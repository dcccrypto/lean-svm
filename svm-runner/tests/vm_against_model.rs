// Raw sBPF v3 bytecode: `lean-svm --oracle` against `solana-sbpf` 0.23.0.
// Needs `lake build lean-svm`.
use solana_sbpf::{
    aligned_memory::AlignedMemory,
    ebpf,
    elf::Executable,
    error::ProgramResult,
    memory_region::{MemoryMapping, MemoryRegion},
    program::{BuiltinProgram, FunctionRegistry, SBPFVersion},
    verifier::{RequisiteVerifier, Verifier},
    vm::{CallFrame, Config, ContextObject, EbpfVm, ExecutionMode},
};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Arc;

const V3: SBPFVersion = SBPFVersion::V3;

struct Model {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Model {
    fn start() -> Self {
        let bin = concat!(env!("CARGO_MANIFEST_DIR"), "/../.lake/build/bin/lean-svm");
        let mut child = Command::new(bin)
            .arg("--oracle")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("lake build lean-svm");
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        Self { child, stdin, stdout }
    }

    /// The verifier's answer, the status and `r0`.
    fn run(&mut self, code: &[u8], r1: u64, r2: u64) -> (String, String, u64) {
        let hex: String = code.iter().map(|b| format!("{b:02x}")).collect();
        writeln!(
            self.stdin,
            r#"{{"kind":"sbpf","bytesHex":"{hex}","textBase":4294967296,"cuBudget":50,"initRegs":[{{"reg":1,"val":{r1}}},{{"reg":2,"val":{r2}}},{{"reg":10,"val":8192}}],"watchRegs":[0]}}"#
        )
        .unwrap();
        self.stdin.flush().unwrap();
        let mut line = String::new();
        self.stdout.read_line(&mut line).unwrap();
        let text = |key: &str| {
            let at = line.find(&format!("\"{key}\":")).unwrap_or_else(|| panic!("{key}: {line}")) + key.len() + 3;
            line[at..].trim_start().trim_start_matches('"').split(['"', ',', '}']).next().unwrap().to_string()
        };
        (text("verify"), text("status"), text("r0").parse().unwrap())
    }
}

impl Drop for Model {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

struct Meter(u64, MemoryMapping);

impl ContextObject for Meter {
    fn consume(&mut self, amount: u64) {
        self.0 = self.0.saturating_sub(amount);
    }
    fn get_remaining(&self) -> u64 {
        self.0
    }
    fn active_mapping_ptr(&mut self) -> std::ptr::NonNull<MemoryMapping> {
        std::ptr::NonNull::from(&mut self.1)
    }
}

fn insn(opc: u8, dst: u8, src: u8, off: i16, imm: i32) -> [u8; 8] {
    let mut b = [opc, dst | src << 4, 0, 0, 0, 0, 0, 0];
    b[2..4].copy_from_slice(&off.to_le_bytes());
    b[4..].copy_from_slice(&imm.to_le_bytes());
    b
}

fn vm_config() -> Config {
    Config { enabled_sbpf_versions: V3..=V3, ..Config::default() }
}

fn chain_verifier(code: &[u8]) -> Result<(), String> {
    RequisiteVerifier::verify(code, &vm_config(), V3).map_err(|e| format!("{e:?}"))
}

/// `r0` from the interpreter, or from the JIT.
fn chain_run(code: &[u8], r1: u64, r2: u64, jit: bool) -> Result<u64, String> {
    let config = vm_config();
    let loader = Arc::new(BuiltinProgram::new_loader(config.clone()));
    #[allow(unused_mut)]
    let mut exec =
        Executable::<Meter>::new_from_text_bytes(code, loader.clone(), V3, FunctionRegistry::default()).unwrap();
    let mut mode = ExecutionMode::Interpreted;
    if jit {
        #[cfg(all(target_arch = "x86_64", not(target_os = "windows")))]
        {
            exec.jit_compile().unwrap();
            mode = ExecutionMode::Jit;
        }
    }
    let mut stack = AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(config.stack_size());
    let len = stack.len();
    let regions = vec![MemoryRegion::new(stack.as_slice_mut() as *mut [u8], ebpf::MM_STACK_START)];
    let mapping = unsafe { MemoryMapping::new(regions, &config, V3) }.unwrap();
    let mut meter = Meter(50, mapping);
    let mut frames = vec![CallFrame::default(); config.max_call_depth];
    let mut vm = EbpfVm::new(loader, V3, &mut meter, len);
    vm.registers[1] = r1;
    vm.registers[2] = r2;
    match vm.execute_program(&exec, &mut mode, &mut frames).1 {
        ProgramResult::Ok(r0) => Ok(r0),
        ProgramResult::Err(e) => Err(format!("{e:?}")),
    }
}

/// lean-svm#262, item 1: `ADD32`, `SUB32` and `MUL32` sign-extend their result in v3.
#[test]
fn alu32_results_agree() {
    let values = [
        0u64, 1, 2, 31, 0x7fff_ffff, 0x8000_0000, 0x8000_0001, 0xffff_ffff, 0x1_0000_0000, 0xdead_beef_8000_0001,
        0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000, u64::MAX,
    ];
    let mut model = Model::start();
    let (mut cases, mut negative, mut differ) = (0, 0, vec![]);
    let mut check = |code: Vec<u8>, a: u64, b: u64, exact: u32| {
        let chain = chain_run(&code, a, b, false).unwrap();
        let (_, status, r0) = model.run(&code, a, b);
        assert_eq!(chain, chain_run(&code, a, b, true).unwrap());
        cases += 1;
        if exact >> 31 == 1 {
            negative += 1;
            // Zero-extended it would be `exact as u64`.
            assert_eq!(chain, exact as i32 as i64 as u64);
        }
        if status != "halted" || r0 != chain {
            differ.push(format!("{code:02x?} r1={a:#x} r2={b:#x}: model {status} {r0:#x}, chain {chain:#x}"));
        }
    };
    let ops: [(u8, u8, fn(u32, u32) -> u32); 3] = [
        (ebpf::ADD32_REG, ebpf::ADD32_IMM, u32::wrapping_add),
        (ebpf::SUB32_REG, ebpf::SUB32_IMM, u32::wrapping_sub),
        (ebpf::MUL32_REG, ebpf::MUL32_IMM, u32::wrapping_mul),
    ];
    let start = insn(ebpf::MOV64_REG, 0, 1, 0, 0);
    let exit = insn(ebpf::EXIT, 0, 0, 0, 0);
    for (reg, imm, exact) in ops {
        for a in values {
            for b in values {
                let e = exact(a as u32, b as u32);
                check([start, insn(reg, 0, 2, 0, 0), exit].concat(), a, b, e);
                check([start, insn(imm, 0, 0, 0, b as u32 as i32), exit].concat(), a, b, e);
            }
        }
    }
    println!("{cases} cases, {negative} with bit 31 set, {} differ", differ.len());
    assert!(differ.is_empty(), "{differ:#?}");
}

/// A conditional jump that compares `r10` as `dst`.
#[test]
fn jump_on_r10_verifier() {
    let jumps: Vec<u8> = (0u8..=255)
        .filter(|o| matches!(o & 7, 5 | 6) && !matches!(o & 0xf0, 0x00 | 0x80 | 0x90 | 0xe0 | 0xf0))
        .collect();
    let mut model = Model::start();
    let mut differ = 0;
    for &opc in &jumps {
        // The same jump on `r1`, as a control.
        for dst in [1, 10] {
            let code = [insn(opc, dst, 0, 0, 0), insn(ebpf::EXIT, 0, 0, 0, 0)].concat();
            let chain = chain_verifier(&code);
            let (verify, status, _) = model.run(&code, 0, 0);
            if (verify == "ok") != chain.is_ok() {
                differ += 1;
                println!("{opc:#04x} dst=r{dst}: model verifier {verify}, run {status}; chain {chain:?}");
            }
            assert!(dst == 10 || chain.is_ok());
        }
    }
    println!("{} jumps, {differ} differ", jumps.len());
    assert_eq!(differ, 0);
}

/// All opcodes with some `dst`, `src` and `imm`: nothing passes the model's verifier that solana-sbpf refuses.
#[test]
fn verifier_sweep() {
    let mut model = Model::start();
    let (mut cases, mut only_model, mut only_chain) = (0, vec![], vec![]);
    for opc in 0u8..=255 {
        for dst in [0u8, 9, 10, 11] {
            for src in [0u8, 1, 10, 11] {
                for imm in [0, 16] {
                    let code = [insn(opc, dst, src, 0, imm), insn(ebpf::EXIT, 0, 0, 0, 0)].concat();
                    let chain = chain_verifier(&code);
                    let (verify, ..) = model.run(&code, 0, 0);
                    cases += 1;
                    match (verify == "ok", chain.is_ok()) {
                        (true, false) => only_model.push((opc, dst)),
                        (false, true) => only_chain.push((opc, dst)),
                        _ => {}
                    }
                }
            }
        }
    }
    println!("{cases} programs; only the model accepts {}, only the chain {}", only_model.len(), only_chain.len());
    only_model.dedup();
    assert!(only_model.is_empty(), "(opcode, dst): {only_model:02x?}");
}
