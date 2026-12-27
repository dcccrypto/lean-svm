// Differential test suite for lean-svm#267 call-model rebuild (I01-I20)
// against LiteSVM 0.18.2 (Agave 4.3.2, mainnet features, p-token@v1.0.0).
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_rent::Rent,
    solana_signer::Signer,
    solana_transaction::Transaction,
    solana_transaction_error::TransactionError,
    std::{
        collections::HashMap,
        path::PathBuf,
        process::Command,
        sync::{Mutex, OnceLock},
    },
};

const SYSTEM: Address = Address::new_from_array([0; 32]);
const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const NATIVE_MINT: Address = Address::from_str_const("So11111111111111111111111111111111111111112");
const INCINERATOR: Address = Address::from_str_const("1nc1nerator11111111111111111111111111111111");
const CLOCK_SYSVAR: Address = Address::from_str_const("SysvarC1ock11111111111111111111111111111111");
const LAMPORTS_PER_BYTE: u64 = 2575;
const TOKEN_MIN: u64 = 754_475;

fn compile(entry: &str) -> Vec<u8> {
    static CACHE: OnceLock<Mutex<HashMap<String, Vec<u8>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    let mut guard = cache.lock().unwrap();
    if let Some(elf) = guard.get(entry) {
        return elf.clone();
    }
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("calls_hunt_{}_{entry}.so", std::process::id()));
    let status = Command::new(root.join(".lake/build/bin/lean-svm"))
        .args(["build", "Examples.CallsHunt", &format!("Examples.CallsHunt.{entry}"), "-o"])
        .arg(&out)
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .current_dir(&root)
        .status()
        .expect("invoke lean-svm");
    assert!(status.success(), "{entry} failed to compile");
    let elf = std::fs::read(&out).unwrap();
    let _ = std::fs::remove_file(out);
    guard.insert(entry.to_string(), elf.clone());
    elf
}

fn new_svm() -> (LiteSVM, Keypair) {
    let mut svm = LiteSVM::new();
    let mut rent = Rent::default();
    rent.lamports_per_byte = LAMPORTS_PER_BYTE;
    #[allow(deprecated)]
    let threshold = &mut rent.exemption_threshold;
    *threshold = 1.0f64.to_le_bytes();
    svm.set_sysvar(&rent);
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    (svm, payer)
}

fn send_signers(
    svm: &mut LiteSVM,
    payer: &Keypair,
    extra: &[&Keypair],
    ix: Instruction,
) -> Result<Vec<u8>, (TransactionError, Vec<String>)> {
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let mut signers: Vec<&Keypair> = vec![payer];
    for k in extra {
        if k.pubkey() != payer.pubkey() {
            signers.push(*k);
        }
    }
    let tx = Transaction::new(&signers, msg, svm.latest_blockhash());
    svm.send_transaction(tx)
        .map(|m| m.return_data.data)
        .map_err(|e| (e.err, e.meta.logs))
}

fn put(svm: &mut LiteSVM, key: Address, owner: Address, lamports: u64, data: Vec<u8>) {
    svm.set_account(
        key,
        Account {
            lamports,
            data,
            owner,
            executable: false,
            rent_epoch: u64::MAX,
        },
    )
    .unwrap();
}

fn spl_mint(auth: &Address, supply: u64, dec: u8) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[0..4].copy_from_slice(&1u32.to_le_bytes());
    d[4..36].copy_from_slice(auth.as_ref());
    d[36..44].copy_from_slice(&supply.to_le_bytes());
    d[44] = dec;
    d[45] = 1;
    d
}

fn spl_tok(
    mint: &Address,
    owner: &Address,
    amount: u64,
    state: u8,
    del: Option<(&Address, u64)>,
    native: Option<u64>,
    close: Option<&Address>,
) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    if let Some((dk, da)) = del {
        d[72..76].copy_from_slice(&1u32.to_le_bytes());
        d[76..108].copy_from_slice(dk.as_ref());
        d[121..129].copy_from_slice(&da.to_le_bytes());
    }
    d[108] = state;
    if let Some(res) = native {
        d[109..113].copy_from_slice(&1u32.to_le_bytes());
        d[113..121].copy_from_slice(&res.to_le_bytes());
    }
    if let Some(ck) = close {
        d[129..133].copy_from_slice(&1u32.to_le_bytes());
        d[133..165].copy_from_slice(ck.as_ref());
    }
    d
}

fn mk_ix(
    n_m: u8,
    n_i: u8,
    ms: &[(u8, u8, u8)],
    is: &[u8],
    mode: u8,
    bump: u8,
    cpi_data: &[u8],
) -> Vec<u8> {
    let mut v = vec![n_m, n_i];
    for k in 0..4 {
        let (i, w, s) = ms.get(k).copied().unwrap_or((0, 0, 0));
        v.extend_from_slice(&[i, w, s]);
    }
    for k in 0..4 {
        v.push(is.get(k).copied().unwrap_or(0));
    }
    v.push(mode);
    v.push(bump);
    v.extend_from_slice(cpi_data);
    v
}

fn report(name: &str, r: &Result<Vec<u8>, (TransactionError, Vec<String>)>) {
    match r {
        Ok(d) => println!("CHAIN {name}: OK ret={d:?}"),
        Err((e, logs)) => {
            let tail: Vec<&str> = logs.iter().rev().take(3).rev().map(|s| s.as_str()).collect();
            println!("CHAIN {name}: ERR({e:?}) logs={tail:?}");
        }
    }
}

#[test]
fn run_all_i01_to_i20() {
    let flex_elf = compile("flexCpi");
    let tamper_elf = compile("tamperCpi");
    let pda_elf = compile("pdaCpi");
    let insp_elf = compile("inspectCallee");
    let prog_a = Address::new_from_array([9; 32]);
    let prog_b = Address::new_from_array([8; 32]);
    let prog_c = Address::new_from_array([7; 32]);

    // === I01: Writable program account credited via System::Transfer & UnwrapLamports ===
    {
        for (tag, mode, n_i) in [
            ("I01_sys_transfer_to_exec_raw", 0u8, 2u8),
            ("I01_sys_transfer_to_exec_no_info", 0u8, 1u8),
            ("I01_sys_transfer_to_exec_sdk", 9u8, 2u8),
        ] {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &flex_elf).unwrap();
            svm.add_program(prog_b, &insp_elf).unwrap();
            let before = svm.get_account(&prog_b).unwrap().lamports;
            let src = Keypair::new();
            put(&mut svm, src.pubkey(), SYSTEM, 2_000_000, vec![]);
            let mut cpi = vec![];
            cpi.extend_from_slice(&2u32.to_le_bytes());
            cpi.extend_from_slice(&1000u64.to_le_bytes());
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![
                    AccountMeta::new_readonly(SYSTEM, false),
                    AccountMeta::new(src.pubkey(), true),
                    AccountMeta::new(prog_b, false),
                    AccountMeta::new_readonly(Address::new_from_array([3; 32]), false),
                    AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
                ],
                data: mk_ix(2, n_i, &[(0, 1, 1), (1, 1, 0)], &[0, 1], mode, 0, &cpi),
            };
            let r = send_signers(&mut svm, &payer, &[&src], ix);
            let after = svm.get_account(&prog_b).unwrap().lamports;
            report(tag, &r);
            println!("  {tag}: prog_b lamports {before} -> {after} (delta={})", after.saturating_sub(before));
        }
        // UnwrapLamports to writable executable account
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &flex_elf).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        let before = svm.get_account(&prog_b).unwrap().lamports;
        let wsol = Address::new_from_array([1; 32]);
        let auth = Keypair::new();
        put(&mut svm, wsol, TOKEN, TOKEN_MIN + 500_000, spl_tok(&NATIVE_MINT, &auth.pubkey(), 500_000, 1, None, Some(TOKEN_MIN), None));
        let mut cpi = vec![45, 1];
        cpi.extend_from_slice(&1000u64.to_le_bytes());
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(TOKEN, false),
                AccountMeta::new(wsol, false),
                AccountMeta::new(prog_b, false),
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
            ],
            data: mk_ix(3, 3, &[(0, 1, 0), (1, 1, 0), (2, 0, 1)], &[0, 1, 2], 0, 0, &cpi),
        };
        let r = send_signers(&mut svm, &payer, &[&auth], ix);
        let after = svm.get_account(&prog_b).unwrap().lamports;
        report("I01_unwrap_to_exec_raw", &r);
        println!("  I01_unwrap_to_exec_raw: prog_b lamports {before} -> {after}");
    }

    // === I02: Running program / System / Clock / SPL Token passed writable at top-level and forwarded writable ===
    for (tag, target) in [
        ("I02_self_prog_writable_cpi", prog_a),
        ("I02_system_writable_cpi", SYSTEM),
        ("I02_clock_writable_cpi", CLOCK_SYSVAR),
        ("I02_token_writable_cpi", TOKEN),
    ] {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &flex_elf).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(prog_b, false),
                AccountMeta::new(target, false),
                AccountMeta::new_readonly(Address::new_from_array([2; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([3; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
            ],
            data: mk_ix(1, 0, &[(0, 1, 0)], &[], 0, 0, &[0]),
        };
        let r = send_signers(&mut svm, &payer, &[], ix);
        report(tag, &r);
    }

    // === I03: Executable account as data (no info, oversized info, bogus ptrs, writable inspect) ===
    for (tag, use_tamper, mode, n_i, w) in [
        ("I03a_exec_no_info", false, 0, 0, 0),
        ("I03b_exec_oversized_info", true, 1, 1, 0),
        ("I03c_exec_bogus_dataPtr", true, 3, 1, 0),
        ("I03d_exec_writable_inspect", false, 0, 0, 1),
    ] {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, if use_tamper { &tamper_elf } else { &flex_elf }).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        svm.add_program(prog_c, &insp_elf).unwrap();
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(prog_b, false),
                if w == 1 { AccountMeta::new(prog_c, false) } else { AccountMeta::new_readonly(prog_c, false) },
                AccountMeta::new_readonly(Address::new_from_array([2; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([3; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
            ],
            data: mk_ix(1, n_i, &[(0, w, 0)], &[0], mode, 0, &[0]),
        };
        let r = send_signers(&mut svm, &payer, &[], ix);
        report(tag, &r);
    }

    // === I04: Same account twice with different rights ===
    for (tag, w0, w1, cal_mode) in [
        ("I04a_dup_RO_RW_inspect", 0, 1, 0),
        ("I04b_dup_RO_RW_mutate", 0, 1, 6),
        ("I04c_dup_RW_RO_inspect", 1, 0, 0),
    ] {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &flex_elf).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        let acc = Address::new_from_array([1; 32]);
        put(&mut svm, acc, prog_b, 1_000_000, vec![0; 8]);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(prog_b, false),
                AccountMeta::new(acc, false),
                AccountMeta::new_readonly(Address::new_from_array([2; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([3; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
            ],
            data: mk_ix(2, 1, &[(0, w0, 0), (0, w1, 0)], &[0], 0, 0, &[cal_mode]),
        };
        let r = send_signers(&mut svm, &payer, &[], ix);
        report(tag, &r);
    }
    // I04d/e: SPL Token with duplicate metas [src(RO), dst(W), auth(S), src(W)] and [auth(nonS), auth(S)]
    for (tag, ms) in [
        ("I04d_spl_src_RO_then_RW", [(0, 0, 0), (1, 1, 0), (2, 0, 1), (0, 1, 0)]),
        ("I04e_spl_auth_nonS_then_S", [(0, 1, 0), (1, 1, 0), (2, 0, 0), (2, 0, 1)]),
    ] {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &flex_elf).unwrap();
        let mint = Address::new_from_array([4; 32]);
        let auth = Keypair::new();
        let src = Address::new_from_array([1; 32]);
        let dst = Address::new_from_array([2; 32]);
        put(&mut svm, mint, TOKEN, 1_000_000, spl_mint(&auth.pubkey(), 1000, 6));
        put(&mut svm, src, TOKEN, 1_000_000, spl_tok(&mint, &auth.pubkey(), 1000, 1, None, None, None));
        put(&mut svm, dst, TOKEN, 1_000_000, spl_tok(&mint, &auth.pubkey(), 0, 1, None, None, None));
        let mut cpi = vec![3];
        cpi.extend_from_slice(&100u64.to_le_bytes());
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(TOKEN, false),
                AccountMeta::new(src, false),
                AccountMeta::new(dst, false),
                AccountMeta::new_readonly(auth.pubkey(), true),
                AccountMeta::new_readonly(mint, false),
            ],
            data: mk_ix(4, 3, &ms, &[0, 1, 2], 0, 0, &cpi),
        };
        let r = send_signers(&mut svm, &payer, &[&auth], ix);
        report(tag, &r);
    }

    // === I05: Shrink and read; Close and revive ===
    {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &compile("shrinkAndRead")).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        let acc = Address::new_from_array([1; 32]);
        put(&mut svm, acc, prog_b, 1_000_000, vec![0xAA; 16]);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![AccountMeta::new(acc, false), AccountMeta::new_readonly(prog_b, false)],
            data: vec![],
        };
        report("I05a_shrink_and_read", &send_signers(&mut svm, &payer, &[], ix));
    }
    {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &compile("closeAndRevive")).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        let a0 = Keypair::new();
        let a1 = Keypair::new();
        put(&mut svm, a0.pubkey(), prog_b, 1_000_000, vec![0; 8]);
        put(&mut svm, a1.pubkey(), SYSTEM, 2_000_000, vec![]);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new(a0.pubkey(), true),
                AccountMeta::new(a1.pubkey(), true),
                AccountMeta::new_readonly(SYSTEM, false),
                AccountMeta::new_readonly(prog_b, false),
            ],
            data: vec![],
        };
        report("I05b_close_and_revive", &send_signers(&mut svm, &payer, &[&a0, &a1], ix));
    }

    // === I06: Nested CPI 10 KiB growth cap ===
    {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &compile("nestedGrowCaller")).unwrap();
        svm.add_program(prog_b, &compile("nestedGrowCallee")).unwrap();
        let acc = Address::new_from_array([1; 32]);
        put(&mut svm, acc, prog_b, 50_000_000, vec![0; 8]);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![AccountMeta::new(acc, false), AccountMeta::new_readonly(prog_b, false)],
            data: vec![],
        };
        report("I06_nested_growth_12008_shrink_6008", &send_signers(&mut svm, &payer, &[], ix));
    }

    // === I07: Unpassed foreign lamports / unpassed RO dirty across unrelated CPI ===
    {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &compile("unpassedLamports")).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        let own = Address::new_from_array([1; 32]);
        let frg = Address::new_from_array([2; 32]);
        put(&mut svm, own, prog_a, 2_000_000, vec![]);
        put(&mut svm, frg, SYSTEM, 1_000_000, vec![]);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new(own, false),
                AccountMeta::new(frg, false),
                AccountMeta::new_readonly(prog_b, false),
            ],
            data: vec![],
        };
        report("I07a_unpassed_lamports_credit_then_reduce", &send_signers(&mut svm, &payer, &[], ix));
    }
    {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &compile("unpassedRoDirty")).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        let ro = Address::new_from_array([1; 32]);
        put(&mut svm, ro, SYSTEM, 1_000_000, vec![0; 8]);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![AccountMeta::new_readonly(ro, false), AccountMeta::new_readonly(prog_b, false)],
            data: vec![],
        };
        report("I07b_unpassed_ro_dirty_restored", &send_signers(&mut svm, &payer, &[], ix));
    }

    // === I08: Owner handover to caller, then caller writes & grows ===
    {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &compile("ownerHandover")).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        let acc = Address::new_from_array([1; 32]);
        put(&mut svm, acc, prog_b, 1_000_000, vec![0; 8]);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new(acc, false),
                AccountMeta::new_readonly(prog_a, false),
                AccountMeta::new_readonly(prog_b, false),
            ],
            data: vec![],
        };
        report("I08_owner_handover_to_caller", &send_signers(&mut svm, &payer, &[], ix));
    }

    // === I09: Return data across calls + overlapping buffers ===
    {
        let rd_elf = compile("retDataChain");
        for (tag, m) in [
            ("I09a_own_ret_cleared_by_cpi", 0u8),
            ("I09b_old_cpi_ret_cleared_by_new_cpi", 1u8),
            ("I09_nested_child_ret_preserved", 3u8),
        ] {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &rd_elf).unwrap();
            svm.add_program(prog_b, &insp_elf).unwrap();
            svm.add_program(prog_c, &rd_elf).unwrap();
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![AccountMeta::new_readonly(prog_b, false), AccountMeta::new_readonly(prog_c, false)],
                data: vec![m],
            };
            report(tag, &send_signers(&mut svm, &payer, &[], ix));
        }
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &compile("retDataOverlap")).unwrap();
        report("I09c_get_return_data_overlap", &send_signers(&mut svm, &payer, &[], Instruction { program_id: prog_a, accounts: vec![], data: vec![] }));
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &compile("pdaOverlap")).unwrap();
        report("I09d_pda_overlap", &send_signers(&mut svm, &payer, &[], Instruction { program_id: prog_a, accounts: vec![], data: vec![] }));
    }

    // === I10: Signer seeds (0 seeds, 17 seeds, 33-byte seed, another program's PDA) ===
    for (tag, mode) in [
        ("I10_unused_0seeds", 6u8),
        ("I10_unused_17seeds", 7u8),
        ("I10_unused_33byte_seed", 8u8),
    ] {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &pda_elf).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(prog_b, false),
                AccountMeta::new_readonly(Address::new_from_array([1; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([2; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([3; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
            ],
            data: mk_ix(0, 0, &[], &[], mode, 0, &[9]),
        };
        report(tag, &send_signers(&mut svm, &payer, &[], ix));
    }
    // Signer seeds of another program (try signing for prog_b's PDA from prog_a)
    {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &pda_elf).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        let (other_pda, bump) = Address::find_program_address(&[&[0x42]], &prog_b);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(prog_b, false),
                AccountMeta::new_readonly(other_pda, false),
                AccountMeta::new_readonly(Address::new_from_array([2; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([3; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
            ],
            data: mk_ix(1, 1, &[(0, 0, 1)], &[0], 5, bump, &[9]),
        };
        report("I10_other_program_pda_seeds", &send_signers(&mut svm, &payer, &[], ix));
    }

    // === I11: Token ops with a PROGRAM (executable) account as authority ===
    {
        let auth_prog = Keypair::new();
        let ap = auth_prog.pubkey();
        let mint = Address::new_from_array([4; 32]);
        let src = Address::new_from_array([1; 32]);
        let dst = Address::new_from_array([2; 32]);
        for (tag, n_i, is_wsol, cpi) in [
            ("I11_transfer_exec_auth_with_info", 3u8, false, [vec![3], 100u64.to_le_bytes().to_vec()].concat()),
            ("I11_transfer_exec_auth_no_info", 2u8, false, [vec![3], 100u64.to_le_bytes().to_vec()].concat()),
            ("I11_mintto_exec_auth", 3u8, false, [vec![7], 100u64.to_le_bytes().to_vec()].concat()),
            ("I11_burn_exec_auth", 3u8, false, [vec![8], 100u64.to_le_bytes().to_vec()].concat()),
            ("I11_unwrap_exec_auth", 3u8, true, [vec![45, 1], 100u64.to_le_bytes().to_vec()].concat()),
        ] {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &flex_elf).unwrap();
            svm.add_program(ap, &insp_elf).unwrap();
            put(&mut svm, mint, TOKEN, 1_000_000, spl_mint(&ap, 1000, 6));
            if is_wsol {
                put(&mut svm, src, TOKEN, TOKEN_MIN + 100_000, spl_tok(&NATIVE_MINT, &ap, 100_000, 1, None, Some(TOKEN_MIN), None));
                put(&mut svm, dst, SYSTEM, 1_000_000, vec![]);
            } else {
                put(&mut svm, src, TOKEN, 1_000_000, spl_tok(&mint, &ap, 1000, 1, None, None, None));
                put(&mut svm, dst, TOKEN, 1_000_000, spl_tok(&mint, &ap, 0, 1, None, None, None));
            }
            let (accs, ms) = if tag.contains("mintto") {
                (vec![AccountMeta::new_readonly(TOKEN, false), AccountMeta::new(mint, false), AccountMeta::new(dst, false), AccountMeta::new_readonly(ap, true), AccountMeta::new_readonly(src, false)], [(0,1,0),(1,1,0),(2,0,1)])
            } else if tag.contains("burn") {
                (vec![AccountMeta::new_readonly(TOKEN, false), AccountMeta::new(src, false), AccountMeta::new(mint, false), AccountMeta::new_readonly(ap, true), AccountMeta::new_readonly(dst, false)], [(0,1,0),(1,1,0),(2,0,1)])
            } else {
                (vec![AccountMeta::new_readonly(TOKEN, false), AccountMeta::new(src, false), AccountMeta::new(dst, false), AccountMeta::new_readonly(ap, true), AccountMeta::new_readonly(mint, false)], [(0,1,0),(1,1,0),(2,0,1)])
            };
            let ix = Instruction { program_id: prog_a, accounts: accs, data: mk_ix(3, n_i, &ms, &[0, 1, 2], 0, 0, &cpi) };
            report(tag, &send_signers(&mut svm, &payer, &[&auth_prog], ix));
        }
    }

    // === I12: p-token / System READ-ONLY accounts on zero-amount / self-transfer / no-op (CLASS B!) ===
    {
        let auth = Keypair::new();
        let mint = Address::new_from_array([4; 32]);
        let src = Address::new_from_array([1; 32]);
        let dst = Address::new_from_array([2; 32]);
        let cases: Vec<(&str, Vec<(u8, u8, u8)>, Vec<u8>)> = vec![
            ("I12a_spl_transfer_0_RO", vec![(0,0,0),(1,0,0),(2,0,1)], [vec![3], 0u64.to_le_bytes().to_vec()].concat()),
            ("I12b_spl_transferChecked_0_RO", vec![(0,0,0),(3,0,0),(1,0,0),(2,0,1)], [vec![12], 0u64.to_le_bytes().to_vec(), vec![6]].concat()),
            ("I12c_spl_transfer_self_100_RO", vec![(0,0,0),(0,0,0),(2,0,1)], [vec![3], 100u64.to_le_bytes().to_vec()].concat()),
            ("I12h_spl_transferChecked_self_100_RO", vec![(0,0,0),(3,0,0),(0,0,0),(2,0,1)], [vec![12], 100u64.to_le_bytes().to_vec(), vec![6]].concat()),
            ("I12d_spl_mintto_0_RO", vec![(3,0,0),(1,0,0),(2,0,1)], [vec![7], 0u64.to_le_bytes().to_vec()].concat()),
            ("I12e_spl_burn_0_RO", vec![(0,0,0),(3,0,0),(2,0,1)], [vec![8], 0u64.to_le_bytes().to_vec()].concat()),
            ("I12f_spl_setAuth_same_RO", vec![(0,0,0),(2,0,1)], [vec![6, 2, 1], auth.pubkey().to_bytes().to_vec()].concat()),
        ];
        for (tag, ms, cpi) in cases {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &flex_elf).unwrap();
            put(&mut svm, mint, TOKEN, 1_000_000, spl_mint(&auth.pubkey(), 1000, 6));
            put(&mut svm, src, TOKEN, 1_000_000, spl_tok(&mint, &auth.pubkey(), 1000, 1, None, None, None));
            put(&mut svm, dst, TOKEN, 1_000_000, spl_tok(&mint, &auth.pubkey(), 0, 1, None, None, None));
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![
                    AccountMeta::new_readonly(TOKEN, false),
                    AccountMeta::new_readonly(src, false),
                    AccountMeta::new_readonly(dst, false),
                    AccountMeta::new_readonly(auth.pubkey(), true),
                    AccountMeta::new_readonly(mint, false),
                ],
                data: mk_ix(ms.len() as u8, 4, &ms, &[0, 1, 2, 3], 0, 0, &cpi),
            };
            report(tag, &send_signers(&mut svm, &payer, &[&auth], ix));
        }
        // UnwrapLamports(0) with RO src & dst
        {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &flex_elf).unwrap();
            let wsol = spl_tok(&NATIVE_MINT, &auth.pubkey(), 100_000, 1, None, Some(TOKEN_MIN), None);
            put(&mut svm, src, TOKEN, TOKEN_MIN + 100_000, wsol);
            put(&mut svm, dst, SYSTEM, 1_000_000, vec![]);
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![
                    AccountMeta::new_readonly(TOKEN, false),
                    AccountMeta::new_readonly(src, false),
                    AccountMeta::new_readonly(dst, false),
                    AccountMeta::new_readonly(auth.pubkey(), true),
                    AccountMeta::new_readonly(mint, false),
                ],
                data: mk_ix(3, 3, &[(0,0,0),(1,0,0),(2,0,1)], &[0,1,2], 0, 0, &[&[45,1][..], &0u64.to_le_bytes()].concat()),
            };
            report("I12i_spl_unwrap_0_RO", &send_signers(&mut svm, &payer, &[&auth], ix));
        }
        // System::Transfer(0) with RO non-empty non-system from & RO to
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &flex_elf).unwrap();
        let from = Keypair::new();
        let to = Address::new_from_array([2; 32]);
        put(&mut svm, from.pubkey(), prog_a, 1_000_000, vec![1, 2, 3, 4]);
        put(&mut svm, to, SYSTEM, 1_000_000, vec![]);
        let mut cpi = vec![];
        cpi.extend_from_slice(&2u32.to_le_bytes());
        cpi.extend_from_slice(&0u64.to_le_bytes());
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(SYSTEM, false),
                AccountMeta::new_readonly(from.pubkey(), true),
                AccountMeta::new_readonly(to, false),
                AccountMeta::new_readonly(Address::new_from_array([3; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
            ],
            data: mk_ix(2, 2, &[(0, 0, 1), (1, 0, 0)], &[0, 1], 0, 0, &cpi),
        };
        report("I12g_sys_transfer_0_RO_nonempty_nonSys", &send_signers(&mut svm, &payer, &[&from], ix));
    }

    // === I13: Frozen, delegate, close auth, SetAuthority trailing, UnwrapLamports src==dst & rent, SyncNative ===
    {
        let auth = Keypair::new();
        let del = Keypair::new();
        let mint = Address::new_from_array([4; 32]);
        let src = Address::new_from_array([1; 32]);
        let dst = Address::new_from_array([2; 32]);
        let run_tok = |tag: &str, src_d: Vec<u8>, src_lam: u64, dst_sys: bool, ms: &[(u8,u8,u8)], cpi: &[u8]| {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &flex_elf).unwrap();
            put(&mut svm, mint, TOKEN, 1_000_000, spl_mint(&auth.pubkey(), 1000, 6));
            put(&mut svm, src, TOKEN, src_lam, src_d);
            if dst_sys {
                put(&mut svm, del.pubkey(), SYSTEM, 1_000_000, vec![]);
            } else {
                put(&mut svm, del.pubkey(), TOKEN, 1_000_000, spl_tok(&mint, &auth.pubkey(), 0, 1, None, None, None));
            }
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![
                    AccountMeta::new_readonly(TOKEN, false),
                    AccountMeta::new(src, false),
                    AccountMeta::new(del.pubkey(), true),
                    AccountMeta::new_readonly(auth.pubkey(), true),
                    AccountMeta::new(mint, false),
                ],
                data: mk_ix(ms.len() as u8, 4, ms, &[0, 1, 2, 3], 0, 0, cpi),
            };
            let r = send_signers(&mut svm, &payer, &[&auth, &del], ix);
            let after_amt = u64::from_le_bytes(svm.get_account(&src).unwrap().data[64..72].try_into().unwrap());
            let after_lam = svm.get_account(&src).unwrap().lamports;
            report(tag, &r);
            if tag.contains("unwrap_self") || tag.contains("amt0_delAmt0") {
                let del_opt = u32::from_le_bytes(svm.get_account(&src).unwrap().data[72..76].try_into().unwrap());
                println!("  {tag}: after src.amount={after_amt} src.lamports={after_lam} delOpt={del_opt}");
            }
        };
        let frozen = spl_tok(&mint, &auth.pubkey(), 1000, 2, None, None, None);
        let frozen_wsol = spl_tok(&NATIVE_MINT, &auth.pubkey(), 100_000, 2, None, Some(TOKEN_MIN), None);
        let state3_wsol = spl_tok(&NATIVE_MINT, &auth.pubkey(), 100_000, 3, None, Some(TOKEN_MIN), None);
        let del_eq_own = spl_tok(&mint, &auth.pubkey(), 1000, 1, Some((&auth.pubkey(), 10)), None, None);
        let del_zero = spl_tok(&mint, &auth.pubkey(), 1000, 1, Some((&del.pubkey(), 0)), None, None);
        let normal = spl_tok(&mint, &auth.pubkey(), 1000, 1, None, None, None);
        let normal_wsol = spl_tok(&NATIVE_MINT, &auth.pubkey(), 100_000, 1, None, Some(TOKEN_MIN), None);

        run_tok("I13a_setAuth_close_frozen", frozen.clone(), 1_000_000, false, &[(0,1,0),(2,0,1)], &[&[6,3,1][..], dst.as_ref()].concat());
        run_tok("I13a_setAuth_owner_frozen", frozen.clone(), 1_000_000, false, &[(0,1,0),(2,0,1)], &[&[6,2,1][..], dst.as_ref()].concat());
        run_tok("I13a_unwrap_frozen_state2", frozen_wsol, TOKEN_MIN + 100_000, true, &[(0,1,0),(1,1,0),(2,0,1)], &[&[45,1][..], &100u64.to_le_bytes()].concat());
        run_tok("I13a_unwrap_state3", state3_wsol, TOKEN_MIN + 100_000, true, &[(0,1,0),(1,1,0),(2,0,1)], &[&[45,1][..], &100u64.to_le_bytes()].concat());
        run_tok("I13b_delegate_eq_owner_over_delAmt", del_eq_own.clone(), 1_000_000, false, &[(0,1,0),(1,1,0),(2,0,1)], &[&[3][..], &50u64.to_le_bytes()].concat());
        run_tok("I13b_delegate_self_xfer_over_delAmt", del_eq_own, 1_000_000, false, &[(0,1,0),(0,1,0),(2,0,1)], &[&[3][..], &50u64.to_le_bytes()].concat());
        run_tok("I13b_delegate_amt0_delAmt0", del_zero, 1_000_000, false, &[(0,1,0),(1,1,0),(1,0,1)], &[&[3][..], &0u64.to_le_bytes()].concat());
        run_tok("I13c_setAuth_trailing_byte_none", normal.clone(), 1_000_000, false, &[(0,1,0),(2,0,1)], &[6, 3, 0, 0xFF]);
        run_tok("I13c_setAuth_trailing_byte_some", normal, 1_000_000, false, &[(0,1,0),(2,0,1)], &[&[6,3,1][..], dst.as_ref(), &[0xFF]].concat());
        run_tok("I13d_unwrap_self_100", normal_wsol.clone(), TOKEN_MIN + 100_000, true, &[(0,1,0),(0,1,0),(2,0,1)], &[&[45,1][..], &100u64.to_le_bytes()].concat());
        run_tok("I13f_unwrap_below_reserve", normal_wsol.clone(), TOKEN_MIN + 50, true, &[(0,1,0),(1,1,0),(2,0,1)], &[&[45,1][..], &100u64.to_le_bytes()].concat());
        // UnwrapLamports to empty account (10 lamports) vs incinerator
        for (tag, target_key) in [("I13d_unwrap_empty_normal_10", dst), ("I13d_unwrap_empty_incinerator_10", INCINERATOR)] {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &flex_elf).unwrap();
            put(&mut svm, src, TOKEN, TOKEN_MIN + 100_000, normal_wsol.clone());
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![
                    AccountMeta::new_readonly(TOKEN, false),
                    AccountMeta::new(src, false),
                    AccountMeta::new(target_key, false),
                    AccountMeta::new_readonly(auth.pubkey(), true),
                    AccountMeta::new_readonly(mint, false),
                ],
                data: mk_ix(3, 3, &[(0,1,0),(1,1,0),(2,0,1)], &[0,1,2], 0, 0, &[&[45,1][..], &10u64.to_le_bytes()].concat()),
            };
            report(tag, &send_signers(&mut svm, &payer, &[&auth], ix));
        }
        // I13e: SyncNative with stored reserve != live rentMin -> violates TokenKept.backed!
        {
            let (mut svm, payer) = new_svm();
            // Raise live rentMin to ~1_500_000 (lamports_per_byte = 5120 -> 293*5120 = 1_500_160)
            let mut rent = Rent::default();
            rent.lamports_per_byte = 5120;
            #[allow(deprecated)]
            let threshold = &mut rent.exemption_threshold;
            *threshold = 1.0f64.to_le_bytes();
            svm.set_sysvar(&rent);
            // wSOL has stored reserve = 754_475, lamports = 3_000_000, amount = 1_000_000 (backed under live rent: 1M + 1.5M <= 3M)
            let wsol = spl_tok(&NATIVE_MINT, &auth.pubkey(), 1_000_000, 1, None, Some(TOKEN_MIN), None);
            put(&mut svm, src, TOKEN, 3_000_000, wsol);
            let ix = Instruction { program_id: TOKEN, accounts: vec![AccountMeta::new(src, false)], data: vec![17] };
            let r = send_signers(&mut svm, &payer, &[], ix);
            let after_amt = u64::from_le_bytes(svm.get_account(&src).unwrap().data[64..72].try_into().unwrap());
            report("I13e_syncNative_breaks_TokenKept_backed", &r);
            println!("  I13e: after SyncNative amount={after_amt} live_rentMin=1500160 sum={} > lamports=3000000", after_amt + 1_500_160);
        }
    }

    // === I14: Depth 4, 5, 8, 9 ===
    {
        let relay_elf = compile("depthRelay");
        for (tag, hops) in [
            ("I14_depth_4_hops3", 3u8),
            ("I14_depth_5_hops4", 4u8),
            ("I14_depth_8_hops7", 7u8),
            ("I14_depth_9_hops8", 8u8),
        ] {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &relay_elf).unwrap();
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![AccountMeta::new_readonly(prog_a, false)],
                data: vec![hops],
            };
            report(tag, &send_signers(&mut svm, &payer, &[], ix));
        }
    }

    // === I15: infosLen 1/32/64/65/128/129, meta flag = 2, 1232-byte tx limit ===
    {
        let many_elf = compile("manyInfosCpi");
        for cnt in [1u8, 32, 64, 65, 128, 129] {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &many_elf).unwrap();
            svm.add_program(prog_b, &insp_elf).unwrap();
            let scratch = Address::new_from_array([99; 32]);
            put(&mut svm, scratch, prog_a, 100_000_000, vec![0; 8192]);
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![
                    AccountMeta::new_readonly(prog_b, false),
                    AccountMeta::new(scratch, false),
                ],
                data: vec![cnt],
            };
            report(&format!("I15a_infos_{cnt}"), &send_signers(&mut svm, &payer, &[], ix));
        }
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &flex_elf).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        let acc = Address::new_from_array([1; 32]);
        put(&mut svm, acc, prog_b, 1_000_000, vec![0; 8]);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(prog_b, false),
                AccountMeta::new(acc, false),
                AccountMeta::new_readonly(Address::new_from_array([2; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([3; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
            ],
            data: mk_ix(1, 1, &[(0, 2, 0)], &[0], 0, 0, &[9]),
        };
        report("I15b_meta_writable_2", &send_signers(&mut svm, &payer, &[], ix));
        // I15c: 1,232-byte serialized tx limit (1 sig = 65 bytes + message_data.len())
        for (tag, payload_len) in [("I15c_tx_size_1232", 1062usize), ("I15c_tx_size_1233", 1063usize), ("I15c_tx_size_1300", 1130usize)] {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_b, &insp_elf).unwrap();
            let data = vec![9u8; payload_len];
            let ix = Instruction { program_id: prog_b, accounts: vec![], data };
            let msg = Message::new(&[ix], Some(&payer.pubkey()));
            let tx = Transaction::new(&[&payer], msg, svm.latest_blockhash());
            let sz = 65 + tx.message_data().len();
            let r = svm.send_transaction(tx).map(|m| m.return_data.data).map_err(|e| (e.err, e.meta.logs));
            report(&format!("{tag}_wire{sz}"), &r);
        }
    }

    // === I17: infoResizeSelf ===
    {
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &compile("infoResizeSelf")).unwrap();
        let acc = Address::new_from_array([1; 32]);
        put(&mut svm, acc, prog_a, 1_000_000, vec![0; 8]);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![AccountMeta::new(acc, false), AccountMeta::new_readonly(prog_a, false)],
            data: vec![0],
        };
        report("I17_info_resize_self", &send_signers(&mut svm, &payer, &[], ix));
    }

    // === I18 / I19 / I20 ===
    {
        // I18: InitAcc3 with dirty bytes 0..64
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &flex_elf).unwrap();
        let acc = Address::new_from_array([1; 32]);
        let mint = Address::new_from_array([2; 32]);
        let own = Address::new_from_array([3; 32]);
        let mut dirty = vec![0xFFu8; 64];
        dirty.extend_from_slice(&[0u8; 101]);
        put(&mut svm, acc, TOKEN, TOKEN_MIN, dirty);
        put(&mut svm, mint, TOKEN, 1_000_000, spl_mint(&own, 1000, 6));
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(TOKEN, false),
                AccountMeta::new(acc, false),
                AccountMeta::new_readonly(mint, false),
                AccountMeta::new_readonly(own, false),
                AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
            ],
            data: mk_ix(2, 2, &[(0,1,0),(1,0,0)], &[0,1], 0, 0, &[&[18u8][..], own.as_ref()].concat()),
        };
        report("I18_initAcc3_dirty_0_64", &send_signers(&mut svm, &payer, &[], ix));

        // I18b: InitAcc3 with dirty byte at offset 70 (in 64..165) while state@108 == 0
        {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &flex_elf).unwrap();
            let mut dirty2 = vec![0u8; 165];
            dirty2[70] = 0xAA;
            put(&mut svm, acc, TOKEN, TOKEN_MIN, dirty2);
            put(&mut svm, mint, TOKEN, 1_000_000, spl_mint(&own, 1000, 6));
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![
                    AccountMeta::new_readonly(TOKEN, false),
                    AccountMeta::new(acc, false),
                    AccountMeta::new_readonly(mint, false),
                    AccountMeta::new_readonly(own, false),
                    AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
                ],
                data: mk_ix(2, 2, &[(0,1,0),(1,0,0)], &[0,1], 0, 0, &[&[18u8][..], own.as_ref()].concat()),
            };
            report("I18b_initAcc3_dirty_64_165", &send_signers(&mut svm, &payer, &[], ix));
        }

        // I19: Trailing bytes on ALL 7 SPL Token ops (with distinct mint=[4;32]!)
        let auth = Keypair::new();
        let mint4 = Address::new_from_array([4; 32]);
        let src = Address::new_from_array([1; 32]);
        let dst = Address::new_from_array([2; 32]);
        for (tag, is_wsol, ms, cpi) in [
            ("I19_transfer_trailing", false, vec![(0,1,0),(1,1,0),(2,0,1)], [&[3u8][..], &10u64.to_le_bytes(), &[0xFF]].concat()),
            ("I19_transferChecked_trailing", false, vec![(0,1,0),(3,0,0),(1,1,0),(2,0,1)], [&[12u8][..], &10u64.to_le_bytes(), &[6, 0xFF]].concat()),
            ("I19_mintto_trailing", false, vec![(3,1,0),(1,1,0),(2,0,1)], [&[7u8][..], &10u64.to_le_bytes(), &[0xFF]].concat()),
            ("I19_burn_trailing", false, vec![(0,1,0),(3,1,0),(2,0,1)], [&[8u8][..], &10u64.to_le_bytes(), &[0x00]].concat()),
            ("I19_unwrap_none_trailing", true, vec![(0,1,0),(1,1,0),(2,0,1)], vec![45u8, 0, 0xFF]),
            ("I19_unwrap_some_trailing", true, vec![(0,1,0),(1,1,0),(2,0,1)], [&[45u8, 1][..], &10u64.to_le_bytes(), &[0xFF]].concat()),
        ] {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &flex_elf).unwrap();
            put(&mut svm, mint4, TOKEN, 1_000_000, spl_mint(&auth.pubkey(), 1000, 6));
            if is_wsol {
                put(&mut svm, src, TOKEN, TOKEN_MIN + 1000, spl_tok(&NATIVE_MINT, &auth.pubkey(), 1000, 1, None, Some(TOKEN_MIN), None));
                put(&mut svm, dst, SYSTEM, 1_000_000, vec![]);
            } else {
                put(&mut svm, src, TOKEN, 1_000_000, spl_tok(&mint4, &auth.pubkey(), 1000, 1, None, None, None));
                put(&mut svm, dst, TOKEN, 1_000_000, spl_tok(&mint4, &auth.pubkey(), 0, 1, None, None, None));
            }
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![
                    AccountMeta::new_readonly(TOKEN, false),
                    AccountMeta::new(src, false),
                    AccountMeta::new(dst, false),
                    AccountMeta::new_readonly(auth.pubkey(), true),
                    AccountMeta::new(mint4, false),
                ],
                data: mk_ix(ms.len() as u8, 4, &ms, &[0, 1, 2, 3], 0, 0, &cpi),
            };
            report(tag, &send_signers(&mut svm, &payer, &[&auth], ix));
        }
        // I19 initAcc3 trailing
        {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &flex_elf).unwrap();
            put(&mut svm, acc, TOKEN, TOKEN_MIN, vec![0u8; 165]);
            put(&mut svm, mint4, TOKEN, 1_000_000, spl_mint(&own, 1000, 6));
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![
                    AccountMeta::new_readonly(TOKEN, false),
                    AccountMeta::new(acc, false),
                    AccountMeta::new_readonly(mint4, false),
                    AccountMeta::new_readonly(own, false),
                    AccountMeta::new_readonly(Address::new_from_array([5; 32]), false),
                ],
                data: mk_ix(2, 2, &[(0,1,0),(1,0,0)], &[0,1], 0, 0, &[&[18u8][..], own.as_ref(), &[0xFF]].concat()),
            };
            report("I19_initAcc3_trailing", &send_signers(&mut svm, &payer, &[], ix));
        }

        // I20a..d: System::Allocate(0) RO, Transfer trailing, Assign same RO, Transfer self RO
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &flex_elf).unwrap();
        let a = Keypair::new();
        put(&mut svm, a.pubkey(), SYSTEM, 1_000_000, vec![]);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(SYSTEM, false),
                AccountMeta::new_readonly(a.pubkey(), true),
                AccountMeta::new_readonly(Address::new_from_array([2; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([3; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
            ],
            data: mk_ix(1, 1, &[(0, 0, 1)], &[0], 0, 0, &[&8u32.to_le_bytes()[..], &0u64.to_le_bytes()].concat()),
        };
        report("I20a_sys_allocate_0_RO", &send_signers(&mut svm, &payer, &[&a], ix));

        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &flex_elf).unwrap();
        let a = Keypair::new();
        let b = Address::new_from_array([2; 32]);
        put(&mut svm, a.pubkey(), SYSTEM, 1_000_000, vec![]);
        put(&mut svm, b, SYSTEM, 1_000_000, vec![]);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(SYSTEM, false),
                AccountMeta::new(a.pubkey(), true),
                AccountMeta::new(b, false),
                AccountMeta::new_readonly(Address::new_from_array([3; 32]), false),
                AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
            ],
            data: mk_ix(2, 2, &[(0, 1, 1), (1, 1, 0)], &[0, 1], 0, 0, &[&2u32.to_le_bytes()[..], &10u64.to_le_bytes(), &[0xFF]].concat()),
        };
        report("I20b_sys_transfer_trailing", &send_signers(&mut svm, &payer, &[&a], ix));

        // I20c: System::Assign to same owner on RO account
        {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &flex_elf).unwrap();
            let a = Keypair::new();
            put(&mut svm, a.pubkey(), prog_a, 1_000_000, vec![1,2,3,4]);
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![
                    AccountMeta::new_readonly(SYSTEM, false),
                    AccountMeta::new_readonly(a.pubkey(), false),
                    AccountMeta::new_readonly(Address::new_from_array([2; 32]), false),
                    AccountMeta::new_readonly(Address::new_from_array([3; 32]), false),
                    AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
                ],
                data: mk_ix(1, 1, &[(0, 0, 0)], &[0], 0, 0, &[&1u32.to_le_bytes()[..], prog_a.as_ref()].concat()),
            };
            report("I20c_sys_assign_same_RO_nonSigner", &send_signers(&mut svm, &payer, &[], ix));
        }
        // I20d: System::Transfer self (a -> a, 100) on RO account
        {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &flex_elf).unwrap();
            let a = Keypair::new();
            put(&mut svm, a.pubkey(), SYSTEM, 1_000_000, vec![]);
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![
                    AccountMeta::new_readonly(SYSTEM, false),
                    AccountMeta::new_readonly(a.pubkey(), true),
                    AccountMeta::new_readonly(Address::new_from_array([2; 32]), false),
                    AccountMeta::new_readonly(Address::new_from_array([3; 32]), false),
                    AccountMeta::new_readonly(Address::new_from_array([4; 32]), false),
                ],
                data: mk_ix(2, 1, &[(0, 0, 1), (0, 0, 0)], &[0], 0, 0, &[&2u32.to_le_bytes()[..], &100u64.to_le_bytes()].concat()),
            };
            report("I20d_sys_transfer_self_100_RO", &send_signers(&mut svm, &payer, &[&a], ix));
        }
    }

    // === Follow-ups: I15a stack infos, I01 bump, F1 roTokenBypass PoC ===
    {
        let stack_elf = compile("manyInfosStack");
        for cnt in [1u8, 64, 65, 128, 129] {
            let (mut svm, payer) = new_svm();
            svm.add_program(prog_a, &stack_elf).unwrap();
            svm.add_program(prog_b, &insp_elf).unwrap();
            let ix = Instruction {
                program_id: prog_a,
                accounts: vec![AccountMeta::new_readonly(prog_b, false)],
                data: vec![cnt],
            };
            report(&format!("I15a_stack_infos_{cnt}"), &send_signers(&mut svm, &payer, &[], ix));
        }

        let bump_elf = compile("sysTransferToExecBump");
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &bump_elf).unwrap();
        svm.add_program(prog_b, &insp_elf).unwrap();
        let before = svm.get_account(&prog_b).unwrap().lamports;
        let src = Keypair::new();
        put(&mut svm, src.pubkey(), SYSTEM, 2_000_000, vec![]);
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(SYSTEM, false),
                AccountMeta::new(src.pubkey(), true),
                AccountMeta::new(prog_b, false),
            ],
            data: vec![],
        };
        let r = send_signers(&mut svm, &payer, &[&src], ix);
        let after = svm.get_account(&prog_b).unwrap().lamports;
        report("I01_sys_transfer_to_exec_bump", &r);
        println!("  I01_sys_transfer_to_exec_bump: prog_b lamports {before} -> {after} (delta={})", after.saturating_sub(before));

        let poc_elf = compile("roTokenBypass");
        let (mut svm, payer) = new_svm();
        svm.add_program(prog_a, &poc_elf).unwrap();
        let auth = Keypair::new();
        let mint = Address::new_from_array([4; 32]);
        let tok = Address::new_from_array([1; 32]);
        put(&mut svm, mint, TOKEN, 1_000_000, spl_mint(&auth.pubkey(), 1000, 6));
        put(&mut svm, tok, TOKEN, 1_000_000, spl_tok(&mint, &auth.pubkey(), 1000, 1, None, None, None));
        let ix = Instruction {
            program_id: prog_a,
            accounts: vec![
                AccountMeta::new_readonly(TOKEN, false),
                AccountMeta::new_readonly(tok, false),
                AccountMeta::new_readonly(auth.pubkey(), true),
            ],
            data: vec![],
        };
        report("F1_poc_roTokenBypass", &send_signers(&mut svm, &payer, &[&auth], ix));
    }
}
