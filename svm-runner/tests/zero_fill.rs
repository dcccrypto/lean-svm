//! Reads of a `stackAlloc` buffer bounded only by a branch must see zeros in a reused frame.
//!   lake build lean-svm Examples.ZeroFillRepro
//!   for e in eReq eRet eParam eCmp eLoad eConst; do
//!     lake exe lean-svm build Examples.ZeroFillRepro Examples.ZeroFillRepro.$e -o build/zero_fill_$e.so; done
//!   cargo test --manifest-path svm-runner/Cargo.toml --test zero_fill
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

fn run(entry: &str) -> Vec<u8> {
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
    let id = Address::new_unique();
    let elf = format!("{}/../build/zero_fill_{entry}.so", env!("CARGO_MANIFEST_DIR"));
    svm.add_program(id, &std::fs::read(elf).unwrap()).unwrap();
    let data = [16u64, 0xDEAD_BEEF_CAFE_BABE].iter().flat_map(|x| x.to_le_bytes()).collect();
    let ix = Instruction { program_id: id, accounts: vec![], data };
    let tx = Transaction::new(&[&payer], Message::new(&[ix], Some(&payer.pubkey())), svm.latest_blockhash());
    svm.send_transaction(tx).unwrap().return_data.data
}

macro_rules! zero { ($($n:ident $e:literal),*) => { $(#[test] fn $n() { let d = run($e); assert!(d.iter().all(|b| *b == 0), "stale bytes: {d:02x?}"); })* } }
zero!(require_then_return "eReq", if_then_return "eRet", through_a_parameter "eParam", memcmp_result "eCmp", guarded_load "eLoad", constant_length "eConst");
