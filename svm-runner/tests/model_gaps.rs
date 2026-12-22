//! Chain side of Examples/ModelGaps.lean. From the repo root:
//!   lake build lean-svm Examples.ModelGaps
//!   lake exe lean-svm build Examples.ModelGaps Examples.ModelGaps.gapEntry -o build/model_gaps.so --certify
//!   cargo test --manifest-path svm-runner/Cargo.toml --test model_gaps -- --nocapture
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::str::FromStr;

const ELF: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../build/model_gaps.so");

fn acct(lamports: u64, data: Vec<u8>, owner: Address) -> Account {
    Account { lamports, data, owner, executable: false, rent_epoch: u64::MAX }
}

fn send(svm: &mut LiteSVM, payer: &Keypair, ix: Instruction) -> Result<(), String> {
    let tx = Transaction::new(&[payer], Message::new(&[ix], Some(&payer.pubkey())), svm.latest_blockhash());
    let r = svm.send_transaction(tx).map(|_| ()).map_err(|e| format!("{:?}", e.err));
    svm.expire_blockhash();
    r
}

fn setup() -> (LiteSVM, Keypair) {
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    (svm, payer)
}

/// The model accepts all three; the chain must reject them.
fn gap(tag: u8) -> String {
    let (mut svm, payer) = setup();
    let prog = Address::new_unique();
    svm.add_program(prog, &std::fs::read(ELF).expect("build/model_gaps.so")).unwrap();
    let a = Address::new_unique();
    svm.set_account(a, acct(1_000_000_000, vec![0; 32], prog)).unwrap();
    let accounts = vec![
        AccountMeta::new(a, false),
        AccountMeta::new(payer.pubkey(), true),
        AccountMeta::new_readonly(Address::default(), false),
    ];
    send(&mut svm, &payer, Instruction { program_id: prog, accounts, data: vec![tag] }).unwrap_err()
}

#[test]
fn owner_reassigned_with_nonzero_data() {
    assert!(gap(0).contains("ModifiedProgramId"));
}

#[test]
fn null_hash_slice() {
    assert!(gap(1).contains("ProgramFailedToComplete"));
}

#[test]
fn growth_split_by_a_cpi() {
    assert!(gap(2).contains("InvalidRealloc"));
}

/// InitializeAccount3 on a token account with `lamports` and every byte of 64..165 except the state set to `dirty`.
fn init3(lamports: u64, dirty: u8) -> (Result<(), String>, Vec<u8>) {
    let (mut svm, payer) = setup();
    let tok = Address::from_str("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA").unwrap();
    let (mint, ta) = (Address::new_unique(), Address::new_unique());
    let mut m = vec![0u8; 82];
    m[45] = 1;
    svm.set_account(mint, acct(1_000_000_000, m, tok)).unwrap();
    let mut d = vec![0u8; 165];
    for i in (64..165).filter(|i| *i != 108) {
        d[i] = dirty;
    }
    svm.set_account(ta, acct(lamports, d, tok)).unwrap();
    let mut data = vec![18u8];
    data.extend_from_slice(payer.pubkey().as_ref());
    let accounts = vec![AccountMeta::new(ta, false), AccountMeta::new_readonly(mint, false)];
    let r = send(&mut svm, &payer, Instruction { program_id: tok, accounts, data });
    (r, svm.get_account(&ta).unwrap().data)
}

#[test]
fn init_account3_needs_rent() {
    assert!(init3(1000, 0).0.unwrap_err().contains("Custom(0)"));
    assert!(init3(10_000_000_000, 0).0.is_ok());
}

#[test]
fn init_account3_keeps_old_bytes() {
    let (r, d) = init3(10_000_000_000, 0xFF);
    assert!(r.is_ok() && d[108] == 1);
    assert_eq!(d[64..76], [0xFF; 12]); // amount, delegate option
    assert_eq!(d[129..133], [0xFF; 4]); // close-authority option
}
