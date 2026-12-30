//! What a program may touch since `virtual_address_space_adjustments` and `account_data_direct_mapping`, both active on
//! mainnet: `Examples/LiveRegions.lean`.
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, error::InstructionError, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use std::{path::PathBuf, process::Command};

fn compile(entry: &str) -> Vec<u8> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::temp_dir().join(format!("live_regions_{}_{entry}_{:?}.so", std::process::id(), std::thread::current().id()));
    let status = Command::new(root.join(".lake/build/bin/lean-svm"))
        .args(["build", "Examples.LiveRegions", &format!("Examples.LiveRegions.{entry}"), "-o"])
        .arg(&out)
        .arg("--certify")
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .current_dir(&root)
        .status()
        .expect("invoke compiler");
    assert!(status.success(), "{entry} must compile");
    let elf = std::fs::read(&out).unwrap();
    let _ = std::fs::remove_file(out);
    elf
}

fn run(entry: &str, price: u64, writable: bool, own: bool) -> Result<(), TransactionError> {
    let program = Address::new_from_array([9; 32]);
    let record = Address::new_from_array([1; 32]);
    let mut svm = LiteSVM::new();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    svm.add_program(program, &compile(entry)).unwrap();
    let owner = if own { program } else { Address::new_from_array([7; 32]) };
    let data = 100u64.to_le_bytes().to_vec();
    svm.set_account(record, Account { lamports: 5_000_000, data, owner, executable: false, rent_epoch: u64::MAX })
        .unwrap();
    let meta = if writable { AccountMeta::new(record, false) } else { AccountMeta::new_readonly(record, false) };
    let ix = Instruction { program_id: program, data: price.to_le_bytes().to_vec(), accounts: vec![meta] };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer], message, svm.latest_blockhash());
    svm.send_transaction(tx).map(|_| ()).map_err(|e| e.err)
}

fn refused(e: InstructionError) -> Result<(), TransactionError> {
    Err(TransactionError::InstructionError(0, e))
}

#[test]
fn controls() {
    assert_eq!(run("keepHighest", 50, true, true), Ok(()));
    assert_eq!(run("keepHighest", 150, true, true), Ok(()));
    assert_eq!(run("storeOnlyHigher", 50, false, true), Ok(()));
    assert_eq!(run("storeOnlyHigher", 50, true, false), Ok(()));
}

#[test]
fn storing_the_same_word_in_a_read_only_account_is_refused() {
    assert_eq!(run("keepHighest", 50, false, true), refused(InstructionError::ReadonlyDataModified));
}

#[test]
fn storing_the_same_word_in_an_account_of_another_program_is_refused() {
    assert_eq!(run("keepHighest", 50, true, false), refused(InstructionError::ExternalAccountDataModified));
}

#[test]
fn a_read_behind_the_data_is_refused() {
    assert_eq!(run("readBehind", 0, false, true), refused(InstructionError::AccountDataTooSmall));
}
