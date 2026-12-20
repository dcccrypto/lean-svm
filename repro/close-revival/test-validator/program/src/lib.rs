//! Dependency-free stand-in for Toly's `demoClose` (VerifiedCloseHandler) for a stock Agave 3.1.15 test validator
//! (which cannot load lean-svm's sBPF v3 ELFs). Same guards and effect as `closeHand`:
//! accounts [receipt (w), dest (w, signer)], data empty. Checks: receipt owner == program id, data_len >= 8,
//! word0 == MAGIC, dest signer. Effect: dest.lamports += receipt.lamports; receipt.lamports = 0; receipt.word0 = 0.
//! It does NOT reassign the owner and does NOT shrink the data (that is the point).
#![no_std]
const MAGIC: u64 = 0x5245435430303031;
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }

#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    let n = *(input as *const u64);
    if n < 2 { return 11; }
    let a0 = input.add(8);
    let dl0 = *(a0.add(80) as *const u64) as usize;
    let sz0 = (88 + dl0 + 10240 + 7) & !7usize;
    let a1 = a0.add(sz0 + 8);
    let dl1 = *(a1.add(80) as *const u64) as usize;
    let sz1 = (88 + dl1 + 10240 + 7) & !7usize;
    let after = a1.add(sz1 + 8);
    let ixlen = *(after as *const u64) as usize;
    let pid = after.add(8 + ixlen);
    // owner(receipt) == program id
    let mut i = 0;
    while i < 32 { if *a0.add(40 + i) != *pid.add(i) { return 12; } i += 1; }
    if dl0 < 8 { return 13; }
    if *(a0.add(88) as *const u64) != MAGIC { return 14; }
    if *a1.add(1) == 0 { return 15; } // dest signer
    let l0 = *(a0.add(72) as *const u64);
    let l1 = *(a1.add(72) as *const u64);
    *(a1.add(72) as *mut u64) = l1 + l0;
    *(a0.add(72) as *mut u64) = 0;
    *(a0.add(88) as *mut u64) = 0;
    0
}
