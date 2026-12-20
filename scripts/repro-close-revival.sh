#!/bin/bash
# Repro: a VerifiedCloseHandler close survives to the next instruction (Agave reaps at tx end, the model per instruction).
# Needs: elan (Lean v4.36.0), Rust >= 1.97.1 (litesvm 0.18.2; pinned in repro/close-revival/rust-toolchain.toml).
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Examples.DslCloseRevival            # kernel side: model_forbids_revival, closeHand_model_eq (std axioms)
mkdir -p build
lake exe lean-svm build Examples.DslCloseRevival Examples.DslCloseRevival.entrypoint -o build/close_revival.so
T="${CARGO_TARGET_DIR:-$PWD/repro/close-revival/target}"
( cd repro/close-revival && CARGO_TARGET_DIR="$T" cargo build --release -q )
FEATURES="$PWD/repro/close-revival/mainnet-features-slot483171455.txt" "$T/release/dsl-close-revival" build/close_revival.so
