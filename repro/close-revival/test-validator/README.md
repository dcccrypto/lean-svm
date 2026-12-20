Second runtime: stock `solana-test-validator` (Agave 3.1.15, real Bank + accounts-db).
It cannot load lean-svm's sBPF v3 ELFs ("invalid file header"), so `program/` is a dependency-free
sBPF stand-in with the same guards and effect as `closeHand` (it does not reassign the owner or
shrink the data).

    (cd program && cargo build-sbf --offline)                        # -> target/deploy/tvclose.so
    node tv-setup.cjs out                                            # ids + 3 preloaded receipts (NODE_PATH has @solana/web3.js)
    solana-test-validator --ledger out/ledger --reset --bpf-program <program id in out/cfg.json> program/target/deploy/tvclose.so \
      --account <S0> out/receipt-S0.json --account <S1> out/receipt-S1.json --account <S2> out/receipt-S2.json
    node tv-run.cjs http://127.0.0.1:8899 out/cfg.json
