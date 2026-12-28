# Init-only Lean 4.37.1 SFT exercise miner

Offline miner that turns two Init-only Lean 4.37.1 proof libraries into
supervised fine-tuning exercise rows. It compiles each module with Lean
4.37.1, parses every theorem with the Lean parser and elaborator, audits
axioms, and emits five exercise types per target theorem.

## Dataset

The mined rows are published as the public dataset
[ahrazzle/init-lean-437-sft-v1](https://huggingface.co/datasets/ahrazzle/init-lean-437-sft-v1)
at revision `5f2ccdb97ab79d126e642d3e75a18f6ac0b9f848`. The dataset has
2,721 rows over 553 target theorems in train, validation and test splits.

## Corpus

The two source libraries are vendored under `corpus/` with their sealed
SHA-256 manifests, so the study is self-contained.

* `corpus/lubell/`: the Init-only `LubellRigidity` library, 17 modules.

* `corpus/eim1/`: the Init-only `Eim1Cert` library, 30 modules.

Both libraries use only `Init` and their own modules. Axioms are limited
to `propext` and `Quot.sound`. Upstream study provenance:
`Foundation-0/math0#439` at `f8dc5e401f850b96ea20ad095d327e1253dafb0a`
and `Foundation-0/math0#442` at `81d87427ad5e90657ff5e62c84e867b4bb136433`.

## Layout

* `miner/`: the pinned corpus builder, Lean probe and audit tools.

* `tests/`: standard-library unit tests with negative controls.

* `receipts/`: build, syntax, axiom, repair and summary evidence.

* `corpus/`: the vendored Init-only source libraries and manifests.

## Replay

See [RUN.md](RUN.md) for the full rebuild sequence. The unit tests run in
three modes: `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.
All files are covered by `SHA256SUMS`.

## License

Apache-2.0. See [LICENSE](LICENSE).
