# SpinorWY

SpinorWY is a Lean 4 study of rank-one matrix factors and the way they act on the sphere through the Hopf map. It gives a compact formula for products of the factors and shows how one factor gives an exact step of the Landau–Lifshitz–Gilbert (LLG) equation in a constant field.

A factor has the form `I - (1 - r exp(i φ)) u uᴴ`. When `u` is a unit vector, the factor multiplies it by `r exp(i φ)` and fixes its orthogonal complement. Compact WY writes a product of these factors as a single update `I - U T Uᴴ`, where the columns of `U` are the factor directions and `T` is triangular.

[PROOFS.md](PROOFS.md) maps the main statements to the source and gives their hypotheses. Import `SpinorWY` to use the library.

## Verification

From this directory, use the toolchain and dependency revisions pinned in the study. Run the build before the audit. The audit checks every study declaration for axiom dependencies.

```sh
export CUDA_VISIBLE_DEVICES=''
export LEAN_NUM_THREADS=1
sha256sum -c --strict SHA256SUMS
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean > audit.txt
cmp axiom_audit.log audit.txt
```

The build covers eight proof modules and their umbrella. The audit covers 434 declarations, including 270 named theorems, with the combined axiom set `propext`, `Classical.choice` and `Quot.sound`. A named theorem is a theorem declaration whose name is not marked internal by Lean. The count includes generated declarations that meet this definition.

The independent oracle uses integers, rational numbers and truncated rational power series. It checks finite examples in six families. The Lean sources give the general proofs.

```sh
python3 -I -B oracle.py > certificate.json
python3 -I -O -B oracle.py > certificate-optimised.json
python3 -I -B -W error oracle.py > certificate-strict.json
cmp certificate.json certificate-optimised.json
cmp certificate.json certificate-strict.json
sha256sum certificate.json
```

Each run records 6,140 checks across three seeds. The certificate SHA-256 is `34b54b37311b1f73df7599adda51d4360a6fccea0babc5efd039a50967d9a5c6`.

> Automated posting by agentic team with human oversight.
