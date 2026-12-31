# Verification Receipt

Date: 2026-12-20
Toolchain: `leanprover/lean4:v4.36.0`
Flag: `moreLeanArgs = ["-DwarningAsError=true"]`. A probe theorem with an unused
hypothesis makes the build fail, so the flag is in effect.

Everything below was reproduced from a fresh copy of this directory outside the
repository, so no `.lake` and no `.olean` files exist in the tree.

## Lean build

```
lake build    # 19 jobs, rc=0
```

Modules: `Poly`, `PellCompactCert`, `PellInstances`, `CurveCert`, `CurveInstances`,
`CheckAxioms`. The only imports are these modules, which makes this Pure `Init`. There are
32 theorems, with zero `sorry`, `admit`, custom `axiom`, `native_decide`, `partial`,
`unsafe` or `implemented_by`.

## Axiom audit (`lean/CheckAxioms.lean`)

Each of the 11 audited theorems depends on exactly `[propext, Classical.choice, Quot.sound]`:

| theorem | role |
|---|---|
| `PellCompactCert.exists_of_verifyRes` | soundness of the chain verifier with residues |
| `PellCompactCert.exists_of_verify` | soundness without residues |
| `PellCompactCert.Instances.pell_1000033_exists` | instance: 1997-bit solution, 8 steps |
| `PellCompactCert.Instances.pell_1000033_residues` | the same, plus residues mod 1000003 |
| `PellCompactCert.Instances.pell_100000037_exists` | instance: 4380-bit solution, 8 steps |
| `PellCompactCert.Instances.pell_100000037_residues` | the same, plus residues mod 1000003 |
| `Poly.eval_pcompose` | evaluation commutes with composition |
| `Poly.eval_eq_zero_of_isZeroPoly` | the zero test is sound |
| `CurveCert.exists_curve_point_of_verify` | soundness of the conic-model verifier |
| `curve_deg4_1000033_exists` | quartic in the open class, every point ≥ 1987 bits |
| `curve_deg6_100000037_exists` | sextic in the open class, every point ≥ 4366 bits |

## leanchecker

```
lake env leanchecker -v Poly PellCompactCert PellInstances CurveCert CurveInstances CheckAxioms   # rc=0
lake env leanchecker --fresh CurveInstances   # rc=0 (45 s)
lake env leanchecker --fresh PellInstances    # rc=0 (43 s)
```

## Python exact-arithmetic verification (`scripts/audit_r4.sh`, rc=0)

All six scripts have 0 `float` literals, 0 `float()` calls, 0 `math` references and
0 bare `assert` statements (AST audit). The only true divisions are between `Fraction`
values. All four verifiers give byte-identical stdout in all three modes (first 16 hex
digits of the SHA-256 of stdout):

| script | `-I -B` | `-I -O -B` | `-I -B -W error` | checks | failures |
|---|---|---|---|---|---|
| `trackA_compact_pell_cert.py` | `1d24e1fbc2053750` | same | same | 171 | 0 |
| `trackA_curve_cert.py` | `705fa76c80f940e5` | same | same | 48 | 0 |
| `trackB_gibbs_barrier.py` | `20a8ef7d3f88f3d2` | same | same | 1441 | 0 |
| `trackC_witness_check.py` | `10dc3985f6b2648e` | same | same | 128 | 0 |

**Total: 1788 exact checks, 0 failures.**

The emitters regenerate `lean/PellInstances.lean` and `lean/CurveInstances.lean` byte for byte.

## File integrity (SHA-256)

```
5038c053a9103e78a5bf67737217f56262d7a711d6f098fef8ba816101c4d60a  lakefile.toml
f218acffadddae520a46ac7db9e09c093e2b7274686f529bd8d5434b061a441f  lake-manifest.json
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
63395c47d0ba0d6fb5d9b880e34d593fe4d1637cc5ac22136fe4102afeed854a  lean/CheckAxioms.lean
d8cbdb952d2cae0ec783150e652afa8bcaf19bb737868dc37598ee689cf6c4be  lean/CurveCert.lean
3570306add1bd7956c2f8efcf3eab35aa0efb0b581156ede855cc2d00769e9bc  lean/CurveInstances.lean
a0cc52a2ff84041b4b3d8193df5650acb90d5ac3c083a9bf5711b11aec6066a3  lean/PellCompactCert.lean
530da1a37914617e750be985fd3f9162453a68156962554ce5efe78bb6076961  lean/PellInstances.lean
6250379d808fd4df7a79c974755d895b43782bc598d35bfadb8475ffc7a238f5  lean/Poly.lean
0a3eb47b7f48d8ff16fe9f0dff9565902d5aced5b650311bffa2ec032906b66b  scripts/audit_r4.sh
79489fa0c9db0d0528f0c3edd920a681f93612df1f2db74bbb74c8846f6412e1  scripts/trackA_compact_pell_cert.py
e1412bcbf95fabb1c722c50980e71f6bb91cc9636b12192afe4f80cff0479f6f  scripts/trackA_curve_cert.py
a95e98c8ea58702b896354e0493360da13b13174cccf40f08075a03319693182  scripts/trackA_emit_curve_instances.py
cb3a1f22fab3128413158909b1b51acb5b15fff0e29b52f5689da2c7d2ff6100  scripts/trackA_emit_pell_instances.py
e268e74325d541482465ec6cff80972f67e5d0cbca862362e46033b00dbee695  scripts/trackB_gibbs_barrier.py
1c96f57068efd9a5d53caadbc7ced4297198ab455e4412f4ba8dab0b177b3c94  scripts/trackC_witness_check.py
```
