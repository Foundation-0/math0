# Audit findings: divisor tower & matrix lift bounds

**Verdict: PASS_WITH_CAVEATS.** No mathematical or computational gap found; caveats are scope/prior-art only.

## Confirmed (attacked and survived)

- AS extension `y_i^q−y_i=(x^q−x)y_{i−1}` irreducible of degree `q=p^r` at every step; pole `t_i=H_{i+1}≡1 (mod p)`.

- Wild different `(q−1)(t_i+1)` valid for `q=p^r` (single break, Bézout uniformizer); char-2 quadratic-transitivity cross-check agrees.

- Hurwitz `2g_k+D=1+kq^{k+1}`; `N=q^{k+1}+1`; `dim L(G)=k+2`; full generation; `D/g<2/(k−1)→0`. Sample (4369,96120,5,65537).

- Upper bound `N·L_s≤D·H_s` ⇒ `(s−1)N≤(q−1)(s+1)D` ⇒ `limsup N/D≤q−1`; Homma Thm 3.2 coefficient = `H_s/L_s` (attribution correct).

- Projective consequence + BMV Thm 1.5(1) ⇒ `D(q)=q−1`. T2 window identities, generation `gcd(S,3S+1)=1`, `m=2` genus re-derived.

- Matrix: minor count universal over all lifts; `p_2,p_3` match brute `F_4` enumeration; all 26 certificates + uniform `k=1..6` re-derived; `k=15` gives `T_2/N≥2.893547>√8`.

- `sha256sum -c` 9/9 OK; both verifiers + `run_all.py` PASS under `-I -B`, `-I -O -B`, `-I -B -W error`; `leanchecker --fresh` exit 0; axioms `{propext,Classical.choice,Quot.sound}`; no sorry/native_decide.

- `audit_independent.py` (zero shared code, 0 bare asserts): AUDIT_INDEPENDENT_PASS, 3-flag byte-identical; 6 tampered controls rejected; 20736 concrete k=1 lifts checked.

- Citations verified: BAT Remark 4.3/Thm 4.4, BMV 1.5, Homma 3.2, CONJECTURES@be01691 (#24 L934 prior k≤9; #26 L1007 prior k≤4, failures 8,7,6,6), Tomar v7 Thm 4.5, Ye Prop 10.9.

## Falsified
- None. No counterexample, sign error, normalization gap, missing lift, or vacuous Lean statement found.

## Caveats (not defects)
- Lean formalizes arithmetic only; curves/RR/GS-base-genus/AS-Hurwitz are written proofs from published theorems (disclosed).
- Lean uses `Classical.choice` (standard core axiom, reported); priority unverified; unbounded conjectures 24/26 open; T2 base genus `m≥4` cited (only `m=2` re-derived).

## Pointers
- `audit/AUDIT_REPORT.md` (full itemized audit + coverage manifest), `audit/audit_independent.py` (independent verifier).
- Deliverable: `divisor_tower.md`, `matrix_bounds.md`, `HighDimDivisorTower.lean`, `verify_*.py`, `run_all.py`.
