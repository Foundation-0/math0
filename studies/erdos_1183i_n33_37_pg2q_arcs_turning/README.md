# Erdos Problem 1183(i) Exact Dimensions n = 33..37, Minimal Complete Arcs in PG(2, q), and Turning Codes n = 10

Exact rational study (pure Python 3 stdlib `int`/`Fraction` only: zero float literals, zero `float()` calls, zero int/int true division, zero bare `assert`). One self-contained verifier, `verify_erdos1183_n33plus_pg2q_hillclimb.py`, runs 8 exact checks (C01..C08) and 8 adversarial negative-control traps (T01..T08), prints the canonical JSON report plus its SHA-256 to stdout, and exits non-zero on any failure. `results.json` is the byte-exact JSON payload of that stdout.

## Pillar 1: Erdos-Ulam problem 1183(i) exact dimensions n = 33..37 (C01-C04, traps T03-T06)

Three lossless speedup theorems, each cross-checked against an independent brute-force poset solver (C01: 128 odd 8-bit masks, 64 duality masks, all 256 length-9 words):

1. Poset duality: `F(rev(sa)) == F(sa)` via `P <-> P^op`.
2. Opposite-endpoint identity: `w[0]=0, w[n]=1` implies `v0(w)=v0(w[:-1])` and `v1(w)=v1(w[1:])` with zero solver calls.
3. De Bruijn horizon pruning: nodes with `max_left + max_right < N - n` are removed losslessly.

Live exhaustive proofs from scratch (C02): `F_6(36) == 0` (horizon core empties at n = 34) and `F_5(32) == 0` (empties at n = 31). Combined with certified witnesses this establishes five new exact dimensions (C03):

- `prk(32..37) = [39, 40, 41, 42, 44, 45]` and `f_rank(32..37) = [20, 20, 21, 21, 22, 23]`
- excess jump indices `[11, 19, 22, 25, 30, 32, 36]`; superadditivity `q(a+b) >= q(a) + q(b)` for `q(n) = prk(n) - 1` verified on all 666 pairs with `a + b <= 37`
- `w_35 = 011010011101001000111011010001101001` is a self-color-reversal palindrome
- honest rational ratio chain `13/11 < 19/16 < 44/37 < 43/36 < 9/7`: the direct n = 36 ratio `44/37 = 1.189189` beats the previous superadditive record `19/16` (704 > 703), and the whole chain stays strictly below the asymptotic paired-prefix bound `9/7`

Live capped hillclimbing on n = 36 (C04) descends `49 -> 47 -> 44` (final split `(22, 22)`); all 36/36 single-bit flips of `w_36` score strictly above 44 (0 below, trap T04). Certified constructive upper-bound witnesses: `prk(38) <= 47`, `prk(39) <= 48`, `prk(40) <= 50`, `prk(42) <= 53`.

## Pillar 2: Minimal complete arcs in PG(2, q) (C05-C06, traps T01-T02)

Live `PGL(3, q)`-frame hillclimbing (frame `[1,0,0], [0,1,0], [0,0,1], [1,1,1]` fixed) discovers certified minimal complete arcs for q = 11 (k = 7, 10 steps), q = 13 (k = 8, 1 step), q = 17 (k = 10, 2 steps), q = 19 (k = 10, 113 steps), and sporadic q = 23 (k = 10, 301 steps, covering all 553 plane points); q = 31 (k = 14, all 993 points) is independently audited. Every arc passes an exact audit: 0 collinear triples (all `C(k,3)` determinants nonzero mod q), 0 uncovered points, exact degree moments `sum d(P) = C(k,2)*(q-1)` and `sum C(d(P),2) = 3*C(k,4)`, and 100% irredundancy (T01: deleting any single point leaves between 8 and 47 uncovered points across the six planes).

Exact minimality (C06): algebraic degree-moment caps `E <= C(k,2)*(q-1) - (6/floor(k/2))*C(k,4)` refute smaller arcs for q = 11, 17, 19, 23, 31, and live exhaustive `PGL(3, q)`-frame-reduced enumeration proves `t_2(2, 11) == 7` (1548 six-arcs, min uncovered 12) and `t_2(2, 13) == 8` (53960 seven-arcs, min uncovered 14).

## Pillar 3: Turning Codes n = 10 combinatorial frontier (C07-C08, traps T07-T08)

- Exact Knuth fan-array counts n = 3..8: `[1, 2, 8, 62, 908, 24698]`
- Exact bitmask-DP values: `f_min(9) = 4374`, `f(C_10) = 10*A_9 = 79360` (Euler zigzag), `DoubleChain_10 = 40850`, `NestedTri_10+center = 24358`
- Stratified complexity accounting: 983 sampled n = 9 arrays produce 89947 n = 10 children (average branching 91.50), estimating ~112.8M fan arrays at n = 10 (112817511), so exhaustive `f_min(10)` enumeration is infeasible inside a short pure-Python replay window
- Live exact-DP coordinate hillclimb: `24358 -> 24288 -> 23964` with 0 collinear triples, giving the certified witness `f_10 <= 23964` and the exact pure-integer base bracket `16520/10000 <= (10!/23964)^(1/10) < 16521/10000`, strictly improving the n = 9 global-minimum base bracket `[16338, 16339]/10000`

## Negative-control traps (all 8 must fire)

- T01: deleting any point from any of the 6 certified arcs breaks completeness
- T02: adding the collinear point `[1,1,0]` yields determinant 0 mod q in all 6 planes
- T03: every 1-bit extension of both n = 35 survivors jumps to P in {45, 46, 47}, above 43
- T04: all 36 single-bit flips of `w_36` stay strictly above 44 (0 below)
- T05: naive 36-bit reversal truncation corrupts the 37-bit word at n = 36 (popcount 18 vs exact 19)
- T06: exact hierarchy `13/11 < 19/16 < 44/37 < 43/36 < 9/7` holds with `44/37 > 19/16`
- T07: a collinear perturbation of the n = 10 witness is rejected by both the orientation check and the DP counter
- T08: the over-claimed base `16521/10000` fails the exact integer power check

## Scope notes

- `prk` and `f_rank` are exact only for n <= 37; the n = 38..42 entries are constructive upper bounds (no witness for n = 41 in this study), not exact values.
- `t_2(2, q)` is proven exact only for q = 11 and q = 13; for q = 17, 19, 23, 31 the study gives algebraic lower bounds plus discovered complete arcs (upper bounds).
- `f_min(10)` is not exhaustively determined: 23964 is a certified upper-bound witness, and the ~112.8M n = 10 fan-array figure is a stratified-sample estimate, not an exact enumeration.
- The q = 31 arc is audited exactly but was not discovered by the live hillclimber in this run.
- All hillclimbers use a fixed deterministic 64-bit integer LCG with pinned seeds, so every trajectory reproduces bit-for-bit.

## Reproduction (3-mode parity)

All three modes must exit 0, produce 0 bytes on stderr, and byte-identical stdout:

```bash
python3 -I -B studies/erdos_1183i_n33_37_pg2q_arcs_turning/verify_erdos1183_n33plus_pg2q_hillclimb.py
python3 -I -O -B studies/erdos_1183i_n33_37_pg2q_arcs_turning/verify_erdos1183_n33plus_pg2q_hillclimb.py
python3 -I -B -W error studies/erdos_1183i_n33_37_pg2q_arcs_turning/verify_erdos1183_n33plus_pg2q_hillclimb.py
```

Verified result: exit 0 in all 3 modes, 0 bytes stderr, stdout byte-identical at 17089 bytes.

## Checksums (SHA-256)

- `verify_erdos1183_n33plus_pg2q_hillclimb.py`: `305b2049055462df57c83e24a558e54c2a65997824ce819690e3c7e7f90005c5`
- `results.json`: `8d31f28077dc970b493743bb64023d221402d0914e9f1d1a2dab32d4a7198bce`
- 3-mode stdout (17089 bytes): `9ff15b799e33afb7fdd12679b84107202dad1a7872b10b49f0669546d8c9db65`
- canonical JSON payload: `c6e0181198ae160f964bf755aba3cb752d76d4ea74d7034f60cd641aec07b7cc`
