# Diwan Question 2 at k=5: certified order-eleven bound

## Certified headline

Every nonempty finite simple graph of order $n \le 11$ and minimum degree $\delta(G) \ge 6$, with arbitrary integer vertex and edge weights, contains a simple cycle of total weight divisible by 5. Thus any smallest counterexample to Diwan Question 2 at $k=5$ has order $n \ge 12$.

**Scope:** the all-order Diwan Question 2 at $k=5$ remains open. This work proves $n \ge 12$ plus the certified structural and connectivity theorems below. It extends the earlier order-ten certificate and no-$K_{5,5}$ exclusion of [studies/circular_costas_and_diwan_k5](../circular_costas_and_diwan_k5/).

## Certified results

| Result | Value |
|---|---|
| Minimum counterexample order | $n \ge 12$ |
| Order-11 maximal isomorphism types (all 10 profiles) | 2,516 |
| Order-11 labeled maximal graphs | 62,906,200,521 |
| Zero-free survivors at order 11 | 0 |
| Connectivity: 2-connected through | $n \le 18$ |
| Connectivity: 3-connected through | $n \le 17$ |
| All order-11 graphs with $\delta \ge 6$ (types) | 868,311 |
| All order-11 graphs with $\delta \ge 6$ (labeled) | 26,566,919,914,276 |
| …with at least one universal vertex (types) | 108,376 |
| …with at least one universal vertex (labeled) | 2,847,216,403,296 |

Structural exclusions for any smallest counterexample: no $K_{5,5}$, no $K_5 \vee \overline{K}_3$, no $K_7$, no subdivided $K_7 - e$, complete classification of $K_4 \vee H$ and $\overline{K}_4 \vee H$ and of all joins with both sides $\ge 4$, five forcing four-edge complements at order eight plus two additional forcing complements, exact $K_7 - e$ five-vertex separator, and the 3-class two-sided separation obstruction at $K_{5,5}$ with proper supergraph witnesses.

## Files

- `verify_diwan_q2_k5_certified.py` — independent exact-integer checker (38 KB, 0 asserts, 0 floats, 0 true divisions, 3-mode byte-identical).
- `PROOF_AND_CERTIFICATION.md` — full self-contained mathematical proof with all reductions, lemmas and certified counts.
- `README.md` — this file.

## Reproduction

Run from this directory. Each command must exit zero with empty stderr; the three stdout files must be byte-identical.

```bash
tmp="$(mktemp -d)"
python3 -I -B         verify_diwan_q2_k5_certified.py > "$tmp/m1.out" 2> "$tmp/m1.err"
python3 -I -O -B      verify_diwan_q2_k5_certified.py > "$tmp/m2.out" 2> "$tmp/m2.err"
python3 -I -B -W error verify_diwan_q2_k5_certified.py > "$tmp/m3.out" 2> "$tmp/m3.err"
cmp "$tmp/m1.out" "$tmp/m2.out"
cmp "$tmp/m1.out" "$tmp/m3.out"
wc -c "$tmp"/*.err   # all zero
sha256sum "$tmp/m1.out"
rm -rf "$tmp"
```

The run ends with `PASS: all finite certificates, including all ten profiles at order 11`.

## SHA-256 receipts

| Artifact | SHA-256 |
|---|---|
| `verify_diwan_q2_k5_certified.py` (source) | `b0e24668a45e97e2c456b3e984258a82c9c64bee680d459263642d25b0fd2841` |
| stdout (all three modes, byte-identical) | `43927dc08e1666171227a9bf0f55c046a266d4687f1b59d30e6a0059b397fae5` |

Runtime: approximately 43 seconds wall time for a single-mode run (CPython 3.14, CPU only). The verifier uses only `math.comb`, `math.factorial`, `math.gcd`, `math.prod` on integers; no floats, no `assert`, no true division, no external input, no network, no third-party packages.
