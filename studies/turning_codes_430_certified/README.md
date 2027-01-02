# Turning codes of spanning paths: certified 43/10 = 4.30 all-left/all-right bound

## Certified headline

For every set $S$ of $n \ge 3$ planar points in general position (no three collinear), letting $f_S(w)$ count permutations of $S$ whose consecutive triples have orientation signs $w$ (free start, every point once, nonadjacent edges may cross),

$$f_S(L^{n-2}) = f_S(R^{n-2}) \;\ge\; n!\,\Bigl(\frac{10}{43}\Bigr)^{\!n}\,(n+1)^{-14421},$$

so $\limsup C_n \le 43/10 = 4.30$ for $C_n = \sup_{|S|=n}(n!/f_S(L^{n-2}))^{1/n}$. This improves the earlier certified $227/50 = 4.54$ of [studies/turning_codes_sub454_audited](../turning_codes_sub454_audited/) by exactly $6/25 = 0.24$, and since $14421 < 17615 < 19000$ it strictly improves that study's finite-$n$ numerical bound for every $n$. Certified comparison only: no priority or world-record claim is made. See also Theorem 1.4 (base $6$) of Antić et al., arXiv:2612.11185v1.

## Certified results

| Result | Value |
|---|---|
| Headline base | $43/10 = 4.30$ (previous certified: $227/50 = 4.54$, improvement $6/25 = 0.24$) |
| Polynomial factor | $(n+1)^{-14421}$ (whole-block argument gives $104180 < 105000$) |
| Geometric cycles | $110 + 110$ (84 enclosing $+ 6+6+7+3+2+2$ per branch; both middle-ray directions proved) |
| Knots / leaves | 234 knots ($126$ LE $+ 108$ GE), $18{,}096$ certified leaves ($11{,}695 + 6{,}401$) |
| Precision | every leaf strictly negative at both 44-bit and independent 96-bit |
| Root-labelled cache keys vs distinct parameter points | $57{,}229$ vs $39{,}407$ |
| Labelled nonempty flooring subsets | $603{,}979{,}740$ (exactly $12$ pure exceptional subsets use the two-word seam) |
| Distinct positive integer log arguments checked | $271{,}399$ |
| Exact small-$n$ minima, $n = 3..9$ | $3, 6, 17, 54, 201, 890, 4374$ |
| Corrected $n=9$ global minimum | $4374$ at $y = (500, 0, 0, -6, 10, 20, -20, -36, -46)$ (old witness gives $4413$) |
| Seven-point base | $f_{\min}(7) = 201$ exceeds $\pi/2$ |

**Release qualifications retained:** (1) the $6/2^{1/3}$ benchmark in arXiv:2612.11185v1 concerns paths whose consecutive triangles enclose a *specified* balanced centre, not the unrestricted problem; (2) both directions of the repaired middle-ray determinant argument across all $110+110$ cycles; (3) the exact $57{,}229$ vs $39{,}407$ keys/points distinction across 234 knots and 18,096 leaves at 44-bit and 96-bit, plus all $603{,}979{,}740$ flooring subsets; (4) the corrected exact minima above.

## Files

- `verify_turning_codes_430_certified.py` — independent pure-integer verifier (standard library only; 0 bare `assert`s, 0 float literals, 0 `float()`/`complex()` calls, 0 true divisions; no file or network input).
- `PROOF_AND_CERTIFICATION.md` — full self-contained mathematical proof with all reductions, lemmas, certificates and qualifications.
- `README.md` — this file.

## Reproduction (3-mode, byte-identical)

Run from this directory. Each command must exit zero with empty stderr; the three stdout files must be byte-identical.

```bash
tmp="$(mktemp -d)"
python3 -I -B          verify_turning_codes_430_certified.py > "$tmp/m1.out" 2> "$tmp/m1.err"
python3 -I -O -B       verify_turning_codes_430_certified.py > "$tmp/m2.out" 2> "$tmp/m2.err"
python3 -I -B -W error verify_turning_codes_430_certified.py > "$tmp/m3.out" 2> "$tmp/m3.err"
cmp "$tmp/m1.out" "$tmp/m2.out"
cmp "$tmp/m1.out" "$tmp/m3.out"
wc -c "$tmp"/*.err   # all zero
sha256sum "$tmp/m1.out"
rm -rf "$tmp"
```

The run ends with `PASS all-left and all-right, n >= 3, base 43/10, K=105000 and refined K=14421`.

## SHA-256 receipts

Verified on CPython 3.14.8, CPU only; each single-mode run takes about 31 seconds wall time.

| Artifact | SHA-256 |
|---|---|
| `verify_turning_codes_430_certified.py` (source) | `7da656fec00d29a46b087ec0bf662e743aaec3f65a644353c23b0885cbc524f3` |
| `PROOF_AND_CERTIFICATION.md` | `a3d3b88b0e63f30d8e62003d745f325116623fe660827a2bf0b2437d64794e07` |
| stdout, all three modes byte-identical (2469 bytes) | `43db4efb4d1e623b4d0eda6fb24a3acfb5547062732c20682626abff0dfbc8e9` |
| LE 44-bit node trace (printed by the verifier) | `eb947adcad34938ea7e52faa463d5187137a30324ba6c63b6f6ab85c5fc6d0f3` |
| GE 44-bit node trace (printed by the verifier) | `09177898bf2b732fec032c859f6ee4c6772ae08d26dcdeae5639507a177519a4` |

Runtimes recorded for the three modes: 31.220 s, 31.401 s, 31.032 s (real), all exit code 0 with zero stderr bytes.
