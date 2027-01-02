# Turning codes of spanning paths: repaired all-left bound and certified Walsh order-type laws

## Results

This study concerns the frequency of turning codes on spanning paths of general-position planar point sets, addressing open problems in Section 4 of Antić, Elashmawi, Glišić, Saghafian, Tkadlec, & Wenk (arXiv:2612.11185v1), Theorem 1.4 and Conjectures 4.1–4.2.

### Theorem A (REPAIRED & VERIFIED): Tightened all-left spanning-path bound

For every general-position planar point set $S$ of size $n \ge 3$, the frequency of the all-left code $L^{n-2}$ (equivalently $R^{n-2}$) satisfies

$$F_S(L^{n-2}) = F_S(R^{n-2}) \ge n! \, b^{-n} (n+1)^{-2000}, \qquad b = \frac{6}{2^{1/4}} \in [5.045378,\; 5.045379],$$

improving the base $6$ of [Antić et al., Theorem 1.4 and Appendix A](https://arxiv.org/pdf/2612.11185v1#page=6). The exact scope: Antić et al. prove a **lower** bound for the frequency of the all-left code on directed permutations where edges may cross; Section 4 asks to lower the denominator base. This is a counting result — Lemma 1.2 of the source already gives realizability of every code, so the number of non-realizable codes is zero.

**Proof repair.** The original argument required replacement after the flooring step. The repaired proof supplies: (1) a **flooring-SCC repair** — a modal-corner connectivity argument showing the surviving cube corners form a connected set in the cube graph, with a finite 728-case certificate that every connected subset admits endpoint-compatible closing triangles; (2) **endpoint control** — forced opposite-parity hull edges at both ends of every tour via parity-class hull peeling, guaranteeing all turns are left at both joints; (3) an **injective permutation count** via a rooted BEST-theorem lower bound with explicit Stirling error control, achieving polynomial counting loss $(n+1)^{-2000}$ while preserving the exact $6/2^{1/4}$ base. A three-component floored example refutes the unrestricted connectivity inference of the original proof.

### Theorems B & C (CERTIFIED on all 135/135 $n=7$ order types)

**Theorem B — Exact 6-point Halving-Line Law $W_4$.** For every 6-point set $T$,
$$W_4(T) = 16 \sum_{\{u,v\}\ \text{halving}} \sum_{ab \mid cd\ \text{straddling}} \chi_{uv}(ab,cd), \qquad \chi_{uv} \in \{-1,0,+1\},$$
with $16(n-6)! \mid W_4(S)$ for all $n \ge 6$. Certified on all 16/16 $n=6$ order types, proving Conjectures 4.1 & 4.2 for $n=5,6$.

**Theorem C — Exact Vertex-Split Law $W_{22}$.** For every $n \ge 7$,
$$W_{22}(S) = (n-7)! \sum_{|T|=7} \sum_{v \in T} \sum_{A \sqcup B = T \setminus \{v\}} \alpha(v;A)\,\alpha(v;B),$$
where $\alpha(v;A) \in \{+6, +2, -2\}$ according as $v$ is inside $\triangle A$, $A \cup \{v\}$ is convex, or $v$ is a hull vertex of non-convex $A \cup \{v\}$. Certified on all **135/135** canonical $n=7$ order types (4,320/4,320 frequencies match the 3-scalar Walsh law), proving Conjectures 4.1 & 4.2 for $n=7$.

**Exact spectral endpoints (sharp at $n=7$):**

| Range | Ratio | Lower | Upper |
|---|---|---:|---:|
| $n \ge 7$ | $W_4/W_2$ | $-6/11$ | $32/69$ |
| $n \ge 7$ | $W_{22}/W_2$ | $-1/3$ | $17/33$ |

**Universal all-$n \ge 7$ bounds** follow by the common-block lift: every global ratio is a weighted average of local ratios with weights $W_2(U) > 0$. Minimum gaps (constant minus largest nonconstant, and minimum nonzigzag minus smaller zigzag) are $2, 6, 12$ at $n = 5, 6, 7$ respectively; both zigzags tie through seven. Neither conjecture is settled for arbitrary $n$.

### Barriers (REPAIRED & CERTIFIED)

- **Exact finite prescribed-origin count:** $(m^2+3)(2m)!(m!)^4$ directed labeled paths with every turn enclosing a specified origin on the 6-cluster configuration. The original displayed count $(2m)!(m!)^4$ is false (counterexample at $m=1$: `ACEBDF` is legal with 8 labeled paths, not 2); the polynomial factor $m^2+3$ is the repair.
- **Rigorous exponential barrier:** Stirling gives limiting denominator base $6/2^{1/3} \in (4.762203, 4.762204)$ for any bound required to work for **every prescribed admissible origin** using only those turns. This is an obstruction to fixed-origin arguments, not to choosing a better origin per input set.
- **Corrected $q=20$ matched-bin analysis:** The explicit feasible circulation on 422 cycles with exact pair balance gives $\ln b_{20} \in (1.559668081294, 1.559668081295)$, strictly below $\ln(6/2^{1/3}) \approx 1.560710$. The original claim $\ln b_{20} \le 1.559668$ is false (inward-rounded ceiling); the corrected decimal ceiling is $1.559669$. The improvement is genuine for matched equal-count bins but does not prove the supremum equals the prescribed-origin obstruction.

## File manifest

- `TURNING_CODES_PROOF_AUDIT.md`: full independent proof audit with repaired arguments, defect ledger, and line-by-line disposition of the original discovery note and verifier.
- `verify_turning_codes_repaired.py`: independent exact-integer/rational verifier (pure stdlib, zero floats, zero bare `assert`s). Reads `ots7_135_reps.json` from the same directory.
- `ots7_135_reps.json`: coordinate fixture of 135 canonical $n=7$ order-type representatives (SHA-256 `e6321f2502ffcbb590b0ac854d78fc2e6dba409ab0c3f7b011500c1bf08a1070`).
- `SHA256SUMS.txt`: source-file integrity manifest.

## Three-mode replay

Run from this directory. Each command must exit zero with empty stderr; the three stdout files must be byte-identical.

```bash
python3 -I -B verify_turning_codes_repaired.py > run1.out 2> run1.err
python3 -I -O -B verify_turning_codes_repaired.py > run2.out 2> run2.err
python3 -I -B -W error verify_turning_codes_repaired.py > run3.out 2> run3.err
sha256sum run*.out
wc -c run*.err
cmp run1.out run2.out && cmp run1.out run3.out
```

Fresh stdout SHA-256 (all three modes, byte-identical): `8420815c4d09f46d31a90859a244586a3241089e9f9d92238624bdbe8e3d9b8b`. All 10 negative-control traps pass. Final line: `PASS: repaired claims and counterexamples`.

Check source integrity with `sha256sum -c SHA256SUMS.txt`.
