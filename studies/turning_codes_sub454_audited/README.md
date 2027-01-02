# Turning codes of spanning paths: audited 227/50 uniform all-left bound, sharp 92/63 eight-point census, and the all-n convex run law

## Results

This study concerns the frequency of turning codes on spanning paths of general-position planar point sets, addressing open problems in Section 4 of Antić, Elashmawi, Glišić, Saghafian, Tkadlec, & Wenk (arXiv:2612.11185v1), Theorem 1.4 and Conjectures 4.1–4.2. It strengthens the prior study in this repository (#707), which established the denominator base $6/2^{1/4} \in [5.045378,\,5.045379]$ with polynomial loss $(n+1)^{-2000}$, to the uniform base $227/50 = 4.54$ valid for every $n \ge 3$, and certifies a sharp eight-point census and an all-$n$ convex run law.

### Theorem A3 (audited & repaired): uniform all-left/all-right bound with base 227/50 = 4.54

For every general-position planar point set $S$ of size $n \ge 3$, the frequency of the all-left code $L^{n-2}$ (equivalently $R^{n-2}$) satisfies

$$F_S(L^{n-2}) = F_S(R^{n-2}) \;\ge\; n! \left(\frac{50}{227}\right)^{\!n} (n+1)^{-19000},$$

i.e. denominator base $227/50 = 4.54$, beating both the prior $6/2^{1/4} \approx 5.045378$ of #707 and the fixed-centre barrier $6/2^{1/3} \approx 4.762203$. The proof yields the stronger exponent $17{,}615 \le 19{,}000$; the advertised $(n+1)^{-19000}$ is a clean round ceiling. Scope: a counting lower bound for directed permutations whose edges may cross (Lemma 1.2 of the source paper already realizes every code); nothing new is claimed about the number of distinct words, individual upper bounds, prescribed starting points, or Conjectures 4.1–4.2 for arbitrary $n$.

Repairs supplied by the audit (full arguments in `PROOF_AND_AUDIT.md` §2):

1. **Uniform finite-$n$ counting (§2.4).** Rooted in-arborescence counting with no convention-dependent BEST multiplier, multinomial mode bounds, and elementary entropy estimates give the exponent $3L+53+12+198+72 \le 36D+335 = 17{,}615$ with $N \le n$; small sizes $3 \le n < 11574$ follow from hull peeling since $n! \le n^n < (n+1)^{19000}$. No Stirling remainder, divisibility of $n$, or positive lower bound on a bucket fraction is required.
2. **Flooring/SCC repair (§2.3).** Whole-block flooring leaves $L < 12D = 5760$ unused core points; an exhaustive flood fill over all $8(2^{12}-1) = 32{,}760$ support choices gives 227 distinct supports, 32,759 one-component cases, and a single two-component exceptional support handled by an explicit two-path join with certified junction windows.
3. **Endpoint control (§2.3).** Opposite-parity hull edges at both joins guarantee strict left turns through every junction; fixed pool lengths make the labelling injective, so parallel-edge labels and cyclic starting points are never overcounted.
4. **Continuous certificate (§2.2).** Exact mass interpolation over 6,321 distinct parameter points; all 5,287 bisection leaves close by depth 20; the independent worst upper bound is $J - \log(227/50) \le -155460550955/2^{56} \le -0.000002157$, using 92 fractional bits with fully error-controlled log enclosures.
5. **Geometry (§2.1).** Ceder six-partition with unspoiled centres, tie-free perturbation, 60 enclosing cycles plus 6 extra cycles, and 8,280 integer relabelings plus 537 general-position samples checked (607,120 enclosing and 64,916 extra triples).

### Theorem B3 (audited & repaired): sharp eight-point census and universal divisibilities

- **Six-scalar reconstruction at $n=8$:** the 15 allowed Walsh modes through length six, with exact local factorization ($\alpha$, $\gamma$, $\delta$ sums) proved by exhaustive finite check over all 62 admissible sorted five-point sign arrays.
- **Window identities for every $n \ge 8$:** $c_5$ and $W_6$ as sums over eight-subsets with $(n-8)!$ placements, verified against direct enumeration of all $10!$ paths on a ten-point witness ($c_5 = 1088$, $W_6 = -5760$ per window).
- **Universal divisibilities:** $32(n-8)! \mid c_5(S)$, $64(n-8)! \mid W_6(S)$, and $32 \mid P_{uv}$ for every unordered pair in a fixed eight-set, with the sharp GCD sandwich $(192, 64, 64, 128, 32, 64, 32)$ over all Boolean sign maps, including the nonrealizable subfamily.
- **Sharp census over all 24,698 anchored eight-point sign arrays** (5,657 distinct scalar tuples; completeness proved by slope-monotonicity reduction, no order-type database needed): the scaled constant-minus-competitor comparison improves $8/33$ to the sharp $\mathbf{92/63}$, attained by an explicit witness with scalars $(4032, -1088, 0, 256, -192, 1024)$. Certified minima: $\mathrm{cr} \ge 19$, $W_{2+2} \ge -128$, $W_6/W_2 \ge -17/75$, $\max |c_5|/W_2 = 1/14$; least constant-over-nonconstant gap 32 and least nonzigzag-over-larger-zigzag gap 40, both attained by supplied witnesses. Both Conjectures 4.1–4.2 hold at $n = 8$; no all-size conjecture follows.

### Theorem C3 (audited & repaired): all-$n$ convex tangent-product run law and narrowed obstruction

- **Run law:** for every convex $n$-gon, $W_I(C_n)/n! = \prod_{\text{runs } R} [x^{|R|+1}] \tan x$, proved via independent uniform circular increments and the kernel $K$ with $\int F = \tanh(x)/x$; all 504 values from $C_5$ through $C_{10}$ reproduced, including the Fibonacci supports $3, 5, 8, 13, 21, 34$.
- **Degree-four truncation:** $D_4 = 2(39-5n)/45$ for $n \ge 6$, first negative at $n = 8$ and staying negative on convex sets; the asymptotic $D_{2d} \sim \frac{2(-1)^{d-1}}{3^d (d-1)!} n^{d-1}$ shows the next degree alone has absolute sum of order $n^d$, so any fixed-cutoff absolute-tail domination argument fails.
- **Narrowed scope:** the obstruction applies to specified truncation and absolute-tail (Cauchy–Schwarz/Parseval) arguments; any general impossibility claim about proof techniques is withdrawn. A nongeometric histogram with identical proper Walsh moments, total, integrality, and reverse-complement symmetry (checked at $n = 6, 8, 10$) rules out inference from proper moments and generic histogram constraints alone.

### Fixed-centre barrier (qualification retained)

The exact finite prescribed-centre count $(m^2+3)(2m)!(m!)^4$ on the six-cluster antipodal fan gives limiting denominator base $6/2^{1/3} \approx 4.762203$. This is an obstruction only for arguments that require every successive triangle to enclose a **specified balanced centre** — not for the unrestricted problem (which A3 settles at $4.54$) and not a proof of optimality over centre choices. The verifier checks the transfer count through $m = 32$.

## File manifest

- `PROOF_AND_AUDIT.md`: full audited proof with the repaired arguments for A3, B3, C3 and the fixed-centre qualification.
- `verify_turning_codes_sub454.py`: standalone exact-arithmetic verifier (pure standard library, zero float literals, zero `float()` calls, zero bare `assert` statements, no file or network input; all decision arithmetic in integers or rationals).

## Three-mode replay

Run from this directory. Each command must exit zero with empty stderr; the three stdout files must be byte-identical. Every check raises an exception on failure, so exit zero with the printed JSON summary is a full pass of all embedded certificates.

```bash
python3 -I -B verify_turning_codes_sub454.py > run1.out 2> run1.err
python3 -I -O -B verify_turning_codes_sub454.py > run2.out 2> run2.err
python3 -I -B -W error verify_turning_codes_sub454.py > run3.out 2> run3.err
sha256sum run*.out
wc -c run*.err
cmp run1.out run2.out && cmp run1.out run3.out
```

Verified on CPython 3.14.8: all three modes exit zero, zero stderr bytes, byte-identical stdout SHA-256 `0c247c056e14d60fa143677a4a6e6757fb609377ba100f3999e08a2c1a1597d7`. Verifier file SHA-256: `cfd3fc6a365b1566b56d13fbf13a85533537fb8efd26ac3c6077d5dc9a8c99e8`.

## Relationship to prior work

This study strengthens #707 (base $6/2^{1/4} \approx 5.045378$, loss $(n+1)^{-2000}$, Walsh laws certified at $n = 7$) to the uniform base $227/50 = 4.54$ for every planar general-position set and every $n \ge 3$, and extends the certified census from $n = 7$ to the sharp $n = 8$ scaled comparison $92/63$ with universal all-$n$ divisibilities.
