# Exact three-support Davenport spectrum of centered integer rectangles

Let $2 \le m \le n$ be integers and write $R = ([-m, m] \times [-n, n]) \cap \mathbb{Z}^2$. Let $D^{(3)}(R)$ denote the maximum length $a_1 + a_2 + a_3$ of a minimal zero-sum sequence $a_1 v_1 + a_2 v_2 + a_3 v_3 = (0, 0)$ ($a_i \in \mathbb{Z}_{>0}$) supported on exactly three pairwise distinct vectors $v_1, v_2, v_3 \in R$. Define
$$A(m, n) = \{(i, j) \in \mathbb{Z}_{>0}^2 : \gcd(i, m) = \gcd(j, n) = \gcd(2m - i, 2n - j) = 1\}, \qquad \delta(m, n) = \min_{(i, j) \in A(m, n)} ij.$$

**Status.** Formally verified by the Lean 4.36.0 kernel (`import Init` only; the build, `leanchecker` replay and axiom list are re-run in [CI](../../.github/workflows/rectangular-davenport-spectrum-ci.yml)). The Lean statements have not been independently read against this prose, and the result has not been peer reviewed.

**Theorem.** For all integers $2 \le m \le n$:
1. **Exact near-extremal spectrum.** An integer $L > 4mn - 2m$ occurs as the length of a minimal zero-sum sequence in $R$ supported on exactly three distinct vectors if and only if $L = 4mn - ij$ for some $(i, j) \in A(m, n)$.
2. **Exact extremum.**
   $$D^{(3)}(R) = 4mn - \delta(m, n).$$
   The witness $(i, j) = (2m - 1, 1) \in A(m, n)$ guarantees $1 \le \delta(m, n) \le 2m - 1$, hence $D^{(3)}(R) \ge 4mn - 2m + 1$.

Girard and Plagne ([arXiv:2610.16562](https://arxiv.org/abs/2610.16562)) determined the square extremum $D^{(3)}([-m, m]^2) = 4m^2 - q(m)$. For non-square rectangles ($m < n$), the threshold $4mn - 2m + 1$ strictly improves inscribed-square and radius-one strip bounds, and arithmetic behaves qualitatively differently from the square case: on a square $(1, 1)$ always fails $\gcd(2m - 1, 2m - 1) = 2m - 1 \ge 3$, whereas on any rectangle with $\gcd(2m - 1, 2n - 1) = 1$ (including every consecutive rectangle $n = m + 1$) the witness $(1, 1)$ hits the ceiling $D^{(3)}(R) = 4mn - 1$. Priority of the rectangular spectrum theorem remains subject to independent literature review.

## Mechanism

Every minimal zero-sum triple in $R$ separates by rank:

- **Collinear exclusion (`RectangularDavenport.collinear_le_threshold`).** If $\det(v_1, v_2) = 0$, all three cross determinants vanish, no $v_i$ can be $(0, 0)$, and 2D minimality reduces to a 1D minimal zero-sum triple in $[-M, M] \setminus \{0\}$ ($M \in \{m, n\}$). Writing $a_1 c_1 + a_2 c_2 = a_3 c_3$ with $c_i \in [1, M]$ forces $a_1, a_2 < c_3$ (otherwise $(c_3, 0, c_1)$ or $(0, c_3, c_2)$ is a proper zero-sum subsequence), so $a_3 < 2M$ and $a_1 + a_2 + a_3 \le 4M - 3 \le 4n - 3 \le 4mn - 2m$.
- **Rank-two normalization (`RectangularDavenport.rank2_normalizes_to_circuit`, `RectangularDavenport.minimal3_bezout`).** When $\det(v_1, v_2) \ne 0$, minimality is equivalent to $\gcd(a_1, a_2, a_3) = 1$. Sorting by first coordinate ($x \le y \le z$), flipping $y \mapsto -y$ if needed to orient $D_3 = xv - yu > 0$, and applying $(x, y) \mapsto (-x, y)$ with reversal $(1, 2, 3) \mapsto (3, 2, 1)$ when $u > w$ brings the triple into canonical form with $x \le y \le z$, $u \le w$, and $D_1, D_2, D_3 > 0$.
- **Corner-area identity (`RectangularDavenport.band`).** Cramer's rule gives $(D_1, D_2, D_3) = g(a, b, c)$ for some $g \ge 1$, so twice the signed triangle area satisfies
  $$gL + (z - y)(w - u) = (z - x)(w - v).$$
  Above $4mn - 2m$, shrinking either box span loses at least $2m$ and taking $g \ge 2$ halves the ceiling, locking $x = -m$, $z = m$, $v = -n$, $w = n$, and $g = 1$. Setting $i = m - y$ and $j = n - u$, boundary cases $i = 0$ or $j = 0$ force $m \mid 1$ or $n \mid 1$, so $i, j \ge 1$ and $L = 4mn - ij$.
- **Exact coprimality equivalence (`RectangularDavenport.test_iff_spectrumTest`).** Using $4mn - ij = 2m(2n - j) + j(2m - i) = 2n(2m - i) + i(2n - j)$, the Bézout primitivity condition $\gcd(n(2m - i), m(2n - j), 4mn - ij) = 1$ holds if and only if $(i, j) \in A(m, n)$, with extremal supports $(-m, n - j), (m - i, -n), (m, n)$ and multiplicities $(n(2m - i), m(2n - j), ni + mj - ij)$.

Whether the unrestricted Davenport constant $D(R)$ equals $D^{(3)}(R)$ on rectangles with $\delta(m, n) \ge 2$ — or whether a support-4 Hilbert-basis zero-sum sequence can exceed $4mn - \delta(m, n)$ — remains open.

## Files

- [`RectangularDavenportSpectrum.lean`](RectangularDavenportSpectrum.lean): `Init`-only Lean 4.36.0 proof covering collinear exclusion, Bézout primitivity, rank-two normalization, converse minimality, coprimality equivalence, exact near-extremal spectrum (`spectrum_above_threshold`) and exact extremum (`exact_davenport_three_support`).
- [`CheckAxioms.lean`](CheckAxioms.lean), [`axioms_audit.txt`](axioms_audit.txt): the `#print axioms` output for the ten headline lemmas, produced by `lake env lean CheckAxioms.lean`; every line lists exactly `[propext, Classical.choice, Quot.sound]`. CI regenerates it and fails on any difference.
- [`verify_rectangular_davenport.py`](verify_rectangular_davenport.py), [`expected_output.txt`](expected_output.txt): exact-integer Python oracle, three parts (below).
- [`lakefile.toml`](lakefile.toml), [`lean-toolchain`](lean-toolchain), [`SHA256SUMS`](SHA256SUMS): build configuration and integrity checksums.

## What the oracle does and does not check

1. **Spectrum above the threshold, via the gcd criterion.** All 13,420,684 triples of distinct points across 27 rectangles ($2 \le m \le 7$, $m \le n \le 8$) are enumerated; the lengths $L > 4mn - 2m$ of minimal rank-two triples are compared with $\{4mn - ij : (i,j) \in A(m,n)\}$. This uses the same "minimal iff $\gcd = 1$" reduction that Lean proves (`minimal3_bezout`), so it tests the corner-area and coprimality parts, not that reduction. Only lengths above $4mn - 2m$ and only $m \le 7$, $n \le 8$ are exercised.
2. **Direct-definition cross-check, no gcd shortcut.** For $(m,n) \in \{(2,2),(2,3),(3,3),(2,4),(3,4),(2,5)\}$ every triple of distinct points (collinear triples and triples through the origin included) is examined, all non-negative integer solutions with entries $\le 2mn$ are listed, the componentwise-minimal ones with all multiplicities positive are kept, and the maximum length is compared with $4mn - \delta(m,n)$. This covers collinear exclusion on small boxes.
3. **Negative controls.** Six mutations of the criterion (drop each of the three gcd conditions, lower the bound $ij \le 2m-1$ by one, swap $m$ and $n$ in the first two gcds, shift every length by one) are each compared with the data of part 1; the script fails unless every mutation disagrees with the data on at least one rectangle.

The oracle is a finite check on the stated range and does not substitute for the Lean proof for larger boxes.

## Reproduce

Requires Lean 4.36.0 (`lake`, `lean`, `leanchecker`) and Python 3.10+ (standard library only). CI runs all of this.

```sh
sha256sum -c SHA256SUMS
lake build
lake env leanchecker -v RectangularDavenportSpectrum
lake env leanchecker --fresh RectangularDavenportSpectrum
lake env lean -DwarningAsError=true CheckAxioms.lean | diff - axioms_audit.txt
python3 -I -B verify_rectangular_davenport.py | diff - expected_output.txt
python3 -I -O -B verify_rectangular_davenport.py | diff - expected_output.txt
python3 -I -B -W error verify_rectangular_davenport.py | diff - expected_output.txt
```

The output `27 13420684 6 6` is: rectangles checked, triples enumerated in part 1, direct cross-check rectangles, mutations rejected.
