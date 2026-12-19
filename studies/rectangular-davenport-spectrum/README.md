# Exact three-support Davenport spectrum of centered integer rectangles

Let $2 \le m \le n$ be integers and write $R = ([-m, m] \times [-n, n]) \cap \mathbb{Z}^2$. Let $D^{(3)}(R)$ denote the maximum length $a_1 + a_2 + a_3$ of a minimal zero-sum sequence $a_1 v_1 + a_2 v_2 + a_3 v_3 = (0, 0)$ ($a_i \in \mathbb{Z}_{>0}$) supported on exactly three pairwise distinct vectors $v_1, v_2, v_3 \in R$. Define
$$A(m, n) = \{(i, j) \in \mathbb{Z}_{>0}^2 : \gcd(i, m) = \gcd(j, n) = \gcd(2m - i, 2n - j) = 1\}, \qquad \delta(m, n) = \min_{(i, j) \in A(m, n)} ij.$$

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

- [`RectangularDavenportSpectrum.lean`](RectangularDavenportSpectrum.lean): complete end-to-end `Init`-only Lean 4.36.0 proof covering collinear exclusion, Bézout primitivity, rank-two normalization, converse minimality, coprimality equivalence, exact near-extremal spectrum (`spectrum_above_threshold`), and exact extremum (`exact_davenport_three_support`), depending only on `[propext, Classical.choice, Quot.sound]`.
- [`verify_rectangular_davenport.py`](verify_rectangular_davenport.py): exact-integer Python oracle exhaustively checking all 13,420,684 triples across 27 rectangles ($2 \le m \le 7$, $m \le n \le 8$) and rejecting 208 single-element spectrum perturbations.
- [`HEADLINER_ENTRY.json`](HEADLINER_ENTRY.json): structured summary record.
- [`SHA256SUMS`](SHA256SUMS): integrity checksums.

## Reproduce

Requires Lean 4.36.0 (`lean`, `leanchecker`) and Python 3.10+ (standard library only).

```sh
sha256sum -c SHA256SUMS
lean -DwarningAsError=true -o RectangularDavenportSpectrum.olean RectangularDavenportSpectrum.lean
LEAN_PATH=. leanchecker -v RectangularDavenportSpectrum
LEAN_PATH=. leanchecker --fresh RectangularDavenportSpectrum
rm -f RectangularDavenportSpectrum.olean
python3 -I -B verify_rectangular_davenport.py
python3 -I -O -B verify_rectangular_davenport.py
python3 -I -B -W error verify_rectangular_davenport.py
```

All three Python invocations produce byte-identical output: `27 13420684 208`.
