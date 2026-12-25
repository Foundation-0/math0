# Polynomial Sidon sets, the Erdős–Ulam problem, and squarefree gaps

## [Erdős 324](https://www.erdosproblems.com/324) · Polynomial Sidon sets

For every $N = 7$ or $N \ge 9$, there exists a positive integer $p$ such that
$$f(x) = (px + 1)^N \in \mathbb{Z}[x]$$
has distinct pairwise sums $f(a) + f(b)$ over all pairs $a \le b$ in $\mathbb{N}$.
Taking $N = 7$ settles the Erdős–Graham question of whether an integer
polynomial makes $(a, b) \mapsto f(a) + f(b)$ injective on $a < b$.

[Erdos324.lean](Erdos324.lean) proves this in two steps.

1. **Theorems.fermat_surface_finite** for $c = (1, 1, -1, -1)$ gives a finite
   set $S$ of projective rational points covering every nontrivial rational
   solution to $x_0^N + x_1^N = x_2^N + x_3^N$ outside the trivial line
   configurations (`x_0 = x_2`, `x_0 = x_3`, `x_0 = -x_1`, etc.).
2. **Erdos324.le_rat_num_natAbs_of_affine_ratio** shows that whenever
   $a \ne m$, the reduced numerator of $(pa + 1)/(pm + 1) - 1$ is nonzero and
   divisible by $p$, hence has absolute value at least $p$. Choosing
   $p = 1 + \max_{P \in S,\, j \in \mathrm{Fin}\,4} |(P_j / P_0 - 1).\mathrm{num}|$
   kills every point of $S$ simultaneously, leaving only the trivial lines and
   proving **Erdos324.exists_sidon_affine_pow** and **Erdos324.erdos_324**.

Four negative controls (`not_injOn_linear`, `not_injOn_sq`, `not_injOn_cube`,
`not_injOn_pow_four`) verify that no linear polynomial works ($f(0) + f(3) =
f(1) + f(2)$) and that $x^2$, $x^3$, and $x^4$ fail via $1^2 + 8^2 = 4^2 + 7^2
= 65$, $1^3 + 12^3 = 9^3 + 10^3 = 1729$, and $59^4 + 158^4 = 133^4 + 134^4 =
635318657$. Degrees $5, 6, 8$ are not touched here; the argument uses the
surface finiteness bound for $N = 7$ and $N \ge 9$.

## [Erdős 212](https://www.erdosproblems.com/212) · Disproof of the Erdős–Ulam problem

No dense subset of $\mathbb{C} \simeq \mathbb{R}^2$ has all pairwise Euclidean
distances rational (**Erdos212.not_erdos_212**). More strongly, every
rational-distance subset $u \subseteq \mathbb{C}$ lies in the real zero locus
of a nonzero bivariate real polynomial $R \in \mathbb{R}[X, Y]$
(**PostAbcErdos.erdos_ulam_subset_real_algebraic_curve**).

Following the Shaffaf (2018) and Tao (2014) reduction to Bombieri–Lang,
the proof splits into two modules:

1. [DoubleCoverGeneralType.lean](DoubleCoverGeneralType.lean) proves
   **PostAbcErdos.doubleCover_product_quintic_isCutOut_and_dominatesGeneralType**:
   for any algebraically closed field $k$ of characteristic zero and injective
   five-tuples $u, v : \mathrm{Fin}\,5 \to k$, the degree-10 double cover
   $$w^2 = \prod_{j=0}^4 (x - u_j) \prod_{j=0}^4 (y - v_j)$$
   is cut out in degree $10$ and dominates a surface of general type.
   Its canonical bundle is shown to be big via the three global holomorphic
   2-forms $dx \wedge dy / w$, $x\, dx \wedge dy / w$, and $y\, dx \wedge dy / w$
   in **PostAbcErdos.doubleCover_quintic_forms_mem_formsAt**, verified at every
   valuation ring of the function field: smooth finite branch points, the 25
   ordinary $A_1$ double points $(u_i, v_j)$ (resolved directly in the
   valuation ring by comparing $v(x - u_i)$ and $v(y - v_j)$), and the
   lines at infinity ($x' = x^{-1}$, $w' = (x')^3 w$).
2. [Erdos212.lean](Erdos212.lean) handles finite and collinear sets directly,
   and for any infinite non-collinear rational-distance set $u$ applies the
   rigid motion $\varphi(z) = (z - a)\overline{b - a}/|b - a|$ to send three
   non-collinear points to $0$, $d \in \mathbb{Q}_{>0}$, and $x_c + i y_c$
   with $x_c \in \mathbb{Q}$ and $k = y_c^2 \in \mathbb{Q}_{>0}$. Every
   $z \in u$ then satisfies $\varphi(z), \overline{\varphi(z)}, w(z) \in
   K = \mathbb{Q}(i y_c)$ with $[K : \mathbb{Q}] \le 2 \le 10$, where
   $w(z) = \prod_{j=0}^4 |z - q_j|$ for five distinct points $q_j \in u$.
   **Theorems.bombieri_lang_uniform_explicit** supplies a hypersurface
   $P(u, v, w) = 0$ containing the $K$-points without containing the surface;
   eliminating $w$ via **PostAbcErdos.mvPoly_div_mod_quad** and
   **PostAbcErdos.prod_quintic_not_sq**, pulling back to real coordinates, and
   taking a nonzero real or imaginary part yields $R \in \mathbb{R}[X, Y]$.

Two boundary controls show that two-dimensional density is essential:
**PostAbcErdos.dense_real_axis_rational_distances** verifies that
$\mathbb{Q} \subset \mathbb{C}$ is dense in the real line with rational
pairwise distances, and **PostAbcErdos.infinite_unit_circle_rational_distances**
verifies that $\{((1 - q^2)/(1 + q^2) + i \cdot 2q/(1 + q^2))^2 : q \in
\mathbb{Q}\}$ is an infinite non-collinear rational-distance subset of the unit
circle. The theorem does not classify the finite exceptions off lines and
circles (the Solymosi–de Zeeuw refinement).

## [Erdős 208 (Part I)](https://www.erdosproblems.com/208) · Squarefree gaps

Let $s_n = \mathrm{Nat.nth}\ \mathrm{Squarefree}\ n$ be the sequence of
squarefree positive integers ($1, 2, 3, 5, 6, 7, 10, \dots$). For every
$\varepsilon > 0$,
$$s_{n+1} - s_n = O_\varepsilon(s_n^\varepsilon)$$
as $n \to \infty$ (**Erdos208.erdos_208.parts.i**).

1. [VojtaRadical.lean](VojtaRadical.lean) proves the general $\mathbb{P}^1$
   Langevin–Granville radical bound **PostAbcErdos.vojta_radical_linear_factors**:
   for every $m \ge 2$, every injective tuple $a : \mathrm{Fin}\,m \to \mathbb{Z}$,
   and every $\varepsilon > 0$, there exists $C > 0$ such that for all $n \ge 1$
   avoiding the roots $-a_i$,
   $$n^{m - 1 - \varepsilon} \le C \operatorname{rad}\!\Big(\prod_{i=0}^{m-1} |n + a_i|\Big).$$
   The proof applies **Theorems.vojta_truncated** directly on $\mathbb{P}^1$
   with $K = -2\infty$, $D = \operatorname{div}(\prod_i (t + a_i)) + (m+1)\infty$,
   $A = \infty$, and $S = \emptyset$, bypassing Belyi maps.
2. [Erdos208.lean](Erdos208.lean) adapts Granville's (1998) sieve to
   **PostAbcErdos.squarefree_free_interval_le**. Given $\varepsilon' =
   \min(\varepsilon, 1/2)$, set $m = \lceil 2/\varepsilon' \rceil + 2$,
   $Y = 4m$, and $Q = Y!$. Inside a squarefree-free interval $(N, N + L)$ with
   $L \le N$, the arithmetic progression $x_j = x_0 + jQ$ ($x_0 \equiv 1 \pmod Q$)
   is coprime to all primes $p \le Y$. Primes $p \in (Y, M]$ with
   $M = \lfloor J / (4m) \rfloor$ hit at most $J/p^2 + 1$ indices each, and
   telescoping $\sum_{d > Y} 1/d^2 \le 1/Y$ bounds the total bad indices by
   $J / (2m)$. Pigeonholing $\lfloor J/m \rfloor$ blocks of length $m$ finds a
   clean block $n_0 + iQ$ ($0 \le i < m$) whose factors each carry a prime
   square $p_i^2$ with $p_i > M$. Then $(\prod p_i)^2 \mid P := \prod (n_0 + iQ)$
   yields $M^m \operatorname{rad}(P) \le P \le (mQ + 1)^m n_0^m$; combining with
   `vojta_radical_linear_factors` at exponent $m - 3/2$ gives
   $L \ll N^{3/(2m)} \le N^{\varepsilon'}$. Applying this to
   $L = \min(s_{n+1} - s_n, s_n)$ forces $L = s_{n+1} - s_n$ for all large $n$.

Two boundary controls verify that the growth exponent $\varepsilon > 0$ cannot
be dropped to $O(1)$: **PostAbcErdos.exists_large_squarefree_gap** constructs
arbitrarily large squarefree gaps via the Chinese Remainder Theorem on $K$
distinct prime squares, and **PostAbcErdos.squarefree_initial_values** checks
$s_0, \dots, s_6 = 1, 2, 3, 5, 6, 7, 10$. Part II of Erdős 208 and the
logarithmic bound variant remain open.

## Reproduction

The target statements follow Formal Conjectures at
`60dd0304d3e9e7d560af31db24091e2caacd1ab5` (files `324.lean`, `212.lean`, and
`208.lean`), adapted under the Apache License, Version 2.0. The proofs compile
under Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
against [Sernau's formalization of Alpöge–Ho–Koymans–Sernau](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16).

From a checkout of that arithmetic library at the pinned commit, set `study` to
this directory and run:

```sh
lake exe cache get
lake build Theorems.FourTerm Theorems.UniformBombieriLang Theorems.Vojta \
  Theorems.Bridge.ProjectiveLineHeights Lib.Pluricanonical.Transport New.Vojta.Abc.Rational
lake env bash "$study/verify.sh"
```

[verify.sh](verify.sh) checks the Lean version, scans all five Lean files for
forbidden tokens, compiles every module with `-DwarningAsError=true`, verifies
that all 28 exported theorems and lemmas depend only on subsets of
`[propext, Classical.choice, Quot.sound]`, replays every module through
`leanchecker -v` (with optional `RUN_FRESH=1` to also run `leanchecker --fresh -v`
over the full Mathlib + arithmetic library closure), and runs
[oracle.py](oracle.py) (exact integers and
`fractions.Fraction`, zero floats, zero bare asserts) three times under
`-I -B`, `-I -O -B`, and `-I -B -W error` for byte-identical output.
