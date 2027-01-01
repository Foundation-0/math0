# Three-dimensional box Davenport constants: support-5 gap closure and the cube law

Ahraz Arifuddin

**Status.** Formally verified by the Lean 4.36.0 kernel (`import Init` only; build, `leanchecker` replay, axiom audit and the exact-integer verifier are re-run in [CI](../../.github/workflows/davenport-3d-support5-gap-and-cube-law-ci.yml)). The Lean statements have not been independently read against this prose, and the result has not been peer reviewed. The Python verifier is a finite cross-check, not a proof.

## Lineage, overlap and references

* **Dependency on merged #263** ([study on main](https://github.com/Foundation-0/math0/tree/1bc81286a459d82d3b78cfe226e2b0b0784c8f6f/studies/davenport-support4-and-3d-box-spectrum)). The three previously duplicated modules (`DavenportSupport4And3DBox`, `Box3DDavenportSpectrum`, `Box3DSupport5Collapse`, 147 named theorems) are now imported from that study using a local Lake path dependency. The new modules here add 50 named theorems (15 second-order gap, 26 support-5 gap closure, 9 cube law). Existing #263 results are not additional new contributions.
* **Related work in this repository.** The two-dimensional centered-rectangle result of PR #208 (`studies/rectangular-davenport-spectrum/`) is the 2D counterpart; `exact_davenport_four_support_rect` here is a support-4 statement in that setting.
* **Prior literature.** Girard and Plagne, [arXiv:2610.16562](https://arxiv.org/abs/2610.16562), determine the square 2D extremum $D^{(3)}([-m,m]^2)$; this study concerns the three-dimensional analogue and higher supports and does not reproduce that paper. No other external references are cited; a literature search for prior three-dimensional box results has not been done, so priority of the statements below is unreviewed.

## Setting

For integers $2 \le m_1 \le m_2 \le m_3$ let

$$
B(m_1,m_2,m_3)=([-m_1,m_1]\times[-m_2,m_2]\times[-m_3,m_3])\cap\mathbb Z^3\setminus\{(0,0,0)\}
$$

and define the ceiling

$$
C_3(m_1,m_2,m_3)=8m_1m_2m_3+(2m_1-1)(2m_2-1)(2m_3-1).
$$

A *minimal zero-sum sequence* on distinct vectors $v_1,\dots,v_k\in B$ with positive integer
multiplicities $a_1,\dots,a_k$ satisfies $\sum_i a_i v_i=0$ and admits no non-zero proper
sub-multiset with the same property. Its length is $L=\sum_i a_i$. The support-$k$ Davenport
constant $D^{(k)}(B)$ is the maximum length over minimal zero-sum sequences of support exactly $k$.

## Theorem statements formalised in Lean

All statements below are proved in Pure-`Init` Lean 4.36.0 with no Mathlib, no `sorry`, no
`native_decide` and no custom axioms. The six proof modules contain 197 named theorems in the combined build, of which 50 are contributed here and 147 are imported from #263. The seventh module audits axioms.
`CheckAxioms.lean` queries 55 public statements; every one depends only on a subset of
`[propext, Classical.choice, Quot.sound]`.

**Support 4, first order** (`DavenportSupport4And3DBox`, `Box3DDavenportSpectrum`).

* `box3d_davenport4_le_ceiling`: $D^{(4)}(B)\le C_3$ for all $2\le m_1\le m_2\le m_3$, over all
  ranks 1, 2, 3.
* `box3d_davenport4_ceiling_iff`: $C_3$ is attained if and only if one of the two explicit
  gcd conditions (the arithmetic criterion `Box3DAttainsCeiling`) holds; the attaining witnesses
  are the chiral ceiling tetrahedra.
* `cube3d_never_attains_ceiling`: on the cube $[-m,m]^3$ ($m\ge2$) the ceiling is never attained,
  so $D^{(4)}([-m,m]^3)\le C_3(m,m,m)-1$.
* `box3d_sharp_consecutive_families`: the three consecutive box families
  $(m,m,m+1)$, $(m,m+1,m+1)$, $(m,m+1,m+2)$ all attain the exact ceiling.
* `exact_davenport_four_support_rect`: in a $2$D rectangle $[m]\times[n]$ ($2\le m\le n$),
  $D^{(4)}=4mn-\delta(m,n)-1=D^{(3)}-1$.

**Support 4, second order** (`Box3DSecondOrderGap`).

* `box3d_davenport4_second_order_gap`: every support-4 minimal zero-sum of length at least
  $C_3-1$ has length exactly $C_3$.
* `box3d_davenport4_nonattaining_le_sub_two`: on any box not attaining the ceiling,
  $D^{(4)}(B)\le C_3-2$.
* Rank at most 2 and support at most 3 circuits satisfy $L\le C_3-2$
  (`rank_le2_3d_min4_gap`, `min2_3d_gap`, `min3_3d_gap`, `sub_minimal_4_3d_gap`,
  `sub_minimal_5_3d_gap`).

**Support 5, rank 3** (`Box3DSupport5Collapse`, `Box3DSupport5GapClosure`).

* `box3d_rank3_support5_lt_ceiling`: $D^{(5)}_{\mathrm{rank}\,3}(B)\le C_3-1$ for every box.
* `box3d_rank3_support5_le_ceiling_sub_two`: $D^{(5)}_{\mathrm{rank}\,3}(B)\le C_3-2$ for every
  box. The remaining value $C_3-1$ never occurs. The proof factors through a two-ray
  decomposition, the kernel level structure and a Diophantine exclusion
  (`rank3_min5_det012_decomp`, `core_level`, `level_one_of_gap`, `dio3`).
* `box3d_rank3_support5_exact`: on every box attaining the ceiling, the maximal rank-3
  support-5 length is exactly $C_3-2$ (`box3d_rank3_support5_exists_ceiling_sub_two` gives the
  matching witness).

**The cube law** (`Box3DCubeLaw`).

* `cube3d_davenport4_le_ceiling_sub_two`: on $[-m,m]^3$ ($m\ge2$), $D^{(4)}\le C_3(m,m,m)-2$.
* `cube3d_family_all`: for every $m\ge2$, explicit vectors and positive cofactors give a
  support-4 minimal zero-sum of length $C_3(m,m,m)-2m(2m-1)
  =16m^3-16m^2+8m-1$.
* `cube3d_family_odd`: for odd $m=2k+1\ge3$, an explicit family gives length
  $C_3(m,m,m)-(2m-1)^2=16m^3-16m^2+10m-2$.
* `cube3d_davenport4_sandwich`: combining the two families with the upper bound,
  $$
  C_3-2m(2m-1)\ \le\ D^{(4)}([-m,m]^3)\ \le\ C_3-2
  \qquad(m\ge2),
  $$
  and additionally $C_3-(2m-1)^2\le D^{(4)}([-m,m]^3)$ for odd $m\ge3$.
  `cube3d_family_closed_forms` records the three closed forms. The Lean development does not
  claim exact equality of $D^{(4)}([-m,m]^3)$ with either lower-bound family for general $m$.

## What is proved versus what is computed

The Lean theorems are universal in $m_1,m_2,m_3$ with the stated hypotheses. The Python
verifier `verify.py` is an independent exact-integer companion; every check calls a witness
checker that raises `ValueError` on failure. It uses no floating point and no `assert`
statements. Its finite results, which are cross-checks rather than proofs of the general
theorems, are:

1. Chiral tetrahedra on 50 boxes $\times$ 16 orientations: closed-form cofactors, ceiling sum,
   primitivity criterion; 44 boxes attain the ceiling.
2. Diophantine exclusion: no solution in 64 boxes for $|\alpha|,|\beta|,|\gamma|\le12$, plus the
   coordinate bound lemma on a $38\times61$ grid.
3. Support-five gap: 10 928 $(\text{tetrahedron},w)$ configurations, none of length
   $\ge C_3-1$; maxima $C_3-2$ on three sample boxes.
4. Cube families certified for $m=2,\dots,40$ (cofactors equal coefficients, Bézout identity 1).
5. The hard-coded values for $m=2,\dots,13$ agree with
   $C_3-(2m-1)^2$ (odd $m$) and $C_3-2m(2m-1)$ (even $m$). This is only a comparison of a hard-coded
   table with the closed form of the explicit families (and with the proved bound $\le C_3-2$);
   they are not independent search results. The only exhaustive search is rank-3 support-4 on
   $[-2,2]^3$ ($m=2$), which gives maximum 79 (matching the even-$m$ family value).
6. Two-dimensional support five: the $D^{(3)}$ delta formula agrees with brute force on four
   boxes; 27 recorded witnesses are certified in-box, zero-sum and minimal, each of length $D^{(3)}-3$.
   This establishes only the lower bound $D^{(5)}\ge D^{(3)}-3$ on those boxes; no upper bound
   for $D^{(5)}$ is checked, so equality $D^{(5)}=D^{(3)}-3$ is not claimed.
7. Negative controls: the odd family is non-primitive at even $m$, $m=1$ breaks the Diophantine
   exclusion, perturbed or doubled witnesses are rejected, cube chiral circuits are
   non-primitive.

`verify.py` finishes with `ALL CHECKS PASSED: 180189` and produces byte-identical stdout under
`-I -B`, `-I -O -B` and `-I -B -W error`.

## Reproduce

Run from this directory with Lean 4.36.0 and Python 3 (standard library only).

```sh
lake build
bash replay.sh
```

CI is [`.github/workflows/davenport-3d-support5-gap-and-cube-law-ci.yml`](../../.github/workflows/davenport-3d-support5-gap-and-cube-law-ci.yml): it runs the Python audit, the three-mode verifier parity check with a comparison against `logs/verify.txt`, `lake build` plus `lake env lean -DwarningAsError=true` on each module, the axiom audit, and `leanchecker -v` on every module. The slow `leanchecker --fresh` pass is run by `replay.sh` locally and is not in CI.

`replay.sh` audits the Python source (zero AST `assert`, zero `float`), runs the three
interpreter modes and compares their outputs, rebuilds the Lean modules, prints the axiom audit
and runs `leanchecker -v` and `leanchecker --fresh` on every module. Committed logs are in
`logs/leanchecker.txt` and `logs/verify.txt`.

## Files

* Imported `../davenport-support4-and-3d-box-spectrum/DavenportSupport4And3DBox.lean`: Bézout and cone lemmas, 2D support-4 Davenport theorem,
  base 3D definitions and support-5 collapse.
* Imported `../davenport-support4-and-3d-box-spectrum/Box3DDavenportSpectrum.lean`: 3D support-4 ceiling, attainment criterion, cube obstruction,
  sharp consecutive families.
* Imported `../davenport-support4-and-3d-box-spectrum/Box3DSupport5Collapse.lean`: rank-3 support-5 wall at $C_3-1$, chiral rigidity, $C_3-2$
  contraction witness.
* `Box3DSecondOrderGap.lean`: support-4 second-order gap and lower-rank bounds.
* `Box3DSupport5GapClosure.lean`: closure of the $C_3-1$ support-5 gap.
* `Box3DCubeLaw.lean`: second-order gap consequences and the two explicit cube families.
* `CheckAxioms.lean`: `#print axioms` audit of 55 public theorems.
* `verify.py`: exact-integer verifier.
* `replay.sh`: reproduction script.
* `logs/leanchecker.txt`, `logs/verify.txt`: committed verification logs.
