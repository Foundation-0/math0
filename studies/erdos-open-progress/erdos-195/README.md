# Erdős #195

Open. The [problem](https://www.erdosproblems.com/195) asks for the largest $k$ such that every permutation of $\mathbb{Z}$ contains a monotone $k$-term arithmetic progression. Adenwalla showed $k(\mathbb{Z})\le 4$; Geneson showed $k(\mathbb{Z})\le 5$ before that. The corresponding question on $\mathbb{N}$ (#196) was solved by Kohlmeyer and Kruer in September 2026 with $k(\mathbb{N})=3$. This work proves $3\le k(\mathbb{Z})\le 4$ in Lean, constructs explicit bijections $\mathbb{N}\simeq\mathbb{Z}$ and $\mathbb{Z}\simeq\mathbb{Z}$ that simultaneously avoid all monotone 5-APs plus broad classes of 3- and 4-APs (strictly strengthening Adenwalla's Theorems 1 and 2 and lifting LeSaulnier–Vijay's Theorem 3 from $\mathbb{Z}^+$ to $\mathbb{Z}$ for the first time), and certifies five independent structural obstructions explaining why the $\mathbb{N}$ solution does not transfer to $\mathbb{Z}$. The remaining dichotomy $k(\mathbb{Z})\in\{3,4\}$ is not closed.

## What is proved

All results below are formalised in [lean/Erdos195.lean](lean/Erdos195.lean) (Lean 4.36.0, pure `Init`, zero Mathlib) with zero `sorry`, zero `admit`, zero `native_decide`. Every `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`.

**Core 2-adic order lemmas.** Define $x\prec_0 y$ when $x\ne y$ and the $v_2(|y-x|)$-th binary digit of $x$ is $0$, and $x\prec_1 y$ as the reverse. Both are strict total orders on $\mathbb{Z}$ (`lt0_irrefl`, `lt0_asymm`, `lt0_total`, `lt0_trans`). No nontrivial 3-AP can be monotone in either order (`binary_no_three_lt0`, `binary_no_three_lt1`), and 4-APs satisfy a polarity-invariance: $a\prec_0 b\iff c\prec_0 d$ (`flip_no_four_lt0`, `flip_no_four_01`, `flip_no_four_10`).

**Theorem 1 — strengthened bijection $\mathbb{N}\simeq\mathbb{Z}$.** An explicit bijection $f$ built from reflection-symmetric shells $B_m$ around odd centres $o_m=2h(m)+1$ (where $h$ is a 5-AP-free bijection) with radii $R_0=10(|o_0|+1)$, $R_{m+1}=10(R_m+|o_m|+|o_{m+1}|+1)$, sorted by alternating $\prec_0/\prec_1$, simultaneously avoids: all monotone $(E,O,E)$ 3-APs (`fBijection_no_eoe_3ap`), all monotone 4-APs with odd difference (`fBijection_no_odd_4ap`, first lift of [LV11] Thm 3 to $\mathbb{Z}$), and all monotone 5-APs (`fBijection_no_5ap`, strictly strengthening [Ad22] Thm 1).

**Theorem 2 — strengthened doubly-infinite bijection $\mathbb{Z}\simeq\mathbb{Z}$.** Define $g(n)=2f(n)$ for $n\ge 0$ and $g(n)=2f(-1-n)+1$ for $n<0$. Then $g$ simultaneously avoids all monotone odd-$d$ 3-APs (`gBijection_no_odd_3ap`), all monotone 4-APs with $4\nmid d$ (`gBijection_no_nondiv4_4ap`), and all monotone 5-APs (`gBijection_no_5ap`), strictly strengthening [Ad22] Thm 2.

**Theorem 3 — lower bound and structural obstructions.** Every bijection $\mathbb{N}\simeq\mathbb{Z}$ contains a monotone 3-AP (`every_perm_int_has_monotone_3ap`), certifying $3\le k(\mathbb{Z})\le 4$. A finite nonempty $A_0\subset\mathbb{Z}$ closed under two distinct reflections $x\mapsto 2b_i-x$ forces $b_1=b_2$ (`finite_reflection_rigidity`). Cross-zero mirrored preference on $\{\pm 10,\pm 6,\pm 2\}$ forces a monotone 4-AP (`cross_zero_deadlock`). The exact Adenwalla Thm 4 symmetric $\mathbb{Z}$-lift produces an odd-$d$ ($d=9801$) monotone 4-AP $(-8900,901,10702,20503)$ (`adenwalla_z_lift_counterexample`).

## What remains open

Whether $k(\mathbb{Z})=3$ or $k(\mathbb{Z})=4$. Theorem 1 shows $k(\mathbb{Z})\le 4$ cannot be improved by any bijection that also avoids odd-difference 4-APs and 5-APs simultaneously — but a bijection avoiding all 4-APs (which would prove $k(\mathbb{Z})=3$) is not ruled out by anything here. The five obstructions in Theorem 3 explain why the $\mathbb{N}$ mechanism of #196 does not lift, but they do not prove impossibility.

## Verification

Two zero-shared-code exact-$\mathbb{Z}$ Python oracles. [oracle_a_erdos195.py](oracle_a_erdos195.py) uses floor-division $v_2$ and a direct $O(N^2)$ pair scanner, verifying $h_{10}$ ($N=1999$), $f_{10}$ ($N=4233$, `EOE3=0, odd4=0, 5AP=0`), $f_8$ ($N=7852$), $g_{10}$ ($N=8466$, `odd3=0, nondiv4_4=0, 5AP=0`), and all of Theorem 3. [oracle_b_erdos195.py](oracle_b_erdos195.py) uses bitwise two's-complement LSB and bit-reversal radix keys with a center-pivot witness finder, and rejects 48/48 adversarial negative controls (planted 5-APs, planted odd-diff 4-APs, structural mutations, reflection-rigidity violations). Both pass under `python3 -I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical output, zero bare `assert`s, zero bytecode caches.

Lean: `lake build` returns 0 errors, 0 warnings. `leanchecker --fresh Erdos195` returns RC=0.

## Reproduction

```bash
export PYTHONDONTWRITEBYTECODE=1
cd lean && lake build
python3 -I -B ../oracle_a_erdos195.py
python3 -I -B ../oracle_b_erdos195.py
```
