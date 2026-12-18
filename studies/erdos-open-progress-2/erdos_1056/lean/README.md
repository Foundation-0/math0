# Scope of the Lean verification

Four files, checked with Lean 4.36.0 and the Mathlib revision pinned in [../../lean-env](../../lean-env). None contains `sorry`, `admit` or a custom axiom, and every `#print axioms` report lists only `propext`, `Classical.choice` and `Quot.sound`.

| File | Statements |
|---|---|
| [ThreeBlocks.lean](ThreeBlocks.lean) | `no_three_unit_blocks` (Theorem E: no complex $z$ makes three adjacent blocks $\prod(z+c)$ equal to 1); `block_prod_one_of_factorial_eq` and `factorial_eq_of_block_prod_one` (both directions of the block/factorial transfer); `factorial_pred_pred` ($(p-2)!\equiv1$). |
| [Center.lean](Center.lean) | `Center.central`: for every $d\equiv6\pmod{12}$ a prime $p\equiv3\pmod4$, $p\ge2d+7$, divides $(2d-1)!!-2^d$ and has the central hits $m-d,m,m+d$ with the end hits for either sign of $m!$, all strictly ordered in $(1,p)$. `Center.unbounded`: $d$ and $p$ can both exceed any bound. |
| [Blocks.lean](Blocks.lean) | `Blocks.irreducible`: $\prod_{s\in S}(X+s)-1$ is irreducible over $\mathbb Z$ for every finite nonempty $S$. `Blocks.bound`: for $S\ne T$ the resultant is nonzero and a common root modulo $p$ gives $p\le|\mathrm{Res}|$. |
| [Multiplicity.lean](Multiplicity.lean) | `Multiplicity.valuation`: $p^{|S'|}$ divides the resultant when both polynomials vanish modulo $p$ on a marked subset $S'$ of $a+b$ integers distinct modulo $p$. |

Not formalised: Corollary F's Bézout step, the size bound on the resultant, the counting estimates (Theorem 3), the splitting argument, Theorem 4 and the reformulations in REDUCTION.md.

From this directory, with the Mathlib cache fetched once in `../../lean-env` (`lake exe cache get`), run

~~~sh
bash run.sh
~~~

or set `LEAN_PATH_OVERRIDE` to the `LEAN_PATH` of another build of the same Mathlib revision. Each file is compiled with `-DwarningAsError=true`. The transcript is [build.txt](build.txt); `../replay.sh --lean` compares a fresh run against it.
