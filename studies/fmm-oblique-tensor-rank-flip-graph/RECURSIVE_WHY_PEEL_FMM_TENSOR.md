# Recursive why test for tensor claims

For each proposed conclusion, first identify the object being minimized. Then remove one hypothesis and look for the smallest failure. Finally locate the exact calculation that remains valid. Here T1-T4 name the four tests used in this note.

## T1. Which invariant survives expansion?

**Claim under test.** Passing a product test proves minimal rank.

**Why it fails.** Expanding every coefficient proves a decomposition identity. Expanding two independent algorithms for $M_{222}$ gives the same array with lengths eight and seven. Even a scalar has the longer integer expression $1=2+(-1)$. Testing only diagonal input pairs is weaker still. The nonzero alternating form $x_0y_1-x_1y_0$ vanishes on all pairs $(x,x)$, including in characteristic two.

**Second why.** What prevents six products? The normalized first-column operators act on the space of product labels. In the two-row case the map to $(H/J)^2$ is injective because the two output rows cannot cancel. Thus $m\le2(h-m)$. Deleting row separation invalidates this inference. The three-row replacement needs the simultaneous kernel $F$ and both codimension estimates.

**Stop condition.** Full contraction gives the upper bounds. The dimension proof gives 7, 11 and 15. Substitution gives only 18 here for unrestricted $M_{333}$. No absence of a move is used as a rank lower bound.

## T2. What changes when the field or limit changes?

**Claim under test.** A binary solution can be read as an integer solution, and a short jet can be evaluated exactly.

**Why it fails.** Even $2$ vanishes upon binary reduction. The pencil $W+e_{110}-2n e_{111}$ keeps all three flattening ranks at two, yet its rational discriminant $1-8n$ is negative. The two-term binary lift misses an entire coefficient. No one-dimensional leg can give such a gap with unchanged flattening ranks. The forward jet for $W$ is exact modulo $t^2$, but its normalized value has residual $tW'+t^2 e_{111}$. The central jet loses its entire leading coefficient modulo two.

**Second why.** What makes the modular lift count possible at the particular length-23 point? A Jacobian kernel is only a necessary first-order condition. For example $x^2=0$ at zero modulo two allows $x=2$ modulo four, but neither lift of that residue modulo eight squares to zero. Here actual unit parameters and invertible coordinate changes supply all 76 tangent directions at every step.

**Stop condition.** Check the residue, all jet layers, and the parameter differential separately. An infinite compatible modular tower gives no automatic rationality statement.

## T3. Which moves and supports have actually been ruled out?

**Claim under test.** An isolated decomposition has optimal cost and the shortest path to an optimum is unique in meaning.

**Why it fails.** The binary length-seven orbit has 36 isolated vertices. Choosing a fixed endpoint requires ten flips before a merge. Choosing any endpoint requires seven. A one-sided shear leaves a cross term. A merge needs two shared factors. A three-cycle of legs can change the labels used to describe a scheme. Keep the domain, allowable edges, quotient and endpoint explicit.

**Second why.** Can a forbidden box disappear through cancellation of poles? For a simple tensor over Laurent series even $t\cdot t^{-1}\cdot1$ has unit product with nonunit valuations in its factors. Unit propagation over a ring of regular coefficients therefore cannot settle the pole case. Recovering the common corner from pair and far vertices handles precisely the eight boxes without singletons.

**Stop condition.** The 23-box obstruction permits one term per prescribed box. The 153-slot minimum is for lifts of a binary orbit. Neither result excludes other supports or arbitrary rank-22 schemes. The 98 additions count separate evaluations without reuse. It is not a circuit lower bound.

## T4. Does the arithmetic conclusion use the source's hypotheses?

**Claim under test.** Coefficient denominators force large projective height and hence a saving in placed price.

**Why it fails.** The line represented by $T/q$ is constant. Its height never changes. The primitive vector $(q,1)$ has squared multiplicative height $q^2+1$ while as a single factor of a simple tensor it contributes no spectral price. Thus scalar size, height and price can separate even in dimension two.

**Second why.** Which datum grows in the secant example? Cancelling the common polynomial content yields a nonconstant rational direction. The two-chart gcd argument bounds the lost integer content. In the fixed chart of $W$, the primitive error is a nonzero lattice vector. Its norm is at least one, yielding the sharp shell. That argument controls approximants. Part I bounds simultaneous rates by the target's height under a strict price saving on arbitrarily high powers. Polynomial interpolation supplies an upper bound on the target spectral point, without such a saving.

**Stop condition.** Compare the Guide and Part I excerpts against the indicated local lines. Keep the three-wire formula and the primitive height calculation. Record `NO_FORCED_LINK` for an alleged height-weighted product count, an automatic strict price saving, or conclusions about the arithmetic curve beyond those definitions.

## Replay boundary

The primary verifier checks coefficients, exhausted finite sets, unit pivots, binary ranks and specific failures. Its finite parameter loops are regression checks. The universal field, Laurent valuation, lifting induction and sharp-height arguments are in the theory note. The separate audit and verifier give an independent implementation. A successful checksum confirms file identity only.

