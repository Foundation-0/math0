# Why the three Ramsey implications hold

The reference for section numbers is [the full proof](COMPARATOR_WAVE6_FULL_SOLVES.md).
The outputs are three mathematical proofs. All Lean plans are
`uncompiled_source`. Throughout this sieve, `NO_FORCED_LINK` means the
indicated stronger inference has no warrant from that argument or test.
A failed control refutes a proposed intermediate implication only within
its displayed scope.

## Recursive dependency check

**Why is one color compatible with exact scale?** A finite group orbit
can be made color-constant by one isometric embedding for the entire
finite action (§1). This immediately handles the transitive ambient
family, even when the selected subset has fewer symmetries. For the
other families every candidate word and every allowed switch is present
before coloring (§2). Finding a line chooses its variable count. Switching
within orbits then realizes exactly its reciprocal squared scale.

**Why can the embedding preserve distances before the coloring is known?**
The number of active places is fixed before choosing the palette. Profile
colorings let those places be found in several slots with unequal lengths.
Split a template by one letter class. The two halves determine the merged
letter up to the needed orbit equivalence. Each old variable occurrence
consumes every original variable once. The pair action uses only two
smaller symmetric groups and a swap. The stabilizer step uses the smaller
symmetric group again. Hence the recursive calls decrease either group
degree or the number of letter classes. The base case comes from two
equal colors among single-exception words. This avoids a circular appeal
to Ramsey configurations.

**Why do the switches exist?** Equal evaluated multisets give coordinate
permutations separately at every label. They come from zero coset sums
of an integer multiple of a finite signed law (§§4-5). Equality of the
two gradient matrices up to a prescribed difference comes from the
second moment. The small negative part permits a common positive
completion. Both exact conditions survive the convolution that shrinks
the relative negative contribution.

**Why can exact cancellation and the moment be imposed together?** The
symmetric tensor gives a quadratic expression that vanishes on every
evaluation quotient. Truncated logarithms lift it to high order. The
finite graded-module argument in §4 permits simultaneous removal of all
remaining quotient errors without changing terms through degree two.
The real sphere equation supplies the desired multiplied coefficients,
and an adjugate constructed using an independent minor corrects the
unmultiplied tensor (§3). For the circle, two line factors give that
independence without any assumption on the affine span (§6).

## T1: Quantifiers, non-vacuity and scope

| Declaration | What must survive | Test against a false starting assumption |
|---|---|---|
| Transitive, lines 19-24 | One positive output dimension per palette, all colorings, a labeled copy of the subset | The sign cube gives a transitive family of quadratic rank seven on eight vertices. A proper subset can have unequal distance profiles. |
| Quadratic, lines 31-37 | A subfield minor, real center and radius, ordered products including the constant | The plane simplex realizes the hypotheses. In dimension zero the singleton works. Four independent rows at $(0,0),(1,0),(0,1),(2,2)$ do not provide a common sphere. |
| Circle, lines 21-23 | All positive sizes through five with no spanning requirement | The five rational unit points and their subsets include a singleton and nonspanning pairs. A collinear triple can defeat a proposed isolator without satisfying the circle hypothesis. |

The output dimension can always be padded by one coordinate. A color at
zero covers zero or one label, even without choosing an input label.
`NO_FORCED_LINK` from transitivity to row independence, from independence
to sphericity, or from having a finite monochromatic example to the
universal palette quantifier.

## T2: Remove the proposed explanation

* If a monochromatic line alone settled scale, its variable count would
  never matter. In the binary square with two colors some colorings force
  count one and others count two. Without switching, the squared distance
  for the double line doubles. The cut formula in §2 is the repair.
* A single choice of a favorable context cannot replace a profile. Two
  suffixes can agree for one prefix and disagree for the next. The
  reserved profile includes all earlier raw words and later arguments.
* A stabilizer is not generally normal. At degree three, $\gamma(m)$
  varies within a left stabilizer orbit. Its inverse-image index is constant.
  The extension argument is used only with a normal subgroup.
* The ordinary sphere equation alone leaves a tensor error. For
  $1\pm\sqrt2$ the lifted error is $XY-2$ in
  $\mathbb Q[X,Y]/(X^2-2,Y^2-2)$. It vanishes under multiplication,
  yet is nonzero. One usable determinant is $-2(X+Y)$, annihilated
  by $X-Y$. The adjugate step divides only after real multiplication.
* A finite jet alone fails. At labels zero and two, restricting the
  truncated logarithm expression along $X_2=X_1^2$ leaves a nonzero
  polynomial even though its first six coefficients at one vanish.
  The explicit replacement $(X_2-1)(X_2X_1^{-2}-1)/2$ has the same
  quadratic jet and zero sums on both quotients.

These deletions locate specific gaps in weaker proofs. `NO_FORCED_LINK`
from them to necessity of the chosen method, or to failure of the
original conclusions under weakened hypotheses.

## T3: Perturbations, signs and boundaries

| Perturbation | Exact discriminator | Repair |
|---|---|---|
| Use one active position for a two-cycle | Parity flips under each one-coordinate change | Two exceptional positions |
| Keep the halves ordered in the split of 112 | The multiset pairs for 112 and 211 at the first slot reverse | Permit independent permutations and a swap |
| Replace $s_j\pi$ by $\pi s_j$ | The index need no longer be $\pi^{-1}(j)$ | Left stabilizer action |
| Select the wrong number of variable positions | $(t+1)/t\ne1$ at positive distance | Prepare all $\alpha_t$ before coloring |
| Add a sixth circle point | The quadratic row rank remains five | Use at most two line factors for at most four other labels |
| Replace $P-Q$ by $Q-P$ inside $E=\nu-(P-Q)$ | Its second moment changes from zero to $2C$ | Use $E=\nu-P+Q$ |
| Preserve only total mass or only the first two moments | Moving a single atom changes its evaluation histogram. A third difference can preserve moments and violate coset cancellation. | Enforce all coset sums |
| Omit the common Gram increment | The raw large Gram generally differs from $(1+\eta)I$ | Add $\eta I-B_-$ on both sides before normalization |

The primary verifier exercises the two-label law
$(X_2-1)(X_2/X_1-1)/2$ on labels zero and one. For the actual
choice $T=2,n=32,R_0=4$, its two auxiliary laws have denominator
16, with weights 10 at zero, 2 each at the opposite vectors
$\pm(1,-2)$ for $P$ or $\pm(1,0)$ for $Q$, and 1 each at
$\pm(0,1)$. The 9,248 nonzero integer coefficients use common
denominator $2\cdot16^{31}\cdot9^6$. Both projected signed laws
vanish, the slope moment of order two is 32 after division, and the
normalized negative energy is below $1/3$. This tests one parameter.
The universal smallness comes from the bound in §5, where the three
normalized errors are bounded by constants times $1/T,1/T^2,1/T$.
`NO_FORCED_LINK` from the finite example to convergence or arbitrary
real inputs.

## T4: Independent reconstruction and stopping rule

The primary checks use the four-element tensor basis and a short list of
affine lattice rows. The independent checks use conjugation channels,
Cramer numerators, separate lattice laws, and a reconstruction by
differences. The geometry checks also differ, using coordinate sign
changes in one and all 48 cube isometries in the other. Agreement tests
finite algebra and distinguishes errors in order, signs and scaling.
The proof supplies the induction on all actions, the graded-module
argument for arbitrary rational relations, and the estimate for all
sufficiently large parameters.

All three implications close at the level of mathematics. The two
implementations can run in isolated directories without reference files.
The optional source checks have narrower scope. The primary one also
compares the actual proof quotations against the three source slices.
`NO_FORCED_LINK` from execution or source agreement to kernel acceptance,
from a rank drop to a non-Ramsey coloring, from these sufficient conditions
to a classification, or to any unselected declaration.
