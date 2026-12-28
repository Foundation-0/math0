# Why three conditions, why the two repairs differ, and what the operators mean

Each section starts from a statement and asks why until the answer is a definition or a short computation. Lean names are in parentheses.

Notation. X is the set of records and Z the set of contexts. A claim is a subset φ of X × Z. The map π sends (x, z) to x. Growth is a reflexive relation on X. The commitment is a function κ on X.

## 1. Why exactly three

**Why does a verdict split into conditions at all?** A verifier accepts a pair (κ(x), c). It is complete when every true (x, z) has an accepted c. It is sound when acceptance at x forces φ at every later x′ and every z.

Put the two together and φ(x, z) holds exactly when some c is accepted at κ(x).

**Why does that sentence carry three demands?** It says that φ equals an expression with three properties, and each property comes from a different part of the sentence.

1. The right side does not mention z. So φ is a union of fibres of π. This is D.

2. The right side is "there is c such that a check passes". This is C.

3. Soundness speaks of later records. So φ is closed under growth. This is M.

**Why are three enough?** Take a certificate that names a record y, a context ζ and a witness t. Accept when the check passes at (y, ζ, t) and κ(y) equals the commitment. The witness gives φ(y, ζ). D moves it to every context. M and cohesion carry it from y to x and on to every later record. No fourth fact is used (`verifiable_iff`, `certifiable_iff_split`).

**Why is closure needed?** The new check combines the old one with projections and an equality test. A verifier class without projections may hold the old check and not the new one. This does happen, even when κ is the identity (`closure_gap`).

Closure belongs to the splitting of certifiability into D and C. The equation "verifiable equals certifiable from the record, and monotone" needs no closure when κ is the identity. The old check already reads the record.

**Why not two?** Each condition can fail alone. Take claims a, b, c that fail D, C and M in turn, and settings that switch on one condition each. If one rectangle covered two of these failures, it would also cover a failure that does not occur. So three rectangles are needed (`cover_lower_bound`).

**Is a lone failure of each kind necessary?** No. It is enough that the three claims fail D, C and M in turn and that no two of them fail each other's condition. This weaker condition is exact (`rank_three_iff`). Example: failure sets {D, C}, {C, M} and {D, M} have rank three, and no claim fails one condition alone.

**Why not four?** Every setting is a set of conditions that are switched on. A claim fails when it misses one of them. The number of rectangles is at most the number of switches. Three switches give at most three.

### When a fourth appears

**Do joint steps on (record, context) add a condition?** Not by themselves. Let a joint step move (x, z) to (x′, z′). Soundness now covers every joint step. On a determined claim, z can be forgotten, so the steps act on X through π. The verdict is the old verdict for the image of the steps under π (`coupled_iff_push`). M changes its meaning. The count stays at three (`eight_settings_rank`).

**Then where does four come from?** From a second switch. Split the steps into those that keep z and those that move z. Monotonicity along a union of relations is the intersection of the two monotonicities (`monoC_split`). If a setting can switch the two parts separately, there are four switches. All sixteen patterns occur, so the rank is four (`sixteen_settings_rank`).

**The general rule.** The rank counts independent switches, not kinds of physical change. Splitting growth into n parts with separate switches gives at most n monotonicity conditions. Whether all are needed depends on the claims that exist.

**What if D fails?** Then forgetting z loses information. Monotonicity along joint steps and monotonicity along their image differ, and neither implies the other (`monoC_push_separate`). The product form still holds, since D is one of its factors.

**Do size limits add a condition?** No. A limit changes which certificates count, so it changes C. Verification within a limit is C within the limit together with M, for every limit (`within_iff`). Cutting certificates at the limit also changes the claim itself. That new claim may lose M when the limit falls (`budget_drop`). This is a failure of M for a different claim, not a fourth condition.

## 2. Why the two repairs are not symmetric

**What are the repairs?** Monotone claims are the sets closed under growth. Any intersection and any union of such sets is again one. So every claim has a least monotone claim above it and a greatest monotone claim below it. When growth is transitive, one quantifier writes each of them.

- Above: "φ held at some earlier record", written ◆φ. The map ◆ is left adjoint to the inclusion of monotone claims.

- Below: "φ holds at every later record", written □φ. The map □ is right adjoint.

**Why does ◆ keep certificates?** It is an existential over an existential. Name the earlier record, a certificate for φ there, and a certificate for the growth step. The size is a sum of three terms. It stays within a budget when the budget covers the past (`once_within`).

**Why does □ lose them?** It is a universal over an existential. Suppose every checker has a code e. Let φ(e, k) say that checker e does not accept the record (e, 0) on certificate k. One evaluation decides φ. Growth raises k. Then □φ at (e, 0) says that checker e never accepts (e, 0). If e certified □φ, it would accept (e, 0) exactly when it never accepts it (`hence_diagonal`).

**Is the asymmetry a fact about order?** No. In the order alone the two adjoints are mirror images. The asymmetry enters with certificates, because "there is c" commutes with "there is an earlier x" and does not commute with "for every later x". When the verifier is unbounded, every determined claim is certifiable and the asymmetry disappears.

**So is it inevitable?** Some claim shows it whenever the futures are unbounded and the checkers can be enumerated and can evaluate each other. For computable checkers both hold. With an unbounded verifier it does not occur. It also need not touch a given claim: a monotone claim is its own repair on both sides.

**Why can a certifiable claim lack a best repair from below?** Every single record's future is certifiable. Any future inside φ can be added to a candidate. A greatest candidate would contain every such future, so it would equal □φ, which is not certifiable (`no_best_below_quiet`).

**What about best approximations without monotonicity?** Here the reason is smaller. Assume a checker may be altered at one record. From above, remove one false point to get a smaller candidate. So a best candidate is φ itself. From below, add one true point. This needs a certificate that fits at that point.

At a record where no certificate fits, nothing can be added. So a best candidate from below exists exactly when φ, cut to the records where some certificate fits, is certifiable (`best_above_iff`, `best_below_iff`). The argument from below is constructive. The one from above gives "not refuted" constructively, and equality by excluded middle.

## 3. The operators, with no other vocabulary

### D is invariance under a quotient

D holds exactly when φ = π⁻¹(S) for some set S of records. In words, φ lies in the image of the pullback π* from subsets of X to subsets of X × Z.

- **Exact:** D is the fixed point condition φ = π⁻¹(π(φ)). If a group acts on Z and is transitive, D is invariance under that group acting on the second factor. A gauge symmetry in this precise sense is a symmetry whose orbits are the fibres of π.

- **It breaks** when the group is not transitive on Z. Invariance then gives a union of orbits, which can be finer than the fibres. It also breaks for approximate invariance. A claim that depends on z only on a rare set of contexts still fails D.

### C is a projection of a decidable set

C holds exactly when φ is the image of a checkable set under the map that forgets the certificate.

- **Exact:** for computable checkers this is the class of recursively enumerable sets. For the finite example used in the sixteen settings, checkable means invariant under an involution, and C is that same invariance.

- **Finite is not bounded.** Each certificate is a finite object. That gives no bound on its size in terms of the record. A bound is a separate datum. It gives a smaller class.

- **It breaks** when the certificate is evidence that raises confidence without settling the claim. Then the set of accepted pairs is not a subset of the true ones, and the equation "true exactly when some certificate passes" fails.

### M is forward invariance

M holds exactly when φ is closed under growth. For transitive growth these are the open sets of the topology whose open sets are the upward closed ones.

- **Exact:** along any run x₀, x₁, x₂ and so on, the truth value of a monotone claim changes at most once, from false to true. If a certificate is found at step n, then the claim holds at every step after n. The first such n is a valid stopping rule. Nothing after it needs to be read.

- **Fixed points:** suppose growth is given by a function f, with x′ = f(x). Then the claim "f(x) = x" is monotone. If equality is checkable, one comparison certifies it for good.

- **It breaks for near fixed points.** The claim "x and f(x) are within ε" is not monotone in general. A later step can move further. It is monotone when f does not expand distances, since then each step is no longer than the one before.

- **It breaks for statistical stopping.** Stopping when an estimate looks stable, or when an error bound holds with probability 1 − δ, accepts some false claims. Soundness as defined here allows none. The equation between verdict and conditions then has no exact form. A version with error terms would need its own theorem, and none is claimed.

- **It breaks without certificates.** A monotone claim that has become true may still give no sign of it. M alone does not supply a stopping rule. C is needed for that.

### What the bridge does not say

The three operators act on one object, the set φ. The bridge is an identity of definitions, not an analogy between fields. It carries theorems only where the hypotheses are met word for word: reflexive growth, a commitment that is cohesive along it, a closed class of checkers, no interaction, and no error. Outside those hypotheses the names D, C and M may still be useful, but the theorem does not apply.
