# Exact structural models

## Binary mechanisms

An `SCM` record contains a case name, a node count, one parent mask per
node, all local tables, the full joint law and the case-specific quantities
below. Every node has a smaller index than each of its children. The order
itself witnesses acyclicity. Parent masks use bit zero for the first node.
A row gives the probability of one for a single assignment of its parents.
Pack the bits of the parents in increasing node order, least significant
first. The joint table uses the same convention for all nodes. For example,
cell five has nodes zero and two set to one and all others zero.

Every local probability is strictly between zero and one in this family.
A table defines a structural equation by giving its node an independent
uniform integer on a common denominator for its rows. Output one when the
draw lies below the row's scaled numerator. The joint mass is the product
of the selected probabilities or their complements. A hard intervention
replaces its factors by indicators of the specified values. Python evaluates
the product separately for each assignment. C splits the current mass at
each successive node. Both check normalization, every observational cell
and positive conditioning mass.

In the formulas, `p` denotes the observational law and a subscript denotes
a hard intervention. A risk for binary Y determines the entire distribution
by complementation. All binary loops in the record layout put zero first.

## Graphical independence and dependence

| Case | Node order | Graph |
| --- | --- | --- |
| `chain` | X M Y | X → M → Y |
| `fork` | U X Y | X ← U → Y |
| `collider` | X Y C | X → C ← Y |
| `descendant` | X Y C D | X → C ← Y, C → D |

Each suffix has three values of
`p(X=1,Y=1 | e) - p(X=1 | e) p(Y=1 | e)`. Use empty evidence first, then
the middle node at zero and one. In the last row the evidence is D.
The verifiers test all four cells when independence is claimed. They
also check strict dependence for the unconditioned chain and fork and
for each collider example at evidence one. An active path makes dependence
possible. Its presence alone would not establish a nonzero difference.

## Adjustment

**Simpson.** In order Z X Y the arrows are Z → X, Z → Y and X → Y.
Removing arrows out of X leaves a fork blocked by Z. Here Z is fair,
`p(X=1 | Z)` is `(9/10, 1/10)`, and the outcome rows are
`(1/10, 7/10, 3/10, 9/10)`. Treatment is concentrated in the lower-risk
stratum. The suffix gives the crude risk difference, both stratum
differences and then the standardized and simulated risks for each x.
Standardization uses the original weights `p(z)`. Its difference is
also checked against the weighted sum of stratum differences.

**M-bias.** In order A B X M Y, the two independent roots A and B stand for
the latent causes U₁ and U₂. The arrows are A → X, A → M, B → M, B → Y
and X → Y. In the graph with outgoing X arrows removed, the only path
`X ← A → M ← B → Y` is blocked until M is observed. The suffix has the
observed risk, the M-standardized risk and the simulated risk for each x.
Although M precedes the outcome and is outside the descendants of X,
conditioning on it changes the estimate at one by `-24/1505`.

## Front-door derivation

The smoking, tar and cancer example has order U X M Y. Its hidden root U
points to X and Y. The remaining edges are X → M → Y. Removing M
destroys every directed route from X to Y. The back-door test succeeds
for X to M with no adjustment and for M to Y with adjustment for X.
The six [graph surgery checks](graphs.md#graph-surgery) give the
premises below, including the intersections of cuts.

1. Expand `p_x(y)` over M. Rule 2 in the graph with outgoing X arrows
   removed gives `p_x(m) = p(m | x)`. Rule 1 under the X intervention
   permits inserting or removing the redundant observation X=x given m.
2. Exchange the observed m for an action by Rule 2, then remove the X
   action by Rule 3. Thus `p_x(y | m) = p_{x,m}(y) = p_m(y)`.
3. Expand the last term over the natural distribution of X. Rule 3 gives
   `p_m(x') = p(x')` and Rule 2 gives `p_m(y | x') = p(y | m,x')`.

Combining the steps gives

```text
p_x(y) = sum_m p(m | x) sum_x' p(y | m,x') p(x').
```

The suffix stores the two inner risks and then the observed risk, outer
sum and simulated risk for each x. The verifiers compare the intermediate
equalities for every m and x. All terms of the formula marginalize U.
The observed risk differs from the causal risk by `1/5` in absolute value
at both x values.

## Napkin identification

In order A B W Z X Y the directed chain is W → Z → X → Y. Independent
hidden parents A of W and X and B of W and Y realize the two bidirected
edges. For either fixed z, W blocks the back-door paths from Z to the
joint outcome (X,Y). Standardize before taking the conditional ratio.

```text
N(x,z) = sum_w p(w) p(x,Y=1 | z,w) = p_z(x,Y=1)
D(x,z) = sum_w p(w) p(x     | z,w) = p_z(x)
N(x,z) / D(x,z) = p_z(Y=1 | x) = p_{z,x}(Y=1) = p_x(Y=1).
```

The penultimate equality exchanges X by Rule 2 after cutting arrows into
Z. The last deletes Z by Rule 3 after cutting arrows into X. Each x block
contains the observed and intervened risks followed by the numerator and
denominator at each z. The verifier compares both parts separately with
the Z intervention and checks both ratios. Neither latent variable enters
the identifying functional.

## Twin SCMs and sharp bounds

```text
TWIN name b[4] qFirst[8] risk0 risk1 ACE qSecond[8] risk0 risk1 ACE L U
```

The latent draw U has mass `q[4*x + 2*y0 + y1]`. Its first bit in this
tuple sets natural treatment X. The equation for Y selects `y0` or `y1`
using the actual treatment. An intervention changes that selection and
leaves the distribution of U unchanged. Each model has the bow graph
U → X, U → Y, X → Y.

Both laws must reproduce exactly the same canonical four tokens
`b[2*x+y]`. Here these are `3/10 1/10 1/10 1/2`. Each model's risks
and average causal effect are computed from all eight latent masses.
The `bow` pair gives opposite signs for the effect while agreeing on every
observational cell. A function of those four cells cannot identify the effect.

Consistency fixes Y(x) in the stratum X=x. The other stratum can contribute
anywhere from zero to its entire probability. Consequently

```text
b[2*x+1] <= P(Y(x)=1) <= 1 - b[2*x].
```

For `manski0` and `manski1`, fill the missing outcomes with zeros in one
law and ones in the other. For `bow`, use opposite fills for the two arms,
attaining the lower and upper differences simultaneously across strata.
The final two tokens must equal the analytic limits and the attained
endpoints. Mixing the laws preserves the observations and fills the interval
at every rational mixing weight.
