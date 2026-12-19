# Auction and matching certificates

The formats below give fields after the record kind and name. Bidder, partner
and item indices start at zero.

## Package bids

Both `vcg` and `paybid` start with four rows of eight valuations, the winning
allocation code and its welfare. Bundle mask `s` contains item `k` when bit
`k` is set. Rows must vanish at zero and increase weakly under inclusion.
The three digits of the allocation code in base five, most significant first,
give the owners of items 0, 1 and 2. A digit of zero leaves an item unsold.
Digit `i+1` awards it to bidder `i`. Both verifiers maximize exactly over
all 125 codes, breaking ties in favor of the smallest code.

### VCG

For each bidder in order, a `vcg` record supplies

1. the optimum welfare without this bidder and the truthful pivot payment,
2. 19 pairs of allocation code and deviator's pivot payment.

The first five deviations scale the bidder's entire valuation by
0, 1/2, 7/8, 9/8 and 2. For each target mask from 1 through 7, two more bids
offer half and twice the value of the grand bundle for any superset of the
target, and zero otherwise. The verifier requires 19 distinct false reports
per bidder. This format is intended for profiles with a nondegenerate grid.

Let $H_i$ denote the optimum without $i$. For outcome $a$ the payment is

$$
p_i(a) = H_i - \sum_{j\ne i} v_j(a_j).
$$

Giving up bidder $i$'s items is feasible without $i$, so payments are
nonnegative. Truthful utility is optimum welfare less $H_i$, which is
nonnegative because the bidder can receive nothing. The code checks both
signs and compares truthful utility with utility under all 76 deviations,
using the bidder's **true** value at the changed allocation.

The same identity gives the unrestricted DSIC argument. Holding the other
reports fixed, utility under any bid equals welfare evaluated with the
bidder's true values and the fixed reports, minus the constant $H_i$.
Truth maximizes that expression over all feasible allocations. This reasoning
uses quasilinear utility. The enumerated grid gives finite regression tests.

In `complements`, code 32 awards items 0 and 1 to bidder 0 and item 2 to
bidder 1. Welfare is 41/2 and payments are (61/6, 77/12, 0, 0).

### Pay your bid

A `paybid` record appends the bidder index, eight weakly lower bids, the new
allocation and the gain. Paying the declared bundle value yields zero utility
at truth. The verifier reoptimizes and requires strictly positive utility
from the changed report. In `shading`, bidder 0 scales values by 7/8, keeps
the same package, and gains 47/32.

## Revenue equivalence

A `myerson` row supplies $n,k,c,d,h,R$ for $2\le n\le32$. The model has
one item, no reserve, risk-neutral bidders and independent uniform private
values on $[0,1]$. The certificate compares a first-price strategy
$b(t)=kt$ with truthful second-price bidding. Both have interim win
probability $x(t)=t^{n-1}$ and zero utility at the bottom type.

The verifier checks coefficients of monomial identities, so it needs no
numerical integration or type grid.

- Integrated allocation is $ct^n$ with $nc=1$. Myerson's payment identity
  gives $t x(t)-ct^n=(1-c)t^n$.
- The second-price payment averaged over rivals is
  $\int_0^t s\,d(s^{n-1})=dt^n$ with $nd=n-1$.
- The first-price interim payment is $kt^n$. The coefficients must satisfy
  $k=d=1-c$.
- For true type $t$, bidding as type $r$ yields $tr^{n-1}-kr^n$.
  Its derivative in $r$ equals $hr^{n-2}(t-r)$ because
  $h=n-1=nk$. It is nonnegative below truth and nonpositive above.
  Bidding above $k$ costs more for the same win probability as bidding $k$.
  In second price, accepting precisely rival prices below one's value
  maximizes utility for each rival price. Ties occur with probability zero.
- Integrating each bidder's interim payment gives total expected revenue
  $R=nk/(n+1)$, namely 1/3 and 3/5 in the two examples.

## Deferred acceptance and the Roth obstruction

The `roth` kind uses size 3 and `matching` uses 6 or 8. Each row holds

1. size $n$, then $n$ men's rankings and $n$ women's rankings,
2. matchings $a$ and $b$ mapping men to women,
3. a woman index and her replacement ranking, then a man index and his
   replacement ranking.

Rankings are permutations from favorite to least favorite. All partners
are acceptable. Every stable matching is perfect in these balanced markets.
The checkers replay men-proposing deferred acceptance, test stability by
looking for blocking pairs, and enumerate all $n!$ bijections at the original
profile and at each of two unilateral changes. In total they visit
$3(3!+6!+8!)=123138$ candidate bijections.

Each original profile has exactly two stable outcomes. Deferred acceptance
returns $a$ and each man weakly prefers it to every stable outcome. If a
stable rule selects $a$, the woman's report forces $b$ as the unique stable
outcome. She strictly prefers her new partner, and deferred acceptance also
returns $b$ on her report. If the rule selects $b$, the man's report forces
$a$ and he strictly gains. Both improvements use the true preferences.

For instance, in `stable-3` the outcomes are (1,0,2) and (0,1,2). Woman 0
ranks (0,1,2) and reports (0,2,1) to obtain man 0. In the second branch man 0
ranks (1,0,2) and reports (1,2,0) to obtain woman 1. The two branches rule
out any deterministic stable rule that is strategy-proof for both sides on
the unrestricted strict domain at each tested size.
