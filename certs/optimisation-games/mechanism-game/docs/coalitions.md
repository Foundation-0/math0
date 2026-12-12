# Cooperative games and social choice

## Transferable utility

The `tu` fields after the name are

```
n  worth[2^n]  phi[n]  status  convex  mode  proof
```

Players are numbered from zero. Bit i of a coalition mask represents player i.
The worth table runs from mask zero (worth zero) to the grand coalition N,
with 3 ≤ n ≤ 5. In mode 0 the proof is an allocation of length n. In mode 1
it is a count, that many pairs of increasing proper nonempty masks and
positive weights, then the claimed weighted worth.

Both verifiers check efficiency and the Shapley marginal identity. Python
walks all n! arrival orders. C counts each predecessor set S with multiplicity
|S|! (n − 1 − |S|)!. They also check that interchangeable players get equal
payoffs and constant marginal contributors get their singleton worth.
If `convex` is one, Python checks supermodularity on all pairs of coalitions
and C checks that adding one more player can never decrease another player's
marginal contribution. Chaining the latter inequalities gives supermodularity.

For each nonempty proper coalition S, its slack at x is the sum of member
payoffs minus v(S). The status of phi is 0, 1 or 2 according as its minimum
slack is negative, zero or positive. The proof in mode 0 must have zero
grand-coalition slack and no negative slack anywhere.

In mode 1 each player must have total weight one across coalitions that
contain them. Both implementations compute these totals in O(2^n) rational
operations by summing the entries with one chosen bit set, then folding
together entries that differ in that bit. The table halves at each step.
For a core allocation, multiplying the coalition inequalities by the weights
and summing would give v(N) at least the weighted worth. A strict excess
therefore proves emptiness.

| Record | Worth and result |
| --- | --- |
| `airport` | Negative of the maximum runway cost required, with costs 1, 3, 6, 10. Negation puts costs in the payoff convention. The supermodular game's Shapley allocation satisfies all proper constraints strictly. |
| `glove` | Two left and two right gloves. Each matched pair is worth one. All four players get 1/2 in the relative interior of the core. |
| `glove-bonus` | The same game with one extra unit for N alone. All four get 3/4 and every proper constraint is strict. |
| `glove-asymmetric` | Two left and one right glove. The Shapley vector (1/6, 1/6, 2/3) pays each cross pair only 5/6. The allocation (0, 0, 1) is in the core. |
| `dummy` | Add 3/2 for player 0, six for containing {1,2} and three for containing {1,2,3}. Player 4 is null. |
| `majority` | Two of three win. The three pairs carry weight 1/2 each, giving 3/2 > 1. |
| `apex` | Player 0 with any other player wins, as do the three others together. Weight 1/3 on each apex pair and 2/3 on the triple gives 5/3 > 1. |
| `weighted-voting` | Quota five with weights (3,2,2,1,1). Each four-player coalition wins. Weight 1/4 on each gives 5/4 > 1. |

In the ordinary balanced glove game every cross pair and its complement
have total worth two. Efficiency forces both inequalities to bind in every
core allocation, so strict slack for every proper coalition is impossible.
At the equal split every other proper constraint is strict. This proves
relative interior and explains the separate grand-coalition bonus example.

## Three alternatives

A ranking lists the alternatives best first, with A, B, C encoded by 0, 1, 2.

* `condorcet` takes three rankings and the three positive majority margins
  for AB, BC, CA. The orders ABC, BCA, CAB give margins 1, 1, 1.
* `iia` takes two distinct alternatives and two blocks of three rankings.
  Each block contains two voters and their Borda order under scores 2, 1, 0.
  Both social orders must have strict score gaps. The ballots (ACB, BAC)
  give ABC while (ABC, BCA) give BAC. Every voter keeps the same A versus B
  judgment and society reverses it. This violates independence of irrelevant
  alternatives (IIA) and rules out either voter as dictator. Any fixed tie
  breaker extends Borda to all profiles without changing these outcomes.

### Finite Arrow certificate

Assume unrestricted strict individual orders and a strict social order.
By IIA, the result on each oriented edge AB, BC, CA is a Boolean function
of the voters preferring the first alternative, with bit i for voter i.
Unanimity fixes zero
at the empty mask and one at the full mask. Let b = 2^(2^n − 2). A function
code in [0,b) stores the result on each interior mask m in bit m − 1.
The rule code combines the three function codes as AB × b² + BC × b + CA.
This counts pair-specific functions without imposing neutrality or anonymity.

Profiles run lexicographically through the Cartesian power of
(ABC, ACB, BAC, BCA, CAB, CBA). The first profile has index one. A tournament
on three alternatives is intransitive exactly when all three edge results
agree. Each candidate gets the index of its first such cycle, or zero when
it survives. Python evaluates all profiles as bits in integers. C searches
profiles in order and compares surviving rules with every voter's comparisons.

The `arrow` fields start with n, followed by the table below and the n surviving
codes in increasing order. Both verifiers recompute all entries and prove
that the survivors are exactly the dictatorships.

| n | Profiles | Candidates | Table | Surviving codes |
| --- | --- | --- | --- | --- |
| 2 | 36 | 64 | 64 first-cycle indices in rule order | 21, 42 |
| 3 | 216 | 262144 | Histogram of first-cycle indices from 0 through 216 | 87381, 158118, 233016 |

The result extends to complete transitive social orders allowing ties.
Resolve all ties by any fixed strict order. The refinement preserves IIA
and unanimity, hence is a dictatorship by the finite check. Two tie breakers
related by an adjacent swap can differ on only one pair. If they selected
different dictators, unrestricted profiles would let those voters disagree
on an unaffected pair, which is impossible. Adjacent swaps connect all tie
breakers, so every refinement has the same dictator. A social tie would
allow two refinements to disagree. Thus no tie occurs.
