# Binary Legendre pairs

## Frontier and witnesses

Sources checked 2026-12-29 UTC. Kotsireas and Koutschan gave [length 147 in §4.3](https://arxiv.org/pdf/2101.03116#page=18). The positive supports of [LP147.json](LP147.json) use their first pair of orbit lists under {1,67,79}. The [modulo-five study, §6](https://www.ricam.oeaw.ac.at/files/reports/22/rep22-05.pdf#page=11) left ten cases below 200 after 85 and 87.

**Length 195 is also known.** [M. Drake Stapleton, 2026-12-04](https://doi.org/10.5281/zenodo.24803808) supplies the [two bit masks, lines 16–23](https://zenodo.org/records/24803808/files/LP195Hadamard392.lean), file SHA-256 `0cfdb9f94249673e8f785d94b3028e2e5f8d98ec5e8807f208fea94606daf1d5`. In [LP195.json](LP195.json) position j is +1 exactly when bit j is set, starting with the least significant bit. Both sums equal 1 and all 194 nonzero PAF sums equal −2. See also [M. Van Horn, version 3, 2026-12-09](https://doi.org/10.5281/zenodo.25015151), which includes a [census of common multiplier searches](https://zenodo.org/records/25015151/files/census_open_lt200.json). Both archived pairs here are N0.

The nine residual lengths in these sources are **115, 145, 159, 161, 169, 175, 177, 185 and 187**. [Kotsireas, Liu and Winterhof](https://www.aimsciences.org/article/doi/10.3934/amc.2026.101106) identify 115 as the smallest undecided binary length. At 115 compare [Mehat's common multiplier bound, revision e0de308c899b65217b14d7c0deae45ddaca7b197](https://github.com/Bome2017/legendre-pairs-multipliers-115/tree/e0de308c899b65217b14d7c0deae45ddaca7b197) and [Cowan's conditioned margin exclusions](https://doi.org/10.5281/zenodo.22141901). The restrictions below include **one-row** results. No prior-art or unrestricted nonexistence claim is made.

## Notation

Choose signs so each row sums to 1. For length n let k = (n−1)/2. Each negative support has size k. For d dividing n, put m = n/d, and let X,Y count the two negative supports by residue modulo d. In the integral cyclic group ring, use I for the identity, J for the sum of the group and * for inversion. Multiplication is cyclic convolution. Expanding the binary correlations and summing by residue gives

    XX* + YY* = (k+1) I + m(k−1) J.                         (1)

Both coordinate sums are k and both alphabets are 0 through m. Thus the sign compressions mJ−2X and mJ−2Y have aggregate correlation (2n+2)I−2mJ. This enforces power sum 2n+2 at each nonprincipal frequency. The off-origin target scales with m.

Write σ_g for multiplying indices by a unit g. If σ_g X equals a translate of X, translating X to make its first moment zero forces exact invariance. Indeed the sum k is invertible modulo d, and shifting by t adds kt to the moment. We may center the rows independently, preserving (1).

## OBSTRUCTION for one row at length 115

**Neither row admits a multiplier of order 11, even up to translation.** Such a multiplier generates the same group as g = 6, trivial modulo 5 and of order 11 modulo 23. In particular a multiplier of order divisible by 11 is impossible on either row.

Here is the transfer argument used by [proof.py](proof.py). Let B be an integer vector on a cyclic group of order d, C = BB* invariant under σ = σ_g, and CL = DI for integral L and positive D. Suppose for each prime p dividing D, g is a power of p modulo d. Then σB is a translate of B.

To see this, put E = B*L, so BE = DI. For p dividing D to exponent e, let t be the smallest p-adic valuation of σʲ(B)E over all j, taking a vector's valuation to be the minimum over its coordinates. If t < e, choose a minimizing j and put F = σʲ(B)E / pᵗ. Then

    p^(2t) F σ^(−j)(F) = D σʲ(B) σ^(−j)(E).

The last product of vectors has valuation at least t by applying σʲ and the definition of t. Hence F σ^(−j)(F) vanishes modulo p. Since σ^(−j) is a Frobenius power there, some positive power of F vanishes. The ring modulo p is reduced because p is coprime to d and the polynomial x^d−1 is square-free. This contradicts the choice of t. Consequently W = σ(B)E/D is integral. Over the rationals W = σ(B)/B, so WW* = I by invariance, and its coordinate sum equals 1. Thus W consists of one +1 and zeros, proving the assertion.

Take X to be the proposed invariant support at full length 115. In each residue class modulo 5 its choices are a singleton and two 11-cycles. Hence each count t belongs to {0,1,11,12,22,23}. Equation (1) at d = 5 and Cauchy-Schwarz give

    t² + (57−t)²/4 + 57²/5 ≤ 1346.

Only 11 and 12 remain. Each class uses exactly one of the two nonzero square classes modulo 23. Two classes also use the singleton. An affine change modulo 5 makes their indices 0 and 1, and a nonsquare decimation modulo 23 lets at most two classes choose the squares. If none choose them, the length-23 norm is 279, exceeding 338−57²/23. This leaves exactly 5 + 10 cases.

In each case put C = 58I+56J−XX* at full length. The function `order_eleven` builds C and solves CL = DI on the 15 multiplier orbits. It then checks all 115 product coefficients and the prime-power hypotheses of the transfer argument by exact integer operations. This forces the other support to be invariant up to translation. Both length-5 quotients now have three 11s and two 12s. Their combined norm 1302 contradicts 1346.

## Other one-row obstructions

* **145, order 7.** Such a multiplier fixes the coordinate modulo 5. In each fiber of size 29 it has a singleton and four 7-cycles. Among counts 0 or 1 modulo 7, total 72, and squared norm at most 2132−72²/5, the only multiset is {14,14,14,15,15}. Its lag-one correlation is 1036 or 1037. The partner needs norm 1094 and lag-one value 1023 or 1022. The function `order_seven` enumerates all 720 ordered partners of the required sum and norm. None works.
* **169 and 175.** For (n,p) = (169,13) and (175,5), a multiplier generated by 1+n/p forces monochromatic fibers of size p over every residue prime to p modulo n/p. Even one row then exceeds the joint sign norm bound after adding the other row's trivial minimum n/p. This is the elementary prime-square restriction.
* **Constant nonzero-lag PAF.** At each (n,d) in the table, neither individual length-d compression can have a constant PAF off zero. By (1), if one does, then both do. Write the two products as aI+bJ and a′I+b′J. Their nonprincipal powers a,a′ are nonnegative, sum to k+1 and are congruent to k² modulo d. The table lists all unordered alternatives.

| n | d | Possible powers before exclusion |
|---:|---:|:---|
|145|29|(22,51)|
|159|53|(40,40)|
|161|23|(6,75), (29,52)|
|177|59|(15,74)|
|185|37|(28,65)|
|187|17|(13,81), (30,64), (47,47)|

Except at 161, one power in each pair has a prime factor p of valuation 1 with pʲ ≡ −1 modulo d. Reduce the associated row modulo p and modulo J. Inversion becomes a Frobenius power, so the row vanishes in this reduced quotient by its product equation. Its integral coordinates therefore agree modulo p. Its product is a multiple of p² modulo J, contradicting the valuation. Here quotient by J over the integers is torsion-free since J has all coefficients 1.

At 161 and also at 115, consider d = 23. For C = aI+bJ one can use L = k²I−bJ and D = ak². For each possible a the transfer argument applies with g = 2. Each centered quotient therefore has counts z at zero and u,v on the two 11-cycles. The conditions z+11(u+v) = k and 23(z²+11u²+11v²) = k²+22a leave only a = 6 or 52. No two sum to 81 at 161.

At 115 they must be paired together, with (z,u,v) equal to (2,2,3) and (2,1,4) up to swapping u and v. This excludes the **additional common multiplier 24** in this constant-PAF class. Indeed 24 acts as inversion modulo 5 and identity modulo 23. Each length-23 count has the parity of the indicator at first coordinate zero in its fiber. There are eleven odd counts per row, so both length-5 compressions have the form (11,t,23−t,23−t,t). No two such norms sum to 1346.

## OBSTRUCTION for symmetric quotients

Both count quotients cannot be symmetric, even after separate translations, for the following (n,d).

* **(145,29) and (177,59).** Let p = k+1, a prime equal to 1 modulo 4. Write Z = X+iY with * now also conjugating coefficients, and b = m(k−1). Symmetry gives ZZ* = pI+bJ. With σ = σ_p, the vector W = (σ(Z)Z*−bJ)/p is Gaussian integral. Indeed σ(Z) ≡ Zᵖ modulo p, and multiplication of J by Z^(p−1) gives J modulo p since the sum k(1+i) has (p−1)st power 1 modulo p. Direct expansion gives WZ = σ(Z), WW* = I and sum W = 1. Symmetry forces the unique nonzero coefficient of W to be at zero. Thus X,Y are fixed by σ. Since p generates all units modulo d, their off-origin counts are constant, incompatible even with row sum k and the bounds.
* **(185,37).** In (1) the coefficient k+1 is 93. Reduce modulo 3 and J. Every symmetric f satisfies f^(3^9) = f since 3^9 ≡ −1 modulo 37. The symmetric equation X²+Y² = 0 forces X=Y=0 in this quotient. In fact (3^9−1)/2 is odd, so X = −XY^(3^9−1), giving XY = −XY, then X=Y=0. Both count vectors are constant modulo 3. This would make 93 divisible by 9 by the same quotient argument as above.
* **(169,169).** Squaring modulo 2 doubles indices. Equation (1) gives X+Y = J−I modulo 2, hence exactly since both binary supports omit the origin by symmetry and even size. Substitution yields X²+X = 42(I+J). Therefore X is a union of doubling orbits. The orbit lengths away from zero are 12 and 156, incompatible with size 84.
* **(175,25) and (175,35).** In (1), k = 87. Modulo 2, symmetry forces X ≡ Y. Their squares agree modulo 4, so each off-origin entry has parity 43m, which is odd. Both origin counts are odd by their sums. Put X = J+2U and Y = J+2V, with sums of U,V equal to s = (87−d)/2. Then U²+V² = 22I+bJ where b = (86m−2d−8s)/4 equals 76 or 38. Repeating the parity calculation forces U,V to have parity b/2 off zero and s at zero. The function `symmetric` enumerates achievable sums and squared norms under those residues. No two vectors meet (1).

## OBSTRUCTION for an order-five action on the quotient at 175

Suppose both length-25 quotients are invariant up to shifts under multiplication by 6. Center them separately. The subgroup {1,6,11,16,21} acts transitively within each nonzero residue class modulo 5. Hence each length-5 count vector has four entries divisible by 5. At d = 5 the target product is 88I+3010J. Enumerating the four multiples between 0 and 35, fixing the last count by the row sum 87, and applying the partner norm lower bound 87²/5 leaves 14 ordered vectors. No two products add to the target. The check in `order_five_quotient` excludes even the weaker condition that each length-5 projection has four counts divisible by 5.

## Search and replay

The C++17 search uses negative-support counts. It joins exact integer quotient PAF vectors, then uses subset sums of orbit sizes within each projected orbit to lift a pair. A tabu move exchanges full orbits of equal projection. For a change δ to a support f the update is δf*+fδ*+δδ*. Only one lag per orbit under the multiplier and inversion is scored. The score is the sum of squared differences between the total support intersections and k−1 at those representatives. Zero is necessary and sufficient. Scores from different orbit sets have different numbers of terms.

In [jobs.txt](jobs.txt) the columns are n, d, full multiplier g, quotient multiplier q, seed cap, starts and steps. The quotient recursion also caps visits at 120 million nodes and three million leaves. [search.txt](search.txt) repeats the first four columns, then reports visited candidate leaves, joins retained, successful starts, scored proposals including repeats, best score and the two lifted words. Each join keeps one partner per PAF key. Empty means no walk started. The independent check recomputes all saved quotient products, multiplier actions, row sums and full scores. These candidates are search records, with no existence claim.

The 16 lifted jobs used 232,501,244 scored proposals across the nine residual lengths. No score reached zero. An auxiliary unrestricted quotient search in [quotient_walk.cpp](quotient_walk.cpp) transferred one count between bins of one row while preserving its sum. The sum of squared correlation errors over lags 0 through ⌊d/2⌋ reached 2, 4 and 8 at (161,23), (175,25) and (175,35), respectively. These three misses have no exclusion force.

Run from this directory. The proof replay needs only the standard library.

```sh
python3 -I -B proof.py
g++ -std=c++17 -O3 -march=native search.cpp -o solve
./solve < jobs.txt > replay.txt
cmp replay.txt search.txt
g++ -std=c++17 -O3 -march=native quotient_walk.cpp -o marginal
./marginal < marginal_jobs.txt > marginal_replay.txt
cmp marginal_replay.txt marginal.txt
```
