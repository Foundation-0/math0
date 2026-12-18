# Independent verification of the finite experiments

`oracle.py` reads `results.json` and recomputes all numerical claims from the mathematical definitions and prescribed parameters. It imports no code or tables from the generator. Any optimal witness is accepted if it satisfies all the checks, regardless of tie breaking.

## Scope

The starts are $A=\{1\},\{1,2\},\{1,2,4\}$ with $N=\max A$. There are 113 unrestricted instances $N<M\le 40$. The 36 remaining records cover three families and four primes $3,5,7,11$ for each start. The oracle counts every pair $(u,c)$ with $u$ a unit and $0\le c<M$, using residues lifted to $1,\ldots,M$. Each tail contains only lifted points strictly above $N$. The affine optima allow deletion of any tail points. Empty tails are allowed. The finite calculations do not quantify over arbitrary $N$, $A$, or $M$.

## Why the checks establish optimality

1. **Unrestricted search.** For a strictly increasing prefix $P$, let $T$ be its pair sums, including doubles. For a candidate $z>\max P$, all $z+x$ with $x\in P$ are distinct, and $2z$ exceeds every other sum. Thus the invalid candidates are exactly $\bigcup_{x\in P}(T-x)$ within the remaining interval. Right shifts of the bit vector of $T$ exclude these candidates. The oracle visits every reachable prefix, records the largest size by last element, and takes running maxima to include all shorter endpoints.
2. **Seeds.** The oracle checks the defining monic polynomials have no roots, sufficient for degrees two and three. It computes each power independently by binary polynomial exponentiation and reduction modulo the defining polynomial. It verifies distinct projective points for the Singer powers and distinct nonzero field elements for Bose powers. For Ruzsa it checks the generator order and solves the two residue conditions directly by the Chinese remainder theorem. For each of the twelve seeds it checks the prescribed size and distinct unordered sums including doubles modulo $M$. Every unit affine image preserves the modular Sidon property and therefore its integer lift is Sidon.
3. **All subsets in parallel.** For each tail of size $r\le 12$, an integer with $2^r$ bit positions represents a collection of subsets. For a conflict requiring a support $I$ of new elements, the oracle constructs the mask whose set bits are exactly the supersets of $I$, by intersecting single-element masks. Equal pair sums involving distinct pairs forbid all those supersets. The two individually Sidon parts leave only collisions between old and mixed sums, within mixed sums, between old and new sums, or between mixed and new sums. The last class alone yields the mask for one-old/three-new conflicts. For that class the ordered count gets weight two for distinct new summands and one for a double. Intersecting each complement of a forbidden mask with layers of decreasing cardinality gives the largest allowed subset. Its complement is a minimum integral hitting set for the corresponding conflicts. Maxima and minima are taken separately over all parameter pairs.
4. **Witnesses.** The checker verifies the initial segment, range, strict increase, size and full integer sum condition. For each affine witness it applies the inverse affine map to every new mark and requires membership in the independently generated seed. The recorded witness size must equal the computed optimum.

## Negative controls and reproduction

Every run first verifies the supplied data, then requires 42 corrupt inputs to fail at their specified checks. The controls cover malformed or ambiguous JSON, missing or extra records and fields, wrong starts, endpoints and sizes, invalid witnesses (including all four possible numbers of old summands from zero through three), suboptimal witnesses, false seed and affine parameters, witnesses outside the lift, and incorrect extrema and counts. Only the intended validation error counts as a rejection. Every numerical operation in the verification uses integers.

Run from the artifact directory.

```sh
python3 -I -B oracle.py
python3 -I -O -B oracle.py
python3 -I -B -W error oracle.py
```

All three invocations produced identical output.

```text
INDEPENDENT_ORACLE=PASS
SMALL_ROWS=113
AFFINE_ROWS=36
AFFINE_PAIRS=82230
NEGATIVE_CONTROLS=42/42
```
