# The ordinary inverse limit, with endpoint controls

**Scope.** The public source search is documented in [the excavation report](../FULL_EXCAVATION_REPORT.md). No manuscript text matching the December 26 preview surfaced. This audits an explicit reconstruction of the claims, including two possible ways of defining addition. It cannot certify an unseen list of lemmas, the authors' exact formulas or the reported formal verification. The project's earlier `portal_mira_laver/WHY_PEEL_830.md` suggested the sorted-block argument and `opus56_laver_second_order/LAVER_SECOND_ORDER_RECONSTRUCTION.md` supplied a separate interval route and the bounded multiplication idea. Both are credited here. The executable checks were written afresh.

## Language and coordinates

Use ordinary representatives 1 through 2^m, with the last representing zero. In the explanation put p=−a mod 2^m and denote the transported operation by ⋆. These are external coordinates only. Use the same convention on coherent threads. The identity for left translation is 0, and the generator column is −1, so p⋆(−1)=p−1. The implementation builds ordinary rows in descending order using a*(b+1)=(a*b)*(a+1), then negates inputs and outputs. The second builder starts with the reflected identity row, increases p and walks columns downward by p⋆(q−1)=(p⋆q)⋆(p−1).

For all-width inputs see [Biane, *Laver tables and combinatorics*, §§3, 5, 6, 7 and 9](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf). These include projections, stable increasing periods in reflected coordinates, the two-bit period formula, Drápal's shift criterion (Prop. 7.1) and the maximal-word criterion (Cor. 9.3). These published facts are imports for the infinite proof. The finite programs test them independently.

Write C(p,q,r) for ∀x p⋆(q⋆x)=r⋆x. The generator forces r=p⋆(q−1)+1. The composite and the proposed translation are endomorphisms agreeing on a generator in each finite quotient, so agree everywhere. Their coordinates commute with reduction. Thus C defines a function even at the limit. Write p∘q for its output. Associativity follows by faithfulness of the left translations.

The following are first-order abbreviations. Every auxiliary object is quantified in the original structure. There are no named constants.

* Id(e) iff ∀x e⋆x=x. Cut(p) iff p∘p=p. Num(p) iff Cut(p) and ¬Id(p). On cuts let p≤q iff p∘q=p. Use strict order and immediate successor on cuts. Zero is the least number. One is its successor restricted to numbers.
* The set sort is the ambient universe. On numbers, i∈s iff the successor cut j of i satisfies j⋆s≠i⋆s. Equality on both sorts is real equality. A sort tag distinguishes the two uses.
* Full(u) says every number belongs to u. Subset, disjointness and union are expressed by quantifying over numbers with this membership. Thus Full defines the generator without naming it.

The cut of index i is 2^i in reflected coordinates. The identity caps the order and is the cut m at finite width. Indeed 2^i⋆x=x mod 2^i by reduction and the row bound. Conversely project a multibit p just beyond its first two set bits i<j. Its period there is 2^(i+1). Idempotence at the generator would give p⋆(p−1)=p⋆(−1), forcing the period to divide p, impossible. Composition of cuts is minimum, and successive truncations read exactly the digit at i. This gives numbers 0 through m−1 in A_m and all natural numbers in the limit.

## Direct partition definition of addition

Define Max(w) by existence of u,p with Full(u), p⋆u=w and every subset of w in the image of p⋆(−). For the same p define Rank(w,i) by i being the least cut with p∘i=p. Only finite masks are needed in the limit. There p=w+1 as a positive integer and its period is stable. At finite width the all-ones mask corresponds to p=0 with period 2^m. Injectivity on one period gives period 2^i for rank i. All outputs are submasks of w. For a missing digit j of w, reduction of p at j+1 lies in [1,2^j], and the row bound excludes bit j. Thus for maximal masks rank counts set bits.

Add(i,j,k) requires that the numbers below k are partitioned by two disjoint maximal masks of ranks i,j. Use number guards for arithmetic, and optionally allow the top cut as a finite endpoint in this partition test. Soundness is cardinality. To prove existence for i+j=k, start from the high end with a singleton of each nonempty color. For each positive count r, express r−1 as distinct powers of two and append all colors' remaining blocks in increasing size, breaking ties arbitrarily. For each color, ignore leading zeros. After its first singleton each successive block has strictly increasing dyadic length d and its following gap has length divisible by d, including the last gap. This is exactly the sufficient form in Biane Cor. 9.3. Zero counts give the empty mask. This also proves the same statement for any finite number of colors by the identical construction. Only two are needed for the formula.

## Independent addition and multiplication checks

An interval [c,d) is maximal for c=0 and otherwise exactly for d−c≤2·lowbit(c). This also follows from the word criterion by splitting d−c−1 into distinct powers whose largest must divide c (length one is automatic). Equivalently, the row with maximal output this interval enumerates scaled consecutive integers. It factors through reduction to width d−c and multiplication by 2^c. The converse follows by agreement at the generator if that scaling is a homomorphism. The shift check tests all ordered pairs for every c,s≥1 with c+s≤10.

For c>0 take the largest admissible d over cuts, then require d to be a number. In the limit the top cannot be admissible by projecting to arbitrarily long intervals. The resulting edges c→c+2·lowbit(c) list the positive integers of each valuation in order. Their positive sources without predecessors are powers of two. Reachability from u means membership in every edge-closed set containing u. The orbit itself separates all other points. This defines lowbit. Among multiples of u up to x, the last one has lowbit u exactly when x has bit u. Multiples include zero. Quantify a set of incoming carries at power positions. Require no initial carry, parity for the output digit, and that majority of the inputs and incoming carry agrees with a carry at the next power. At the final power absence of a successor forces no overflow. This defines the exact bounded sum even when m is not a power of two.

Divisibility x|z means membership in every set containing zero and closed under addition by x. The multiples witness the converse. For 0<x<y find the least z>0 divisible by y such that z=w+x with (y−1)|w. Writing z=ky gives k≡x mod y−1. The least positive possibility is x, including x=y−1. Every intermediate lies at most at the output. Swap unequal arguments as needed, handle zero and 1² separately and compute x²=(x−1)x+x for x>1. Thus products outside the number domain have no output. The lcm/polarization shortcut can overflow even when the product fits.

## Exact census

| m | size | period of ordinary 1 | doubled upper lifts | maximal masks | ordered partition witnesses | triples per table law |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 1 | 0 | 2 | 3 | 8 |
| 2 | 4 | 2 | 1 | 4 | 7 | 64 |
| 3 | 8 | 4 | 3 | 8 | 15 | 512 |
| 4 | 16 | 4 | 5 | 14 | 27 | 4096 |
| 5 | 32 | 8 | 11 | 24 | 43 | 32768 |
| 6 | 64 | 8 | 15 | 38 | 67 | 262144 |
| 7 | 128 | 8 | 22 | 58 | 95 | 2097152 |
| 8 | 256 | 8 | 28 | 84 | 131 | 16777216 |
| 9 | 512 | 16 | 47 | 120 | 163 | 134217728 |
| 10 | 1024 | 16 | 57 | 166 | 211 | 1073741824 |

Each vector comparison visits every third argument, including repeated periods. There are 1,227,133,512 triples **each** for left distributivity and the composition action, 1,398,096 adjacent projection pairs each for ⋆ and ∘, and 466,020 shift pairs across 45 shifts. Positive stable lower rows repeat. For each upper lift p+h the projected period either stays fixed, with a single threshold separating unraised and raised values, or doubles with one entire unraised copy and one raised copy. The histogram in [normal.jsonl](normal.jsonl) uses same@t for t initially unraised values. Shift failures count actual disagreeing products beyond the predicted threshold, never test exceptions.

All 2,046 masks were probed, 518 maximal. All 1,398,100 ordered mask pairs were screened, giving 762 witnesses and the correct answer on 4,355 cut triples including top cuts. The two sum graphs agree on all 3,025 number triples with 220 true entries. The product graph has 200 true entries on those same triples. These are different sorts and counts.

[Controls](controls.txt) compare every entry with the backward construction and reject 697,004 incoherent adjacent prefix pairs. A successor restricted to Num loses 1,023 high-bit memberships. At m=1 there is no number one. Omitting the output guard admits 25 top endpoints for positive starting cuts. Using p in place of p−1 in the popcount test changes 578 answers. The first missing submask occurs at m=4, w=13, submask 5. So maximality is substantive. The first row stalls at A₄, with E[4]=3, E[8]=5, E[16]=9 in the catalogue convention.

## What the inverse limit adds

All coherent bit strings give elements uniquely. Thus the quantifier over ambient elements ranges over the full powerset. Conversely a uniform finite table algorithm in arithmetic checks every output prefix, giving the reverse effective truth translation. An elementary self-embedding fixes each definable finite index and hence each mask. This is elementary rigidity. None of these deductions requires unbounded first-row periods.

Finite-support reflected masks form a countable dense subalgebra. Their prefixes are surjective and stable rows give closure. Full(u) fails there since the number cuts and probes are still present but no infinite all-ones mask exists. More generally every countable subalgebra lacks the external full powerset. A universal **first-order** separation claim would fail. Downward Löwenheim–Skolem applied with a countable dense seed gives a countable dense elementary substructure. The finite tests verify prefix extension and closure at the tested depths. The cardinal and elementary conclusions use arguments, not finite extrapolation.
