# Which weighted perimeters grow when disks are pushed apart?

Push disks apart and the area they cover cannot shrink (Bezdek and Connelly, 2002). Their perimeter can. This
study determines exactly which weighted perimeters are safe.

**Result.** Give ball `i` of radius `r_i` the weight `w_i`. For three or more balls in any dimension
`d >= 2`, the weighted surface measure of the union never decreases under smooth expansions of the centres if
and only if `w_i = c/r_i` with a single constant `c >= 0`. For three balls the same weights, and no others, work for the
intersection.

- Ordinary surface measure is therefore monotone for three balls exactly when they are congruent. Every other
  triple of radii fails, however close the radii are.
- Three is the smallest number: two balls of any radii never fail.
- An explicit failure: disks of radii 2, 5, 5 move from centres (0,0), (4,0), (-4,1) to (0,0), (5,0), (-2,4). No
  distance decreases, yet the perimeter of the union falls from 50.17 to 49.40.

Statement and full proof: [THEOREM.md](THEOREM.md).

## Credit and novelty

That `1/r` weights suffice is a theorem of Bezdek and Connelly. That ordinary perimeter can fail for
intersections of unequal disks is known from Bezdek, Connelly and Csikós (2006), with three disks. The contribution here
is the converse: no other weights work, for any prescribed radii and in every dimension. It comes from an exact formula for the
derivative near three spheres with a common radical centre.

We found no earlier statement of the converse, so it is **provisionally** new. The search was limited:
arXiv was not reachable while this was written, so the papers above were consulted through the source ledger in
[#516](https://github.com/Foundation-0/math0/pull/516) and through web-search summaries, not in full. Someone who
has them at hand should check the attribution, in particular Theorem 3 of Bezdek-Connelly and the
counterexample section of the 2006 paper.

The proof is written by an AI system and has not been refereed or formalised.

## Relation to other work here

[#516](https://github.com/Foundation-0/math0/pull/516) and
[the Kneser-Poulsen section of #553](../huang_rao_and_kneser_poulsen_repairs/MANUSCRIPT.md) concern *volume* and
conditions for its monotonicity. This study concerns *boundary measure*. It says nothing new about the
Kneser-Poulsen conjecture itself.

## Not claimed

- Nothing about non-smooth expansions of more than `d+1` balls. Union perimeter can fail there even for
  congruent disks (Habicht and Kneser).
- Nothing about Alexander's conjecture on intersections of congruent disks. Corollary 2 only shows that its congruence
  hypothesis cannot be dropped for any triple of radii.
- No converse for intersections of four or more balls with prescribed radii.

## Checks

Python 3.10 or later, standard library only. Run from this directory.

```sh
python3 -I -B verify.py
python3 -I -B independent_check.py
```

`verify.py` takes under a second and uses only rational numbers and outward-rounded rational intervals. It certifies both
integer witnesses, with the `1/r` weights and a congruent triple as controls that must go the other way. It
also rechecks the first-order identities of Section 3 on 2,000 random rational configurations, and the sign
selection of Section 4 on a finite grid. These are spot checks of the algebra; the proof is in the text.

`independent_check.py` takes about ten seconds and shares no code with the first program. It measures exposed arcs (and,
for `d = 3`, exposed spherical area) directly in floating point and compares finite differences with formula (1). In
20,000 random planar expansions near the critical configurations it finds 4,752 violations for weight 1 and none for `1/r`.
