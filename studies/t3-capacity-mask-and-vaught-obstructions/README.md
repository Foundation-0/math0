# How many old tips does a triangle test need?

Ten slots suffice for a six-position test. Select five of them for each row and the test becomes impossible. Select just two for the first row, keep five for the second and leave three blank, and the test at position zero becomes possible again.

I wanted to know how much of a request one could rule out before even seeing the graph. In the [Ackerman–Freer–Knight construction](https://github.com/cameronfreer/vc-simpler/tree/b5ffa7c7427a4cfd79a63b049972025a714e5cb6) the same tip can appear several times in a list. This looks like a complication until one asks the converse question. How many different requests do we actually need to write down?

The capacity and minimum lengths below have elementary proofs for arbitrary sizes. The [verifier](verify_study.py) checks finite instances independently. The diameter argument uses the source theory as input. The last section examines a separate dimension question in [elliotglazer/astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math/tree/52b88b2a1b00d7c1859ed19c401edaa1e5c9b090/smoothings-and-vaught). Its topological implications are informal. No proof assistant replay or priority claim is intended.

## Four cuts decide the mask

In [cameronfreer/vc-simpler](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleGraph.lean#L16-L95), an owner belongs to at least two triangles. Every vertex belongs to a triangle, every triangle has exactly one owner, and every edge incident to an owner lies in a triangle. Hence every other vertex, a tip, has a unique owner and a unique partner.

[T3](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleExtension.lean#L42-L76) asks for two fresh partners at an owner $o$. On a finite partner-closed set $D$ of old tips their neighbourhoods must be exactly $A,B\subseteq D$. Both sets are independent, disjoint and avoid neighbours of $o$. Every newly completed test must have an allowed answer on its ordered centres.

For the **possibility of a test**, stop just before looking up that answer. Take a length $n$ listing with range $D$. Its masks select positions whose images are $A,B$. Ignore bits above the list and reject overlapping masks. Write $(a,b,c)$ for the counts of first, second and unselected slots. Fix $k\ge6$ and the new position $i$. The [single links](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TrianglePattern.lean#L15-L36) form the cycle on $0,\ldots,k-4$ with tails $0\!-\!(k-3)$ and $1\!-\!(k-2)\!-\!(k-1)$. Other distinct positions require double links. Put $r=k-1$, $s=\deg(i)$ in this pattern and $d=r-s$.

**Claim.** Some finite graph satisfying the three local laws admits a ready listing with these masks and a new test at $i$ exactly when

$$
a\ge d,\qquad b\ge d,\qquad a+b\ge 2d+s,\qquad c\ge s.
$$

The centres are distinct. Each old centre supplies two different old tips, and uniqueness of ownership separates all $r$ pairs. A double link needs one tip in each row. A single needs one selected tip and one outside both image sets. A blank occurrence of a selected tip cannot supply the latter.

Make four groups of unit demands of sizes $d,d,s,s$ with allowed slot colours $\{A\},\{B\},\{A,B\},\{C\}$ respectively. Here $C$ means blank. Each displayed inequality is the Hall cut for all demands confined to the indicated colours. Mixed cuts involving $C$ add independent cuts. A deficit of one already certifies impossibility, even for fractional flow. Adding the last two cuts gives

$$
2(k-1)\le n,\qquad k\le\lfloor n/2\rfloor+1.
$$

Conversely, send $x=\max(0,r-b)$ of the flexible units to the first row. The cuts give $x\le\min(s,a-d)$. The resulting integral loads are $(d+x,r-x,s)$.

Here is why the flow can actually be drawn. Give each of $k$ owners two private partner pairs. Designate one pair at each old centre, with a left and a right tip. Between old designated pairs draw one crossed edge for a single and both crossed edges for a double. Select left for the first row and right for the second, taking both in a double and the prescribed side in a single. The tip graph is bipartite. Each owner sees only its own matched pairs. This verifies the laws, independence, foreignness and all old links. List each designated tip in a slot of the required colour, then repeat one of that colour to fill any surplus. All three colours occur since $1\le s\le3$ and $d\ge2$.

This proves sharpness over legal diagrams. A particular graph may lack the crossed edges. Size six in the opening example is a pattern size with no assigned literal in this encoding. The [existing list bound](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleTestBound.lean#L25-L46) counts one representative per old owner. The sharper bound uses both tips.

At $n=2r$ the $s+1$ load triples exhaust the possibilities. At $n=2r+t$ with $t\ge0$, setting $c=s+j$ leaves $s+t-j+1$ choices for $a$ for each $0\le j\le t$. Thus there are $(t+1)(s+1)+t(t+1)/2$ triples, before weighting by the number of words.

### An edit certificate

At $n\ge2r$, the minimum number of slot recolourings is

$$
h=(s-c)_+ + \max(0,d-a,d-b,2d+s-a-b).
$$

The two terms count unmatched blank and selected demands. Match the mandatory rows first and then use any remaining row capacity for flexible demands. The unmatched demands can each receive a distinct leftover slot by one edit. Below $2r$ no edit works.

Give every triple its multinomial mass and send that mass to feasible triples along unit edits. The distance $h$ vanishes on goals and drops by at most one per edge. It therefore bounds the cost from below after weighting. Sending mass down edges of drop one attains the bound. Every count move lifts to a letter change in every word of that count. The verifier constructs both sides, then damages the flow and checks that conservation fails.

## How much repetition buys one fixed mask

The [request theorem](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleScheme.lean#L61-L112) uses only the range and the two image sets. For one diagram of $p$ pairs, $2p$ entries suffice and are necessary. The interesting cost is for **one fixed mask pair covering a family**.

For nonempty diagrams with at most $m$ pairs and $j$ nonempty rows, allow row exchange. Use consecutive blocks with these sizes.

| $j$ | First | Second | Blank | Minimum total |
|---|---:|---:|---:|---:|
| 0 | 0 | 0 | $2m$ | $2m$ |
| 1 | $m$ | 0 | $2m-1$ | $3m-1$ |
| 2 | $m$ | $m$ | $2m-2$ | $4m-2$ |

Each row takes at most one tip per pair. List it onto its block, repeating one member as needed. Cover the remaining values in the blank block, padding with **any** old tip. A selected value can have a blank occurrence. Interchanging the rows preserves the link tables and ordered centres, and one swaps the returned partners back. Thus the same answer predicate works. Keeping the empty instance and these three masks at $m=2,4,8,\ldots$ gives all of T3 under the local laws. The lengths are respectively divisible by four, odd and two modulo four. The number of masks through a length bound is logarithmic. A given request can move to a longer length.

For minimality take $m$ pairs at an owner separate from $o$, adding private pairs outside the list if needed. Fill each occupied row to $m$ by splitting pairs. In another diagram select just one tip per occupied row. The same mask must meet the row maxima and the blank maximum, even though different diagrams force them.

### Charge only for diagrams containing the test

Take $m=\lfloor n/2\rfloor$ for an input budget of $n$ slots. If $m<r$ this family is empty. Otherwise one fixed mask for the family admitting the specified $(k,i)$ has minimum length

$$
\boxed{4m-2r+\lfloor s/2\rfloor}.
$$

Sort the rows by size. The larger can reach $m$. The smaller is at most $m-\lceil s/2\rceil$ since at least $s$ tips are blank. At most $2m-2r+s$ values are blank since at least $2r-s$ are selected. These three maxima give the optimal blocks. To attain the row bounds, put all singles on one side or balance them, splitting every extra pair. To attain the blank bound, leave all extra pairs blank. Use extra private pairs without cross edges in the construction above. Taking the maxima over **all** positions at fixed $k$ gives $(m,m-1,2m-2r+3)$, total $4m-2r+2$. Subtract $2p$ for the repetitions on a particular $p$-pair input. These are exact-image minima. They give no lower bound on arbitrary equivalent axiom systems.

## Is diameter three essential?

[The source theorem](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/DecidableFirstOrderCounterexample.lean#L21-L42) combines decidability, smallness, elementary homomorphisms and a thin spectrum of $\aleph_1$ countable isomorphism classes. The decoded order supplies infinitely many owners. Two owners cannot be adjacent or share a neighbour. A request with only one selected tip and an empty second row cannot close a test, since every position needs a double. It puts any owner within two steps of any tip. One more edge covers all pairs. Within these laws diameter two would leave just one owner and a matching on all remaining vertices. There is only one countably infinite such graph.

**Change the coding.** Adjoin one vertex adjacent to the entire base. The cone has diameter two. Why should a homomorphism respect that extra vertex?

The tips contain every finite triangle-free graph. Add its vertices successively at unused owners with their earlier neighbours in just one row, closing the old set under partners. In particular they contain the Mycielski graph of a pentagon. Give each cycle vertex a shadow adjacent to its two original neighbours and join a last vertex to all shadows. This triangle-free graph needs four colours. In a three-colouring, recolour each original of the last vertex's colour by its shadow's colour. This would two-colour the pentagon.

In the base every edge lies in at most one triangle, so each neighbourhood has maximum degree one. In the cone every old neighbourhood is therefore three-colourable. Only the apex has a neighbourhood admitting a homomorphic image of the four-chromatic graph. This is a positive existential definition. A homomorphism must send apex to apex and the remaining vertices into the base by looplessness. There it is elementary by the source theorem.

Split each quantified variable into the apex case and the base case. This effective translation proves elementarity on the cone, completeness, decidability and smallness by the finite choice of apex coordinates. Require a marker witness, make every witnessed apex universal to the other vertices, and relativise each base $\forall\exists$ axiom off each witnessed apex. Quantify the marker witnesses universally in the implications. The guards are quantifier-free and the relativised existential witnesses must avoid the apex. This gives a $\forall\exists$ presentation. Taking all consequences of that syntactic shape makes it decidable.

Deleting the unique apex recovers precisely the original isomorphism classes. In a purported perfect antichain take a Cantor subset and fix the apex label on an uncountable closed slice (universality is closed for a fixed label). Restrict to a Cantor subset of that slice. Deletion and fixed relabelling are continuous and injective there, contradicting thinness in the base. Diameter one would force a complete graph. So two is sharp for the recoded problem.

## Where the extra dimension enters

In [Smoothings and Vaught v1.3, §§2–6](https://github.com/elliotglazer/astra-6-3-math/blob/52b88b2a1b00d7c1859ed19c401edaa1e5c9b090/smoothings-and-vaught/manuscript/smoothings-and-vaught.tex), degree seven on a two-sphere produces torsion which the product with $S^5$ carries to $H_7$. The smoothing calculation uses the kernel of seven on $\mathbb Z/28$, of size seven, and the unit $\pm6$ modulo seven detecting $p_2$. Functionals on the resulting ordered family of vector spaces determine cuts by the levels where their restriction becomes nonzero.

Why should two functionals with the same cut be equivalent? One can fill a zero coordinate by adding a nonzero one at an earlier or equal level. **That addition has to come from a homeomorphism.** At levels $(0,0,1)$ over $\mathbb F_7$, permutations within levels give 196 orbits, adding independent unit scalings leaves six, and allowing the flag-preserving shears leaves three, of sizes $1,6,336$.

The manuscript thickens a five-dimensional block by an interval before multiplying by $S^5$. Restoring a three-handle uses [isotopy of two-spheres in a simply connected five-manifold](https://arxiv.org/abs/2312.16905). Omitting the interval puts those spheres in a four-manifold. Discs avoiding a sphere lose the strict inequality $2+2<5$. There is also a genuine group change. For the compact five-block $Q\simeq S^2\cup_7 e^3$ in five-space, $H_2(\partial Q)\to H_2(Q)$ is onto by Mayer–Vietoris in $S^5$. Duality gives $H_2(Q,\partial Q)=H^3(Q)=\mathbb Z/7$, hence $H_1(\partial Q)=\mathbb Z/7$. The stabilised block has simply connected boundary by dual handle indices.

There is a sharper obstruction for a **finite compact** boundary connected sum $P$ of these five-blocks. By van Kampen its boundary fundamental group is the free product of the block boundary groups. In a [Grushko decomposition](https://doi.org/10.1515/jgth-2021-0154) of each finitely generated factor, just one indecomposable summand contributes to abelianisation because the latter is cyclic of prime order. Automorphisms permute the freely indecomposable factors other than $\mathbb Z$ up to conjugacy. This includes finite cyclic factors. Thus on $H_1(\partial P)$ the action is monomial, a permutation followed by unit scalings. The connecting map identifies that group with $H^3(P)$ by the same duality calculation block by block. Naturality up to orientation and $H^3(P)=\operatorname{Ext}(H_2(P),\mathbb Z)$ force a monomial action on $H_2(P)$ too. The identification respects the block coordinates by excision on the summands away from the connecting discs. This rules out a shear by a self-homeomorphism of $P$. Passing to the open glued space removes the compact boundary on which this argument depends.

[Jack McCarthy's proposed ten-dimensional factor](https://github.com/elliotglazer/astra-6-3-math/pull/1) gives a concrete place to ask whether shears survive. Even a perfect pairing does not exclude them, as the inverse transpose compensates on the other side. For instance $(a,b)\mapsto(a+b,b)$ and $(c,d)\mapsto(c,d-c)$ preserve $(ac+bd)/7\bmod 1$. Conversely, permuting blocks alone leaves too many orbits. The precise missing test is whether the homeomorphism action is transitive on each required cut fibre up to the order action. Realising the full flag and order action from the manuscript would suffice. Neither finite orbit counts nor a product splitting settles that question. **No dimension-ten smoothing count is claimed.**

## Replay

Run in this directory with Python 3.11 or later. Each run rewrites `CERT.json` deterministically.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_study.py
python3 -I -O -B verify_study.py
python3 -I -B -W error verify_study.py
sha256sum -c SHA256SUMS
```

The checks cover 1,249,500 triples, 369 local graph witnesses with edge deletions, 12 exact flow objectives through $n=128$, 19,607 partner assignments, 84 constrained minima and all 65,536 cross masks between two owners with two pairs each. They also check the finite marker, the Moore group arithmetic and four finite flags. The all-size arguments and infinite transfers above require the proofs.
