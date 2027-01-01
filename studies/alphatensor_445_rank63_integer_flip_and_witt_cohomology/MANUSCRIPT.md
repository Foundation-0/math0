# When a binary flip changes liftability

The supplied $\langle4,4,5\rangle$ decomposition first lifts at distance four in its ordinary-flip graph. The unique success in that ball has 63 integer products with coefficients in $\{0,\pm1,\pm2\}$. Exactly 127 of the 553,190,400 vertices in a specified product of shared third factor orbits lift modulo four. Each has an integer lift with the same bound.

For the supplied $\langle4,4,4\rangle$ scheme, every vertex reachable with at most 48 terms is obstructed. There is one length-47 vertex and 4,632,876 length-48 vertices. For the supplied $\langle5,5,5\rangle$ scheme, the ordinary-flip ball of radius four and a family of 3,037,376,633,760 vertices are obstructed. A common detector exists through radius three and disappears at radius four.

N0 denotes standard identities and their direct consequences. N1 denotes the exact derivations and finite computations proved here, including the conditional ternary result in §7. N2 denotes claims beyond those scopes. These include minimum multiplication ranks, minimum dual weights, unrestricted graph components and the remaining ternary length-13 case.

## 1. Data, conventions and the obstruction

The binary input consists of 20 AlphaTensor schemes. The certificate records their masks in original column order and supplies the integer lifts and dual supports. The source archive was `factorizations_f2.npz` with reported SHA-256 `70f09f349d8d2874ef0e0e089459c7320f5aa3eef277df5ffa67f573709db2da`. The bundle checks the supplied tables directly. Archive provenance is external to that check.

Bit $j$ of a mask gives coordinate $j$, starting at zero. In shape $m,n,k$ the leg sizes are $mn,nk,km$. The target ones occur at $(in+j,jk+h,hm+i)$, with the last index varying fastest in the flattened tensor. Rank of a scheme here means its number of nonzero products. Historical priority remains unassigned.

Write $F(S)=\sum_i u_i v_i w_i$ with juxtaposition denoting outer products. The spaces are $A,B,C$ over $\mathbb F_p$, with $V=A\otimes B\otimes C$. For $F(S)=\bar M$, define

$$
 K_S=(F(\widehat S)-M)/p\pmod p,\qquad
 J_S=\sum_i(A v_i w_i+u_i B w_i+u_i v_i C).
$$

The hats lift the individual factors. Adding $p$ times arbitrary corrections changes the residual by precisely an element of $J_S$, since mixed corrections are multiples of $p^2$. Thus the exact obstruction is $K_S+J_S$ in the cokernel of the derivative. This class is the Witt carry obstruction at the first lift.

A dual certificate is a functional annihilating $J_S$ and pairing nontrivially with $K_S$. All failures rule out higher and integral lifts of those reductions, including rational lifts with denominators prime to $p$. A different binary decomposition can behave differently.

For bit lifts and a bit target, each added product mask $x$ updates the high and low planes by $h\gets h\oplus(l\mathbin{\&}x)$, then $l\gets l\oplus x$. Check $l=M$ and take $K=h$. A non-bit target also requires subtraction of its high plane.

## 2. Flip law and the exact comparison theorem

Write the pair as $u b c,u d e$, the new pair as $u(b\oplus d)c,u d(c\oplus e)$. In this section $p=2$. With bit representatives and coordinatewise product $\odot$, **over the integers**

$$
 F(S')-F(S)=2u\big[d c-(b\odot d)c-d(c\odot e)\big].
$$

This follows by using $x\oplus y=x+y-2x\odot y$ in both terms. Divide by two and reduce to obtain $\Delta K$. The increment lies in the common space $H$ below, where $J_0$ is the contribution from untouched terms.

$$
 H=J_0+u B\langle c,e\rangle+u\langle b,d\rangle C
       +A(bc+de).
$$

Indeed the two opposite spans stay unchanged and the sum $bc+de$ stays unchanged.

The exact update of the image is

$$
 J_S=H+A bc,\qquad J_{S'}=H+A(b+d)c,\qquad
 J_S+J_{S'}=J_S+A dc=J_{S'}+A dc.
$$

Here $A bc$ denotes all $x\otimes b\otimes c$ for $x\in A$. For the first equality the other old generator $A de$ is recovered by adding $A(bc+de)$ with the same varying vector. The second follows identically from the new sum.

Adding the two displayed generators gives the cross block $A dc$. This proves the formulas including all dependencies caused by the rest of the scheme. Each side can gain or lose at most $\dim A-1$ directions because the direction $u$ already belongs to the common part of the variation.

In $V/H$ set $k=K_S+H$, $P=(H+A bc)/H$ and $Q=(H+A(b+d)c)/H$. Then

* the affine sets of attainable carries are equal exactly when $P=Q$,
* the liftability bit switches exactly when $k\in P\mathbin{\triangle}Q$,
* for $k\notin P+Q$ one detector works on both ends. Conversely a common detector implies $k\notin P+Q$.

The first two statements follow by translating both spaces by the same $k$. The third is separation by extending a basis of $P+Q$. For instance the exact loss and gain relative to the intersection are $\dim(P+Q)-\dim Q$ and $\dim(P+Q)-\dim P$. The cokernels themselves have no prescribed identification. In their common quotient by $J_S+J_{S'}$ the two classes always coincide.

There can be **no pair-only test** deciding a switch independent of the target and the other terms, as the examples below also show.

Permute modes for the other shared factors. For a general basis change $G$ on a shared group, put the opposite columns in matrices $Y,Z$ and replace them by $YG,ZG^{-t}$. The unchanged part is $J_0+u B\operatorname{span}Z+u(\operatorname{span}Y) C$, and the remaining summands in the image are $A y_i z_i$ before and $A y'_i z'_i$ after. The carry difference belongs to the unchanged part.

Indeed lift $G$ invertibly modulo four and use its actual inverse transpose, obtaining identical products before recanonicalizing the opposite factors. Equivalently, every binary elementary addition is a flip and permutations are free. This covers all of $\mathrm{GL}_2(\mathbb F_2)$ and proves the common carry comparison used for larger groups.

**Deletion and splitting.** If a factor vanishes, deleting its term also deletes its derivative block. For a split $u b c\mapsto x b c,(u+x)b c$ the new image is $J_S+x B c+x b C$. The bit carry changes by $(x\odot(u\oplus x))bc\in A bc$. Hence splitting preserves success and merging preserves failure. This handles zero-producing flips via reduction of a pair sharing two legs.

An identical pair can be removed with its entire tangent contribution, since its carry contribution lies in that contribution. Adding two identical terms is a length increase of two.

## 3. Sharp small switches

For a general integral target two terms suffice. In dimensions $2,2,2$ flip $(1,1,1),(1,2,2)$ on the first leg. Use the bit sum plus twice the product with masks $(2,3,1)$ as target. Outside the shared first line the old image contains only diagonal matrices. The added product is off that subspace and is a new first-leg partial. Thus the flip removes the obstruction.

A flip uses two terms, so this minimum is sharp. The replay builds the integer target and computes both divided residuals before testing membership in the two derivative images.

For a **canonical bit target**, two terms cannot switch. The initial carry is $u(b\odot d)(c\odot e)$. In the slice $u$ this belongs to the image exactly when $b\odot d\in\langle b,d\rangle$ or $c\odot e\in\langle c,e\rangle$. To see necessity, quotient both opposite factors by the indicated spans. Sufficiency follows from the two partials.

The same bit target applies after the flip. The opposite spans stay fixed, and the two products that enter the test change by $d$ and $c$, respectively. Indeed $(b+d)\odot d=b\odot d+d$ and $c\odot(c+e)=c+c\odot e$ over $\mathbb F_2$. Thus both membership tests are invariant.

For a degenerate pair that merges, lift the resulting single bit product and undo the split. The verifier checks 756 ordered nondegenerate pairs in $2,2,3$ and a persistent obstruction in $1,3,3$.

Three terms suffice in $2,2,3$. Keep the third fixed and flip the first two on their first leg.

| Scheme in masks | Target mask | Carry mask | Tangent rank | Outcome |
|---|---:|---:|---:|---|
| $(3,3,1),(3,1,3),(1,3,5)$ | 679 | 73 | 11 | detector 4095 |
| $(3,2,1),(3,1,2),(1,3,5)$ | 679 | 8 | 12 | lifts |

The detector is the all-ones functional. In each initial term at least two factors have even weight, so all partials vanish under it, and the carry has odd weight. The new image is full by elimination. Removing the third term and taking the corresponding bit target leaves the same flipped pair without a switch. Reversal creates an obstruction.

The target itself has rank three since its last-leg slices are independent. These minima concern fixed targets. The zero-target minimum is a separate problem.

## 4. AlphaTensor census and exact local geometry

Vertices are multisets of nonzero triples without a basis-change quotient. One edge applies the displayed binary flip, keeping both nonzero terms. For shared mode $i$, use $j=i+1,k=i+2$ cyclically and both orders of the pair. The flip adds the second $j$ factor to the first and the first $k$ factor to the second. The opposite choice of cyclic order gives the same two outcomes.

Matrices in $\mathrm{GL}_2(2)$ give just the original pair and the two alternatives up to ordering. Repetition is the inverse for the ordered elementary operation.

These are the binary factor operations used for the supplied schemes. A merge adds the differing factors of a pair that agrees in two legs. A split is its inverse, and a plus is the two-to-three operation in §6. The mod-four test permits arbitrary corrections at zeros as well as corrections on the support.

### Detectors and neighbors

For the 17 other seeds the verifier solves on the support and checks the resulting signings by exact integer expansion. The three failed seeds have the following new certificates. For indices listed in `dual_supports` take the XOR of the corresponding output equations, in the flattening of §1.

| Shape | Terms | Carry weight | $\dim J$ | Dual weight | Ranks of three detector flattenings |
|---|---:|---:|---:|---:|---|
| 444 | 47 | 396 | 2117 | 148 | 13,14,13 |
| 445 | 63 | 477 | 3269 | 181 | 16,18,17 |
| 555 | 96 | 980 | 6836 | 235 | 23,21,21 |

All three yield $0=1$. Previously reported detector weights 272, 320 and 541 are historical comparisons from outside this replay. The restricted equation ranks are 147, 180 and 234 respectively, proving inclusion-minimality by a one-dimensional dependency space.

Discovery repeatedly varied row order in elimination, favoring sparse equations and entries of the previous best contradictory dependency. Minimum weight is open. The flattening ranks give a structural restriction too. Quotient each factor by the kernel of the corresponding detector map.

The form factors through the three quotients, so the projected target and projected terms still fail in the displayed smaller dimensions. Use integer lifts of the quotient maps on **both** terms and target to transport the carry. A canonical bit target can differ from the transported integer target by an even tensor and thereby change the pairing.

If $\pi$ is the tensor product of the quotient maps, the lifted difference divided by two reduces to $\pi K$, and the image of every old partial is a partial of the projected tuple. The descended form annihilates all projected partials since each quotient map is onto. Its pairing with $\pi K$ is the original pairing. The replay checks the original pairings and flattenings.

| Shape | Flips sharing modes 0,1,2 | Joint tangent dimension of seed and neighbors | Weight of a common detector | Distinct vertices at distances 1,2,3,4 |
|---|---|---:|---:|---|
| 444 | 0,0,0 | 2117 | 255 | 0,0,0,0 |
| 445 | 18,4,36 | 4089 | none | 58,1686,32546,466498 |
| 555 | 10,44,12 | 8305 | 630 | 66,2184,48333,804821 |

Each direct neighbor fails. For 445 the carry is in the joint span already at radius one. For 555 the joint ranks at radii two, three and four are 9411, 10738 and 11655. Common detector weights from back substitution are 1289 and 2315 at radii two and three, and the carry belongs to the last span. Hence the loss of a joint detector does not suffice for a lift.

The following immediate-neighbor rank histograms are observed in the replay and pinned by the transcript digest in the receipt. Each entry $(r,n)$ counts $n$ neighbors of tangent rank $r$.

| Shape | Shared mode | $(r,n)$ |
|---|---:|---|
|445|0|(3268,3) (3269,2) (3270,4) (3271,4) (3272,2) (3273,2) (3277,1)|
|445|1|(3269,1) (3271,1) (3273,1) (3275,1)|
|445|2|(3267,2) (3268,2) (3269,10) (3270,9) (3271,5) (3272,4) (3273,4)|
|555|0|(6829,1) (6832,1) (6836,2) (6837,2) (6839,1) (6840,2) (6841,1)|
|555|1|(6834,1) (6835,5) (6836,30) (6837,4) (6838,3) (6839,1)|
|555|2|(6833,1) (6835,1) (6836,4) (6837,2) (6838,1) (6839,1) (6842,1) (6844,1)|

### Completeness and exact arithmetic

The direct test replaces just the two blocks in the shared mode, checks the actual new bit sum, compares the carries by the flip law and performs elimination. The ball traversal assigns each term a distinct index and stores the sorted symmetric difference with the seed. New terms are checked distinct and absent before each update. Thus these keys are exact.

Breadth-first expansion processes every outward edge up to the requested radius.

Along any path, the sum of its tangent spaces equals the initial image plus one cross block per edge, by §2. All carries along that path agree modulo this sum. Hence failure of membership of the seed carry in this sum proves failure at the endpoint. Taking all edges of a spanning tree likewise gives the exact joint image. This proves the common-detector test used here.

In `radius`, each nonpivot ambient coordinate gets a fixed 128-bit vector generated from its index. Assign each pivot coordinate the XOR dictated by its echelon row in increasing pivot order. This defines a linear map killing the seed image, checked directly. Nonmembership of the projected carry in the projected cross span proves nonmembership before projection.

Every inconclusive result receives the full, unprojected endpoint test. No probabilistic inference or assumption on hash collisions enters. For 555 the first three shells use the exact joint test, and each fourth-shell edge first tries the radius-three span enlarged by its last cross block. The 445 search has one full fallback, the hit. The 555 search needs none.

## 5. The integer unlock and larger flip families

### A shortest path, including the output convention

Use zero-based original archive positions. In each ordered pair $(s,t)$ keep the common third factor and perform

$$
   u_s\gets u_s\oplus u_t,\quad v_t\gets v_t\oplus v_s .
$$

No intervening reorder is made.

| Step | Positions | Rank of derivative afterwards | Mod four |
|---:|---|---:|---|
|0|seed|3269|fails|
|1|57,52|3270|fails|
|2|59,57|3270|fails|
|3|59,58|3266|fails|
|4|60,56|3263|lifts over the integers|

The radius-four computation proves that the last vertex is the unique success within the ordinary-flip ball. A rule requiring tangent rank to increase would discard this path. The outcome is determined by carry membership in the tangent image.

For the integer scheme in `integer_445` of [CERTIFICATES.json](CERTIFICATES.json), compute

$$
 p_r=\left(\sum_{i,j}u_{r,4i+j} A_{ij}\right)\left(\sum_{j,h}v_{r,5j+h} B_{jh}\right),
 \qquad C_{ih}=\sum_r w_{r,4h+i}p_r .
$$

There are 2927 zeros, 347 ones, 199 negative ones, 21 twos and 34 negative twos. The verifier matches the explicit term order to the four flipped positions and matches the scheme to its witness in the orbit census. The independent oracle evaluates all 320 pairs of input matrix units and checks their 20 output entries. Bilinearity then gives $C=AB$ for all integer inputs.

### Exact census with all third factors fixed

Every ordinary mode-2 flip stays within one of the groups

$$
 (52,57,58,59),\quad(44,49,56,60),\quad(16,17,24),\quad(29,35,41).
$$

All other groups are singletons. For size $q$, elementary additions generate all invertible changes on that group, since row addition and swaps suffice for elimination. A swap merely reorders terms. The number of unordered bases is $\prod_{j=0}^{q-1}(2^q-2^j)/q!$. Expansion checks 840, 840, 28 and 28 states, exhausting the unordered action of each group.

Every vertex counted has nonzero terms. Distinct common third factors distinguish the groups, so they give a Cartesian product of size $840^2\cdot28^2$.

To test this product put all fixed blocks in $B_0$, omitting only third-mode corrections of nonsingleton groups. By §2 all carries agree modulo $B_0$. For each group keep its chosen third-mode blocks and relax each other group by allowing all $A$- and $B$-factor cross pairs from that group times the entire third leg.

This contains every possible derivative for the other choices by bilinearity. Each cross pair used in the relaxation comes from adding an elementary flip block to a seed block, so all cross pairs occur in the relaxation span. A rejection rules out the chosen state with every setting of the other groups. The four lists shrink to **3,9,28,1**.

For a surviving tuple, adjoining its actual third-mode blocks to $B_0$ recovers its exact tangent image, since the other mode spans are unchanged. Elimination on the 756 remaining tuples gives **127** successes, leaving 553,190,273 failures.

| Distance using mode 2 only | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|
| Successes |1|6|16|38|57|9|

Distances add because every step changes one component, and shortest paths concatenate. At ranks 3261 through 3276 the success counts are $3,0,1,3,5,9,6,6,13,27,16,11,16,5,3,3$. The verifier checks parity for every integer list and every entry of every resulting tensor modulo 4, 8, 16 and over $\mathbb Z$. Each lift uses between 18 and 55 coefficients of absolute value two.

The array `orbit_lifts_445` is in the nested orbit enumeration order in `gl445`. Inside each list the unchanged terms come first, then the sorted union of the four groups.

**Finding the integer lifts.** A first arbitrary solution modulo four need not extend. The search starts by solving for the first correction $x$ and a basis $h_i$ of the binary derivative kernel. For a current integer list $U$ solving modulo four, changing to $U+2h_i$ changes the residual divided by four modulo two by

$$
 dF_U(h_i)/2+Q_U(h_i),
$$

where $Q_U$ uses two changed factors in each product, summed over all pairs of modes. The division is exact by kernel membership. The search appends these effects to the ordinary tangent columns, applies the suggested kernel changes and recomputes the actual residual when mixed terms occur.

At precision $2^j$, $j\ge3$, changes $2^{j-1}h_i$ have only the linear effect $dF_U(h_i)/2$ after division by $2^j$. The search varies pivot order and tries centered small representatives of the low bits. The search is heuristic. The integer identities themselves are the proof, independent of any completeness of this lifting procedure.

### Rank 96 beyond the ball

Take repeated groups greedily in mode order 1,2,0 and ascending factor mask, omitting positions already used. This gives seventeen pairs, one triple and one quadruple. The verifier checks disjointness even of the sets of reachable products across groups and against untouched terms. The orbit counts multiply to $3^{17}\cdot28\cdot840$.

All derivatives lie in the direct-neighborhood joint image. Indeed each changed shared-mode block expands in the original pair cross blocks, and the other two mode spans are unchanged. The flip law transports the carry through this span along any path in the orbit product. The same 630-entry detector therefore covers every combination.

The verifier also tests a walk guided by tangent rank. At each of 16 steps it selects the maximum derivative rank among four candidate moves avoiding visited points, with the first maximum winning. All 64 candidates fail. Starting at 6836, the final rank is 6853. Another 8192 deterministic steps give 8127 distinct visited vertices counting the seed and the selected initial steps.

Each segment of 512 steps is certified by its joint span. The first and last such spans have dimensions 9611 and 9621. The counts of different searches may overlap and are not added. No success appeared in the tested rank-96 region.

## 6. Plus, flip, reduce and complete closure below rank 49 for the 4-cube

After a permutation of the legs, the rank-raising plus used here is

$$
 (a,b,c),(d,e,f)\ \longrightarrow (a,b+e,c),(a+d,e,f),(a,e,c+f).
$$

Use all six leg orders per unordered pair with all three corresponding factors different. Reversing the original terms gives the same set of choices, by exchanging the first two legs in this formula. The operation splits $d$ into $a,d+a$ and flips the two terms sharing $a$. Thus the carry change is in the sum of the seed and new images.

With a shared leg one output vanishes and the result is already accounted for by an ordinary flip or reduction.

**Slice certificate.** For an anchor $s=(a,b,c)$ enlarge the original image by

$$
 E_s=a B C+A b C+A B c.
$$

The verifier finds $K\notin J+E_s$ separately for every original term of all three seeds. This excludes every one-term split, whatever the new vector. It also excludes every plus involving that term. For example, modulo the three fixed lines of $s$ the new products above are zero, $d e f$, zero.

For the partials, every surviving pair of unchanged factors after that projection is a pair from $d e f$ or zero. Indeed the first product contains two fixed factors, the second reduces to the other old product, and the third contains $a$, leaving at most $e f$. The same argument works with the second term as anchor. Thus all new partials lie in $J+E_s$.

Lifting the split and flip or using §2 gives the required carry comparison. A single form covering *every* split in all positions is impossible here. Varying the split vector freely and varying another factor would force that form to vanish on full slices along each remaining original vector. Those vectors span the leg by conciseness of the trace tensor.

### Rank 48

All 47 factors are distinct within each leg. Consequently there are no ordinary edges or reductions at the seed. There are $6\binom{47}{2}=6486$ distinct plus results, all irreducible under the specified merge. An arbitrary split gives two terms sharing two legs. It is the only repeated pair, since neither other leg occurs elsewhere.

Thus there are $47\cdot3\cdot(2^{15}-1)=4620147$ distinct split vertices, counting complementary choices once.

A nonzero ordinary flip from a split must match one of its two new vectors to another seed vector. The split siblings themselves only admit zero-producing flips, and every unchanged leg is unique outside the siblings. Such a matching flip gives exactly a plus vertex, by the split realization above.

Thus the following breadth-first computation together with the symbolic split family is closed. Start at all plus vertices, follow every flip between irreducible vertices, and check each reducible exit merges uniquely to the original seed. All irreducible vertices encountered have 48 distinct products. Each line describes components after removing the reducible vertices.

Incidences in the middle column include the exits.

| Vertices per component | Outgoing incidences per component | To reducible vertices | Components |
|---:|---:|---:|---:|
|6|24|12|946|
|42|216|36|13|
|270|1626|84|6|
|312|2004|84|3|
|1317|10200|132|3|

The 6,486 plus vertices are included in the 12,729 irreducible vertices. Adding the 4,620,147 distinct split vertices gives 4,632,876 length-48 vertices. The irreducible set has 71,880 directed incidences, of which 12,972 reach 6,321 distinct split vertices. No reduction produces a new rank-47 point. The verifier handles each irreducible component in batches.

Form the joint span by taking, for each mode, a basis of all opposite pair products and varying the remaining vector freely. If the seed carry is in this enlarged space, bisect the batch. Otherwise recover a dual by assigning the leading nonpivot of the residual and back-substituting.

Check the actual binary target and the actual carry pairing of *each* member, so no path internal to a batch is required. **976** successful batches certify the full irreducible set.

Together with the slice test this proves the complete non-liftability claim with a ceiling of 48, allowing ordinary flips, splits, pluses and merges. A literal added cancelling pair first takes 47 to **49**. If one reduces immediately back to 48 one gets a split. Even one intervening nonzero flip before merging is covered.

Indeed the duplicate $a e f$ must flip against an original $a b c$, giving $a(b+e)c,a e(c+f),a e f$ up to ordering of legs. An internal merge gives a split. A merge with another original must match the last two legs of one of the latter two terms since $a,c$ occur nowhere else. Either match produces a plus on the two originals by the displayed formula.

Longer excursions through 49 are outside the ceiling theorem.

### The two larger seeds

Here P is a genuine plus, F a rank-preserving flip, R one merge. PF and PFR count ordered paths. Each P is counted once. A zero-producing directed operation at a P vertex is tabulated separately and excluded from F.

| Seed | P vertices | P already reducible | PF | Zero-producing choices | PFR | Distinct PFR endpoints |
|---|---:|---:|---:|---:|---:|---:|
|445|11544|78|718812|312|28040|3748|
|555|27162|84|1907160|336|60320|4629|

Every listed P, PF and PFR vertex fails. In particular the 445 success requires leaving this particular short path family. A zero-producing flip has the effect of a merge on the nonzero terms and also preserves failure.

For reproducibility, `pf` first lists ordinary flips disjoint from the chosen two seed positions. Each such flip is checked irreducible on the seed. Unless P was already reducible, a reduction after this flip must therefore match a pair from a newly added plus term to one of the two flip outputs. A pair-key test skips only impossible cases.

Flips touching a plus term are obtained by grouping equal factors and trying both orders. All possible reducing pairs are enumerated at candidate endpoints.

To certify PF in bulk, enlarge $J+E_s$ by the single cross block of §2. In forming that block a fixed factor $s_i$ kills it modulo $E_s$ and a factor $s_i+t_i$ can be replaced by $t_i$. Seed pair blocks can be omitted. Test groups of blocks together, bisecting failed relaxations. For the few inconclusive cases retry with $J+J_{\rm P}$ and the actual cross block.

This required 292 retries for 445 and zero for 555. Since failure persists under reduction this certifies all last steps. The rank-48 replay checks the target and the dual pairing for each irreducible member. The P, PF and PFR replay instead uses preservation of the binary target by the moves and agreement of the carries modulo the certified span along each short path.

The short path counts cover only the stated move sequences.

## 7. Zero-target attacks

### Binary contractions and endpoint checks

A nonliftable convolution pair in a group algebra alone would only preclude a restricted correction space. The unrestricted tests here use actual tensor cancellations.

For the 444 seed choose one of the three adjacent pairs of legs cyclically. At the common matrix index take a two-space $H\le\mathbb F_2^4$ on the first leg and $H^\perp$ on the next. Use the two smallest nonzero masks as bases. There are 35 choices of $H$, counted by ordered independent pairs divided by six.

Contract each row of the first coefficient matrix against the first basis and each column of the second against the second basis. The trace tensor maps to zero because every shared-index dot product is zero. The resulting leg sizes are $8,8,16$. Remove zero terms. Keep cyclic coordinate windows of equal width 5 or 6 on the first two legs, trying all starts.

On the third leg use width 5 at even starts and 6 at odd starts. Keep lengths 16 through 27 with full factor spans. After again dropping all zero terms, check every cancellation and its tangent afresh. Dropping a zero product can remove a correction direction, which is why testing only the parent would not suffice.

| Ordered dimensions | Trials | Obstructed |
|---|---:|---:|
|5,5,5|13420|0|
|5,5,6|14079|0|
|6,6,5|11906|0|
|6,6,6|11082|0|

These 50,487 trials include possible repetitions, without an unrestricted exclusion. The replay verifies the two diagonal upper witnesses in `endpoints`. In the binary case the seven labels are the nonzero three-bit vectors. At $x$ take incident labels $I=\{j:x\cdot j=0\}$ and their indicator $m$. Include $(x,m,m)$ and $(x,e_j,m+e_j)$ for $j\in I$.

In the ternary case use the eight labels $v_i=(1,0,-i),d_i=(1,-1,-i)$ for $i=0,1,2$ and $h_j=(0,1,-j)$ for $j=0,1$. For each of the following rows let $m$ be the support indicator of $a$ and include $(x,m,a)$ and $(x,e_j,-a+a_j e_j)$ on its support.

| $x$ | $a$ in label coordinates |
|---|---|
|$(i,0,1)$|$v_i-d_i-h_0$|
|$(i,1,1)$|$-v_i+d_{i-1}+h_1$ with cyclic subscript|
|$(0,1,0)$|$\sum_i v_i$|
|$(1,1,0)$|$-\sum_i d_i$|

For both primes the detector is $\sum_j(x\cdot\ell_j)y_j z_j$ with labels $\ell_j$. The fillers remove the off-diagonal entries at each $x$. The remaining diagonal entries cancel down columns by the point relations. Incidence gives the last two partials and the label relation in a row gives the first, with disjoint supports for the fillers.

Direct integer sums, division by the prime and all partials are checked. The pairings are respectively 1 and 2, proving failure modulo four and nine.


### A zero-target switch with every flip

**Corollary.** For the binary 28-term endpoint just verified, every ordinary flip gives full tangent rank 147, hence annihilates the obstruction. There are 126 directed choices. Thus the change is possible even with $M=0$.

**Proof.** Denote by $I_x$ the three labels orthogonal to $x$. Each set is a projective line, any two such lines meet at one point, and every label belongs to three lines. Within a group with first factor $x$, the second and third lists both span the coordinate space on $I_x$.

This follows from the three units on the second leg and the three weight-two vectors together with the weight-three vector on the third. These spans persist on a flip within a group. The only other possible common factor is a second-leg unit $e_j$ shared by fillers from different groups. Indeed each weight-two support determines its line, and the weight-three indicators are distinct.

This gives $7\cdot4\cdot3+7\cdot3\cdot2=126$ choices. For the cross-group flip each affected group still has three untouched products spanning the whole line on both opposite legs. On the second leg the indicator and two units suffice. On the third, the indicator and two distinct weight-two vectors suffice.

Let $D'(x)$ be the matrix slice of any functional killing the new tangent. For every $x$ its rows and columns on $I_x$ must therefore vanish by the opposite partials. Each matrix entry is linear in $x$. Off the diagonal it vanishes on two distinct hyperplanes and so is zero. Diagonal entry $j$ must equal $\lambda_j(x\cdot j)$.

For each untouched line, the indicator product forces $\sum_{j\in I_x}\lambda_j j=0$, so all three scalars agree. Even after removing two lines these equalities connect all labels, since every remaining line meets every other and each label occurs on at least one. The only nonzero candidate is the original diagonal detector.

Within a line, the flip introduces the cross pair of the second factor from one term and the third from a different term. Their supports overlap in one or two labels. The sum of those labels is nonzero, violating the first partial for the original detector.

Across two lines the flip replaces one weight-two third factor by its sum with the weight-two factor from the other line, retaining the first vector of the original line. The two newly included labels lie outside that line, violating the second partial. Hence the dual kernel vanishes in either case.

Eliminating the 126 updated tangents gives 84 full-rank choices in mode 0 and 42 in mode 1. The minimum length of a zero-target switch remains open here.

### A stronger ternary pair-rank obstruction

**Conditional theorem.** Under the earlier exclusions stated below, any detected ternary cancellation with a pair of modes of actual dimensions $(3,5)$ or $(4,5)$ must have pair rank at least **9**, at any length. Consequently a length-13 minimum can occur only in actual dimensions $4,4,4$, with each pair rank 9.

The reduction assumes the earlier thin-mode exclusions, the small pair-rank floors and the length floor. A ternary obstruction is excluded with a mode at most two or with two modes bounded by three and four. The earlier pair-rank floors are eight for $(3,5)$ and nine for $(4,4)$. The earlier ternary length floor is 13. The earlier binary length floor is 16.

These hypotheses come from the previous Witt carry studies and are external to this bundle.

The finite replay here covers both $(3,5,8)$ and $(4,5,8)$. The conditional narrowing applies to an obstruction of minimum length 13. The explicit length-28 and length-32 upper witnesses above are independently checkable from their displayed data.

**Reduction.** Suppose there is a counterexample with pair dimensions capped by 4 and 5 and pair rank at most eight. Minimize length, then dimension sum. Pass to the spans of the factors, projecting back from the ambient spaces as necessary. Linear maps transport a cancellation, its carry class and tangent contributions via arbitrary lifted maps.

In particular, quotienting a radical of a detecting form preserves detection, since the form descends. A zero term can always be erased using a zero lift of the zero factor. Minimality gives injective detector flattenings. Write $W$ for the pair span and $r$ for its dimension. The earlier results force the ordered dimensions of this pair to be $(a,5)$ for $a=3$ or $4$.

The remaining dimension $c$ is at least five for $a=3$, and at least four for $a=4$. The pair rank is exactly eight. For $(3,5)$ this uses the earlier rank floor. For $(4,5)$ it follows from the connectedness inequality below, $r\ge4+5-1$. A whole fiber $x\otimes\mathbb F_3^5$ cannot be in $W$ for $x\ne0$, since the third partial annihilates $W$ and that would give a detector radical.

A proper cancelling subsum cannot occur, since its complement cancels too and at least one of the two divided evaluations is nonzero. Proportional pair points could be merged by absorbing the scalar and adding the third factors. Use common lifts of the pair. Linearity preserves the divided evaluation and all three vanishing partials for the same detector. This contradicts minimal length.

Thus the number of distinct projective pair points is the length, which is at least 13 by the earlier length floor. Also $r+c\le L$ since the $c$ independent rows of third factors are relations.

In any pure basis of $W$, join all indices appearing together in the support of the coefficients of each further pure point of $W$. Disconnection would split the original list among direct summands, each used since it spans, giving a proper cancellation.

The test can therefore demand connectivity and at least five additional points, even if some chosen basis points were absent from the original list.

**Lift test.** Let $P_i=y_i z_i^t$ be the pure basis and $T(P)=y\otimes\mathbb F_3^5+\mathbb F_3^a\otimes z$ for $P=yz^t$. For every projective pure point $P=\sum s_iP_i$ outside the basis, impose simultaneously

$$
 \frac{\sum \widehat s_i\widehat P_i-\widehat P}{3}
             +\sum s_i d_i\in W+T(P),\qquad d_i\in T(P_i).
$$

Use integer product lifts. Write the left side of the condition as $\sum_i a_iP_i+y\,\delta z^t+\delta y\, z^t$ over $\mathbb F_3$ when $P=yz^t$. For a basis product with $d_i=y_i\,\eta_i^t+\xi_i z_i^t$, put $\widetilde P_i=(\widehat y_i+3\widehat\xi_i)(\widehat z_i+3\widehat\eta_i)^t$. Terms with two corrections vanish modulo nine. Substituting gives

$$
 \sum_i(\widehat s_i-3\widehat a_i)\widetilde P_i
 \equiv (\widehat y+3\widehat{\delta y})(\widehat z+3\widehat{\delta z})^t\pmod 9 .
$$

Thus each used pair product can be lifted inside the span of the same lifted basis, including products equal to a basis point. A nonzero rank-eight minor modulo three lifts to a unit minor modulo nine, giving unique coordinates in that span. Lift the projective scalars to units and absorb them in a factor.

The coefficient vectors of the used products span $\mathbb F_3^8$, since their reductions span $W$.

For each third coordinate, sum the lifted pair products with the original lifted third coefficients. In the free lifted basis the resulting coordinate vector is divisible by three. Divide by three modulo three and express it using the used coefficient vectors. Subtract three times the corresponding coefficients from that third coordinate and the vector becomes zero modulo nine.

Apply this to every coordinate to lift the whole cancellation.

The replay checks that the linear system is consistent for every enumerated input. It also constructs lifted products and checks their basis relations entry by entry modulo nine for 42 adjusted systems in $(3,5)$ and 45 in $(4,5)$. It takes the first adjusted system of each left list that has one.

| Left multiplicities | Right assignments per left list | Left lists | Systems | Requiring adjustment |
|---|---:|---:|---:|---:|
|431|43|1|25|0|
|422|82|1|82|0|
|4211|454|4|463|9|
|41111|3307|6|829|25|
|332|82|1|76|0|
|3311|444|3|244|30|
|3221|1088|4|1530|71|
|32111|7795|11|4208|403|
|311111|70769|7|8200|935|
|2222|2476|2|440|8|
|22211|19400|8|13678|374|
|221111|189228|13|51364|4948|
|2111111|256900|9|909|426|
|11111111|260197|3|16|11|
| Total | |73|82064|7240|

This table gives the $(3,5)$ run. All **82,064** systems pass. Counts include redundant assignments and may include deficient right spans. They count a cover, without weighting orbits.

The $(4,5)$ cover below requires full right span. All 13,053 systems pass.

| Left multiplicities | Right assignments per left list | Left lists | Systems | Requiring adjustment |
|---|---:|---:|---:|---:|
|4211|454|1|104|1|
|41111|3307|5|615|37|
|3311|444|1|42|0|
|3221|1088|1|179|2|
|32111|7795|8|1524|187|
|311111|70769|17|4248|862|
|2222|2476|1|185|0|
|22211|19400|6|1162|40|
|221111|189228|29|4391|620|
|2111111|256900|54|603|338|
|11111111|260197|44|0|0|
|Total||167|13053|2087|

#### Exhaustiveness of the cover

**Left lists.** Normalize projective vectors by making the first nonzero entry one and sort by reversed coordinate tuples. Among all pure bases and left coordinate changes choose the least sorted left list. Its successive independent vectors are units since earlier vectors can be fixed and the next independent vector moved to the least vector outside their span.

Remove one of each unit and enumerate the remaining multisets. The marking in `left3` uses attainable transformations only, namely coordinate permutations, sign changes and exchanges with an extra vector $x$ in position $i$ with $x_i\ne0$. The map $v\mapsto v+x_i v_i(e_i-x)$ takes $x$ to $e_i$ and fixes the other units. The old unit becomes an extra.

Removing the same multiset of units preserves lexicographic comparisons of sorted lists. A multiplicity five is excluded by the fiber argument. Sorting by multiplicities afterwards only reorders basis positions.

**Basis exchanges.** For a candidate pure sum and any basis index used by it, exchange that position with the sum. This is a new pure basis.

Expressing its left vectors in successive independent coordinates and consulting the marking table gives an attainable list. A strict improvement contradicts minimality. This proves the pruning in `better3`. All marked replacements preserve the space up to the indicated coordinate changes. Basis permutations within equal left groups preserve it exactly.

**Right directions.** For the last two rows `right3` normalizes right directions in order. Next independent vectors are units. Previous dependent vectors require remaining diagonal rescalings to agree within components of their supports. On a new dependent vector one may normalize the first nonzero coefficient in each touched component separately, then merge those components.

This retains a representative of every list. For one doubled left direction its two right vectors must differ.

**Right subspaces.** In the other rows each equal-left group of size $h$ needs only its right $h$-space. Replacing its basis preserves $W$. The recursion `echelon` either omits the last coordinate or introduces a last pivot cleared at previous pivot positions. This lists all subspaces.

Starting with elementary transvections, `subflags` takes a representative of each orbit under the current subgroup, storing a transporter $h_s$ to each point of the orbit. For an edge $g:s\to u$, $h_u^{-1}gh_s$ stabilizes the representative. Keeping at most twelve such generators gives a subgroup of the actual stabilizer.

Reducing the subgroup can increase enumeration, never lose coverage.

**Pure points and connectivity.** For a batch of right lists, `planes` computes bit sets indicating zero linear combination for each of the $3^8$ coefficient strings, coordinate by coordinate with disjoint plus and minus planes. Given coefficients $s$, row $j$ of the resulting matrix has combination coefficients $(s_i y_{ij})_i$.

A zero matrix discards a dependent basis. At the first nonzero row, test every subsequent row against zero, that row and its negative by looking up the differences. This is precisely the rank-one criterion and recovers the left point. For the $(4,5)$ run it also requires exactly 27 zero strings among all 6561 strings for the right list, equivalent to right rank five by nullity.

The program tests all $(3^8-1)/2$ projective coefficient strings except units already known. It applies the exchange exclusions, counts extra points and propagates connectivity seven times, enough on eight indices.

**Consistency.** The implementation `solve3` checks independence, reconstructs the product, verifies divisibility and takes the annihilator of $W+T(P)$ by elimination and back substitution.

Its scalar equations share all basis tangent variables. A nonzero pivot in the constant position alone would give a contradiction. For $(3,5)$ zero corrections suffice for 74,824 systems. The remaining 7240 pass with adjustment. The same consistency test is required on every $(4,5)$ survivor. This proves the theorem's pair-rank claim.

**Length consequence.** For a pure basis of a connected pair span of rank $r$, the sum of its two factor dimensions is at most $r+1$. Start with singleton components. When a pure sum joins $q$ components, the nonzero partial matrices have ranks $r_i\ge1$.

If the dimensions of the two combined spans drop by $u,v$ relative to the respective direct sums, concatenating minimal factorizations gives two matrices of ranks at least $\sum r_i-u$ and $\sum r_i-v$. Their product has rank at least $\sum r_i-u-v$ by the dimension of the intermediate space. Purity forces $u+v\ge q-1$, proving the component bound by induction.

Since $r\le L-c$, dimensions sum to at most $L+1$.

For a minimal detected tuple of length 13, order its dimensions. If the smallest is three, the next is at least five. A second dimension six would already force sum at least 15. With second dimension five the pair rank is at most eight, now excluded. If the smallest is four, the only options are $(4,4,c)$ with $4\le c\le6$ or $(4,5,5)$.

The latter would have a pair of rank at most eight in dimensions $4,5$, excluded by the second run. Two fours require pair rank at least nine by the assumed pair-rank floor, so $c=4$ and every pair has rank nine. Three dimensions of at least five exceed the sum bound.

Using the earlier length floors and the explicit endpoints gives

$$
16\le L_2^*\le28,\qquad 13\le L_3^*\le32.
$$

The ternary case in actual dimensions $(4,4,4)$ and pair ranks $(9,9,9)$ remains open here. A zero-target obstruction requires a separate check from the rank-63 multiplication lift. Concatenating decompositions frees the corrections on both sides, which can kill a relative obstruction.

## 8. Reproduction

Run the bundle from its directory with Python 3.11 or later on Linux with fork support.

```sh
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_bundle.py --root . --check
```

The primary replay reads the exact integer data in the certificate. It checks all listed lifts and traversals, including the two guarded ternary totals and adjusted mod-nine samples. The independent oracle shares only the data. It evaluates matrix units, contracts the explicit scheme and all 127 orbit witnesses in each of the three residue rings, and recomputes the three dual restrictions.

[BUNDLE_RECEIPT.json](BUNDLE_RECEIPT.json) records the checked outputs. The wrapper checks file coverage and digests, runs both mathematical programs and the mutation controls, and compares the resulting streams to the receipt. The replay writes no files in the bundle.
