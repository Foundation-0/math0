# How much of the return trip has to be straight?

Take a uniformly random completed n = Nk step self-avoiding walk from zero on the square lattice. Mark times N,2N,…,kN and let M be the largest number of marks on a line. Write cₙ for the number of walks and μ for their connective constant. Splitting at a fixed time gives submultiplicativity, so log cₙ/n tends to its infimum log μ. North-east paths and nonbacktracking give 2 ≤ μ ≤ 3. Logs are natural.

The [marble walk files of 1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/46e23f648c7490c3a3cc8195a608437a1a4421e0/lean/Conjectures/Asides) use a straight run to certify many marks on a line. That costs roughly two lengths of the run because the walk has to get back. A bridge can pay for the ascent. The question I kept coming back to was why the descent had to stay on the line between successive visits.

## A strictly wider sufficient range

For every fixed positive integer N put

    x = μ^(−2N),    λ = x/(1−x),    ρ = (1+√(1+4λ))/2.

For b,d > 0 and t = floor(b log k), the following holds eventually.

    d + Nb log(μ/ρ) < 1    implies    Pr(M ≤ t) ≤ exp(−k^d).

Consequently liminf E[M]/log k ≥ 1/(N log(μ/ρ)). Since 0 < λ ≤ 1/3, we have 1 < ρ < μ. In particular d + Nb log μ < 1 is **not sharp**, and 1/(N log μ) cannot be a matching upper coefficient. The true growth of the mean remains open in this argument.

### Recover the cost of climbing

A bridge stays strictly above its starting level after the start and never exceeds its final level. Cut at every internal joint allowing two bridges. This gives a unique word in irreducible bridges, since the condition is that the past stays at or below the joint and the future strictly above it.

Here is the critical mass argument behind the construction. Concatenating equal-length bridges gives Bₙ ≤ μⁿ for their counts. The sum of μ^(−length) on irreducibles is at most one. Otherwise a finite subalphabet of mass above one, concatenated m times, gives exponential mass on only O(m) lengths. If the sum were below one, all bridge words together would have finite mass. Cut a strict half-space walk at its last highest site, then its last lowest remaining site and so on. Reflect alternate pieces vertically relative to their starts. These bridges have strictly decreasing positive heights by the strict start and last-extremum rule. The ordered pieces recover the walk. The mass of such lists is bounded by the product over heights of one plus the bridge mass there, finite if total bridge mass is finite. Cutting any walk at the first minimum, reversing the prefix and prepending one upward step to the weak suffix would then give finite walk mass. This contradicts cₙ ≥ μⁿ. This is the bridge normalisation argument, also given in [Duminil-Copin and Hammond, Lemma 2.2](https://arxiv.org/abs/1205.0401).

For any η > 0 choose a finite irreducible alphabet with total weight above one at weights μ^(−length) exp(η height). In m letters there are only O(m³) triples of length, height and final abscissa. Fix one m and a triple (l,a,z) for which the number P of words satisfies P μ^(−l) exp(ηa) ≥ 1. Concatenate any two, reflecting the second horizontally. This returns to the initial abscissa at height 2a in a fixed strip [−W,W]. Stack J pairs and add one upward step. The extreme levels are now unique. Take J the least positive multiple of N with H = 2aJ+1 ≥ N(t+1)+1. Then

    L = 2lJ+1,    F = P^(2J),    log F ≥ (L−1) log μ − η(H−1).

The ascent has length L = O(H) and H = Nb log k + O(1). The independent choices are letters we insert into a path. The unedited random walk has no assumed renewal points.

### Find many places for the edit

Fix a width limit f ≥ 1. Choose E ≥ W+fN with E+2 divisible by N. Every low walk with M ≤ t visits at least k/t columns. From its leftmost column partition the interval of visited columns into blocks of width B = 4E+6, ignoring the final remainder. Discard blocks containing either endpoint. Use the first A = max(0,floor(k/(tB))−2) remaining blocks. All choices of location and orientation below can use a fixed tie order.

Leave two margin columns at each end of a block. A highest site over its 4E+2 central columns has a horizontal edge since it is internal in time and cannot go up. If the edge is internal to the centre, orient it with 2E further central columns behind the first endpoint. This gives a flat edge with both endpoints at their column tops. If it points outward, name the last central and successive margin columns 0,1,2 in that direction. If column 1 is no higher, we again have a flat edge. Otherwise its top v has an outward edge since above and inward are unavailable. Column 2 has top T ≥ v. Equality gives a flat edge starting on column 1. If T > v its top has a downward edge for the same reason. For T = v+1 the edge from column 1 followed by this upward step gives a stair. For T ≥ v+2 use that last vertical edge as a wrap.

Translate and reflect into the coordinates below. For the stair set the origin at the first margin top, for the wrap set the zero level at T−2 with the last central column still 0. Columns −2E through 0 have tops at most zero, and column 1 has top at most zero except in the stair case where it is one.

|Kind|Removed segment up to reversal|Approach to (0,1)|Exit from column 1|
|---|---|---|---|
|Flat|(0,0), (1,0)|up|finish at (1,0)|
|Stair|(0,0), (1,0), (1,1)|up|finish at (1,1)|
|Wrap|(2,1), (2,2)|via (1,1)|from (1,2) go right|

From (0,1) go E steps left, climb a chosen bridge, then E right to (0,H+1). For a stair take one further step up. Cross to column 1, descend and take the indicated exit. The ascent lies between −E−W and −E+W. Its unique extreme levels leave the connectors free. Each replacement adds exactly

    Δ₀ = L + H + 2E + 2 = 2(l+a)J + 2(E+2)

steps. This multiple of N preserves every surviving outside mark phase, including after reversing an edit. A straight descent alone would give the sufficient range d + Nb log μ < 1 because log(c_{Δ₀}/F) ≤ H(log μ+η)+o(H). This removes the factor two from the straight out-and-back price.

### Recover some of the descent as well

For each edge from (1,y) to (1,y−1), 4 ≤ y ≤ H, either keep it or go iN left, one down, iN right, for 1 ≤ i ≤ f. Two adjacent detours revisit a site on their shared row. Nonadjacent ones use disjoint row pairs. Their leftmost abscissa is 1−fN, strictly to the right of the ascent, and they miss both landings. Hence this one-dimensional exclusion is exact for these rectangles. Each adds 2iN steps. Every original site in column 1 at levels 2 through H+1 is still visited at its old time modulo N, in either orientation. The H consecutive original times contain at least t+1 positive marked times.

With m = H−3 available edges, the total weight of these words charging μ per added step in the denominator is

    Z₀ = 1,    Z₁ = 1+λ_f,    Zₘ = Z_{m−1} + λ_f Z_{m−2},
    λ_f = x + … + x^f,      ρ_f = (1+√(1+4λ_f))/2.

Split on the first edge. Induction using ρ_f² = ρ_f+λ_f bounds Zₘ between ρ_f^m and (1+λ_f)ρ_f^m. Partition by the sum u of the chosen indices. Pick a largest weight class, of cardinality C. Then

    C μ^(−2Nu) ≥ Zₘ/(fm+1).

All FC choices now add the same Δ = Δ₀+2Nu. For fixed f, Δ = O(H), and

    log(c_Δ/(FC)) ≤ H(log μ + η − log ρ_f) + o(H).

No single length class can exceed Zₘ in weight. Thus the common-length restriction preserves exactly this exponential rate within the stated rectangle family. Taking the supremum over fixed f gives ρ. The block width is fixed **before** k grows.

### Recover the original walk

For each s ≤ A choose s blocks and one edit in each. The column interval does not change. Unedited blocks retain all their marked times modulo N and gain no sites. Detect exactly the edited blocks by a column containing more than t marks in the longer walk, still marking every N steps. In each detected block record the origin column, reflection, kind and time orientation, at most 12B possibilities. The top of column 1 is H+1 above the zero level, or H+2 for a stair. It recovers the vertical translation. The two endpoints occur uniquely and delimit the entire inserted word. Reading its ascending piece and its rectangles recovers both choices. Undoing the disjoint slices recovers the original path.

Now count images with tags and use c_{n+sΔ} ≤ cₙ c_Δ^s. For p = Pr(M ≤ t),

    p binom(A,s) (FC)^s ≤ (12B c_Δ)^s,
    p ≤ (A+1) (1+FC/(12B c_Δ))^(−A).

The second inequality sums after division. Under the strict hypothesis choose f large and η small so Nb(log μ+η−log ρ_f) < γ < 1−d for some γ > 0. Eventually the fraction inside the parentheses is at least k^(−γ). Since A has order k/log k, the logarithmic saving dominates k^d + log(A+1). Finally E[M] ≥ (t+1)(1−p) and b can approach the strict limit. This is a counting injection. Treating visits in distant columns as independent random events would not justify the product.

## A second use of finite memory

Let U_{N,j}(k) count walks with M ≥ k−j, H_N(k) = U_{N,0}(k) and R_N the limiting kth root of H_N(k). For fixed N ≥ 1 and integer j ≥ 0, the ordinary generating function of U in k is rational over the rationals.

* For k ≥ 2j+2 the qualifying line is unique. Two such lines share at least two marks. Three noncollinear marks at j = 1 show why a finite prefix needs its own count.
* Set L = N(j+1). Consecutive on-line marks in time are at most L steps apart. Orient the primitive direction v by its first nonzero coordinate, positive. Its lattice norm is at most L. Translate the spatially least on-line mark to zero. Write a word in spatial rank r, where rv may hold a mark. Start and end occupied. A run of L blanks would force a chronological jump too long to cross it.
* An occupied letter stores signed predecessor and successor rank offsets of magnitude at most L or source and sink flags. Store the ordered incoming unit steps ending there, of length (1+a)N, starting at the predecessor or the walk origin for the source. At the sink store the last bN steps too. Require internal scheduled marks and all positive scheduled times in the terminal piece to miss the line. Count misses a and b, rejecting totals above j. Give the letter weight z^(1+a+b), taking b = 0 away from the sink. The start is unmarked.
* Record each incoming footprint omitting its initial point except at the source. Include the sink tail without its first point. Detect repeats within each letter and across the last 2L ranks. Each recorded point is within distance L of its rank, and each chronological joint has exactly one owner.
* Check reciprocal references, one source, one sink and connectivity. Store the partition of the last L ranks by undirected connectivity through processed edges. Join before forgetting. Reject a component losing its last representative, since it can never reach another letter and the word must end occupied. At the end require one component and no dangling references. This eliminates detached cycles. Cap the mark counter at 2j+2 to enforce the prefix cutoff.

These finite data give a deterministic recogniser for each of finitely many directions. Following the single directed path and translating its start back recovers the walk uniquely. Blanks have weight one but bounded runs, so on useful states T(0) is nilpotent for the weighted transition matrix T(z). The accepting series is an entry sum of (I−T(z))⁻¹. Summing directions and restoring the finite polynomial proves rationality. It implies differential finiteness. No general converse from differential finiteness to algebraicity is used.

Perfect walks split into two perfect pieces at any marked cut. Thus H_N is submultiplicative, and 1 ≤ H_N(k) ≤ 4^(Nk) gives a finite nonzero radius 1/R_N. A reduced rational denominator has algebraic roots, so R_N is algebraic. The rational series and its growth constant are different objects. For j = o(k), splitting into fixed blocks of m marks leaves at most j imperfect blocks. Choosing their locations costs exp(o(k)) for fixed m, and their unrestricted choices and the remainder also cost exp(o(k)). The upper root is at most H_N(m)^(1/m). Take the infimum and use perfect walks for the lower bound. This root argument gives no rationality for growing j.

### Small spacings

The first three growth constants were already determined in the source. Their monic minimal polynomials are X−1, X−2 and X−3. Here is a short way to check dominance. For N = 1 the line forces straight continuation. For N = 2 the possible increments on each fixed line have a common absolute length and cannot reverse. The diagonal has two choices per block and the axis one. For N = 3 a nonaxial line uses permutations of a displacement of type (2,1), giving at most three choices, all attainable along a fixed positive direction with disjoint successive level intervals. On the axis the displacement is one or three in magnitude. A jump of three visits both skipped sites and a jump of one leaves no intervening site, so reversal is impossible. A short jump goes around a unit square. Two consecutive short jumps must use opposite sides. The long and short counts are bounded by the two-state update (l+s,2l+s) with rate 1+√2 < 3. The verifier counts the axial and nonaxial terms separately through k = 5.

## What is sharp in the two finite inequalities?

For m ≥ 2 marks, if each triple is collinear with probability at most p, the maximum occupancy X satisfies E binom(X,3) ≤ T = p binom(m,3) by counting all collinear triples. Under only this moment constraint, with any T ≥ 0, the exact optimum is

    min( m, min over 2 ≤ i < m of i + (T−binom(i,3))/binom(i,2) ).

Omit the inner minimum at m = 2. The discrete differences of binom(i,3) are binom(i,2), strictly increasing from i = 2. Each consecutive chord extended in both directions is a lower support on the integers. Inverting it gives the displayed upper bound. Between two consecutive budgets put mass (T−binom(i,3))/binom(i,2) at i+1 and the rest at i. Above the last knot take m. At (5,2) the optimum is 10/3. Attainment is for laws on integers. Geometric realisability by a uniform walk would be an additional condition.

The raw detour inequality in the source gives p_low ≤ s!/X₀^s with X₀ = (k−10t)/(24t c_{2(N(t+1)+2)}) when k > 10t > 0. The ratio (s+1)/X₀ chooses floor(X₀), tying the preceding integer at integral X₀. For N = 1, k = 10⁸, t = 2 the count c₁₀ = 44100 gives s = 47 and a bound below 10⁻¹⁸. This optimisation leaves the leading exponential cost unchanged.

### Switching

Use the two fixed directed shapes in the verifier, with 16 and 18 sites, in the list order of the source. Their digit pairs are coordinates. Assume a finite family F of simple walks stable under both directions of the labelled switches and windows with p+q+16 ≤ r, q ≥ 20. Let x,u count short and long starts in [p,p+q), and y,v count long starts in [r,r+q) and short starts in [r+2,r+2+q). A short at i and long at j become a long at i and short at j+2. The inverse moves the second start back two. The switch is assumed available for each such pair, as in the source.

Distinct occurrences have disjoint vertex intervals. The verifier checks all 66 relative starts by matching the common segment and testing simplicity of the union. All other starts between the edits shift by two. The inverse gives the reverse correspondence. Hence each scan changes by at most two, one net boundary crossing and one net change from the edited pair. This also explains the fibre count. For N > 1 each short slot has at least two replacements in the long footprint fixing every marked offset, with equality possible for even offsets at N = 2. For N = 1 the long slot has another path through its entire footprint. The two extra sites (2,1) and (2,2) have only one another and interior sites of the short path as neighbours. Any outside visit would have to pass an already used interior site to reach an endpoint. Thus each replacement is safe. Make the choices in temporal order. Every later slot is still present in a simple path and retains its own protection, so s slots give at least 2^s walks with the same marked set by first differing prefix.

Set R = xy, L = uv, Δ = R−L and m = ceil((q+2)/16). Then x+u and y+v are at most m. Counting labelled edges in both directions gives ΣR = ΣL ≤ m²|F|/2 since R+L ≤ m². For an edge to a primed walk,

    Δ−Δ′ = y(x−x′)+v(u′−u)+x′(y−y′)+u′(v′−v) ≤ 4m.
    ΣΔ² = Σ_edges (Δ−Δ′) ≤ 2m³ |F|.

Use indicators Iₜ with Mₜ = Σ R Iₜ = Σ L I_{t+1} for successive indices through h−1 and D Σ_{t=0}^{h−1} Iₜ ≤ 2h pointwise. These are the transport and sparsity hypotheses. Suppose D > 0, 2h ≤ q, h ≥ 1 and (Dh)² ≤ q. Since ΣΔ = 0, Mₜ−M_{t+1} ≤ Σ|Δ|/2. Average the telescoped bound over t. Cauchy–Schwarz gives, with a = m/q,

    D M₀ ≤ 2 ΣR + D(h−1) Σ|Δ|/4
         ≤ q² |F| [a² + (1−2/q) √(2a³)/4].

Already a ≤ 1/10 by checking q = 20,…,35 and adding 16. Dropping 2/q and bounding √(1/500) by 9/200 gives 17/800 in place of 1003. Retaining it gives **81/4000**. Check q = 20,…,99 by squaring with positive sides. For q ≥ 100 use a ≤ (q+17)/(16q) ≤ 1/11. At q = 19 even the packing estimate m ≤ q/10 fails. Whenever the good event supplies R ≥ α²q² and I₀ = 1, its fraction is at most (81/4000)/(Dα²). This disproves optimality of 17/800 as a sufficient constant under these hypotheses. No pattern frequency is estimated here.

## Two consequences with different inputs

**Separated triples.** Suppose classes of m separated marks have triple probabilities at most p. Since (X−2)₊³ ≤ 6 binom(X,3), Jensen gives E[X] ≤ 2+m p^(1/3), also valid for fewer than two marks. For separation w in walk steps split the marks into ceil(w/N) residue classes. Summing class maxima gives

    E[M] ≤ 2 + 2kw/n + k p^(1/3).

For clarity, the stronger rate uses additional inputs. Write E_a(n) = exp(a√log n). Assume eventually log cₙ−n log μ ≤ E_C(n) and Pr(diameter in maximum norm > n/E_c(n)) ≤ exp(−√n) for fixed C,c > 0. Use also the isolated-window and fixed-pattern estimates of the pinned walk files. Their application needs 2h ≤ q, q ≥ 20, 1 ≤ D ≤ h, (Dh)² ≤ q, diameter at 4h at most h/D except with probability exp(−√(4h)), and the same failure bound for each isolated pattern window. The latter follows from exponential pattern frequency at scale q with fixed α > 0. The three failure terms after gluing cost at most 3 exp(3E_C(n)−√(4h)) once the count bound covers earlier lengths as well.

Set γ = c/√2, v = √log n, h = floor(√n exp(−2γv)), D = exp(γv−4γ²)/4, q = ceil((Dh)²), w = 10q. The scale conditions hold eventually, w/n = O(exp(−2γv)), and 4D ≤ E_c(4h) since log(4h) ≥ v²/2−2γv and its square root is at least (v−4γ)/√2 for v ≥ 4γ. The gluing cost is at most 3/D eventually. The window estimate gives p ≤ (3+1003/α²)/D already with the original constant. Thus E[M] ≤ 2+O(k/E_{c/(3√2)}(n)). Separately on the good diameter event at n, at most 1+n/E_c(n) columns contain the marks, giving E[M] ≥ (1−o(1)) E_c(n)/N. Neither assumption is needed for the decorated descent.

**Perfect-event cost.** Let B_N count bridges and B_{N,r} their counts by primitive endpoint ray. Take any first bridge then k−1 independently chosen bridges on one ray. They meet only at joints and the marks align. The cut times and second piece recover the choices. For k ≥ 2 the power mean gives

    H_N(k) ≥ B_N Σ_r B_{N,r}^{k−1} ≥ B_N^k / D_N^{k−2},

where D_N ≤ N(N+1)/2 counts rays. Indeed all possible endpoints (x,y) with y > 0 have |x|+y ≤ N and the right parity, hence (x,y) = (i+j−N,i−j) with 0 ≤ j < i ≤ N.

The first-minimum cut above sends a walk of length N−1 to two unfolded bridges of total length N. Record their two sets of distinct positive spans, the second nonempty. Concatenate the bridges. The last visit to the height equal to the first span sum recovers the joint. Successive last visits to cumulative spans undo each unfolding. If pₕ counts these ordered pairs of sets with total span h then c_{N−1} ≤ Σₕ pₕ B_{N,h}^{height}. For q = exp(−t), t > 0, let F = ∏_{i≥1}(1+qⁱ). The generating function is F(F−1). Increasing the largest member of the second set makes pₕ nondecreasing, so pₕ qʰ/(1−q) ≤ F². By the decreasing integral comparison and log(1+x) ≤ x−x²/4 on [0,1], t log F ≤ 7/8. Take t = √(7/(4N)). For N ≥ 16, 3(1−q) ≤ 3t ≤ 1, so c_N ≤ 3c_{N−1} ≤ B_N exp(√(7N)). For 1 ≤ N ≤ 15 use B_N ≥ 2^(N−1) by an upward step and north-east continuation, giving log(c_N/B_N) ≤ (N+3)/2 ≤ √(7N).

For N ≥ 4, D_N ≤ 5N²/8 ≤ exp(4√N/3) by exp(y) ≥ e y at y = √N/3 and (65/24)^4 > 81·5/8. For N = 1,2,3 use the exponential series through degree three. With c_{Nk} ≤ c_N^k this yields

    −log Pr(M=k)/(Nk) ≤ (√7+4/3)/√N < 4/√N.

This finite estimate concerns the opposite tail. It supplies no upper bound of logarithmic order on the typical score.
