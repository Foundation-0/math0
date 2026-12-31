# Exact upper bound for the Kagome connective constant

30 December 2026

## Results

I obtain one strict improvement over the strongest rigorous upper bound I
located, on the Kagome lattice. The inequality is proved by the accompanying
finite certificates and the arguments below. Priority is a separate literature
question, covered in the [survey](PRIOR_ART_SAW_CONNECTIVE.md).

| Lattice | Certified upper, reduced | Exact decimal | Best previous upper located | Status |
|---|---:|---:|---:|---|
| Kagome | $16033823/6250000$ | **2.56541168** | $g(h) \approx 2.5674465$ | N1 |
| Honeycomb, sanity check | $748243567/400000000$ | $1.8706089175$ | $h=\sqrt{2+\sqrt2}$, exact | N0 |

Here $g(h) = (h+\sqrt{h^2+4h})/2$ with $h = \sqrt{2+\sqrt2}$ the exact
honeycomb connective constant, proved by Duminil-Copin and Smirnov. The
classical Kagome upper bound of Guttmann, Parviainen and Rechnitzer substitutes
this $h$ into their transfer theorem and gives $g(h)$.

Since $2.5674465 < g(h) < 2.5674466$, the improvement on Kagome exceeds
$0.00203482$. The most recent located compilation, Hernandez version 2 of
8 December 2026, uses the same $g(h)$ for Kagome in its Table 2, and its
Remark 8 notes that $g(h)$ lies well below what direct finite-memory automata
reach.

For clarity I use N0 for no improvement, N1 for a checked strict improvement
over the best located benchmark, and reserve N2 for an externally confirmed
result. No N2 claim is made. The honeycomb row is a sanity check: our automaton
bound exceeds the exact $h$, as any valid upper bound must. The search is
bounded by the accessible literature on the date above.

## 1. Growth and the positive-vector certificate

Write $c_n$ for the number of $n$-step walks from a fixed vertex with all
$n+1$ sites distinct. Both lattices here are vertex transitive. Cutting at step
$n$ gives $c_{n+m} \le c_n c_m$. For any fixed $s > 0$, writing $n = as+b$ with
$0 \le b < s$ gives $c_n \le c_s^a \max_{j<s} c_j$.

Taking roots proves existence of $\mu = \inf_{s>0} c_s^{1/s}$. Consequently the
series $\sum c_n x^n$ has radius $1/\mu$, and convergence at positive $x$ gives
$\mu \le 1/x$.

For a finite nonnegative matrix $A$, if $v_i > 0$ and $qAv \le pv$
componentwise, induction gives $A^r v \le (p/q)^r v$. Thus
$A^r{\bf 1} \le (p/q)^r v/\min v$ and
$\|A^r\|_\infty \le (\max v/\min v)(p/q)^r$.

Applying the norm bound to an eigenvector proves $\rho(A) \le p/q$. This works
for zero rows, transient states and reducible matrices. No eigenvalue estimate
or power-method convergence enters the proof. Every row inequality below is
checked in exact integer arithmetic, and every row is strict.

## 2. The spine automaton

Use the signed coordinate unit steps of the triangular lattice,
$(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)$ in axes meeting at 60 degrees, packed
as $x + 128y$. In the same coordinates delete the sites $x-y \equiv 2 \pmod 3$.
Color 0 has directions 0, 2, 4 and color 1 has 1, 3, 5. The remaining graph is
the honeycomb lattice.

Root the tip at color 0. A move changes color. Recentring at the new tip and
sending the backward edge to direction 0 uses an odd rotation, possibly with
reflection, and exchanges the two color roles.

The state is a simple path written backwards from the current tip in a local
frame. Its sites $P_0 = 0, P_1, \ldots, P_l$ are all known to have been
visited, and consecutive remembered sites are lattice neighbors.

For a move $d$ absent from the stored path, count the other neighbors of $d$ in
the stored path, excluding the old tip. Call the count $c \in \{0,1,2\}$.
Append the step and keep the longest recent path whose length plus the distance
back to its oldest vertex is at most $k = 28$.

Contacts are counted before shortening. A true contact between nonconsecutive
spine vertices is charged at most once, when its later vertex is reached.

The canonical word is the lexicographic minimum over the dihedral group of the
six directions. Each frame has a bijection between physical moves and local
moves, so the row sum with multiplicities is exact in that frame.

The list of move choices, including parallel choices, reconstructs the original
walk, which proves $c_n \le (A^n{\bf 1})_\varnothing$. Forgetting admits extra
walks, which only raises the bound.

States with the same sorted multiset of target IDs are merged, taking the
minimum certificate weight per class; this quotient preserves all path sums.

| System | Capacity $k$ | Reachable states | Row classes | Moves |
|---|---:|---:|---:|---:|
| Honeycomb and Kagome spine, shared | 28 | 553,991 | 433,787 | 913,739 |

Counts of moves with $c = 0, 1, 2$ are respectively 677,603, 205,116 and
31,020. The unweighted matrix gives the honeycomb sanity bound. The same moves
with the weights of section 4 give the Kagome input.

## 3. Kagome via conflicting detours

Kagome is the line graph of honeycomb. A rooted Kagome SAW is a sequence of
distinct honeycomb edges $e_0,\ldots,e_n$ with successive edges incident. For
$n > 0$, write down the shared vertex of each successive pair and coalesce
equal consecutive entries into runs.

The resulting $u_0,\ldots,u_m$ form a honeycomb SAW. A run has length one or
two by degree three, and two separate runs at one vertex would require four
distinct incident edges. The single edge at the change of runs joins the two
successive vertices.

Fix $0 < x < 1$ and weight each Kagome step by $x$. At an internal spine vertex
one can go directly from the incoming to the outgoing edge, or use the third
edge as a detour. The sum of their weights is $y = x + x^2$.

Two nonconsecutive adjacent internal spine vertices necessarily share their
third edge, so they cannot both take their detours. Such contact pairs form a
matching, since each internal vertex has just one free edge. For each pair the
two-vertex factor is reduced from $y^2$ to at most $x^2 + 2x^3$, a ratio
$a = (1+2x)/(1+x)^2$ with $0 < a < 1$.

For an $m$-edge spine with $m \ge 1$, let $C$ count these internal contacts.
After ignoring all additional restrictions the internal weight is bounded by
$y^{m-1} a^C$.

Endpoint choices cost only a uniform constant: two choices for the initial
shared vertex at the fixed initial edge, at most two ways to reach the first
spine edge, and at most four ways to finish at the last vertex. A single run
($m = 0$) contributes a finite polynomial. These data determine every original
sequence, so the bound counts all walks.

Let $D$ be the sum of the transfer contact counts along a genuine spine.
Contacts involving either endpoint contribute at most four in total. Every
other detected pair is included in $C$, hence $D \le C+4$ and
$a^C \le a^{-4} a^D$.

The constant 4 is sharp: exhaustive enumeration through $m = 18$ gives
$\max(D-C) = 0,0,0,0,0,1,1,1,1,2,2,2,3,3,2,3,4,4,3$ for $m = 0..18$, so the
value 4 is first attained at spine length $m = 16$.

It suffices to sum $y^m Z_m$, where $Z_m = \sum_\omega a^{D(\omega)}$ over
rooted honeycomb SAWs of length $m$.

## 4. The moment inequality

Take $r = 12$. Hölder's inequality for finite sums gives
$Z_m^r \le c_m(\mathbb{H})^{r-1} \sum_\omega a^{rD(\omega)}$. Use $B = 10^{13}$,
$b = 3741207282189$, and give a transfer with $c = 0,1,2$ integer weight
$B, b, \lceil b^2/B \rceil = 1399663192831$ respectively. Write $M$ for this
integer matrix.

At $x = q/p$, with $p/q = 2.56541168$, the verifier checks

$$B\,[p(p+2q)]^r \le b\,(p+q)^{2r}.$$

Thus each move weight divided by $B$ dominates $a^{rc}$, and the rounding of
$b^2/B$ is upward, the safe direction. The sum on the right in Hölder is
bounded by $((M/B)^m{\bf 1})_\varnothing$ by the same injective lifting as
above.

For the supplied vector $w$ the verifier establishes $QMw \le PBw$ with
$P = 18253858122229$ and $Q = 10^{13}$. Let $H = 18477590650226$ and
$J = 10^{13}$. Using $h < H/J$ from section 5,

$$\limsup_m (y^m Z_m)^{r/m} \le y^r h^{r-1} P/Q < 1,$$

where the final strict test is $[q(p+q)]^r H^{r-1} P < p^{2r} J^{r-1} Q$. The
root test proves convergence of the Kagome walk series at $x$, which proves
$\mu \le p/q$.

The normalized weighted matrix acts on honeycomb spines; the Kagome growth per
physical step follows from the generating function and the moment inequality.
Losing the distinction between these two lengths would invalidate the argument.

## 5. The exact honeycomb input and rational comparisons

The exact value $h = \sqrt{2+\sqrt2}$ is the theorem of Duminil-Copin and
Smirnov, proved with the parafermionic observable. Only two consequences are
used here, both checked in integers.

First, the rational bracket

$$\frac{18477590650225}{10^{13}} < h < \frac{18477590650226}{10^{13}},$$

where each side is tested by nested squaring: for positive $p, q$ on the branch
$u = p^2 - 2q^2 > 0$, the sign of $u^2 - 2q^4$ determines which side of $h$
contains $p/q$.

Second, the comparison with $g(h)$ uses that $z^2/(z+1)$ is strictly increasing
for positive $z$, since $g(h)$ is the positive root of
$\lambda^2 = h(\lambda+1)$.

The verifier checks $p^2 J < H_-\, q(p+q)$ for the Kagome bound, where
$H_-/J$ is the lower bracket endpoint. At $z = 25674465/10^7$ the corresponding
right minus left difference is $78995540046250000000$, and at $25674466/10^7$
it is negative, which justifies the decimal comparison without approximating a
radical.

Our honeycomb automaton bound $748243567/400000000$ is also tested against $h$
and exceeds it, the N0 sanity check.

## 6. Verification

Two verifiers ship with this study and share no code. `verify_kagome_saw.py`
reconstructs the transfer in packed base-128 coordinates with dihedral
canonical forms. `independent_kagome_recheck.py` uses sum-0/1 triples, axis
words, L1 graph distance tested against breadth-first search, and greedy
first-occurrence relabelling.

Both read only `certificates/bounds.json` and the two weight vectors, use only
`int` and `Fraction`, and contain no float literals, no true divisions and no
bare assertions.

Between them they check $553{,}991 \times 2 = 1{,}107{,}982$ row inequalities,
all strict. The minimum residuals are $237270335000$ (honeycomb) and
$11105900350000000000000$ (weighted).

The tightest row ratios from the same vectors are $3920013443/2095581501$ and
$4945950549/2709537083$, so the certificates sit close to optimal for their
policies. The tightest Kagome value the same vector supports, with $b$, $r$ and
$H/J$ unchanged, is $2.565411679140130$.

Both verifiers also enumerate walks directly. Honeycomb counts agree with the
known sequence through length 16 and with $(A^n{\bf 1})_\varnothing$ through
length 32.

Kagome counts $1,4,12,32,88,240,652,1744,4616,12208,32328,85408$ are reproduced
through $n = 11$ by brute force, by a second enumeration via runs, and by an
injective lift into spines with a per-spine polynomial bound.

The transfer contact count $D$ matches its geometric definition on every
enumerated spine through $m = 18$, internal contacts form a matching, and the
Hölder and tilted-sum inequalities hold exactly for $m \le 18$.

The primary verifier additionally pins the unweighted and contact-weighted path
sums through $n = 12$ against both hard-coded known answers and a geometric
enumeration, so under-counting faults cannot pass silently.

Reproduction is CPU only, with three flag combinations per script:

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
sha256sum -c SHA256SUMS
python3 -I -B verify_kagome_saw.py
python3 -I -O -B verify_kagome_saw.py
python3 -I -B -W error verify_kagome_saw.py
python3 -I -B independent_kagome_recheck.py
python3 -I -B mutate_kagome_saw.py
```

All three runs of each script exit 0 with empty stderr and byte-identical
stdout, captured in `verification.txt`, `independent_verification.txt` and
`mutation_audit.txt`.

The mutation suite injects 110 faults, covering JSON and parameter faults,
radical tests, weight and row faults, graph shape faults, the capacity guard,
zeroed contact factors, under-counted path sums, source edits to counting and
canonicalization, and thresholds tightened to $10^{-20}$ below the exact
optimum. All 110 are rejected, with zero survivors.

`SHA256SUMS` seals every file, and `verify_kagome_saw.py --check-sha256`
rechecks it.
