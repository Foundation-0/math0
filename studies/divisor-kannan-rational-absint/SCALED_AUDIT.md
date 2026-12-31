# The scaled Kannan sketch

**N0 · Source.** The [three-page PDF](https://math.hawaii.edu/~bjoern/scaled-kannan.pdf)
returned HTTP 200, 226827 bytes, SHA-256
`9a722a44bda9e2394ebf8bad954cd6225e8523a9f6eb03890f66505246250c97`.
The December 2026 sketch *If P = NP then SUBEXP ⊈ P/poly* has no author byline. It cites R. Kannan (1982).
**OBSTRUCTION.** Its objects are Boolean circuits and truth tables. No lattice,
norm, distance, packing density or reduction to a geometric optimization problem
is specified. There is no shortest-vector, covering-radius or Cohn–Elkies
constant in this result.

## N0 · Exact operator and assumptions

All logs are base 2. Let $\ell=\lceil\log n\rceil$, $s=2^{\ell^2}$,
$m=2\ell^2$ and $N=2^m=s^2$. Size counts AND, OR and NOT gates with fan-in
at most two. We use unary NOT, binary AND/OR, input projections, and no free constants. For each $n\ge256$ the operator maps the set of functions
realizable by at most $s$ gates to the **lexicographically least missing
$N$-bit truth table**, then evaluates it on the first $m$ input bits
. The published count is
$(12s^2)^s\le2^{s(2\log s+4)}<2^{s^2}$, using $m\le s$ and $s\ge16$.
One can make the output last by dropping dead gates and padding with identity
gates $x\land x$. A circuit on $n$ inputs for this slice would restrict to
one on $m$ inputs by replacing unused inputs with the first input, avoiding
any need for free constants.

**Conditional theorem.** If P = NP, the resulting language is in
$\mathrm{DTIME}(n^{O(\log n)})$, yet for every such $n$ its size exceeds
$s\ge n^{\log n}$. Checking a guessed circuit against an explicit table is
polynomial in $N+s$ with unary $s$. In general the witness takes
$O(s\log(m+s))$ bits, which becomes $O(s\log s)$ here. Thus Hard is in coNP,
hence P under the hypothesis. Ext asks whether a given prefix has a Hard
completion, with unary $N,s$. It then belongs to NP, hence P by a second use
of the hypothesis. Each of the $N$ prefix decisions tries 0 first, preserving
extendibility. Total time is polynomial in $s$ .

For any fixed $k$, $n>2^k$ gives $s>n^k$. Consequently QP and SUBEXP escape
P/poly, NSUBEXP escapes nonuniform NC¹, and even infinitely-often polynomial
size fails for this language, all under the same hypothesis. Without it the
sketch gives QP with a $\Sigma_2^p$ oracle for Ext. It does not settle P vs NP.
Remark 6 extends the conditional construction to time-constructible
$n\le s\le2^{n/2}$, including $n^k$ and the exponential endpoint. Use
$m=\lceil\log(s^2)\rceil$ to make this integral, with $s^2\le N<2s^2$
.

## N1 · Smaller tables by counting rooted circuits

This is a derivation relative to the sketch. No literature priority is claimed.
For integers $s\ge2049$ and $1\le m\le s/128$, the number $F(m,s)$ of
realizable functions satisfies

$$\log F(m,s)<s(\log s+3/2).$$

1. Choose a minimum-size circuit for each function. For $k\ge1$ gates its
   output is a gate. All gates compute distinct functions, since a later
   duplicate could be replaced by an earlier wire. A binary gate with identical
   predecessors could also be eliminated. Label the output 1. The other labels
   give $(k-1)!$ distinct descriptions, since any automorphism fixing inputs
   preserves functions and hence fixes every gate. At each gate there are
   $v=m+k-1$ possible other wires, so at most $v+2\binom v2=v^2$ local
   descriptions. Counting cyclic descriptions as well only increases the bound.
2. Put $D=(m+s-1)^2$, $B=D^s/(s-1)!$. Including the input projections,
   $F\le m+\sum_{k=1}^s D^k/(k-1)!\le3B$. The backwards ratio is
   $(k-1)/D\le1/s$, and $B\ge m$.
3. With $c=11/4$ one has $s!\ge(s/c)^s$ by induction, since
   $(1+1/j)^j\le\sum_{i\ge0}1/i!\le8/3+5/96<c$ for $j\ge1$.
   With $d=129/128$, $d^{2048}>3\cdot2048$ and
   $d>2049/2048$ imply $3s<d^s$ by induction. Thus
   $3B\le3s(cd^2s)^s<(cd^3s)^s$. The final comparison is exact,
   $(cd^3)^2=557601113189241/70368744177664<8$.

For $q=\lceil\log s\rceil\ge12$ take
$m_* = \lceil\log(s(2q+3))\rceil-1$. Then
$s(q+3/2)\le 2^{m_*}<s(2q+3)$. The required wire bound follows from
$m_*\le q+\lceil\log(q+2)\rceil\le2^{q-1}/128<s/128$.
At $q=12$ the middle inequality is equality and its left side increases by
at most two per increment while its right side doubles.

**OBSTRUCTION · Scope of tightness.** When $s=2^q$, one has
$m_*=q+\lceil\log(q+2)\rceil$ and $2^{m_*-1}\le s(q+1)$.
Even the last summand $B$ at any positive dimension is at least
$(s/2)(2s)^s$, by pairing $j$ with $s-j$ in $(s-1)!$. Thus dropping
one more input bit cannot be justified by this particular count.
This says nothing about the actual maximum circuit complexity there.

| $\ell$ | Input lengths | Published $m$ | New $m_*$ |
|---:|---:|---:|---:|
| 5 | 17–32 | 50 | 30 |
| 6 | 33–64 | 72 | 42 |
| 7 | 65–128 | 98 | 55 |
| 8 | 129–256 | 128 | 71 |

For $\ell\ge8$, $2\ell^2\le2^{\ell-1}$ by induction. Thus the original
dimensions fit continuously from **98**, and the new ones from **42**.
The original fails at 97, the new one at 41. The shorter table also fits
30–32 before the next jump. For a language with either earlier cutoff, define
the corresponding slices there instead of the sketch's empty slices.

**N1 · Conditional exponential schedule.** For $n\ge15$ put
$h=n-\lfloor\log n\rfloor+1$, $t=\lfloor2^{n+1}/(2h+3)\rfloor$.
At 15, $t=2259$. From 16 on, $t\ge\lfloor2^{n+1}/(2n+3)\rfloor\ge3744$
and $t\ge n$ by induction. Since $h+3/2>n/2\ge2^{n-h}$, $t\le2^h$.
Hence $t(\lceil\log t\rceil+3/2)\le2^n$, so $m_*(t)\le n$.
The schedule is computable by integer arithmetic in polynomial time in $n$.
The same conditional search gives a language in E outside
$\mathrm{SIZE}(t)$, improving Remark 6's exponential endpoint.

## N0 · Finite replay and controls

`check_scaled()` in `verify_divisor_kannan_exact.py` checks the rational
induction constants, bucket boundaries, direct factorial comparisons at four
sizes, and the exponential schedule through 256. The arguments above supply
the infinite tails. On two inputs, unrestricted ordered circuit enumeration
and an independent enumeration of sets of distinct wire functions both give
2, 6, 14, 14, 16 reachable tables at gate budgets 0 through 4. At budget 3
the two missing tables are 0110 and 1001. The four other weight-two tables
are easy controls at the same dimensions and budget. Prefix search returns
0110, and budget 4 leaves no missing table. Twelve mutations test constants,
cutoffs, dimensions, viability and lexicographic order. No large Hard oracle
was run.
