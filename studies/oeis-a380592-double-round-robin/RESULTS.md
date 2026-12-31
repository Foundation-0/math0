# Exact counts and independent checks

For nine and ten teams the integers announced independently outside this package, on X and in the OEIS A380592 discussion, match the counts here exactly. For each of the two team counts the integer difference and bitwise XOR are zero.

Two separate C++ algorithms and a five-prime Chinese remainder reconstruction verify both values. The values for eleven and twelve teams are newly computed here.

The twelve-team value rests on a deterministic multi-limb GMP C++ run, 60 modular rotation checks, prime congruence checks for 12=2*6 and 12=3*4, and no-draw checks against A007080. It is not verified by full multi-prime CRT reconstruction; CRT uniqueness is claimed only through ten teams.

| Teams | Assignments finishing level | Comparison |
| ---: | ---: | --- |
| 1 | 1 | OEIS |
| 2 | 3 | OEIS |
| 3 | 27 | OEIS |
| 4 | 1083 | OEIS |
| 5 | 296081 | OEIS |
| 6 | 696779523 | OEIS |
| 7 | 16503494334993 | OEIS |
| 8 | 3439079361325736243 | OEIS |
| 9 | 6939097800033895442470737 | VERIFIED |
| 10 | 121040215950296718995771508111153 | VERIFIED |
| 11 | 16892685077134956432626821285067206614729 | Computed |
| 12 | 22118931088839191026886066750466929317175259380715 | Computed |

The [OEIS record](https://oeis.org/A380592/internal) starts at one team and lists eight terms. It links the [paper by Jehn, Habermann and Lavrov](https://arxiv.org/abs/2503.14509), [A053764](https://oeis.org/A053764) for all assignments and [A007080](https://oeis.org/A007080) for ties without draws. The record has no formula field. The values here make no claim of priority.

## The coefficient

A match contributes either two or three points in total. If all $n$ teams finish on $s$ points, exactly $n(s-2(n-1))$ fixtures were decisive. Write $C(n,h)$ for the count at $s=2(n-1)+h$. Then

$$
C(n,h)=[x_1^s\cdots x_n^s]\prod_{i<j}(x_i^3+x_ix_j+x_j^3)^2,
\qquad a(n)=\sum_{h=0}^{n-1}C(n,h).
$$

The square distinguishes venues. In increasing order of the first team's points the pairs of awards are $(0,6),(1,4),(2,2),(3,3),(4,1),(6,0)$ with weights $1,2,1,2,2,1$.

## Counting completions

Let $F(b)$ count completions for a labelled list of remaining point requests $b$ on $k$ teams. Choose one pivot. For each opponent $i$ choose a pair $(u_i,v_i)$, with $u_i$ going to the pivot. Keep rows whose $u_i$ sum to the pivot's request. Multiply the pair weights by $F((b_i-v_i)_i)$ and add. One team has one completion exactly when it needs zero points.

Every assignment has a unique row and a unique remainder. Relabelling the remaining teams bijects their completions, so `count.cpp` sorts the surviving requests before looking them up. For a group of tied opponents it lists only sorted pair choices. It restores their labelled orders by multiplying by the group factorial divided by the product of the six multiplicity factorials.

For a request $b_i$ with $g=2(k-1)$ games left, the number of wins lies between $\max(0,\lceil(b_i-g)/2\rceil)$ and $\lfloor b_i/3\rfloor$. The sum of wins must equal $\sum b_i-kg$. The program rejects states outside these bounds. It also discards negative requests and requests above $3g$.

Each removed team can reduce a request by at most six. For the original size $n$ set $L=\max(0,2(n-1)-6(n-k))$ and $U=\min(6(k-1),3(n-1))$. The sorted requests occupy at most $\binom{U-L+k}{k}$ slots. Their rank is $\sum_{i=0}^{k-1}\binom{b_i-L+i}{i+1}$ because adding the index makes them strictly increasing.

The main cost is looking up the children of many similar rows. With five to eight opponents the program saves row patterns by tie positions and pivot score, then sorts 16 children in parallel batches. Larger states with ten or more remaining teams use sparse maps. For 11 teams the serial run made 2,212,582,116 cache hits at seven remaining teams.

With three threads the 11-team run took 18 seconds. The 12-team run took 848 seconds and peaked at 4.52 GiB of resident memory. It recorded 35,919,923,694 hits at eight remaining teams. Timings depend on hardware and compiler options. The 12-team answer needs 164 bits.

### Integer bounds

For $k$ teams every coefficient and positive partial sum is at most $3^{k(k-1)}$. This fits in 64 bits through six teams and in 128 bits through nine. The program uses GMP integers above that and for final totals. Cache tags add two to a value or its high word, well within those bounds.

A row with $m$ opponents has total weight $9^m$. Multiplying by at most $2m$ before the exact division in a multinomial update fits in 64 bits for $m\le11$. Saved patterns have $m\le8$ and fit 32-bit weights. The largest dense rank uses fewer than $2^{32}$ slots.

## Counting prefixes independently

`forward.cpp` starts with all scores zero. A histogram records points already earned by active teams. Each entry carries the number of partial assignments with that histogram. The program finishes one team per step and builds the next layer. It calculates each tied group's award distribution by expanding the two individual fixtures per opponent and collecting equal monomials.

The pivot depends on the histogram. One may choose the lowest labelled team among tied candidates. For every history in that histogram, the distribution of next histograms is the same by relabelling. Choosing a pivot contributes no multiplicity. The final layer retains one team on the required score.

Each program has its own state encoding, transitions and arithmetic. The forward program uses primes 2147483647, 2147483629, 2147483587, 2147483579 and 2147483563 in that order. A modular update is bounded by $(9^9+1)2^{31}<2^{64}$. The tests verify primality by trial division and use the Chinese remainder theorem to recover each coefficient.

The product is 45671921168693645933699105804560590380377589537, larger than $3^{90}$. This proves uniqueness for all 55 coefficients through ten teams. For 11 and 12, the direct run gives the integers. The following independent checks cover specific coefficients exactly and every coefficient modulo small primes.

## Independent checks

The exhaustive test visits 1, 9, 729 and 531441 assignments at one through four teams. At five it joins the point vectors of two single rounds by matching complementary scores.

* $C(n,0)=1$ because every game must be a draw.

* For $C(n,1)$, write wins and losses as $w$ and $l$. Each team satisfies $2w-l=1$, hence wins at least once. There are exactly $n$ wins, so each team wins and loses once. Arrows from winners to losers form a permutation without fixed points. A cycle of length two has two fixture choices. A longer cycle of length $d$ has $2^d$. The endpoint program sums by the cycle containing the first team.

* With no draws each team wins $n-1$ times. Let $T(v)$ count single rounds with labelled win vector $v$. Reversing all winners gives the complementary vector, so $C(n,n-1)=\sum_v T(v)^2$. The program inserts one team at a time and counts choices of winners within each score group. It divides each histogram total by its number of labelled vectors before squaring per vector.

The no-draw counts match A007080 through 12 teams. Draw an arc from the home team to the visitor for every home win. Each team wins $n-1$ plus its outdegree minus its indegree. Equality therefore gives a directed graph with equal incoming and outgoing degrees at each vertex. Missing arcs specify away wins, so this is a bijection.

## A congruence at every score

Partition the teams into blocks of sizes that are powers of a prime $p$, including singletons. Rotate each block independently. The acting group has order a power of $p$, so every orbit except a singleton has size divisible by $p$. Thus the count for a given score equals the number of fixed assignments modulo $p$.

Within a block of size $b$, one outcome per nonzero cyclic distance specifies all fixed fixtures. Every team plays once at home and once away at each distance. With $h$ decisive distances each earns $2(b-1)+h$ internally, with $\binom{b-1}{h}2^h$ choices. Between two blocks a single outcome applies to every fixture in each direction, so the award per team scales by the opposing block size.

The rotation program uses the base $p$ digits of $n$ as block counts. At 11 and 12 teams it checks each score for $p=2,3,5,7,11$. These checks can detect errors, but a multiple of 2310 can pass all five.

For $n=pk$, choose $k$ equal blocks of size $p$. Every block must have the same internal gain $h$ since $0\le h<p$ and external points are multiples of $p$. The external results must form a tied tournament on the $k$ blocks. Conversely, these conditions suffice. Independent choices within the blocks give

$$
 C(pk,pj+h)\equiv C(k,j)\left(2^h\binom{p-1}{h}\right)^k\pmod p.
$$

Since $\binom{p-1}{h}\equiv(-1)^h$, summing over $h$ gives a geometric series with ratio $q=(-2)^k$. Its sum modulo $p$ is zero if $q\equiv1$ and one otherwise, since $q^p\equiv q$. Therefore $a(pk)\equiv0$ in the first case and $a(pk)\equiv a(k)$ otherwise. In particular $3$ divides $a(3k)$ and $C(11,h)\equiv(-2)^h\pmod{11}$.
