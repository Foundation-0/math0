# Mixed rings of arbitrary length

A **cell** is a finite simple source graph with an oriented edge $LR$ deleted.
Choose $m\ge 2$ disjoint cells, allowing repetition and either orientation.
Add edges $R_j L_{j+1}$ with indices taken cyclically. The resulting ring $G$
has the sums of the source orders and source edge counts. A nonbridge cut in
each connected source gives a connected ring. The calculation also allows
bridge cuts without assuming connectivity of the result.

The finite enumeration and the comparison below imply that **every such
ring** built from the following sources satisfies

$$
4^{|V(G)|}D_4(G)^2\le 2^{|E(G)|}i(G)^2.
$$

* Connected graphs of orders 5 through 11 with degrees in $\{4,5,6\}$.
* Connected 5-regular graphs of orders 12 and 14.
* 4-regular graphs of any order and cycles of length at least 6.

All choices can be mixed. This implies $D_4\le i$ whenever the average
degree is at most four. Dense rings alone need not satisfy the degree budget.
For example, two cut $K_6$ cells and one cut $C_6$ give a connected
18-vertex, 36-edge ring with $D_4=452$ and $i=1045$. The executable checks
these two counts both by transfer and by all $2^{18}$ subsets.

The comparison argument is elementary. Coverage of the finite source
classes depends on nauty's generator and the C++ checks. This leaves
arbitrary cores unresolved.

## Boundary states

For one cell write $s=e-2n$ using the **source** edge count and order, and
$c=2^{s/2}$. The table $U$ counts independent sets by membership of the left
and right terminals, in order absent, present. The table $V$ counts subsets
$D$ for which each nonterminal outside $D$ has at least four neighbours in
$D$. A terminal is in one of three states, in this order.

1. Inside $D$.
2. Outside $D$ with at least four neighbours in $D$.
3. Outside $D$ with exactly three neighbours in $D$.

Discard subsets with a terminal outside $D$ having fewer than three
neighbours in $D$. Rows refer to $L$ and columns to $R$. The compatibility
matrices on a new edge are

$$
A=\begin{pmatrix}1&1\\1&0\end{pmatrix},
\qquad
B=\begin{pmatrix}1&1&1\\1&1&0\\1&0&0\end{pmatrix}.
$$

State 3 needs the opposite endpoint in state 1. Thus $i(G)$ and $D_4(G)$
are respectively the traces of $U_1 A\cdots U_m A$ and $V_1 B\cdots V_m B$.
A consecutive pair can be treated as a single block with tables $U_1 A U_2$
and $V_1 B V_2$ and surplus $s_1+s_2$.

## Local inequalities and why they suffice

Use entrywise comparison and the fixed matrices

$$
P=\frac13\begin{pmatrix}3&0\\1&2\\0&3\end{pmatrix},
\quad H^T=\begin{pmatrix}1&1&0\\0&0&1\end{pmatrix},
\quad T=\begin{pmatrix}2&33\\1&32\end{pmatrix}.
$$

| Test | Inequality |
|---|---|
| Open | $B V P A \le c P A U A$ |
| Interior | $B V P T \le c P A U T$ |
| Close | $A^2 H^T V P A^2 \le c A^2 U A^2$ |

The columns of $A$ generate the cone $x_0\ge x_1\ge 0$. The columns of $T$
generate its subcone $x_0/2\le x_1\le 32x_0/33$. Open implies interior.
For every nonnegative vector $x$, the vector $A U x$ lies in the subcone.
Indeed, put $z=Ux$. Deleting the left terminal from an independent set gives
$z_1\le z_0$. Conversely, erase its selected neighbours and add the terminal.
There are at most $2^5$ preimages because its degree in the cell is at most
five. The right terminal is nonadjacent to the left, so its weight is
preserved. Thus $z_0\le 32z_1$, giving the claimed bounds on $(z_0+z_1,z_0)$.
The same reasoning holds for a block of consecutive cells with its two free
terminals.

Suppose the first block passes close, the last passes open, and all
intervening blocks pass interior. First replace the last $B$ in the trace
by the entrywise upper bound $P A H^T$. Apply open to the last block, since
each column of $A H^T$ belongs to the larger cone. Work right to left
through the intervening blocks, applying interior. All matrices are
nonnegative, so each replacement is an upper bound. With
$X=U_2 A U_3\cdots A U_m$ this gives

$$
D_4(G)\le \left(\prod_{j=2}^m c_j\right)
\operatorname{tr}(H^T V_1 P A X A).
$$

Here $X=A Y A$ for some nonnegative $Y$. To see this, fix an independent set
on the path of blocks 2 through $m$ with the two free terminals removed.
Each terminal is either free to be added or blocked by a neighbour.
These are the two columns of $A$. The terminals are nonadjacent even for a
one-cell path. Count the four pairs of conditions in $Y$. By cyclicity,
the trace is $\operatorname{tr}(A^2 H^T V_1 P A^2 Y)$.
Close bounds this by $c_1\operatorname{tr}(A^2 U_1 A^2 Y)=c_1 i(G)$.
Multiplying the $c_j$ and squaring proves the desired inequality.

## Choosing the first and last blocks

The finite checks found just two kinds of exceptions to passing both open
and close.

* A cut $K_6$ passes open and fails close. Its tables are
  $U=\bigl(\begin{smallmatrix}5&1\\1&1\end{smallmatrix}\bigr)$ and
  $V=\bigl(\begin{smallmatrix}11&1&4\\1&1&0\\4&0&0\end{smallmatrix}\bigr)$.
  Two together pass close as one block, which the executable checks.
  The two-cell ring has $D_4=420$ and $i=57$, with $420^2\le 2^6 57^2$.
* Twelve oriented cuts of order 11, giving five distinct triples $(U,V,s)$,
  pass close and interior but fail open. The executable checks every ordered
  pair of these five types, including repeats. Each pair passes open as one
  block and its two-cell ring satisfies the desired squared inequality by a
  direct trace comparison.

If some cells pass open and others fail it, rotate to put a passing cell
last followed cyclically by a failing cell first. If all pass open, start
with any cell that passes close. The remaining cases consist entirely of one kind
of exception. For length two use the explicit pair checks above. For length
at least three group two consecutive cells as the first block for the
$K_6$ case, or the last block for the second case. This proves coverage for
every length, with no bound on the number of changes of cell type.

The two unbounded source families pass analytically.

* For a 4-regular source, $c=1$ and $V$ is $U$ embedded at states 1 and 3,
  with a zero row and column at state 2. Indeed the outside set must be
  independent in the cut graph. Then $H^T V P=U$ and $B V P\le P A U$.
* For a cycle source of order $n\ge6$, $s=-n$ and only the all-inside
  choice contributes to $V$, at its top left. The entry $U_{00}$ counts
  independent sets of a path on $n-2$ vertices. This is $F_n$ for
  $F_1=F_2=1$, and $F_n\ge 2^{n/2}$ by $F_6=8$, $F_7=13$ and
  $F_{n+2}\ge 2F_n$. Thus $cU_{00}\ge 1$ suffices for both tests by direct
  substitution.

## Reproduction

Use Bash, a C++17 compiler supporting the GCC bit-count builtins and nauty
2.8.9 `geng` on PATH. The last generation is the most expensive. Already
generated graph6 streams can be reused, including concatenated shards of
one order. Run the order-11 stream as a whole so the program compares all
five exceptional types against each other.

```bash
set -eo pipefail
g++ -std=c++17 -O3 -march=native -Wall -Wextra -Wpedantic -Werror transfer.cpp -o /tmp/k4-transfer
for n in 5 6 7 8 9; do geng -qcd4D6 "$n" | /tmp/k4-transfer --direct; done
for n in 10 11; do geng -qcd4D6 "$n" | /tmp/k4-transfer; done
for n in 12 14; do geng -qcd5D5 "$n" | /tmp/k4-transfer; done
```

For a quick check without nauty, compile as above and feed the five graph6
sources responsible for both kinds of exceptions.

```bash
printf '%s\n' 'E~~w' 'JCdcrIYXVo?' 'JCdbMMw]Dp?' 'JCdbJNWmDp?' 'JQhTV`[jal?' | /tmp/k4-transfer --direct
```

This gives `graphs=5 oriented_cuts=232 direct=232 K6_exceptions=30 interior=12 types=5 failures=0`.

Full replay output in increasing order of source size follows.

```text
graphs=1 oriented_cuts=20 direct=20 K6_exceptions=0 interior=0 types=0 failures=0
graphs=4 oriented_cuts=108 direct=108 K6_exceptions=30 interior=0 types=0 failures=0
graphs=29 oriented_cuts=966 direct=966 K6_exceptions=0 interior=0 types=0 failures=0
graphs=274 oriented_cuts=10514 direct=10514 K6_exceptions=0 interior=0 types=0 failures=0
graphs=5693 oriented_cuts=249550 direct=249550 K6_exceptions=0 interior=0 types=0 failures=0
graphs=194917 oriented_cuts=9625528 direct=0 K6_exceptions=0 interior=0 types=0 failures=0
graphs=9036436 oriented_cuts=497004012 direct=12 K6_exceptions=0 interior=12 types=5 failures=0
graphs=7848 oriented_cuts=470880 direct=0 K6_exceptions=0 interior=0 types=0 failures=0
graphs=3459383 oriented_cuts=242156810 direct=0 K6_exceptions=0 interior=0 types=0 failures=0
```

A zero exit status means every table passed the stated tests or a checked
exception case. Compare the graph and oriented cut counts too. The program
consumes graph6 and does not establish completeness of its input. Across
these runs there are 12,704,585 sources and 749,518,388 oriented cuts. Cuts
of a fixed representative are counted even when related by automorphisms.

### Counting and cross-checks

The fast method traverses subsets $S$ of the uncut source in increasing
vertex order. Use $S$ as the independent set for $U$ and the complement of
$D$ for $V$. For each $v\in S$, count neighbours outside $S$ in the source.
A count of 4 is tight and a count of 3 is deficient. Counts never increase
as $S$ grows. Prune if a count falls below 3, more than two vertices are
deficient or two deficient vertices are nonadjacent. Only the endpoints of
a single edge can receive external help. These prunings also preserve every
independent set of every cut graph, since in the source its only possible
induced edge is the cut and all source degrees are at least four.

* For $U$, independent subsets of the source give all entries except the
  one with both endpoints present. The latter counts subsets inducing
  exactly the deleted edge.
* For $V$, if only one endpoint is in $S$, it loses one neighbour in $D$
  on deletion. A tight endpoint then needs help. If both are in $S$, the
  counts do not change, and any deficient vertices must lie among the two.
  These cases give the entries in `Census::tables`.

`--direct` deletes each oriented edge and recomputes every entry from all
subsets without pruning. The run uses this check on all 261,158 oriented
cuts through order 9 and automatically on the 12 interior exceptions.
The code tests the two-cell clique case and the mixed ring on every run.

The program uses $3P$ and squares nonnegative entries to compare against
$2^s$ exactly. For a single enumerated source, $0\le s\le14$ and each
table sums to at most $2^{14}$. A test entry before squaring is at most
$99\cdot 2^{14}$, using the largest coefficient of the interior test.
For the interior pair checks the code requires each table sum at most 256
and $s\le5$ per cell. A combined table then sums to at most $2^{16}$ and
the open test contributes a factor of at most 3 before squaring. These
bounds keep the scaled comparisons within signed 64-bit integers.
