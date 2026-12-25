# Sharp threshold for simultaneous minimum–maximum multiplicity avoidance

Let $N,k\ge1$. A word over $\{0,\ldots,N-1\}$ is admissible
if every nonempty contiguous factor contains its minimum and its
maximum at most $k$ times each. Its maximum possible length is

$$
M(N,k)=(k+1)^{\lfloor N/2\rfloor}
      +(k+1)^{\lceil N/2\rceil}-2.
$$

For each split $N=a+b$, the Lean theorem `Extremes.cut` proves
$|w|+2\le(k+1)^a+(k+1)^b$. For $N=2r+b$, where $b\in\{0,1\}$,
`Extremes.sharp` proves that a recursively constructed admissible word
has length $(k+1)^r+(k+1)^{r+b}-2$ and bounds the length of every
admissible word. This also includes the empty alphabet at $r=b=0$.

## Proof

Each letter $i$ is encoded by its ascending and descending ranks
$(i,N-1-i)$. Their sum plus one is $N$. For a rank $d$, the scanner
counts letters of rank $d$ since the most recent strictly smaller
rank, imposing the cap $k$ at every prefix. A factor whose minimum is
$d$ lies in one such segment, and if the count in a segment exceeds
$k$, the segment up to the offending occurrence is a factor with
minimum $d$. Applying this argument to both rank projections gives
the stated factor condition.

If $C_d$ counts ascending ranks strictly below $d$, the scanner
implies $C_{d+1}+1\le(k+1)(C_d+1)$, hence
$C_d+1\le(k+1)^d$. The analogous descending count and the relation
between the two ranks partition the word for any split $a+b=N$.
Taking $a=r$, $b=r$ or $r+1$ yields the desired bound.

Start with $W_0=\epsilon$ and $W_1=0^k$. To obtain $W_{N+2}$,
shift every letter of $W_N$ by one to form $V$, then set

$$
W_{N+2}=(V\,0\,(N+1))^k V.
$$

The shifted copies preserve the avoidance condition and the inserted
extrema occur $k$ times each, with the new outer letters separating
the repetitions of interior ranks. The recurrence multiplies
$|W_N|+2$ by $k+1$. The proof checks legality of this construction and
its length, so the split bound is attained.

The oracle computes the optimum independently by tracking the
extrema and their multiplicities in every distinct suffix state.
It also checks every contiguous factor of the constructed words.

Publication priority remains unconfirmed.

## Verification

An `Init`-only Lean 4.36.0 proof compiled with warnings treated as errors and passed kernel replay in both ordinary and fresh environments. All 11 theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The theorems `Extremes.proj` and `Extremes.size` omit `Classical.choice`. Source audit found zero proof placeholders, custom axiom declarations or native decision calls. The Python oracle contains zero assertion statements and uses exact arithmetic throughout. All three execution modes produced identical successful output. Checks cover 26 exhaustive parameter pairs, 125 additional construction checks, 49 one-symbol extension rejections and 12 single-extremum violation controls per execution.

Run the following from the study directory with Lean 4.36.0 and Python 3.

```sh
set -e
build_dir=$(mktemp -d)
export LEAN_PATH="$build_dir"
lean -DwarningAsError=true -o "$build_dir/MinmaxMultiplicityAvoidance.olean" MinmaxMultiplicityAvoidance.lean
lean -DwarningAsError=true AxiomAudit.lean
leanchecker -v MinmaxMultiplicityAvoidance
leanchecker --fresh MinmaxMultiplicityAvoidance
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
sha256sum -c SHA256SUMS
```
