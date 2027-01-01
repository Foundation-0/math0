# Bipartite Ramsey multiplicity for an even number of rows

**Status:** Lean-kernel checked for the 68 theorems listed in `manifest.json` (Lean 4.36.0, `Init` only; axioms limited to `propext`, `Classical.choice`, `Quot.sound`), with an exact-integer Python verifier replaying the counts. Not peer reviewed and not independently replicated beyond the CI workflow `.github/workflows/even-row-bipartite-ramsey-multiplicity-ci.yml`.

Let $M_{2k}(n,t)$ be the minimum number of monochromatic copies of $K_{2,t}$ in a red–blue colouring of $K_{2k,n}$. The two-vertex part lies on the $2k$ rows. We take $k\ge 1$, $n\ge 0$ and $t\ge 2$. Each copy is counted once.

We prove a lower bound for every even number of rows. **A single explicit colouring at each width attains the minimum for every target size** in the ranges below.

| Rows | Widths covered | Minimum | Lean theorem in `EvenRows` |
| --- | --- | --- | --- |
| 10 | $0\le n<10$ | Short table below | `Ten.exactTenAll` |
| 10 | $n\ge 10$ | $L_k(n,t)$ | `Ten.exactTenAll` |
| 12 | $n\ge 12$ | $L_k(n,t)$ | `Twelve.exactTwelve` |
| 14 | $n=14,15,16$ or $n\ge 18$ | $L_k(n,t)$ | `Fourteen.exactFourteen` |

In the three ranges with minimum $L_k$, **every** rectangle minimizer simultaneously minimizes all the higher multiplicities. Each namespace has an `optimal_iff` theorem. We leave width 17 at fourteen rows unresolved.

## The lower bound

Put $N=2k(2k-1)$, $K=k(k-1)$ and $P=4k-2$. Write $nK=Nq+s$ with $0\le s<N$. The ordinary convexity bound is

$$
F=N\binom qt+s\binom q{t-1}.
$$

Set $L_k(n,t)=F$ unless $n=Pu+4j+1$ with integers $u\ge0$ and $1\le j\le k-2$. In that case set $m=(k-1)u+j$ and

$$
L_k(n,t)=F+\left(k\min(j,k-1-j)+[k\text{ and }j\text{ both odd}]\right)\binom{m-1}{t-2}.
$$

The brackets denote an indicator. The correction may vanish when the binomial coefficient is zero. `plainBound` and `residueBound` prove $M_{2k}(n,t)\ge L_k(n,t)$. The latter uses $d=k-1$. The coefficient first occurs in one residue class at six rows, then in two classes at eight rows.

| Rows | $P$ | Residues $n\bmod P$ in increasing order | Corresponding coefficients | Upper indices $m-1$ |
| --- | --- | --- | --- | --- |
| 10 | 18 | 5, 9, 13 | 6, 10, 6 | $q-1,q-1,q$ |
| 12 | 22 | 5, 9, 13, 17 | 6, 12, 12, 6 | $q-1,q-1,q,q$ |
| 14 | 26 | 5, 9, 13, 17, 21 | 8, 14, 22, 14, 8 | $q-1,q-1,q-1,q,q$ |

For example, at fourteen rows and width 39 we have $q=m=9$ and $s=0$. The correction is $7\cdot3+1=22$ for rectangles, giving $182\binom92+22=6574$.

### Ten rows at short widths

| $n$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $M_{10}(n,2)$ | 0 | 0 | 0 | 4 | 8 | 20 | 30 | 54 | 72 | 104 |

All higher minima in this table are zero except $M_{10}(9,3)=12$.

## Why the correction appears

For each row pair take its red and blue codegrees, the numbers of columns where both entries have the specified colour. These give $N$ loads $x$. The number of copies is $\sum_x\binom xt$. A column with $b$ red entries contributes $\binom b2+\binom{2k-b}2\ge K$ to total load, with equality exactly at $b=k$.

For odd $n$, partition the rows by majority colour. At least $K$ pairs have the same majority, and each such pair has unequal codegrees. For any integer $m\ge0$, `oddBound` gives

$$
Nm+2\sum_x (x-m)_+\ \ge\ nK+K+2[k\text{ and }m\text{ both odd}].
$$

Indeed, equality before the parity increment would force balanced columns, two majority classes of size $k$, and both codegrees exactly $m$ across the cut. The crossing red total would be $mk^2$. A balanced column with $u$ red entries in the first class contributes $u(k-u)$, even when $k$ is odd. This rules out equality when both $k$ and $m$ are odd. Both sides before the increment are even.

### From the hinge to the formula

`formulaBound` uses an anchor $a=q-1$ when $n$ is odd and $s<K$, and $a=q$ otherwise. Subtraction in Lean is truncated at zero. Put $e=0$ for even $n$. For odd $n$ put

$$
e=\max\left(0,\frac{(n+1)K+2[k\text{ and }a+1\text{ both odd}]-N(a+1)}{2}\right).
$$

The support inequality for binomial coefficients gives the bound in the form

$$
N\binom at+(nK-Na)\binom a{t-1}+e\binom a{t-2}.
$$

To see the equivalence, write $n=Pu+4j+1$ with $0\le j\le k-1$. Then $nK-Nm=k(k-1-2j)$. On interior residues $a=m-1$, and $e=k(k-1-j)+[k,j\text{ both odd}]$. When $2j\le k-1$ we have $q=m$, and Pascal's identity reduces the coefficient of the correction to $e-s$. Otherwise $q=m-1$ and the coefficient is $e$. At the endpoints the correction is zero. The remaining odd residues $4j+3$ have $s=k(3k-3-2j)$ for $0\le j\le k-2$, so $a=q$ and $e=0$.

The profile tested in Lean requires total load $nK$, hinge sum $\sum_x(x-a-1)_+=e$, and all loads in $\{a,a+1,a+2\}$. These conditions suffice for equality at every $t$. For $a>0$, equality at $t=2$ forces them by `iffProfile`.

### Attainment and the obstruction at short widths

`period` and `extendLaw` show how to extend any sharp profile by a block of $P$ columns with every load equal to $k-1$. Adding the block shifts the anchor by $k-1$ and preserves $e$. The proof supplies such blocks and a seed for each residue at 10, 12 and 14 rows. The fourteen-row seeds have widths 14 through 39 with 43 replacing 17. The block is always the width-$P$ seed. The kernel checks all masks directly.

`transposeBound` counts rectangles by pairs of columns. At $n=2k-1$, `boundaryGap` and `boundaryObstruction` show that for every $k\ge4$ the rectangle minimum exceeds $L_k(n,2)$ by at least $h(h-1)$ for $k=2h$, or $h^2-(h\bmod 2)$ for $k=2h+1$. This rules out a smaller general threshold than $2k$. Whether $2k$ suffices in general is outside the result.

At ten rows and width nine the transposed bound gives 104 instead of the row bound 100. On odd widths `nextBound` gives $\mathrm{copies}_2+K\le3\,\mathrm{copies}_3+N$, using $\binom x2-3\binom x3\le[x=2]$. Thus at least 12 copies of $K_{2,3}$ are necessary, and the same short seed attains both bounds.

## Reproduction

`EvenRowBipartiteRamsey.lean` imports only `Init` in Lean 4.36.0. Its 68 public theorems depend only on subsets of `propext`, `Classical.choice` and `Quot.sound`. A grid is a list of Boolean columns indexed by natural numbers. Only the first $2k$ rows are read. Repeated columns are allowed. The argument `t` in `copies k t` denotes target size $t+2$.

Run the following from this directory with Lean 4.36.0 and Python 3.10 or later. The temporary build directory holds all compiled files.

```bash
set -eu
build=$(mktemp -d)
cp EvenRowBipartiteRamsey.lean manifest.json "$build/"
(
  cd "$build"
  export LEAN_PATH="$PWD"
  lean -j3 -DwarningAsError=true -o EvenRowBipartiteRamsey.olean EvenRowBipartiteRamsey.lean
  python3 -I -B - <<'PY' > Audit.lean
import json
from pathlib import Path
print("import EvenRowBipartiteRamsey")
for name in json.loads(Path("manifest.json").read_text())["theorems"]:
    print("#print axioms", name)
PY
  lean -DwarningAsError=true Audit.lean
  leanchecker -v EvenRowBipartiteRamsey
  leanchecker --fresh -v EvenRowBipartiteRamsey
)
python3 -I -B verify_even_row_bipartite_ramsey.py > "$build/normal"
python3 -I -O -B verify_even_row_bipartite_ramsey.py > "$build/optimized"
python3 -I -B -W error verify_even_row_bipartite_ramsey.py > "$build/strict"
cmp "$build/normal" "$build/optimized"
cmp "$build/normal" "$build/strict"
sha256sum "$build/normal"
```

The integer verifier reads all four tables from the Lean source. It checks 54,264 pair cases at widths 0 through 15, 230,242 comparisons of the hinge, anchor and residue formulas for $1\le k\le66$, and the boundary gap for $4\le k\le500$. It checks 22,940 constructed cases using each long seed with zero through four added blocks and all short seeds, for $2\le t\le n+2$. Controls include a bit flip, a weight-preserving swap, the width-nine gap and parity increments.

`check.sh` in this directory runs all of the above (plus manifest hash, theorem-count and forbidden-construct checks) and is run by `.github/workflows/even-row-bipartite-ramsey-multiplicity-ci.yml` on every change under this directory.

## Related work and scope

The [six-row study](https://github.com/Foundation-0/math0/pull/250) uses a crossing-parity obstruction. The [eight-row study](https://github.com/Foundation-0/math0/pull/264) gives the next two correction classes. This file adapts basic counting and binomial lemmas from the latter and proves the general lower bound independently of both files. [Alm and Miller, Table 2](https://arxiv.org/pdf/2611.19635#page=4) tabulates rectangle minima for dimensions 3 through 8. We make no priority claim or claim of exactness for arbitrary $k$.
