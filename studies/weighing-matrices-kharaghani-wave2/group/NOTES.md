# Six order-180 constructions by projection onto nine coordinates

The [public order-180 classification](https://github.com/waydelyle/weighing-matrices-order-180/blob/499e173c62e99017129baccd0a43702bf91bc7e0/README.md#summary-of-order-180-classification) listed these six gaps on 2026-12-29 UTC. Each file contains the weight and four strings in the order used for the Goethals-Seidel array. Read character number $x+3y+9z$, starting at zero, as the value on $(x,y,z)$ in $G=C_3^2\times C_5$. The [padding construction](../padding/NOTES.md) separately supplies weights 168 and 176, so these two carry the derived label. The symbols are `+`, `-` and `0`. Use componentwise group differences in every developed block.

| Weight and generators | Row sums | Fiber profiles, unordered | Trials through first hit | Compressed joins |
|---|---|---|---:|---:|
| [167](n167_hits) | 7, 3, 3, 10 | 7, 7, 2, 3 | 57,304 | 13 |
| [168](n168_hits) | 4, 4, 6, 10 | 1, 3, 8, 5 | 57,776 | 87 |
| [173](n173_hits) | 12, 2, 5, 0 | 1, 1, 2, 3 | 263,846 | 280 |
| [175](n175_hits) | 7, 3, 6, 9 | 0, 0, 2, 3 | 527,589 | 1,307 |
| [176](n176_hits) | 4, 4, 12, 0 | 1, 1, 1, 1 | 31,767 | 80 |
| [177](n177_hits) | 4, 4, 8, 9 | 1, 1, 0, 6 | 283,441 | 2,679 |

The sum of the four squared row sums equals the weight in each row of the table. The full group correlation test uses all 45 displacements. A group translation commutes with every other translation, and the transpose of a translation is its inverse. Reversal by $g\mapsto b-g$ for fixed $b$ intertwines every developed block with its transpose. Thus the four-block identity applies.

## Exact projection and lift

Write $H=C_3^2$. On each fiber above a point of $H$, take values $(c,u,v,v,u)$ with entries in $\{0,1,-1\}$, subject to the exceptions below. The trivial character of $C_5$ yields the compressed entry $F=c+2u+2v$. For $\zeta=\exp(2\pi i/5)$, the transform at $\zeta$ is $(A+B\sqrt5)/2$, where $A=2c-u-v$ and $B=u-v$. The transform at $\zeta^2$ replaces $\sqrt5$ by $-\sqrt5$.

For arrays of four functions on $H$, write $\lbrack P,Q\rbrack(h)=\sum_i\sum_{x\in H}P_i(x)Q_i(x+h)$. In the reflection-symmetric case the required equations are
$$
[F,F]=w\delta_0,\quad
[A,A]+5[B,B]=4w\delta_0,\quad
[A,B]+[B,A]=0.
$$
Indeed the transform in the last coordinate of the group autocorrelation is the Hermitian correlation of the transformed fibers. The three integer equations give the required value at all five characters, and the transform is invertible. The left sides are even in $h$, so testing zero and four opposite-pair representatives suffices.

Each ordinary fiber is full. Profiles 1, 2, 3, 5 and 8 modify just the fiber at the origin. They set, respectively, $c$, $u$, $(c,u)$, $(c,u,v)$ and $(c,v)$ to zero. Profile 0 is full throughout. Profile 7 sets $c=0$ at the four nonzero points of the coordinate axes in $H$.

**Obstruction at weight 177.** The number of odd row sums must be 1 modulo 4, hence exactly one. Since each row has length 45 and there are just three zeros, the numbers of zeros must be 1, 1, 1 and 0. If every fiber is reflection symmetric in $C_5$, its nonzero-lag autocorrelation modulo 4 is unchanged on replacing every sign by $+1$. Indeed the involution $z\mapsto -d-z$ pairs equal products at lag $d$ and the fixed product is a square. Each singleton zero therefore yields row correlation 43 modulo 4 at a nonzero pure $C_5$ shift. A full row gives 45 modulo 4. Their sum is 174 modulo 4, excluding this family.

**Exceptional profile 6.** Use $(0,1,1,-1,-1)$ at the origin and identical ordinary fibers over $x$ and $-x$ elsewhere. The exceptional transform $S=\zeta+\zeta^2-\zeta^3-\zeta^4$ is purely imaginary with $|S|^2=5+2\sqrt5$. Its cross terms cancel because the real part is even on $H$. Setting $F=A=B=0$ at that one point therefore requires adding $20\delta_0$ and $8\delta_0$ to the second and third left sides. The resulting construction at 177 breaks the reflection restriction.

## Search replay

[reflection.cpp](reflection.cpp) chooses the four row sums by the sum of squares condition and support parity. It enumerates compressed rows with squared norm at most 90, samples three, and looks up a complementary fourth. On ordinary fibers the residual ambiguity is the sign of $B$ when $u=-v$. The search matches pairs of lifts against pairs using integer fingerprints. It rechecks the exact equations and all 45 correlations before output. The bound 90 and the sampling are search choices. No conclusion about other weights follows from a miss.

Run in this directory. The default seed is 757861. The recorded run reproduced all six generator files byte for byte. Other standard library implementations may shuffle or enumerate equal keys in a different order. The generator certificates are independent of the search order.

```sh
set -eu
export TMPDIR="$PWD"
trap 'rm -f .replay .sample' EXIT
g++ -std=c++17 -O3 -march=native reflection.cpp -o .replay
for w in 167 168 173 175 176 177
do
    ./.replay "$w" > .sample
    cmp .sample "n${w}_hits"
done
```
