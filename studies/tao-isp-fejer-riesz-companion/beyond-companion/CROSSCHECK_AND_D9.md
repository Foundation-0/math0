# Definition 14.3, an independent cross-check, and the bracket at $d=9$

Tao's strong left/right pair needs a chain gap of two, not three. One sentence in §3 of the [beyond-companion report](BEYOND_COMPANION_REPORT.md) had three, and the report's verifier copied it into its `strong` flag. Every number survives the correction. Under exact anchors the gap is $-1 \bmod d$, so for $d\ge4$ no chain ever sits on the boundary that the two readings disagree about. The same independent pass gives a new exact bracket $554\le D^*\le558$ at $d=9$, $\varepsilon=1/2$, and shows that the sequence $10,38,146$ does not continue geometrically.

## The definition, read literally

In [§14 of arXiv:2612.21477v1](https://arxiv.org/abs/2612.21477v1), $V^-$ annihilates $\mathrm{span}(T^je,\ldots,T^{d-1}e)$ and $V^+$ annihilates $\mathrm{span}(T^{j+1}e,\ldots,T^{d-1}e)^\perp$ for some $0\le j<d$. The example right after it settles the convention, since coordinate projections onto $x_1..x_i$ and $x_j..x_d$ form a strong pair exactly when $i<j-1$.

Index the chain $X^iY^jg$ by $dj+i$. Let $L$ be the last index with a nonzero first slot and $R_+$ the earliest index that any last-slot vector uses. The first inclusion holds for tails from $L+1$ on, and the second needs $R_+\ge j+1$, so the pair is strong iff $R_+-L\ge2$.

With exact anchors both endpoints act as the shift $t$. The first slot of $Y^jg$ is $(-t)^jg_1$, so $L=d(d-1)$. The last-slot generator has coefficients $c_{j-1}=tc_j$, so $R_+=d(D-d)+d-1$. Hence

$$R_+-L=d(D-2d+2)-1\equiv-1 \pmod d.$$

For $d\ge4$ this jumps from $-1$ to $d-1$ at $D=2d-1$, and both thresholds give $D\ge2d-1$, which is 11 at $d=6$. They would part only at $d=3$, with minima 5 and 6, where the report claims nothing. The approximate-anchor minimum of 4 is also untouched, because the report's bound $R_+-L\le d(D-4)+3$ is already negative at $D=3$.

The [cross-check verifier](verify_tao_autopeel_crossfamily.py) tests the definition as written, by rank tests of the two subspace inclusions on the Krylov chain, and separately solves for $R_+$. The two agree everywhere.

* **Right shift.** For $d_0=2..9$, the pair is strong iff $i<j-1$. A gap of three wrongly rejects 28 pairs, exactly those with $j=i+2$.
* **Exact anchors at $d=6$.** $(L,R_+)$ is $(30,17),(30,23),(30,35),(30,35),(30,41),(30,47)$ at $D=8,9,11,11,12,13$. The pair is strong iff $D\ge11$, and whole rows hold iff $D\ge13$.
* **Approximate anchors.** $D=3,4,5$ give $(15,2),(10,13),(10,19)$, so the pair is strong iff $D\ge4$.

After the flag was corrected to `>= 2`, the original certificate regenerated bit for bit (`75c4f8ff…`). This is the cleanest evidence that no recorded result moved.

## Targets 1–3, recomputed

Nothing here imports the earlier script or reads its certificate.

| Target | Recomputed | Outcome |
|---|---|---|
| Sharp constant | trace column $2(q/2)^{2M}$ on all 20 grid points | matches |
| Balanced packets | brute force over all 255 values of $s/B$ at $\mu^*$ and $\mu^*-1$, the powered binomial series, the Schur complement $B^2(1-\mathcal C)$ and a dyadic link reserve | all 20 match |
| Fixed links | tile recurrence at $(M,q)=(2,4),(2,6),(3,4)$, giving 92/50, 439/227 and 930/193 | matches |
| | fixed links at $q=10$ within 0.3% above $2/(3M)$, the shear determinant $(4-\alpha^2)^2-4h^2$, $kn\,b_k\to1$ | holds |
| $d=6$ minima | 8 core, 11 strong pair, 13 whole rows, the $-34903/555660$ null at 12; ring traces of $F^k$, $Y^D=0$, rank $6D$, exact Gram pivots | holds |
| Odd $d$ at $1/2$ | 10 and 12 at $d=3$, 38 at $d=5$, the 146-point witness at $d=7$ rebuilt by moments and by the product polynomial | holds |

The exclusion of 141–143 middle slots at $d=7$ still rests on the report's integer cover. I re-ran it but did not re-derive it.

## Nine-dimensional blocks

Put $s=2u$. Then $\sum s^m=-2\cdot4^{m/2}$ for even $0<m\le8$ and vanishes for odd $m$. For real $c$ the function $h(s)=\sum c_ac_bH_{a-b}(s)$, with $H_m=s^m$ for $m\ge0$ and $\bar s^{-m}$ otherwise, is harmonic and equals $|\sum c_as^a|^2$ on the circle. So $\sum_jh(s_j)\ge0$, which reads

$$n\ \ge\ \frac{2\,x^\top Cx}{x^\top x},\qquad C=\bigl(4^{|i-j|}\bigr)_{i\ne j},\ 0\le i,j\le4.$$

An integer power-iteration vector puts the Rayleigh quotient at $551.797866\ldots$ and the Collatz–Wielandt cap at $551.797867\ldots$. That is exactly the Fejér–Riesz mass $W^*(4,1/2)$ from the KMS quadrinomial [one folder up](../README.md). Hence $n\ge552$ for any complex configuration, symmetric or not, and $D\ge554$.

For the upper end, work in $w=z^2$ with $y=s/4$. Put 74 conjugate pairs on the unit circle at $\cos\theta=623/1000$ and 63 at $\cos\theta=-943/1250$. Newton's identities then fix four more nodes, the roots of

$$s^4+\tfrac{1437}{1250}s^3+\tfrac{5080759}{6250000}s^2+\tfrac{15481849}{78125000}s+\tfrac{2569836174959}{7812500000000}.$$

A Schur–Cohn reduction in exact arithmetic places all four strictly inside the disk. The product polynomial satisfies $(1-w)G\equiv1 \bmod w^5$. That gives 278 nodes in $w$, so 556 middle slots and $D=558$.

$D\in\{554,\ldots,557\}$ remains open. Numerical searches over pair-structured configurations found nothing at 552 or 554 middle slots, but that is a search, not a bound. The $d=7$ precedent suggests closing it needs an integer cover of the same kind. This witness touches $|u|=1/2$. [Recomputing the four residual roots](../DISK_LIMIT.md) at $r=40001/10000$ gives the same upper bound strictly inside that disk.

## Does $10,38,146$ continue as $4^k$?

Not exactly. The middle counts $8,36,144$ have ratios $4.5$ and $4$, and then $[3.83,3.86]$ at $d=9$. The obvious continuation $4\times144=576$ and the closed form $9\cdot4^{M-1}$ both exceed the 556 witness, so both are refuted. The continuous part tracks $4^M$ with a different constant. Exact brackets show $W^*(M,1/2)/4^M$ decreasing strictly from $M=2$ and staying above $32/15$ through $M=10$, where it is $2.13335$.

The reason sits in the Perron vector of $C$. It concentrates at both ends with geometric tails $4^{-k}$, and self-consistency gives $\sum_i16^{-i}=16/15$. The [fixed-radius proof](../DISK_LIMIT.md) now gives $W^*(M,\varepsilon)\sim2r^M\cdot r^2/(r^2-1)$ at fixed $r>1$ with explicit bounds for each $M$.

The trace bound $2\cdot4^M$ is the Rayleigh quotient at $e_0+e_M$ alone, so using all moments together is what buys the extra $16/15$. Integrality then adds $0$, $0.40$ and $3.89$ at $d=3,5,7$, and between $0.20$ and $4.20$ at $d=9$.

## Replay

From this directory, run

```sh
python3 -I -B verify_tao_autopeel_crossfamily.py
```

It finishes in a few seconds with the standard library alone. Runs with `-I -O -B` and `-I -B -W error` produce the same bytes.

| File | SHA-256 |
|---|---|
| `verify_tao_autopeel_crossfamily.py` | `11b761544860bfdbf761740112955157aaa8d58978f9cc57546a1ec061dad178` |
| `TAO_AUTOPEEL_CROSSFAMILY_CERT.json` | `3c2d6753c05c327a0c0afd13512af1ccca148967fe2ec11e15d87243fbaac0fe` |
| `verify_tao_beyond_companion.py` (flag corrected) | `20c6007bfb5f9c7e027f348f929fe1fd499c0cc26d116137a16dffa7472226b6` |
| `TAO_BEYOND_COMPANION_CERT.json` (unchanged) | `75c4f8ffb2677df6467decd20e6f12a0d4edcfef6814fc9598bc76b891c61855` |
