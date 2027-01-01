# Exact linear circuits and certified lazy reduction

## Results at a glance

**Two Poseidon2 blocks have shorter critical paths.** With binary addition, subtraction and doubling at unit cost, the Plonky3 circulant goes from depth 4 to **3**, and the Horizen Labs block from 5 to **4**. Both reach the depth lower bound. They cost two and one additional gates respectively. The composed layers also reach their depth lower bounds at widths 8, 12, 16 and 24. At width 24 the respective changes are **8 to 6** and **9 to 7**. A separate, count-oriented change saves one addition in each of three Plonky3 Goldilocks internal routines.

**ML-KEM inverse sums need far fewer reductions.** For inputs with absolute value at most 3,328, two fixed signed 16-bit plans use **52** and **48** Barrett reductions in the seven layers, versus **896** in the [reference inverse loop](https://github.com/pq-crystals/kyber/blob/3edd5af5991927164edd4aacebfcbee00b8064e7/ref/ntt.c). A signed 32-bit variant removes all 896 and performs 256 final centered reductions. The 896 twiddle and 256 final scale Montgomery operations remain in every plan. Exact field outputs match, including the reference's Montgomery scale. The raw signed representatives can differ.

**Limits matter.** A canonical Goldilocks residue can exceed the signed 64-bit maximum. Centering fits one term but gives zero headroom for a second arbitrary term. A split into two limbs allows the full external layer to run with no intermediate field reductions. The 31-bit primes need just one signed 64-bit accumulator per coordinate. ML-DSA's existing inverse already runs all eight addition levels without intermediate sum reductions.

[Numerical certificates](certificates.json) · [Source integers](parameters.json) · [Formal proofs](CryptoCircuitSoundness.lean) · [Independent replay](verify_meta09_exact.py) · [Verification receipt](R4.txt)

## What creates the gap

1. **Why can an optimized matrix still have a long path?** A value such as the total of four inputs can feed many outputs. Computing one more shared value from that total saves gates but places a dependency on every consumer. Reassociation can move this work beside the total. Registers, vector shuffles, memory traffic and the number of proof constraints do not follow directly from circuit depth.
2. **Why does a field proof leave the lane width open?** A field identifies all lifts differing by a multiple of its modulus. A signed lane distinguishes them. Even an exact proof of the final residue says little about the transient sum before a subtraction or the numerator before a division.
3. **Why can eager reduction be excessive?** On a sum branch the bound doubles. On a twiddled difference branch a division by the Montgomery radix contracts the product. Merging all branches into one interval loses the places where this contraction has already occurred. Keeping a bound at each index exposes reductions that can be skipped on a public schedule.
4. **Why can delaying reductions still lose time?** A wider lane can halve throughput per vector. Splitting and recombining values can consume the saved instructions. The supplied native measurements found a delayed Poseidon2 win in 12 of 28 comparisons, all on BabyBear. Their separate forward transform study reports fewer ML-DSA reduction sites alongside a rise from 384 to 416 multiply-add instructions in its fused variant. These results motivate counting both work and dependencies. No native timings are inferred for the circuits below.
5. **Why two independent checks?** Exact coefficient expansion checks the map for every input. Interval propagation checks every intermediate against its machine contract. A preserving rewrite can change the second result. The synthesis follows the signed-pair reachability and deletion method of the supplied matrix-product work. The interval domain follows its rational box and shared-affine counterpart. The other supplied mathematical studies motivate paired lower and upper witnesses and a second computation in a different representation. Their numerical results supply no cryptographic constants. The additional cloud report was zero bytes on disk and contributed no evidence.

## External circuits

### Comparison rules

N1 denotes a strict improvement on the stated metric against a named source DAG. These are counts derived from the source expressions, with balanced multi-input sums, free copies and fanout, no zero seed charge and free wiring permutations. Each binary $+$ or $-$ costs one, as does $x+x$. Every such gate increases the longest incoming depth by one. All inputs arrive at depth zero. The primary comparison implements a shift by two bits as two doublings, exactly as in the named code. See the separate shift model below. No claim of publication priority, faster wall time, smaller proving system or global minimum size follows.

The [Plonky3 source](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/poseidon2/src/external.rs#L23-L151) contains both schedules. Its second block is the circulant $B$. The first, $H$, implements the Appendix B schedule of [Grassi, Khovratovich and Schofnegger](https://eprint.iacr.org/2023/323), also present in [Horizen Labs](https://github.com/HorizenLabs/poseidon2/blob/055bde3f4782731ba5f5ce5888a440a94327eaf3/plain_implementations/src/poseidon2/poseidon2.rs). In row order the two maps are

$$
 B=\begin{pmatrix}2&3&1&1\\1&2&3&1\\1&1&2&3\\3&1&1&2\end{pmatrix},
 \qquad
 H=\begin{pmatrix}5&7&1&3\\4&6&1&1\\1&3&5&7\\1&1&4&6\end{pmatrix}.
$$

The four-word comparisons concern the block functions themselves. At width four the pinned generic Plonky3 outer wrapper also adds the one-block sum. Substituting one block for the other would change the permutation. For $t=4m>4$ the exact external map is $(I_m+J_m)\otimes A$ with $J$ all ones and $A=B$ or $H$. All 69 nonempty square minors of each block are nonzero in each of the six residue fields. For the full matrix, rows 0 and 1 on columns 0 and 4 give proportional columns, so its full MDS criterion fails. The internal map has an all-ones off-diagonal rectangle. The MDS description applies to the blocks.

### Reproducible schedules

Let $u=a+b,\ v=c+d,\ S=u+v$. For $B$ the reference shares $S+b,S+d$. Computing the four short summands in parallel gives

$$
 Bx=(S+(u+b),\ S+(b+2c),\ S+(v+d),\ S+(d+2a)).
$$

For $H$ put $r=v+2b,\ s=u+2d,\ T=r+s,\ F=4u,\ G=4v$. Share each doubled intermediate. The source forms the first and third outputs from the second and fourth. Instead use

$$
 Hx=(F+T,\ F+r,\ G+T,\ G+s).
$$

| Block | Source gates | New gates | Source depth | New depth | Result |
|---|---:|---:|---:|---:|---|
| Plonky3 $B$ | 11 | 13 | 4 | 3 | N1 depth |
| Horizen Labs and Plonky3 $H$ | 14 | 15 | 5 | 4 | N1 depth |

For each column of the block outputs $x_i$, compute $x_i+\sum_j x_j$. With two or four blocks, retain the balanced total and add each input. With three blocks, form the three pair sums and add the two incident to each index. With six, form $U=(x_0+x_1)+(x_2+x_3)$ and $V=x_4+x_5$, then $U+(V+x_i)$. Per column the four costs are 3, 6, 7, 16 and the depths are 2, 2, 3, 3. The reference costs $2m-1$ and depth $\lceil\log_2 m\rceil+1$. Four independent columns account for the outer cost.

| Block | Width | Source → new gates | Source → new depth | Largest row sum | Result |
|---|---:|---:|---:|---:|---|
| B | 8 | 34 → 38 | 6 → 5 | 21 | N1 depth |
| B | 12 | 53 → 63 | 7 → 5 | 28 | N1 depth |
| B | 16 | 72 → 80 | 7 → 6 | 35 | N1 depth |
| B | 24 | 110 → 142 | 8 → 6 | 49 | N1 depth |
| H | 8 | 40 → 42 | 7 → 6 | 48 | N1 depth |
| H | 12 | 62 → 69 | 8 → 6 | 64 | N1 depth |
| H | 16 | 84 → 88 | 8 → 7 | 80 | N1 depth |
| H | 24 | 128 → 154 | 9 → 7 | 112 | N1 depth |

### OBSTRUCTION · sharp lower bounds

**Depth, even allowing subtraction and arbitrary fusion.** An integer coefficient vector at depth $d$ has 1-norm at most $2^d$, by the triangle inequality. In a field, lift the entire signed addition circuit to integers. Each centered residue has the smallest absolute value in its class. Here every target coefficient is between 0 and 14, so every lift has at least the displayed norm. Taking the ceiling of the binary logarithm gives precisely the claimed depths, including 3 and 4 for the standalone blocks. The proof covers all binary signed addition circuits in the primary model.

**Size at minimum depth, positive binary gates.** For $B$, every weight-seven output at depth three splits as a weight-three and a weight-four form. Each triple is a pair plus a singleton. Each quadruple is a sum of pairs. The bipartite graph linking triples and quadruples for the four outputs has no cycle, since alternating the edges of a cycle gives a linear dependence between distinct rows. Thus at least five different depth-two forms are needed. Five or more depth-one pair types cost at least $5+5+4=14$. Among at most four types the verifier enumerates all subsets of the ten possible pairs including pairs of identical inputs, then all legal decompositions. Exactly 760 plans remain and the minimum is **13**.

For $H$ the two weight-16 rows $R,S'$ saturate the depth-four bound. Their unfolded trees therefore use pairs, fours and eights exclusively. At least three distinct pairs are needed, since two would have to be disjoint and would force repeated coordinates in $R$. Two fours $P,Q$ would yield $R=nP+(4-n)Q$ and $S'=jP+(4-j)Q$ with $1\le n,j\le3$ by oddness. The difference has norm 16, forcing $|n-j|=2$ and, up to exchange, $P-Q=(2,2,-2,-2)$. This makes $R$ even, a contradiction. At least three eights are needed because neither odd row can double a single eight.

With only three eights the shared one must equal the coordinatewise minimum $(1,3,1,3)$, which already has weight eight. The others are $4u,4v$. To form these last two requires disjoint sets of fours confined to the two halves. If only three fours exist, at least one half uses just one, say $2u$. This cannot enter the shared eight because its first coefficient is too large. If the other half uses two fours, the shared eight has no first-half source. If it uses one, $2v$ is also excluded, leaving only a double, which is even. Hence at least ten auxiliary gates occur in the saturated trees, and equality requires just three pair types. In that equality case the two remaining weight-12 outputs must each sum an eight and a four unless another auxiliary is present. Then all four outputs lie in the span of three pairs, contradicting rank four. The minimum at depth four is therefore **15**. These size proofs apply to positive binary addition with doubling. The unrestricted gate minimum is outside their scope.

**One gate per shift by any positive distance.** The source $H$ now costs eight binary sums and four shifts at depth four. The rewrite costs nine sums and four shifts at the same depth. No N1 applies. Depth three cannot realize the exact integer row $(5,7,1,3)$. In an unfolded tree four odd coefficients require four unshifted leaves and three of them need an additional occurrence, giving at least seven leaves. Eight leave no unary gate. Seven allow only one bottom-level shift, leaving at most six unshifted leaves for three other coefficients whose magnitudes sum to at least nine. For $B$, depth two with support four forces four unit leaves, so depth three stays optimal. This shift obstruction concerns integer-exact circuits. A modular shift with an unbounded exponent is a different cost model.


## Internal matrices and transforms

### Internal diagonals

The [internal operator](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/poseidon2/src/internal.rs) is $J+\operatorname{diag}(d)$. The fixture stores the **increment** $d$, so a diagonal entry of the dense map is $1+d_i$. The external map is checked at all requested widths over each field. Internal profiles are limited to published combinations within those widths.

| Family and source | Widths | Gates of the signed integer lift, in order | Depths | Sufficient signed widths for centered input |
|---|---|---|---|---|
| [Plonky3 Goldilocks](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/goldilocks/src/poseidon2.rs) | 8, 12, 16 | 27, 45, 64 | 5, 6, 6 | 127, 127, 127 |
| [Plonky3 BabyBear](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/baby-bear/src/poseidon2.rs) | 16, 24 | 63, 103 | 6, 7 | 61, 61 |
| [Plonky3 KoalaBear](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/koala-bear/src/poseidon2.rs) | 16, 24 | 63, 103 | 6, 7 | 61, 61 |
| [Plonky3 Mersenne31](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/mersenne-31/src/poseidon2.rs) | 16, 24 | 45, 69 | 6, 7 | 48, 54 |
| [Horizen Labs Goldilocks](https://github.com/HorizenLabs/poseidon2/blob/055bde3f4782731ba5f5ce5888a440a94327eaf3/plain_implementations/src/poseidon2/poseidon2_instance_goldilocks.rs) | 8, 12, 16 | 346, 526, 694 | 25, 25, 26 | 127, 127, 127 |
| [Horizen Labs BabyBear](https://github.com/HorizenLabs/poseidon2/blob/055bde3f4782731ba5f5ce5888a440a94327eaf3/plain_implementations/src/poseidon2/poseidon2_instance_babybear.rs) | 16, 24 | 333, 487 | 14, 14 | 61, 61 |

Each lift uses the unique centered integer representative of each field increment, a shared sum, signed nonadjacent digits and unit-cost fixed-distance left shifts. The exact affine bound for a wire of coefficient vector $c$ on $[-h,h]^n$ is $h\sum_i |c_i|$, attained by choosing the input signs. This accounts for correlations and every temporary. It also explains the 127-bit figures. Using these Goldilocks lifts directly in a single 64-bit lane is excluded. A field inverse power of two is never silently treated as an ordinary right shift.

**N1 for addition count against the three named Goldilocks routines.** Keep all their field divisions and the exact implementation of the other small multipliers. Replace the first row $S-2x_0$ by $T-x_0$ and form $S=T+x_0$, where $T=\sum_{i>0}x_i$. At widths 8, 12 and 16 the addition, subtraction and doubling counts change from **23 to 22**, **33 to 32**, and **41 to 40**. The numbers of division-by-power-of-two operations remain 2, 5 and 9. This comparison is separate from the integer lifts above. A balanced tail may delay the full sum at power-of-two widths. The partial-sum trick is already used in the Bear and Mersenne implementations, so its use there carries no novelty label. For a fixed architecture requiring one common total and one separate combination per output, $t-1$ binary merges are required to connect $t$ inputs and $t$ combinations are stipulated, giving $2t-1$ before independent scalings. This constrained cost argument gives no unrestricted lower bound on opaque scalar circuits.

### Radix two and radix four

The [ML-KEM standard, Algorithms 9 and 10](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=35) and [ML-DSA standard, Algorithms 41 and 42](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=53) specify the field transforms. Representation and correction schedules below refer to Kyber and [Dilithium](https://github.com/pq-crystals/dilithium/blob/d35ba3fe5449bee3e6d43e1f296c3ca818bd36be/ref/ntt.c). All 256 positions are kept. The parameters $(q,g,b,R)$ are $(3329,17,7,2^{16})$ and $(8380417,1753,8,2^{32})$. At nonzero indices the table is regenerated as the centered residue of $R g^{\operatorname{rev}_b(i)}$. Entries at zero are unused. The two ML-KEM parity classes stop at distance two. ML-DSA continues through distance one.

A forward pair shares $zb$ between $a+zb,a-zb$. Two binary combinations are necessary for these distinct non-input forms. With the parent $z$ and children $u,v$, two adjacent levels evaluate the rows

$$
 (1,u,z,zu),\quad (1,-u,z,-zu),\quad
 (1,v,-z,-zv),\quad (1,-v,-z,zv).
$$

The ordinary graph shares $a\pm zc$ and $b\pm zd$, then uses child twiddles. The alternative takes $L=a+zc,\ H'=a-zc,\ U=ub+(zu)d,\ V=vb-(zv)d$, then $L\pm U,H'\pm V$. In the integer replay, $zu,zv$ are the full signed products of the chosen lifts. Table preprocessing is outside the gate count. Both graphs use eight binary combinations. With unit-cost scalar multiplications, dependency depth falls from 4 to **3** while multiplications rise from 4 to 5. Depth two for a four-input output forces unit coefficients up to signs, so three is optimal for these nontrivial twiddles. The transform study already contained this reassociation. No N1 is assigned. The fused integer expression can require wider temporaries. The lane results below concern the explicitly reduced radix-two execution.

The replay checks **63 and 127** parent groups over the integers and their fields. In addition, a 256-by-256 matrix is expanded independently for each direction and modulus. Point $i$ is $g^{2\operatorname{rev}_b(i)+1}$. Direct powers on the appropriate parity class check the forward rows. Negative powers check the unscaled inverse, followed separately by $R^2/2^b\bmod q$ in the last REDC. This covers 262,144 matrix entries. The boundary suite also compares little-endian canonical coefficient encodings with direct evaluation on 14 ML-KEM and 15 ML-DSA vectors. The comparison uses internal coefficient encodings. Protocol serialization remains outside its scope.

### Shift and addition costs for fixed products

[The synthesizer](synthesize.py) searches over binary shifts, signed digits, and factorizations $k=ab+c$ with small $b$ and centered residual $c$. An earlier product can feed several shifted copies. The scope is one input and one required magnitude per graph. Signs may be absorbed by an adjoining add or subtract. On 389 distinct magnitudes from the twiddle tables, reduction and final scales, the sum of these standalone costs falls from 6,398 to 3,738 versus independent binary shift-and-sum. This is a local control, with each magnitude counted once.

| Magnitude | Binary reference | Selected gates | Depth |
|---:|---:|---:|---:|
| 1,441 | 8 | 6 | 6 |
| 3,327 | 18 | 6 | 6 |
| 3,329 | 6 | 6 | 4 |
| 20,159 | 20 | 6 | 6 |
| 41,978 | 19 | 9 | 8 |
| 8,380,417 | 20 | 4 | 4 |
| 58,728,449 | 8 | 6 | 6 |

For instance $20159=5(2^6-1)2^6-1$ and $8380417=(2^{10}-1)2^{13}+1$. These are integer identities. Replacing a machine multiply by the corresponding graph requires checking its shifted temporaries and its cost on that target. The reduction lane proofs below use double-width multiplication.

## Reduction contracts

**Montgomery.** Write $R=2h$, choose $I q=1+kR$, and define

$$
 m=((xI+h)\bmod R)-h,\qquad y=(x-mq)/R .
$$

For ML-KEM, $I=-3327,k=-169$. For ML-DSA, $I=58728449,k=114592$. Substitution proves exact divisibility and $Ry\equiv x\bmod q$ for every integer $x$. In $[-hq,hq)$, the bound $-h\le m<h$ gives $-q<y<q$. Both extreme integers occur, using $x=(q-1)R-hq$ and $x=(1-q)R+(h-1)q$. The positive endpoint $hq$ itself yields $q$, hence the half-open precondition. In double width, compute the signed low word of $x$ before multiplying by $I$, project again to get $m$, then form $x-mq$. Each low-word projection has explicit residue semantics. Only the retained arithmetic is subject to the no-overflow bound.

**Floor reciprocal.** For $0\le x<R,\ \mu=\lfloor R/q\rfloor$, put $t=\lfloor x\mu/R\rfloor,\ d=R\bmod q,\ s=x\mu\bmod R$. The identity $R(x-tq)=sq+dx$ gives $0\le x-tq<2q$ and one conditional subtraction returns the canonical residue. This also serves as the final fold for the 31-bit external layers.

**Rounded variants.** The [Kyber reduction](https://github.com/pq-crystals/kyber/blob/3edd5af5991927164edd4aacebfcbee00b8064e7/ref/reduce.c) uses $t=\lfloor(20159x+2^{25})/2^{26}\rfloor$. Since $20159q-2^{26}=447$ and $447\cdot32768<2^{25}$, the remainder has magnitude strictly below $q/2$. The endpoints $\pm1664$ occur already at those inputs. Every signed 16-bit input is checked. Products, bias and $tq$ use signed 32 bits, including when $|t|=10$.

The [Dilithium reduction](https://github.com/pq-crystals/dilithium/blob/d35ba3fe5449bee3e6d43e1f296c3ca818bd36be/ref/reduce.c) uses $D=2^{23}, t=\lfloor(x+D/2)/D\rfloor$ on $[-2^{31},2^{31}-1-D/2]$. The remainder equals $(x-tD)+8191t$. With $t=-256$ the first term is nonnegative. For the other cells it lies in $[-D/2,D/2-1]$. The exact range is **[−6,283,009, 6,283,008]**, attained at **−2,143,289,344** and **2,143,289,343**. The negative endpoint differs by one from the symmetric comment in that revision. The verified contract uses the formula and all 512 quotient cells. Both endpoints still permit a single addition of $q$ for negative remainders.


## Exact headroom and schedules

### Maximum safe run lengths

A statement of a maximum needs a representation, a starting value and a butterfly definition. Let $M=p-1,\ h=M/2,\ L=2^{w-1}-1,\ U=2^w-1$. Define three **term capacities** $C=\lfloor L/M\rfloor,\ D=\lfloor L/h\rfloor,\ E=\lfloor U/M\rfloor$, for signed canonical, signed centered, and unsigned canonical **sums**. Starting with one valid word, the exact number of additional unreduced additions is the capacity minus one. Starting with zero and counting every addition, it is the capacity. A zero capacity excludes even the input. In this table the first two numeric columns give **additional additions** and the last two give complete **raw butterfly levels**, with no product reduction and unit twiddles. The unsigned addition column equals the centered signed addition column numerically for all twelve cases, as checked separately.

| Field | Bits | Canonical signed additions | Centered signed or canonical unsigned additions | Raw signed levels, canonical | Raw signed levels, centered |
|---|---:|---:|---:|---:|---:|
| Goldilocks | 32 | n/a | n/a | n/a | n/a |
| Goldilocks | 64 | n/a | 0 | n/a | 0 |
| BabyBear | 32 | 0 | 1 | 0 | 1 |
| BabyBear | 64 | 4,581,298,448 | 9,162,596,897 | 32 | 33 |
| KoalaBear | 32 | 0 | 1 | 0 | 1 |
| KoalaBear | 64 | 4,328,785,935 | 8,657,571,871 | 32 | 33 |
| Mersenne31 | 32 | 0 | 1 | 0 | 1 |
| Mersenne31 | 64 | 4,294,967,299 | 8,589,934,599 | 32 | 33 |
| ML-KEM | 32 | 645,276 | 1,290,554 | 19 | 20 |
| ML-KEM | 64 | 2,771,445,924,535,688 | 5,542,891,849,071,378 | 51 | 52 |
| ML-DSA | 32 | 255 | 511 | 8 | 9 |
| ML-DSA | 64 | 1,100,586,419,200 | 2,201,172,838,401 | 40 | 41 |

The moduli are $2^{64}-2^{32}+1,\ 2^{31}-2^{27}+1,\ 2^{31}-2^{24}+1,\ 2^{31}-1,\ 3329,\ 8380417$, respectively. The certificate records each capacity, additional count, raw depth, last safe extreme and first failing extreme. Its sentinel $-1$ means an unavailable run.

**Why these maxima are exact.** For $m=M$ or $h$, the sum of $n$ independent terms has magnitude at most $nm$. The all-$m$ vector attains that bound. At capacity $n$, $nm\le L<(n+1)m$ for signed words, and the unsigned proof uses $U$. Each raw pair $x+y,x-y$ doubles the radius at most. The all-plus tree on $2^d$ maximal leaves attains $2^d m$. Thus the last safe depth is $\lfloor\log_2 n\rfloor$. For example $256\cdot8380416=2145386496$, leaving exactly 2,097,151 units below the signed 32-bit maximum. A ninth raw level fails. A raw unsigned subtraction can underflow on $0-1$ in the first level, so the unsigned sum count conveys no subtraction guarantee.

**A different exact maximum with product reduction.** For a Cooley–Tukey step $x\pm\operatorname{rep}(zy)$ with a fresh disjoint side subtree and every product returned to canonical or centered form, the extrema after $d$ stages are $[-dM,(d+1)M]$ or $[-(d+1)h,(d+1)h]$. The exact signed level cap is then the corresponding **addition** column, subject to the length of the transform. Start the main path at its endpoint and set one unscaled leaf of each opposite subtree to $z^{-1}m\bmod p$, all other leaves zero. Nonzero twiddles permit every required product. Select the sum or difference path for the desired sign. This proves attainability and covers the next failing level without allocating an exponential tree. Products require a separate wide lane. These maxima describe fully normalized products. A Montgomery output can have a different interval.

### Abstract interpretation and the implemented NTT plans

For boxes $[a,b],[c,d]$, addition transfers to $[a+c,b+d]$, subtraction to $[a-d,b-c]$, multiplication to the hull of the four corners. Shared integer linear wires retain their full coefficient vectors. The Montgomery transfer for $|x|\le T$ first constructs the rational interval

$$
 \left[\frac{-T-(R/2-1)q}{R},\ \frac{T+(R/2)q}{R}\right].
$$

It rounds the lower endpoint up and the upper endpoint down, using the divisibility proof. It checks products, correction, retained numerator, output and any narrowing. Correlations between the low word and the input can make this enclosure conservative. Only bounds accompanied by attainability arguments above are claimed as exact extrema. All arithmetic in the replay uses integers or exact rational fractions.

For the forward transforms, use the actual centered Montgomery twiddle at each node, propagate its product range, and add that radius to the left input radius. Starting from $|x|\le q-1$, the last radii are **16,180** and **42,035,253** for ML-KEM and ML-DSA. All seven and eight levels fit signed 16 and 32 bits respectively, with signed double-width products. The reference forward loops already defer the sum reductions. Zero is an exact lower bound on their count.

For an inverse pair with incoming radii $A,B$, set $W=A+B$. Compute $a+b$ and $b-a$ before reduction. Use $T=W|z|$ in the transfer above on the difference, with $z$ a signed Montgomery table word. The ML-DSA sign convention $(-z)(a-b)$ gives the identical product. The final scale words are 1,441 and 41,978.

* **Uniform signed 16-bit ML-KEM.** Use $|z|\le1664$. In levels 1–6 apply centered Barrett to the sum precisely when $W>16383$, then reset its radius to 1,664. The new difference radius is $\lfloor(1664W+32768q)/65536\rfloor$. Starting at 3,328, the invariant before each pair is radius at most 16,383, so $W\le32766$. This proves both signs fit and $1664W<32768q$. The last level needs no reset. Uniform histories pair with identical histories. At depth $j$ from the root each history has $128/2^j$ sum sites. The proof computes **52** resets by splitting this multiplicity at every step.
* **Table-specific signed 16-bit ML-KEM.** Use the actual magnitude at each block and propagate all 256 radii separately with the same reset rule. The cuts are stored as zero-based sum indices. They are independent of coefficient values. There are **48** cuts, saving **848** of the reference's sum reductions. No optimality claim is made for the choice of cuts.
* **Widened signed 32-bit ML-KEM.** Use no sum resets. The all-plus branch reaches $128\cdot3328=425984$. A signed product plus its correction in absolute value is at most $425984\cdot1664+32768\cdot3329=817922048$, below $2^{31}$. The signed low word is still 16 bits. Use the divisibility identity with the wider interval, since the usual $(-q,q)$ guarantee no longer follows. The final factor 1,441 gives radius at most 11,031. Apply one centered Barrett to each of 256 outputs and the same final sign repair as the narrow plans. This saves **640** Barrett operations net against the reference with the same canonical output contract.
* **Signed 32-bit ML-DSA.** The input condition is $|x|\le8380416$. The sum path attains the eighth raw level. All twiddle products have magnitude below $2^{31}q$ and the signed correction fits with them in 64 bits. The final scale has the same contract. The reference already achieves zero intermediate sum reductions.

| Plan | Pre-reduction absolute caps by stage | Sum reductions by stage |
|---|---|---|
| ML-KEM uniform | 6656, 13312, 26624, 14664, 29328, 32032, 29600 | 0, 0, 32, 0, 8, 12, 0 |
| ML-KEM table-specific | 6656, 13312, 26624, 14175, 28296, 29455, 32039 | 0, 0, 32, 0, 8, 8, 0 |
| ML-KEM widened | 6656, 13312, 26624, 53248, 106496, 212992, 425984 | 0 throughout |
| ML-DSA | 16760832, 33521664, 67043328, 134086656, 268173312, 536346624, 1072693248, 2145386496 | 0 throughout |

The zero-reset 16-bit inverse cannot start with four raw sum layers on arbitrary inputs, since all 3,328 gives 26,624 after three and 53,248 after four. Keeping the post-product history avoids a blanket normalization at that boundary. The counts are scalar coefficient sites. A vector containing a mix of cases may require masks or rearrangement.

### Lazy external layers

Every intermediate of the positive schedules is bounded by the maximum output norm $N\le112$ times the input maximum. All nodes are live and nonnegative, and taking every input to its maximum realizes the largest such output. At 31 bits $N(p-1)<2^{38}$. Taking $R=2^{40}$ gives $\mu\le1024$, so the reciprocal product fits in signed 64 bits. One reciprocal reduction per final coordinate suffices. For example the width-24 circulant source has 110 addition sites if corrected eagerly. The full lazy layer has 24 terminal reductions. This comparison counts corrections separately from the depth rewrite. It cannot predict throughput.

For Goldilocks, let $b=2^{32}$ and split each input into low and high limbs. Apply the same positive graph to both streams. Each result $l,h$ is at most $112(b-1)$. Set

$$
 H=h+\lfloor l/b\rfloor,\qquad
 X=(l\bmod b)+\lfloor H/b\rfloor(b-1),\qquad
 F=(H\bmod b)b+X .
$$

Then $F=l+bh-\lfloor H/b\rfloor p$, and $0\le F<2p$. The implementation keeps $X<113b$, $t=(H\bmod b)+\lfloor X/b\rfloor\le b+111$, and $v=X\bmod b$. Compare $(t,v)$ to $(b-1,1)$ and subtract once with an explicit borrow. Recombine the two final limbs as an unsigned word. No signed lane holds the mathematical expression $F$ in full. This path uses two streams of additions and one final normalization per output. All-maximum words, limb carries, zeros and mixed edges are checked against direct dense evaluation.


## Formal scope and reproduction

The [proof file](CryptoCircuitSoundness.lean) imports only `Init`. Its 44 theorems use the built-in commutative ring interface for polynomial identities, mathematical integers for division and lane bounds, and exact rationals for the box transfer. The supplied rational interval source was treated as a design reference. The proof file here is self-contained.

| Proof group | What is established |
|---|---|
| `circulant`, `four_rows`, `shift_exact`, `external_row`, `mix_three`, `mix_six` | Four explicit rows per block, shift semantics, the distinguished block plus all other blocks, and the two shortened outer associations |
| `internal_row`, `negative_two`, `radix_two`, `radix_four`, `fused_four`, `inverse_pair` | Dense row identities, reuse of the tail and the exact butterfly polynomials over any commutative ring |
| `cancellation`, `montgomery_congruence`, `montgomery`, `reciprocal`, `centered`, `rounded32`, `corrected` | Divisibility, residue identities, preconditions and output ranges |
| `rational_pair`, `pair`, `every_stage`, `band_mul` | Rational and integer transfers, signed product bound and induction over every stage of an admitted trace |
| `acc_bound`, `sharp`, `exact_end`, `all_capacities`, `growth_exact`, `raw_pair` | A universal accumulation bound, endpoint attainability, all 36 numerical capacities and exact growth under doubling |
| `product_step`, `safe_pair`, `repeated`, `terminal_pair`, `reset_count` | The uniform ML-KEM pair invariant, arbitrary histories, the last pair and the number 52 |
| `wide_step`, `wide_final`, `dsa_inverse_step`, `gold_bounds` | Widened ML-KEM step and scale, ML-DSA inverse step and the congruent two-limb Goldilocks fold |

The formal statements concern the mathematical schedules and their transfer rules. Indexing all 256 wires, matching the published literals, the table-specific 48-cut plan, counting synthesized gates and the finite searches are independently replayed outside the proof kernel. The results do not include a compiler proof, machine-code verification, constant-time audit, end-to-end permutation test, protocol certification or security assessment.

### Offline replay

1. The [parameter fixture](parameters.json) contains the 14 diagonal lists and two signed twiddle tables. For the Bear and Mersenne profiles the supplied export was used at the pinned Plonky3 revision. The remaining literals come from the linked source files. The checker regenerates every active root and all reduction constants, checks the Goldilocks dyadics, and pins the literal lists by digest.
2. [Synthesis](synthesize.py) optionally regenerates [the circuit and interval certificates](certificates.json). Wires start at zero, inputs occupy the first $n$ indices and gate $i$ produces wire $n+i$. A shift records its distance and a multiplication names a public scalar. The signed closure pass reconstructs reachable live forms in order of depth and tries removing auxiliaries without increasing depth. The independent checker imports no synthesis code.
3. [The runner](run_r4.py) executes the checker with isolation and bytecode disabled in ordinary, optimized and warnings-fatal modes. Run `python3 -I -B run_r4.py` in this directory. It checks the [manifest](SHA256SUMS) when present. The separate command `sha256sum -c SHA256SUMS` checks every release file. No network access is needed.
4. All three outputs were byte-identical. The [common receipt](R4.txt) is 2,378 bytes with SHA-256 `f9388117cff8de47c9f6f9a6cd477e158c74bd67b83d0c38b039ba572463a4d2`. Each pass rejected 18,840 mutations across 22 main circuits, 389 scalar circuits, source integers, constants, intervals and cut schedules. The checker corrupts individual gates and propagates their differences through the exact linear suffix. It also rejects invalid references, bad outputs, changed endpoints and changed cuts. A final byte digest pins the complete serialization, including equivalent rewrites. The mutation count refers to the defined finite test suite.
5. [The build script](check_proof.sh) completed on Lean 4.37.1 with a single worker, warnings fatal and no diagnostics. The [build receipt](proof_receipt.json) records the source hash, requested options and a child peak RSS of 462,744 KiB. The sampled aggregate peak was 488,240 KiB. The source contains zero proof holes, new axioms, native decisions or unsafe declarations. The build script expects the installed toolchain. The ordinary verifier runs independently.

### Supplied sources used in the synthesis

The table identifies the local inputs without depending on workspace paths. The public implementation links above pin the external comparisons.

| Local subject | SHA-256 |
|---|---|
| Poseidon2 and inverse vector kernels | `49e6ce82b3be2cb746e4b5ce4fa8d2763d693be74d751290c58021c51c24cf67` |
| Extension fields, forward transforms and folding | `e2cc4018987913463b4bf209c9b3b9a3092b0ebd088a54e02d65dd3190c8c749` |
| Additional cloud report, empty | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| Matrix products and shared linear forms | `ed5e72320367f43738a66b634b5061c7f3740dc58244c0d292fce6e4ce15f7cc` |
| Rational interval study | `961617185aefd4a8492b2648dcbf55347784104b1a25c3f2fc5b4e32b0fe5dab` |
| Rational interval proof source | `3a4b42a1617b80a6141d6596a29043deb33cc125d4a7ce4aff90326293dd21a2` |
| Extremal polynomial certificates | `a930bd416085855a7432d5a7326062d579b1963567b83ce9905c0f597d69aafc` |
| Independent integer and residue replay | `64ce39c712c5158a0059367eb5e438a16572f669284f72e0837d4c9afc6b2694` |
