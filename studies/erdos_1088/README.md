# Distinct distances when dimension and subset size grow together

In [Erdős problem 1088](https://www.erdosproblems.com/1088), $f_d(n)$ is the least number of points in $\mathbb R^d$ guaranteeing $n$ points whose $\binom n2$ distances are all different. Call such a subset rainbow. A set could determine a great many distances without any one quadruple seeing six of them. This distinction is what makes it possible to enlarge a constant-weight layer, and what prevents the few-distance bound from answering the question.

**Status.** Research proofs for review, including computer-assisted finite arguments. The scripts check the finite claims. The general arguments have no formal verification here.

[Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00766v1) proved the fixed-$n$ subexponential estimate in November 2026. [Friedrich Eibl](https://github.com/friedrich-eibl/math/tree/45febcc/erdos-1088) removed a logarithm in December, giving $2^{O_n(\sqrt d)}$. A [separate rebuild report](https://www.erdosproblemaday.com/day/1088-distinct-distance-subsets-sqrt-d-lean-rebuilt) discusses the formal statements. The order of growth for fixed $n\ge4$ remains open.

## Results

* [Uniform upper bound](uniform.md). For all $d\ge1,\ n\ge3$ we obtain $\log_2 f_d(n)\le 2^{44}n^2\sqrt d$. Thus $n=o(d^{1/4})$ still gives a subexponential threshold. The [rectangle proof](rectangles.md) keeps track of how many intervals disappear across two successive restrictions. The selection argument then keeps a separate set of possible labels for each unchosen position. It uses the halving estimate in Eibl's Lemma 2.
* [Signed layers](layers.md). Put $D=d+1$ and $s=\binom n2-1$. For $d\ge5$, $f_d(4)\ge\binom D5+2D+1$. For fixed $n\ge5$ the extra term over $\binom Ds$ is at least a positive constant depending on $n$ times $D^{n-3}$ for large $D$. We give explicit coefficients. The exponent $s$ of the leading term stays the same.
* [One-point extensions](extensions.md) and [simultaneous extensions](matching.md). For all sufficiently large $D$, if the **whole** centred weight-five layer is present in the zero-sum hyperplane, the maximum number of additions there avoiding a rainbow quadruple lies between $2D$ and $2D+13$. This restriction on the initial set is essential to the proof.
* [Binary codes and roots](codes.md). Exactly 1,024 words can be retained from the 2,048-word extended Hamming code. Equality requires one word per complementary pair. A separate Delsarte certificate gives the same maximum among all 15-bit codes with distances in $\{4,6,8,10,12\}$.

In particular a binary code with at least $2^{Rd}$ words for fixed $R>0$ contains a rainbow subset of size $\Omega(\sqrt R\,d^{1/4})$ as $d$ grows. Apply the uniform bound with $n=\lfloor 2^{-22}\sqrt R\,d^{1/4}\rfloor$, since Hamming distance is squared Euclidean distance. For constant **density** $\alpha$ in the cube, [Brukhim, Bruner and Raz, Theorem 6](https://arxiv.org/abs/2510.10869) give the stronger $\Omega(\sqrt{\alpha d})$. A fixed positive rate below one allows exponentially small density.

## Which numbers are comparable?

The [elementary upper bound from sphere intersections](uniform.md) illustrates how loose the uniform constant is in small examples. The last column bounds the base-two logarithm, rounded up using $\lceil\sqrt d\rceil$.

| $d$ | $n$ | $f_d(n)$ at least | $f_d(n)$ at most | $\log_2 f_d(n)$ at most |
|---:|---:|---:|---:|---:|
|4|4|26|$8\cdot512^5+1$|562949953421312|
|8|4|242|$8\cdot512^9+1$|844424930131968|
|15|4|4401|$8\cdot512^{16}+1$|1125899906842624|
|24|4|53181|$8\cdot512^{25}+1$|1407374883553280|
|15|5|11802|$10\cdot1250^{16}+1$|1759218604441600|
|24|6|4466602|$12\cdot2592^{25}+1$|3166593487994880|

For $n=3$ the isosceles-set maximum is $f_d(3)-1$, hence [Blokhuis's bound](https://www.erdosproblems.com/503) gives $f_d(3)\le\binom{d+2}2+1$.

[Problem 1089](https://www.erdosproblems.com/1089) uses $g_d(m)$ to force $m$ distinct distances **in the whole set**. Thus $g_d(\binom n2)\le f_d(n)$. The Bannai–Bannai–Stanton bound $\binom{d+s}s$ limits the size of a set with at most $s$ distances. It puts no such ceiling on all rainbow-free examples. [Problem 1208](https://www.erdosproblems.com/1208) concerns the other regime, where dimension is fixed and the input size grows.

## Replay

From this directory with Python 3.10 or later and the standard library, run

~~~sh
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
~~~

The workflow [erdos-1088-ci.yml](../../.github/workflows/erdos-1088-ci.yml) runs these three commands on Python 3.11, 3.12 and 3.13 and compares the output. Each command prints the same JSON. The checks include all 2,096,128 codeword pairs, every quadruple in the 32-word block, all 65,536 occupied-pair masks, every quadruple of the 72- and 144-point constructions, and the two independent calculations of the 243 elimination coefficients. In the larger signed examples coordinate permutations reduce pairs meeting the constant-weight layer to one fixed endpoint against every other point. The scripts also reject 21 altered inputs. The count records finite cases, including those controls, once per run.

[The primary calculation](exact.py) and the [elimination](matching.py) share no implementation with the [geometric](geo_oracle.py), [truth-table](ham_oracle.py), [spectral](spectral_oracle.py) and [Sylvester matrix](matching_oracle.py) replays. The main script compares the results. All distance and polynomial calculations use integers or rational numbers.
