# Explicit Burau kernel words

Use $[A,B]=A^{-1}B^{-1}AB$ and $s_i=\sigma_i$. Signed lists encode products
in written order. [Bigelow, §3, pp. 403–404](https://arxiv.org/pdf/math/9904100#page=7)
gives two different commutators. [examples.py](examples.py) constructs both,
plus a five-strand consequence of the first.

## Five strands

Take the conjugating words

```text
P = [-3,2,1,1,2,4,4,4,3,2]
Q = [-4,3,2,-1,-1,2,1,1,2,2,1,4,4,4,4,4]
```

and put

$$
A=P^{-1}s_4P,\qquad B=Q^{-1}(s_4s_3s_2s_1^2s_2s_3s_4)Q.
$$

The printed formula expands to $2(21+40)=122$ letters. The paper reports
120. Cancelling the adjacent $s_4s_4^{-1}$ in $B$ and its counterpart
in $B^{-1}$ leaves 118. The certificate uses the literal 122-letter expansion.

Both Burau matrices of $[A,B]$ are identity matrices over the Laurent ring.
An ordinary stack gives lengths 26,079 and 17,213 for $AB(x_1)$ and
$BA(x_1)$ respectively. Applying $(BA)^{-1}$ to these unequal words
proves $[A,B](x_1)\ne x_1$. The compressed computation below also gives
the entire reduced image. This exhibits a nonidentity braid in the kernel.

## Two conjugates of the third generator in five strands

Set $H=s_4^{-1}s_3^{-1}P$ and $K=HB$. The braid relation
$s_3s_4s_3=s_4s_3s_4$ gives

$$
H^{-1}s_3H=A,\qquad K^{-1}s_3K=B^{-1}AB.
$$

Their Burau images coincide because the matrices of $A$ and $B$ commute.
The verifier checks both conjugacies in the free action and computes the
commutator of these two words from scratch. Its nontrivial action is a
separate check, since noncommutativity of $A$ and $B$ alone would not
establish this conclusion.

## Six strands

The pair of conjugates of $s_3$ in Bigelow's paper uses
$P'=[4,-5,-2,1]$ and $Q'=[-4,5,5,2,-1,-1]$. The word
$[(P')^{-1}s_3P',(Q')^{-1}s_3Q']$ uses the fifth generator.

## How to read the witnesses

| Construction | Letters | Concatenations | Reduced length of the image of $x_1$ | Image evaluated in $S_7$ |
| --- | ---: | ---: | ---: | --- |
| Five strands | 122 | 815 | 521,066,001 | $(0\ 2)$ |
| Derived pair | 260 | 1,934 | 208,426,399,477,920,001 | $(1\ 2)$ |
| Six strands | 44 | 210 | 6,975 | $(2\ 3)$ |

In [kernels.jsonl](data/kernels.jsonl), leaves $1,\ldots,n$ represent the
free basis. Each successive pair in `nodes` concatenates two earlier words,
starting at index $n+1$. A negative reference takes the inverse. The entries
of `roots` select the final images. To multiply reduced words $u,v$,
[artin.py](artin.py) removes the common suffix of $u$ and $v^{-1}$.
Equal references allow whole subwords to cancel. Different references
with matching final letters are split until letters disagree or a stack
empties. All decisions use exact comparisons.

[dag_check.py](dag_check.py) rechecks every concatenation boundary,
length and root abelianization. It also assigns $x_i\mapsto(0\ i)$ in
$S_7$ and compares all computed images with direct substitution into the
Artin action, repeating with two further tuples. The last column uses the
first assignment. Each result differs from $(0\ 1)$. These are evaluations
of free words, distinct from the strand permutation of the braid, which is
trivial in every row.
