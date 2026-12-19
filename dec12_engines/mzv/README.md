# Hoffman coordinates through weight 12

Use increasing summation indices, as in [OpenAI, *Algebraic independence of odd zeta values*, §1.1](https://github.com/openai/math/blob/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/build/main.tex#L121-L170).
Thus `1 2` means $\sum_{0<i<j} i^{-1}j^{-2}$. The final part must be at least two.
Reverse input and output tuples if using decreasing summation indices.

Run from this directory with a C11 compiler and Python 3.10 or newer.

```sh
export CUDA_VISIBLE_DEVICES='' WEIGHTS=0 PYTHONDONTWRITEBYTECODE=1
export ENGINE_BIN="$(mktemp -d)"
cc -std=c11 -O3 -Wall -Wextra -Werror hoffman.c -o "$ENGINE_BIN/hoffman"
python3 -I -B mzv.py 1 2 5
python3 -I -B test.py
```

For example, `normal_form((1, 2, 5))` gives the following expansion with
`Fraction` coefficients. The CLI prints one term per line.

$$
\zeta(1,2,5)=\tfrac{361}{55}\zeta(3,3,2)+\tfrac{314}{55}\zeta(3,2,3)
 +\tfrac{246}{55}\zeta(2,3,3)-\tfrac{21016}{825}\zeta(2,2,2,2).
$$

## Mathematical input

Theorem 1.2 (`thm:hoffman`) in the December 11 edition states

> Let $E=\mathbb{Q}$ or $\overline{\mathbb{Q}}$. The Hoffman family
> $\bigl(\zeta(u)\bigr)_{u\in\{2,3\}^*}$ is an $E$-basis of
> the $E$-algebra of multiple zeta values. In each weight $w$
> the corresponding subfamily is a basis for the $E$-span of
> all multiple zeta values of weight $w$.

The recurrence preceding (1.1), `eq:zagier`, is
$d_w=d_{w-2}+d_{w-3}$ for $w\ge1$, with $d_0=1$ and $d_j=0$ for $j<0$.
The empty word has value one. The theorem specifies the target coordinates.
The reduction uses the following finite relation system.

* Encode $k$ as a one followed by $k-1$ zeros. Reversal and bit complementation give the dual word.
* Equate the shuffle of bits with the stuffle of parts, counting multiplicities. In the stuffle, coincident indices contribute their summed exponent.
* Include the product of $(1)$ with each admissible word of weight $w-1$. The degree-one regularization terms cancel, leaving only convergent terms. Both implementations check this cancellation.

## Computation and checks

`hoffman WEIGHT` collapses dual pairs, pivots outside the Hoffman basis and
back-substitutes modulo five primes. Each output block starts with the prime
and the basis words encoded as binary integers printed in decimal. Subsequent
rows contain an index and its residues in that basis. Python reconstructs
rationals by the Chinese remainder theorem and the extended Euclidean algorithm.

`table(w)` caches a verified, read-only map. Python independently generates the
relations, checks every residual with integer arithmetic after clearing
denominators, and checks the identity block on the basis. It also pivots
on the full set of nonbasis columns modulo 127. Full column rank there
certifies full column rank over the rationals. Thus even an incorrect modular
lift cannot pass as an alternative solution. In weight 12 there are 1,024
admissible indices, 1,012 pivots and 12 basis elements. Inputs above weight
12 are rejected. Sufficiency of this relation set at higher weights is untested.

The tests compare a separate direct `Fraction` elimination through weight 9.
For all weights they also evaluate every index independently by
[Borwein et al., Hölder convolution (7.1)](https://arxiv.org/abs/math/9910045).
The iterated integral is split at $2/5$. Each cut contributes a prefix
polylogarithm at $2/5$ times the reversed, complemented suffix polylogarithm
at $3/5$. The series use 210 terms and 55 decimal digits. The asymmetry
exercises both sides of the duality check. Across 2,048 forms including
the empty word and 4,079 relations, observed maximum absolute residuals
were $1.20\times10^{-47}$ and $6.38\times10^{-46}$ respectively. The test
threshold is $10^{-14}$. These residuals are numerical diagnostics.
