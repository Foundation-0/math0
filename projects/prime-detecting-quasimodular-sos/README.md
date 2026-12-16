# Prime-detecting coefficients and rational SOS partitions

Author — Ahraz Arifuddin

## Prime detection

Write $\sigma_j(n)=\sum_{d\mid n}d^j$. The two scaled coefficients are

$$
6b_6(n)=(n^2-n+1)\sigma_1(n)-\sigma_3(n),
$$

$$
24b_k(n)=(n^2+1)\sigma_{j+2}(n)-n^2\sigma_j(n)-\sigma_{j+4}(n),
\qquad k=8+2m,\quad j=k-7,\quad m\ge 0.
$$

For every $n\ge 2$, `six_detects` and `higher_detects` prove that each scaled
coefficient vanishes exactly when $n$ is prime. At weight six, the terms for
$1$ and $n$ cancel. At higher weights, the divisor contribution factors as
$d^j(d^2-1)(n^2-d^2)$. Each divisor strictly between $1$ and $n$ contributes
a positive term.

## Repaired congruence

Three counterexamples to the indices in Corollary 1.4 of Chrobak–Craig,
*Universal Ramanujan-type congruences for prime-detecting quasimodular
forms* ([arXiv:2608.18892](https://arxiv.org/abs/2608.18892)), can be checked
with integer arithmetic.

| Prime | Index | Coefficient | Residue |
| ---: | ---: | ---: | ---: |
| 3 | 144 | $b_6$ | 1 |
| 31 | $2^{150}$ | $b_8$ | 17 |
| 127 | $2^{882}$ | $b_{10}$ | 122 |

For a prime $p=2^d-1\ge 3$, `repaired` proves that every weight above satisfies

$$
b_k\left(2^{dp-1}(2n+1)\right)\equiv 0\pmod p
\qquad(n\ge 0).
$$

The proof retains the denominator in the divisibility statement. For $p=3$
it uses divisibility by nine for the odd-power divisor sums before cancelling
the factor of three. The specializations `repaired_three` and `repaired_seven`
give the progressions $64n+32$ and $2^{21}n+2^{20}$.

## Sums of squares

For $r\ge 0$ define $G_r(s)=\sum_{i=0}^r s^i$ and
$W_r(s)=\sum_{i=0}^{r-1}(r-i)s^i$. The theorem `partition` proves the
denominator-cleared identity for every integer $s$.

$$
G_r(s)+(1-s)W_r(s)=r+1.
$$

The proof adds $G_r$ to $W_r$ at each step. The lemma `weighted_step` gives
the equivalent recurrence $W_{r+1}=r+1+sW_r$. Dividing by $r+1$ gives the
rational partition of unity.

On the ball, set $s=\sum_j x_j^2$. Each power expands into squares of
monomials with positive multinomial coefficients. Lean proves the resulting
polynomial identity in $s$; the step from positive multinomial coefficients
to a sum of squares is prose, supported by the finite Python checks of the
Gram bounds ($n\le3$, $r\le5$). The theorem `ball_two`
uses two variables and $r=2$, with denominator three. On the box, use
$s=x_j^2$ separately for each coordinate and multiply the identities.
The theorem `box_tensor` gives denominator $(r+1)^n$ in dimension $n$.
The instance `box_three` has $n=r=3$ and denominator 64. These are
Theorems 3.7 and 3.8 of Henrion–Ibrahim–Magron, *Exact certification for
conic optimization over quadratic modules: partitions of unity and recession
directions* ([arXiv:2611.06315](https://arxiv.org/abs/2611.06315)).

## Verification

The Lean development uses only `Init` from Lean 4.36.0 and avoids
`propext`, so every theorem is expected to have an empty axiom list. The
PR ships no axiom-audit log, so the replay below is the evidence a reader can
reproduce: it generates a file importing the module and prints the axioms of
all 130 theorems. Build the module first (`lake build` in `lean/`, as in the
steps below), because the replay imports it. Then run from `lean/`:

```sh
check=$(mktemp --suffix=.lean)
{ echo "import PrimeDetectingQuasimodularSOS"; \
  awk '/^theorem / { print "#print axioms PDQ." $2 }' \
    PrimeDetectingQuasimodularSOS.lean; } > "$check"
lake env lean "$check"
rm "$check"
```

Each line must end with `does not depend on any axioms`.
The Python verifier uses exact integer and rational
arithmetic from the standard library. It tests weights 6 through 14 in steps
of two for $2\le n\le120$, the counterexamples and selected repaired
progressions. It compares ball polynomial coefficients through $r=12$,
checks diagonal Gram bounds for $n\le3$ and $r\le5$, and expands box
products for $n,r\le3$.

Run from this directory.

```sh
(cd lean && lake build)
python3 -I -B verify_quasimodular_sos.py
sha256sum -c SHA256SUMS
```

The verifier regenerates `QUASIMODULAR_SOS_CERT.json`. A successful run
reports 4,417 checks and zero failures.

## License

Apache License 2.0 (see [LICENSE](LICENSE)).
