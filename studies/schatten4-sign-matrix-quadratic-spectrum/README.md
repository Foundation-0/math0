# Exact quadratic-range Schatten-4 spectrum of rectangular sign matrices

Let $A\in\{\pm1\}^{2b\times n}$ with $b\ge2$ and $n\equiv2\pmod4$. Write

$$E(A)=\sum_{i<j}\langle A_i,A_j\rangle^2.$$

The diagonal of $AA^\top$ consists of $n$, so the fourth Schatten moment is

$$\|A\|_{S_4}^4=\operatorname{tr}((AA^\top)^2)=2bn^2+2E(A).$$

The theorem `obstruction` gives

$$E(A)=4b(b-1)+4x,\qquad x\ge0,\quad x\bmod4\in\{0,1\}.$$

For every $k$ with $2b\le2^k$, take $n=2^{k+1}+2$. The theorem `realize` attains every permitted integer $x$ in the interval $0\le x\le b^2+4b-4$. At these widths the minimum is $2bn^2+8b(b-1)$, and within the guaranteed interval the excesses over the minimum begin $0,8,32,40,64,72,\ldots$ (subject to the interval endpoint). The endpoint is a guaranteed range of coverage. Its maximality and literature priority remain open in this study.

## Proof mechanism

Let $p_i$ be the product of the signs in row $i$. The congruence of the row Gram entry is

$$\langle A_i,A_j\rangle\equiv n-1+p_i p_j\pmod4.$$

When $n\equiv2\pmod4$, squaring gives a nonnegative increment divisible by 16 above the base value $2+2p_i p_j$. Summing yields

$$E(A)+4b=4b^2+\left(\sum_i p_i\right)^2+16u,\qquad u\in\mathbb Z_{\ge0}.$$

The row-product sum is even, so $x=d^2+4u$ for an integer $d$. This produces the residue obstruction.

For the converse, two orthogonal Walsh blocks of width $2^k$ are augmented by two columns. Flipping one entry in the last row of each block gives a matrix with $q$ rows on one side of the cut and $2b-q$ on the other. For $b\le q\le2b-1$ and $0\le t\le q$, `attained` gives the exact increment $x=(q-b)^2+4t$. The intervals for successive values of $q-b$ of the same parity cover the stated quadratic range (`cover`, `realize`). The parity mechanism is classical, and the quadratic-range converse is a candidate original refinement.

The formalisation represents columns as Boolean-valued functions on row indices and proves the integer energy formulation. The trace identity above connects that formulation to the spectral moment.

## Verification

`Schatten4SignMatrixQuadraticSpectrum.lean` has 14 named theorems and imports only `Init`. Every theorem's axioms are within `propext`, `Classical.choice` and `Quot.sound`. `Audit.lean` prints the dependencies of all 14 theorems.

`verify_schatten4_sign_spectrum.py` computes binary Walsh characters directly, with integer arithmetic and explicit failure checks. Per run it checks 2,401 construction instances across 33 parameter pairs, 2,367 interval membership comparisons, all 32,768 normalised $4\times6$ sign matrices, a minimum witness and six forbidden-excess controls.

With Lean 4.36.0 and Python 3 available, reproduce the checks in a temporary directory from this study directory.

```sh
sha256sum -c SHA256SUMS
work=$(mktemp -d)
cp Schatten4SignMatrixQuadraticSpectrum.lean Audit.lean verify_schatten4_sign_spectrum.py lean-toolchain "$work/"
(
  set -e
  cd "$work"
  export LEAN_SYSROOT="$(lean --print-prefix)"
  export LEAN_PATH="$PWD:$LEAN_SYSROOT/lib/lean"
  lean --version
  lean -DwarningAsError=true -o Schatten4SignMatrixQuadraticSpectrum.olean Schatten4SignMatrixQuadraticSpectrum.lean
  lean -DwarningAsError=true Audit.lean
  leanchecker -v Schatten4SignMatrixQuadraticSpectrum
  leanchecker --fresh Schatten4SignMatrixQuadraticSpectrum
  python3 -I -B verify_schatten4_sign_spectrum.py > normal.out
  python3 -I -O -B verify_schatten4_sign_spectrum.py > optimised.out
  python3 -I -B -W error verify_schatten4_sign_spectrum.py > strict.out
  cmp normal.out optimised.out
  cmp normal.out strict.out
  cat normal.out
)
```

The three oracle outputs are identical (`OK` followed by a line feed).
