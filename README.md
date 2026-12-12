# Diophantine certificates

For $\sqrt{661}$, the **39 digits of one continued-fraction period**
fit in a single [record](certs/pell-661.cert). They prove that the first positive
solution of $x^2-661y^2=1$ is

$$
\begin{aligned}
x &= 16421658242965910275055840472270471049,\\
y &= 638728478116949861246791167518480580.
\end{aligned}
$$

Checking the norm proves that the pair works. Checking the first
return of the continued fraction proves that no smaller pair works.

This repository gives **71 certificates** with an exact Python
constructor and two readers. The standalone C11 reader has its own
arithmetic and algorithms. Neither reader uses floating-point
approximations, a primality service or a curve database.

[Mathematical foundations](WHY_ANALYSIS.md) ·
[Verification and limits](VERIFICATION.md) · [MIT license](LICENSE)

## Reproduce

Use a Linux environment with Python 3.10 or newer, Make, a C11 compiler
supporting `__int128` and overflow intrinsics, address and undefined
behaviour sanitizers, and `sha256sum`. No package installation or
network access is needed with those tools present.

```sh
make check
```

The check verifies the manifest, performs four isolated byte-identical
replays, runs both C profiles and tests **522 corrupt certificates**
and **120 paired changes to the verifier source**. The extra positive
checks include all 969 nonsquare radicands through 1000.

For a single record, run either reader from the repository root.

```sh
make
build/check certs/pell-661.cert
python3 -I -B run.py verify certs/pell-661.cert
```

To construct a new ABC proof, supply the positive coprime summands
in the desired order. The example below writes a new file under
`build/` and verifies it with C.

```sh
python3 -I -B run.py abc 5 27 > build/example.cert
build/check build/example.cert
```

Use `make replay` to compare the examples against a fresh in-memory
construction. Use `python3 -I -B run.py generate --out build/examples`
to save a separate copy, or `make bench` for local timings.

## Results

| Family | Files | What the readers establish |
|---|---:|---|
| [Continued fractions](docs/quadratic.md) | 26 | 12 primitive periods, 12 positive and 9 negative fundamental solutions, 12 Legendre comparisons and two spectrum records |
| [Lattice reduction](docs/lattice.md) | 11 | Four basis examples, three minimal polynomials and four simultaneous approximation bounds |
| [ABC and Szpiro](docs/abc.md) | 19 | 82 recursive prime proof nodes across the examples, radicals, minimal discriminants, conductors and rational bounds on both ratios |
| [Rational torsion](docs/torsion.md) | 15 | All 15 groups in Mazur's list, 107 table entries, 1,009 ordered sums, two reduction bounds per curve and four further rational identities |

**Approximation constants.** Write $K=\liminf_{q\to\infty}q\|q\alpha\|$
with distance to the nearest integer. The [periodic words](certs/markov.cert)
attain $1/\sqrt5$, $1/\sqrt8$ and seven more constants for Markov numbers
through 200. The [gap record](certs/spectrum-gap.cert) supplies the
endpoint and digit inequalities in a direct proof that no $K$ lies
strictly between $1/\sqrt{13}$ and $1/\sqrt{12}$. The notes distinguish
this argument from the use of Markov's theorem above $1/3$.

**What a short row means.** For $\sqrt2+\sqrt3$, LLL finds
[$X^4-10X^2+1$](certs/relation-2-3.cert). Its rounded lattice residual
is 9 but the polynomial evaluates to zero in the biquadratic field.
For [two radicals](certs/simultaneous-2-3.cert), the readers prove

$$
\frac1{58}\le\max\{\lvert41\sqrt2-58\rvert,\lvert41\sqrt3-71\rvert\}<\frac1{57}.
$$

**Radical and height.** For [Reyssat's example](certs/abc-reyssat.cert),
$2+3^{10}\cdot109=23^5$, the radical is 15042 and the quality is
strictly between $665/408$ and $207/127$. In particular it exceeds
$1.6299$. For [Nitaj's example](certs/abc-nitaj.cert) the ordered
Frey curve has conductor 53130 and Szpiro ratio exceeding $1052/153$.
The [de Weger example](certs/abc-de-weger.cert) uses $1+4374=4375$.

**Full torsion.** On $y^2=x^3-1386747x+368636886$ the points
$(-933,29160)$ and $(282,0)$ generate
[$C_8\times C_2$](certs/torsion-2-08.cert). The table proves
independence. Counts of 16 over both $\mathbb F_{11}$ and
$\mathbb F_{13}$ exclude extra rational torsion.

These are finite results. The global classification theorems and local
reduction theory used to interpret them are identified in the notes.
The conjectural uniform height bounds remain open.
