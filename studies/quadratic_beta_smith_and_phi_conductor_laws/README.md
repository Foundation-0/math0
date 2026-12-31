# Periodic states of quadratic beta-maps

This study derives an exact conductor return formula and recapitulates the metallic-clock classification. For the metallic quadratic units $\beta^2=m\beta+1$ with $m\ge1$, it classifies periodic points of the greedy map and computes how much longer a golden-ratio unit takes to return when the congruence is tested in a smaller order.

Section 1 revisits the periodic domain, residue bijection and Smith-factor count already established in [Math0 #549](https://github.com/Foundation-0/math0/blob/b1356b24424d1c9a3067aa07065c48a114ce1ded/studies/eim1_metallic_clock_smith_factors/MANUSCRIPT.md) and [golden-return-grids](https://github.com/Foundation-0/math0/blob/b1356b24424d1c9a3067aa07065c48a114ce1ded/studies/golden-return-grids/FINDINGS.md). It supplies an alternative uniqueness argument. The broader finite grid is a replication, not a new general result. [Qu, Rao and Yang (2005), Periods of β-expansions and linear recurrent sequences](https://www.impan.pl/shop/en/publication/transaction/download/product/82162), Theorem B and Lemmas 2.2–2.3, give the periodic domain and lattice tiling/uniqueness; Remark 2.4 gives the norm +1 boundary counterexample. Theorem 1.1 already relates return periods of quadratic periodic points to modular recurrence; Theorem 1.2 notes that the period may be a multiple when the modulus shares the index of the order. Section 2 gives an explicit multiplier for odd powers of the golden ratio in the smaller order. No global priority is asserted.

## Results

For every integer $m\ge1$, let $\beta>1$ satisfy $\beta^2=m\beta+1$ and put $R=\mathbb Z[\beta]$. For every $q\ge1$, the periodic points in $q^{-1}R\cap[0,1)$ occupy two rectangles in the real and conjugate coordinates. Each class modulo $R$ has one periodic point.

The scope is the norm-$-1$ family. For the norm-$+1$ unit $\beta=\varphi^2$, where $\beta^2=3\beta-1$, both $0$ and $\beta-2$ are fixed in the same residue class, so the one-per-class claim does not extend to general quadratic units. Two Smith factors count the points fixed by the $n$th iterate for every $n\ge1$.

For every positive odd $h$ and $q\ge2$, put $t=\varphi^h$ and $f=F_h$. If $d$ is the order of $t$ modulo $q$ in $\mathbb Z[\varphi]$, its order modulo $q$ in $\mathbb Z[t]$ is $d f/\gcd(f,F_{hd}/q)$. The conductor $f$ measures the restriction on the coefficient of $\varphi$ in the smaller order.

For $m=1$, $n=4$, and $q=5$, the Smith factors are $1$ and $5$. The fourth iterate fixes five states, one of which is rational. [The manuscript](MANUSCRIPT.md) gives the endpoint arguments and the conductor proof, including the prime $2$.

## Classical foundations

Rényi (1957) and Parry (1960) established the framework for greedy $\beta$-expansions. Schmidt (1980) studied periodicity for Pisot numbers; as reported in Math0 #549 via Masáková and Pelantová (2024), his rational orbit result covers the quadratic units $\beta^2=m\beta+1$. [Rényi](https://doi.org/10.1007/BF02020331), [Parry](https://doi.org/10.1007/BF02020954), [Schmidt](https://doi.org/10.1112/blms/12.4.269).

Ito and Rao (2005) proved the purely periodic criterion for $\beta$-expansions with a Pisot unit base. [Ito and Rao](https://doi.org/10.1090/S0002-9939-04-07794-9).

The two-coordinate domain belongs to the natural-extension and Rauzy-fractal tradition of Ito and Takahashi, Rauzy, Thurston, and Praggastis. Smith's normal form (1861) diagonalises the integer multiplication matrix. Wall's work (1960) on Pisano periods gives the modular Fibonacci and Lucas context for the return calculation. [References and scope](MANUSCRIPT.md#references).

## Run the checks

From this directory, use a POSIX system with Python 3.10 or later and an external writable temporary directory.

~~~sh
python3 -I -B verify_bundle.py --root . --check
~~~

The **primary verifier** ([source](verify_quadratic_beta_laws.py)) computes the Smith factors and the conductor formula with integer arithmetic. The **independent oracle** ([source](independent_oracle.py)) walks the greedy map, enumerates the residue kernel, and walks the modular unit until it returns. Each computes the entire report with its own code.

Both check 2,880 fixed-point cases with $1\le m\le6$, $1\le n\le24$, $1\le q\le20$, and 1,287 conductor cases with odd $1\le h\le25$ and $2\le q\le100$. The [certificate](CERTIFICATES.json) stores the individual cases. The [receipt](BUNDLE_RECEIPT.json) records the live verification counts, and the [manifest](SHA256SUMS.txt) seals the other eight files.

The mutation script runs 16 faults through the small math-only probe, 14 paired across both engines and 2 in the primary engine alone, and reports count-changing faults separately from endpoint-fixture faults. It tests altered probe certificates and a changed full certificate. It also injects exceptions into both stages of both engines.

The bundle command checks ordinary and optimised results, unsafe paths, integer-only source rules, and manifest damage. The bundle directory can be read-only.

Each script also has a light mode used to confirm the guards accept a clean copy: `--probe` for the engines, `--guard` for the mutation script and the bundle command.

| Exit | Label | Meaning |
| --- | --- | --- |
| 0 | | Checks passed |
| 1 | RUN-ERROR | A control or child process failed unexpectedly |
| 10 | MATH-REJECT | A mathematical check failed |
| 11 | CERT-REJECT | A certificate or receipt disagreed with the live report |
| 12 | GUARD-REJECT | A path, file, source, or manifest check failed |
| 13 | TIMEOUT | A verification time limit expired |
