# How many primes would a covering for Erdős 203 need?

Give each prime $p\ge5$ one translate of the kernel of $(k,\ell)\mapsto 2^k3^\ell\pmod p$. Even after using **every prime through a million**, a finite cover of the exponent plane would still need **at least 2,137 further primes**, each with image order greater than 20,000. There is no bound on the period in this assertion.

This is a computer-assisted obstruction to one construction for [Erdős 203](https://www.erdosproblems.com/203), open as of 18 December 2026. Erdős and Graham ask for a positive $m$ coprime to 6 for which $2^k3^\ell m+1$ is composite for every $k,\ell\ge0$. An affirmative answer could use a larger cover or have no finite covering proof at all.

## Where the count comes from

Write $d_p=|\langle 2,3\rangle\bmod p|$ and let $w(d)$ count the distinct prime factors of $d$ at least 5. The actual set $P$ has 78,599 primes. Include $p\ge5$ whenever **any** of the following holds.

* $p\le10^6$
* $d_p\le20000$
* $d_p\mid1441440$
* $d_p<14000(5/3)^{w(d_p)}$

For every choice of the translates there is a measure supported on the points they miss, of mass at least

$$
R=\frac{6488963246239707011893}{42515280000000000000000}.
$$

Each further coset has mass at most $1/14000$. Consequently $\lceil14000R\rceil=2137$ primes outside $P$ are necessary. The measure lives on any common period torus, with extra coordinates supplied uniformly as needed. **Its mass is weighted.** The ordinary proportion missed need not be as large as $R$.

Equivalently, for every positive $m$ and every list of at most 2,136 further primes, there are arbitrarily large $k,\ell$ for which the term has no prime divisor in $P$ or on the list. Take both exponents positive to dispense with 2 and 3. A term surviving this test could still be composite.

The [proof](proof.md) gives sharp coefficients for two kinds of line intersections in the distortion method. The distinction matters because when $q$ divides $d_p$ exactly once we see a full affine line in the new coordinate, whereas a condition modulo $q^2$ occupies only a fraction of one. The count uses 4,603,168 pairs across 82 prime factors at which mass can be lost.

## What happens at a fixed period?

The first $D$ with $\sum_{d_p\mid D}1/d_p\ge1$ is 5040. At that period the 31 primes have enough total mass to cover the torus with a little to spare. How much of it can actually be used?

| $D$ | Primes | Sum | Upper bound on covered fraction | With additional power classes |
|---:|---:|---:|---:|---:|
| 5040 | 31 | 143/140 | 537371/725760 | 1427135149/1658880000 |
| 720720 | 99 | 900149/720720 | 3976259/4633200 | 3195306072619/3344302080000 |
| 1441440 | 114 | 260399/205920 | 365797/421200 | 5977106054573/6193152000000 |

These are ordinary densities. Each row allows all primes of any size with $d_p\mid D$. The last column also allows one arbitrary translate of $4\mathbb Z^2$ and one of $q\mathbb Z^2$ for each of any finite set of odd primes $q$. This includes the usual odd-power and fourth-power factorisations, even if one ignores their restrictions on the prime cosets. The upper bounds optimise a relaxation, so the true maxima could be smaller.

At $D=5040$ I get a lower bound of **18,217,229 out of 25,401,600** from

```text
m = 442309846495132437086437459092361272713231375021608599717068653579
```

Changing any one prime's residue cannot improve it. The checker tries all 9,279 choices with the other 30 fixed. This also gives a concrete counterexample to using 0.713 as an upper bound on coverage. Multiplying the uncovered fractions of the three parity directions would require independence. The third parity is the sum of the first two.

## Reproduce

Run in this directory with Python 3.11 or newer. The standard library suffices. The two prime enumerations spend most of their time taking integer gcds. Allow several minutes per run.

```sh
sha256sum -c SHA256SUMS
python3 -I -B check.py
python3 -I -O -B check.py
python3 -I -B -W error check.py
```

Each run reconstructs [certificate.json](certificate.json) and compares every byte. Append `--emit` to print the reconstruction instead. The two implementations share the mathematical specification and the multiplier. Neither imports the other's algorithms. The driver compares their independently reconstructed inventories, characters, layer sums, projections and swap counts. The certificate counts one comparison per layer, separately recording the number of pairs inside the sums. The small tests include one-generator controls, direct counts on residue squares, lines attaining both coefficients and rejected changes to the arithmetic.

## Earlier work

The [discussion](https://www.erdosproblems.com/forum/discuss/203) includes AnimishSharma's density test and bounded search, and veljjanoski's complete small-index pools, local search and strip obstruction. The [search repository](https://github.com/veljjanoski/erdos203) already reports coverage around 71.7% at 5040. The [12 October](https://www.erdosproblemaday.com/day/203-no-covering-system-with-period-up-to-30000) and [14 October](https://www.erdosproblemaday.com/day/203-the-quotient-lemma-lines-close-the-open-pools) calculations exclude ordinary periods through 65,520 and several further pools including 720720. They also explain the quotient test. The argument here uses it on a common kernel before passing to the remaining prime powers.

The redistribution step follows [Balister, Bollobás, Morris, Sahasrabudhe and Tiba](https://arxiv.org/abs/2211.01417), building on Hough's method. Distinct primes can have equal indices here. No distinct-moduli hypothesis enters the calculation. The [fixed-base construction of Virbalas](https://arxiv.org/abs/2610.05149) varies one exponent. The second independent exponent is essential here.
