# Which greedy clocks are arithmetically exact?

The greedy clock of EIM-1 sends $x\in[0,1)$ to the fractional part of $\beta x$. For the metallic units $\beta^2=m\beta+1$ every residue class of $\mathbb Q(\beta)/\mathbb Z[\beta]$ has exactly one purely periodic state, and the Smith factors of $M^n-I$ count the states that return after $n$ steps ([#549](https://github.com/Foundation-0/math0/pull/549), [#559](https://github.com/Foundation-0/math0/pull/559), after Qu, Rao and Yang 2005).

This study proves that no other Pisot unit has this property, and measures the failure exactly. [The manuscript](MANUSCRIPT.md) has the proofs.

## Results

Let $a_n$ be the number of points fixed by the $n$th greedy iterate, and $E_\beta(n)=a_n-|N(\beta^n-1)|$ the *Lefschetz defect*: fixed states minus fixed residue classes.

* **Closed form.** For every Pisot number, $\exp\sum_nE_\beta(n)z^n/n$ is an explicit rational function built from the digit expansion of 1 and the exterior powers of the companion matrix. For the Tribonacci number $E_\beta(n)=\operatorname{Tr}(\beta^{-n})-3[3\mid n]$.
* **Rigidity.** $E_\beta\equiv0$ exactly for the integers and the metallic units $\beta^2=m\beta+1$. $E_\beta$ is bounded exactly for the integers and the quadratic units. In every other case $|E_\beta(n)|$ grows like $\Theta^n$ with $\Theta\ge\beta^{(d-2)/(d-1)}>1$.
* **Return law.** For a Pisot unit and any modulus $q$ divisible by $\beta^n-1$ in $\mathbb Z[\beta]$, the number of states of $q^{-1}\mathbb Z[\beta]\cap[0,1)$ returning after $n$ steps is the Smith count plus $E_\beta(n)$. The number of surplus periodic states satisfies $\Delta_\beta(q)\ge|E_\beta(n)|$.
* **Classification.** One periodic state per class, $P_\beta(q)=q^d$ for all $q$, the Smith return law, and $\beta^2=m\beta+1$ are equivalent. The defect $\Delta_\beta(q)$ is bounded if and only if the degree is 2; in degree $d\ge3$ it exceeds $q^{(d-2)/(d-1)-\varepsilon}$ infinitely often.
* **Counterexamples.** Seven natural extensions of the quadratic laws fail, each with an explicit witness: for instance $\beta^3=3\beta^2-1$ has norm $-1$ and two fixed states in $\mathbb Z[\beta]$, and for the plastic number two states of one class modulo 5 are exchanged by $T^4$.

The growth exponent of $\Delta_\beta(q)$ and the existence of a quasi-polynomial law in degree $\ge3$ remain open; Section 9 of the manuscript states the questions precisely.

## Scope and attribution

The fixed-point formula for the greedy map is classical (Takahashi; Ito and Takahashi; Flatto, Lagarias and Poonen) and is reproved here in a page. The toral count is the Lefschetz formula. The exact quadratic clocks are from #549, #559 and the open #567 and #576, which also contain the Tribonacci gap graph and the Multinacci results that this study does not reprove. The closed form of the defect, the rigidity theorem, the saturated return law, the defect bound and the classification are derived here.

The primary literature could be consulted only through abstracts and search summaries in this session. We did not find the classification or the defect bound there, and we claim no priority.

## Run the checks

Python 3.10 or later, standard library only, about two minutes.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_lefschetz_defect.py
python3 -I -B independent_oracle.py
~~~

Each program prints `PASS` and exits 0, or prints `REJECT` with the failed check and exits 10.

| File | Contents |
|---|---|
| [MANUSCRIPT.md](MANUSCRIPT.md) | Statements, proofs, closed forms, counterexamples, open questions |
| [verify_lefschetz_defect.py](verify_lefschetz_defect.py) | Primary engine: digit series, Parry polynomial, exterior powers, every digit word; 29 bases, ages 1 to 24 |
| [independent_oracle.py](independent_oracle.py) | Oracle: complete lists of periodic states by orbit following; 17 units, 167 moduli, 327 saturated pairs |
| [CERTIFICATES.json](CERTIFICATES.json) | Section `spectral` from the primary engine, section `census` from the oracle |
| [SHA256SUMS.txt](SHA256SUMS.txt) | Digests of the other five files |

The two programs share no code. The primary engine counts fixed points through digit words and series; the oracle lists periodic states through orbits and never forms a word, a series or a determinant. The oracle reads the primary engine's counts from the certificate and checks them against its own lists at every saturated pair. Run with `--seal`, each program rewrites its own section of the certificate; seal the primary engine first.
