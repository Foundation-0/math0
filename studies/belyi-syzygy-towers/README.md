# The first prime-power ambiguity in Belyi–syzygy towers

At degree 18, two connected three-point examples give identical fixed-space counts at every prime power on every fibre. Testing order 6 on the first fibre gives opposite answers to the question $Q_{\rm syz}>1$.

| Fibre over zero | Fixed coordinates at order 6 | Weight over zero | Total weight | Quality |
|---|---:|---:|---:|---:|
| $A=(2,3,3,10)$ | 10 | $5/3$ | $53/3$ | $54/53$ |
| $B=(1,5,6,6)$ | 14 | $7/3$ | $55/3$ | $54/55$ |

Both have type $(4,1^{14})$ over one and $(18)$ over infinity. Their orders at these last two punctures are 1, so the two fibres contribute $15+1$ to each weight. Infinity enters once.

**Degree 18 is minimal.** Among partitions of the same positive degree through 18, the only distinct pair giving identical prime-power counts is $A,B$, up to permutation and interchange. One further measurement at 6 recovers the partition. After postcomposition by the power $t\ge1$, one further measurement at $6t$ still recovers the original partition, with the same bound on the starting degree.

## What the measurements see

For a partition $X$ of $D$ into local indices, write

$$
C_X(m)=\sum_{e\in X}\gcd(m,e),\qquad
r(m,e)=\frac{m}{\gcd(m,e)},\qquad
W_X(m)=\frac{C_X(m)}m=\sum_{e\in X}\frac1{r(m,e)}.
$$

The same integer appears in two calculations. An upstairs valuation $v$ is allowed precisely when $m\mid ev$, equivalently $r(m,e)\mid v$. On the rational sequences of period $e$, the translation $u(i)\mapsto u(i+m)$ fixes exactly the sequences of period $\gcd(m,e)$. Restriction to that many entries and periodic extension are inverse linear maps. Taking the cycles together gives $C_X(m)$ independent coordinates.

With $q=p^k$ and $p$ prime, the increments satisfy

$$
C_X(pq)-C_X(q)=q(p-1)\,\#\{e\in X:pq\mid e\}.
$$

Thus the measurements give exactly the length and the separate divisibility counts for each prime. We include $k=0$ so the starting value is explicit. A prime larger than the degree also gives the length. What can be lost is which powers of different primes occur on the *same* cycle. Here the entire signed difference is

$$
C_A(m)-C_B(m)=4\bigl(\mathbf{1}_{10\mid m}-\mathbf{1}_{6\mid m}\bigr).
$$

The difference at 10 has the opposite sign to the one at 6. At 10 both weights over zero are already less than 2, so the two orders distinguish the lists but only 6 reverses the decision.

### Why nothing smaller works

For degree at most 18 the only parts involving multiple primes are $6,10,12,14,15,18$. Let their multiplicities be $(a,b,c,d,e,f)$. Replace each such part $uv$ by the two coprime prime powers $u,v$, subtracting a formal copy of 1 to preserve the length. This preserves every prime-power measurement, and the change in degree is $(u-1)(v-1)$ per part. Consequently equal measurements and equal degree force equal values of

$$
a+2b+3c+3d+4e+4f.
$$

Only eleven multiplicity vectors fit the degree budget. Given two candidates $x,y$, the first must also budget at least $(c_y-c_x)_+$ copies of 4, $(b_y+e_y-b_x-e_x)_+$ copies of 5, $(d_y-d_x)_+$ copies of 7 and $(f_y-f_x)_+$ copies of 9. Here $z_+=\max(z,0)$. Applying the same test in reverse leaves only one distinct possibility, a single 10 against two 6s. The separate counts and degree then force the missing parts. [Rigidity.lean](Rigidity.lean) derives the linear constraints from the measurements, checks the small table in the kernel and recovers arbitrary lists up to permutation.

## What survives composition

Write $tX$ for the partition obtained by multiplying each part by $t$. For every positive $m,t$,

$$
C_{tX}(m)=\gcd(m,t)\, C_X(r(m,t)),\qquad
W_{tX}(m)=W_X(r(m,t)).
$$

[PrimeBands.lean](PrimeBands.lean) proves that common scaling both preserves and reflects equality of all prime-power measurements. For the reverse implication one can strip off factors of $p$ from $t$ by moving up one measurement at a time. The part of $t$ coprime to $p$ leaves each measurement unchanged.

For either $X=A,B$, the three fibres of the power family are

$$
tX,\quad (4,1^{18t-4}),\quad (18t).
$$

[Witnesses.lean](Witnesses.lean) checks the two base permutations for each example, including coverage of all eighteen labels and the fact that their product advances each label by one modulo 18. The product is transitive and its inverse supplies the infinity cycle. For the power construction, take $t$ blocks of eighteen labels. Advance one block at a time, applying the first permutation on wraparound. Apply the second permutation only on the initial block. The product returns there after $t$ steps by the original full cycle. This gives the displayed cycle types. The general block construction is an argument here, with direct permutation tests through $t=30$ in the oracle. The formal all-$t$ result works on the displayed partitions.

At orders $(m,1,1)$ the total weight is $18t-2+W_X(r(m,t))$. [PowerFamily.lean](PowerFamily.lean) proves the two decisions differ **if and only if** $r(m,t)=6$. In that case the surpluses are $+1/3$ and $-1/3$ and the qualities are $54t/(54t-1)$ and $54t/(54t+1)$. Indeed $C_X(n)\le18$ settles all $n\ge10$, leaving nine orders to check. The choice $m=6t$ always works.

## Any number of punctures and either genus

Take one list $X_i$ of positive local indices summing to $D$ for each of $n$ distinct target points. Give it an integer order $m_i\ge1$. Write $g,h$ for source and target genus, $R$ for total ramification off the marked fibres and $N=\sum_i |X_i|$. The geometric input is the numerical Riemann–Hurwitz identity

$$
2g-2=D(2h-2)+\sum_i\sum_{e\in X_i}(e-1)+R.
$$

Use the logarithmic degree $d=D(2h-2+n)$, weight $W=\sum_i W_{X_i}(m_i)$, saving $s=N-W$ and correction

$$
E=\sum_i\sum_{e\in X_i}\frac{e-\gcd(e,m_i)}{m_i}\ge0.
$$

[Balance.lean](Balance.lean) proves both expressions for the same surplus,

$$
d-W=s+2g-2-R
=D\left(2h-2+n-\sum_i\frac1{m_i}\right)+E.
$$

For $W>0$, $d/W>1$ exactly when $s+2g>2+R$. This is also exactly when a positive rational loss $\varepsilon$ is possible in $(1+\varepsilon)W<d$. The scale dichotomy proves boundedness for the three abstract inequalities $dL\le H$, $\rho\le WL$, $H\le\lambda\rho+1$ precisely when $\lambda W<d$, for nonnegative rational $\lambda$.

A second consequence counts exceptions directly. Let $b$ count points where $m_i\nmid e$, each once. [Divisibility.lean](Divisibility.lean) gives

$$
D\left(2h-2+n-\sum_i\frac1{m_i}\right)+R\le 2g-2+b,
$$

**with equality precisely when $e=m_i$ at every marked preimage.** The slack is $E+(b-s)$. The first term vanishes exactly when every $e\mid m_i$, the second exactly when every $m_i\mid e$. In particular, if all failures lie in a set of size $S$, the same upper bound holds with $S$ in place of $b$.

### Refining a fibre

For each outer index $e$ let $Y_e$ be a list of inner indices of common degree $u$. The composite list $Z$ concatenates the lists $eY_e$, retaining repeated occurrences separately. Write $I(X)=\sum_{e\in X}(e-1)$ and $E_X(m)=D/m-W_X(m)$ for $X$ of degree $D$. [Composition.lean](Composition.lean) proves

$$
\begin{aligned}
I(Z)&=uI(X)+\sum_e I(Y_e),\\
W_Z(m)&=\sum_e W_{Y_e}(r(m,e)),\\
E_Z(m)&=uE_X(m)+\sum_e E_{Y_e}(r(m,e)).
\end{aligned}
$$

The orders compose because $r(m,ef)=r(r(m,e),f)$. The nonnegative corrections cannot cancel. With the full inverse image of the marks at the intermediate level, the three numerical genus identities also force $R_{\rm composite}=uR_{\rm outer}+R_{\rm inner}$.

Minimal orbifold pullback and its functoriality have a classical treatment in [Pakovich, *On semiconjugate rational functions*, §§3–4](https://pakovich.github.io/semicon.pdf). The inverse question here is how much of a fibre and its certificate decision can be recovered from single-prime measurements.

## Verification and scope

Run `./verify.sh` in this directory with the pinned 4.36.0 toolchain and the standard library for the oracle. It builds all eight modules in temporary storage, checks the dependency report for each of 49 public theorems and 15 private lemmas, then replays each module from imports and from a fresh environment. The only foundational dependencies permitted are `propext`, `Classical.choice` and `Quot.sound`. Set `JOBS=1` for sequential fresh replays.

[The independent oracle](oracle.py) enumerates all 1,596 partitions of degrees 1 through 18, counts orbits by following permutations and finds residual orders by searching valuations. It also checks 5,780 refinements, 22,595 numerical genus profiles and 60 connected lifts. Three isolated runs, including optimisation and warnings as errors, must agree byte for byte. The 286,831 comparisons include 16 negative controls.

The proofs concern finite cyclic shifts, ramification lists and exact rational certificates. The genus formula is an input for general covers. Realisation of arbitrary lists, arithmetic height estimates, finiteness of Diophantine solutions and infinite-dimensional spectral limits are outside these conclusions.
