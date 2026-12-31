# Cyclotomic clearing denominators, trace-class depth and shift-modification duality

This study proves the exact least integer that clears the denominator of an inverse-phase cyclotomic trace representative. It gives the full local denominator ideal at every prime. It tests when finite shift and trace data force rigid conclusions. Four Python programs verify every finite claim by exact integer and rational arithmetic. The unbounded results rest on the case proofs in the specification and report.

## Main results

### Exact clearing denominator

For modulus $m \ge 1$ and phase $j \in \mathbb Z$, the cyclotomic sum $S(s,j;m) = \sum_a \zeta_m^{sa + j/a}$ (over units $a$ modulo $m$) is always an integral residue functional. Representing it by the ordinary algebra trace requires division by $\Phi_m'$. The least positive integer $D$ clearing that denominator is

$$D(m,j) = \min\{d \ge 1 : m \mid 24 j d^2\} = \prod_{p \mid m} p^{\lceil (\nu_p(m) - \nu_p(24j))_+ / 2 \rceil}.$$

The representative is integral exactly when $m \mid 24j$, and rational under the same condition. The first failure as $m$ increases is $(m,j) = (5,1)$ with $D = 5$.

### Exact local denominator ideal

At each prime $p$ over the cyclotomic ring, write $n = \nu_p(m/\gcd(m,j))$ and $e = \varphi(p^n)$ for $n > 0$. The denominator ideal exponent $\delta$ (in uniformizer units, before multiplying by the ramification index) is:

| Case | $\delta$ |
|---|---|
| $n = 0$ | $0$ |
| $p$ odd, $n = 1$ | $1 - 2/(p-1)$ |
| $p$ odd, $n \ge 2$ | $n/2 - 1/(p-1) - \mathbf{1}_{\{n \text{ even or } p \equiv 1 \bmod 4\}}/e$ |
| $p = 2$, $n \le 3$ | $0$ |
| $p = 2$, $n = 4$ | $1/2$ |
| $p = 2$, $n \ge 5$ | $(n-3)/2 - 4/e$ |

Rounding up gives the integer exponents in $D(m,j)$. At $(25,1)$ the depth is $7/10$ and $D = 5$. Charging the entire prime power would overcharge.

### Shift-modification duality

For a monic polynomial $g$ of degree $d$, the residue pairing $\lambda(a) = [X^{d-1}](a \bmod g)$ is perfect. The regular trace satisfies $\operatorname{Tr}(M_a) = \lambda(g'a)$. Moving the weight by $X - z$ shifts moments to $\mu_{i+1} - z\mu_i$ and multiplies the full Hankel determinant by $(-1)^d g(z)$.

The Desnanot-Jacobi condensation identity $\tau_{r+1}^s \tau_{r-1}^{s+2} = \tau_r^s \tau_r^{s+2} - (\tau_r^{s+1})^2$ holds without division.

When the weight span is stable under $X^2$ and the Wronskian is invertible, $u = 2\partial_x(\tau_x/\tau)$ satisfies the KdV equation $4u_t = u_{xxx} + 6uu_x$. The arbitrary two-mode row $e^{x+t} + 2e^{2x+8t}$ gives residual $-4$ at zero. The commuting shift and cubic evolution alone do not enforce this reduction.

### Flag rigidity classification

For an endomorphism $T$ on a finite-dimensional space with a decreasing flag, one-sided shortness at tolerance $s$ means $TP^i \subseteq P^{i-s}$. Uniqueness holds if and only if every proper rank is retained (plateau length $> s$), there is exactly one primary allocation, and every partially used component is cyclic.

The unique flag is self-dual under a perfect pairing exactly when the rank profile is symmetric and $T^*P^i \subseteq P^i$ for all $i$.

## Verified counts

All figures are exact counts from the staged programs. The programs use only standard-library integer and rational arithmetic with no floating point.

| Program | What it checks | Count |
|---|---|---|
| `smk_relational_engine.py` | Flag pairs on $\mathbb F_2^3$, four intermediate levels | 126,025 ordered pairs, 512 operators, 35 profiles |
| | One-sided shortness instances | 89,600 total: 4,064 empty, 21,564 singletons, 63,972 multiple |
| | Invertible two-sided instances | 29,400 total, 528 feasibility losses, no singleton change |
| | Self-dual singletons (dot product) | 2,596 total, 356 with self-adjoint operator |
| | Condensation identities | 832 |
| | Formal KdV jets | 20 passing, residual $-4$ control rejected |
| | Weighted cyclotomic determinants | 260 |
| `verify_smk_independent.py` | Interpolants through modulus 60 | 1,830 total, 244 integral |
| | Phase triples through 60 | 73,810 |
| | Projective line counts at $p = 2,3,5,7,11,13$ | 46,325 matrices agree with eigenvalue test |
| | Invertible Wronskians with paired roots | 95 passed |
| | Weighted determinants in cyclic group rings | 198 |
| | Smith spectra (local elimination) | 166 |
| | Direct Hom reductions | 18 |
| `trace_class_depth.py` | Unit inputs solving trace equations in basis $(z-1)^i$ | 219 |
| `verify_cyclotomic_depth.py` | Primitive evaluations for $1 \le m \le 60$, $0 \le j < m$ | 1,830 pairs, 244 integral |
| | Prime-power sweep at $j=1$ | 40 levels through $2^{12}, 3^7, 5^5, 7^4, 11^3, 13^3, 17^2, 19^2, 23^2$ |

The two denominator programs (`trace_class_depth.py` and `verify_cyclotomic_depth.py`) share no implementation. They compare against the same integer criterion $m \mid 24jD^2$ and agree on every tested case.

## Boundaries (NO_FORCED_LINK)

The following implications are not claimed.

- From finite flag enumeration to uniqueness of an arithmetic lattice, shifted duality of complexes, or a global height.

- From Hankel determinant identities to a curve, a Baker-Akhiezer function, a KdV reduction, or an entire hierarchy.

- From finite cyclotomic sums to positivity of a restored spectrum, uniqueness of a modular completion, or optimality of the $3a/8$ threshold. The analytic existence statement carries separate hypotheses.

- From trace separation or a Lefschetz isomorphism to fullness of an invariant-class algebra, algebraicity of all invariant classes, or a chosen Weil cohomology.

- From arbitrarily long separate finite lifts to a compatible integral lift. The profinite common-residue example has every finite projection liftable but no nonzero integral continuous functional.

- From equal two-site prices or equal total Smith length to reconstruction of a global object. The pairs $(0,2k)$ and $(k,k)$ have equal determinant valuation but different lifting depths.

## Files

| File | Role |
|---|---|
| `RELATIONAL_SMK_SPEC.md` | Full specification with theorem statements and proofs |
| `SMK_RELATIONAL_REPORT.md` | Long-form report developing each theorem |
| `SMK_ADVERSARIAL_AUDIT.md` | Independent audit of the finite models |
| `RECURSIVE_WHY_PEEL_SMK_BRAID.md` | Four-test false-bedrock sieve, side-by-side table |
| `RECURSIVE_WHY_PEEL_SMK_RELATIONAL.md` | Recursive why-peel tracing each conclusion to its hypotheses |
| `SMK_VERIFICATION_RECEIPT.md` | Verification receipt with SHA-256 digests |
| `smk_relational_engine.py` | Primary exact certificate engine |
| `verify_smk_independent.py` | Independent verifier sharing no code with the engine |
| `trace_class_depth.py` | Local denominator ideal solver in uniformizer basis |
| `verify_cyclotomic_depth.py` | Independent Fourier-numerator denominator check |
| `replay_smk.py` | Replays all four programs in three modes, reports stdout digests |
| `SHA256SUMS.txt` | SHA-256 over all staged files |

## Reproduce

```sh
# Three-mode verification, byte-identical stdout per program
python3 -I -B smk_relational_engine.py
python3 -I -O -B smk_relational_engine.py
python3 -I -B -W error smk_relational_engine.py

# Same for the other three programs, or replay all at once
python3 -I -B replay_smk.py

# Check file integrity
sha256sum -c SHA256SUMS.txt
```

Each program exits 0 with empty stderr and writes no bytecode cache. The three interpreter modes produce byte-identical stdout per program.
