# KrawtchoukZero

This Lean package proves identities for the coefficient of `x^k` in `(1-x)^A (1+x)^B`. It proves infinite families of zeros and reduces offset seven to a finite set of cubic equations. The Python scripts replay the bounded searches and check two offset-seven zeros. PARI/GP can replay the full offset-seven enumeration.

## Prior art and context

John C. asks whether `coeff A B k ≠ 0` whenever `9 ≤ A ≤ k` and `2*k+9 ≤ A+B`. Lean proves the odd binomial case. The full statement remains open. [MathOverflow 515696](https://mathoverflow.net/questions/515696/if-2f-1-k-a-ab2-0-for-integers-a-b-k-must-min-a-ab-2k-le8)

Laurent Habsieger and Dennis Stanton give five infinite families of integral zeros for binary Krawtchouk polynomials in *More zeros of Krawtchouk polynomials* (1993). [Author's copy](https://www-users.cse.umn.edu/~stant001/PAPERS/krhab.pdf)

Ilia Krasikov and Simon Litsyn give conditions for nonexistence and upper bounds on the number of integral zeros in *On Integral Zeros of Krawtchouk Polynomials* (1996). [Journal article](https://www.sciencedirect.com/science/article/pii/S0097316596900382)

The coefficient definition and conjecture match `Mathoverflow515696.coeff_ne_zero` from the Formal Conjectures pull request. [google-deepmind/formal-conjectures#12691](https://github.com/google-deepmind/formal-conjectures/pull/12691)

## Exact identities in Lean

Write `S = A+B` and use natural numbers for the indices unless a theorem specifies integers. The definition `coeff A B k` sums `(-1)^j choose A j * choose B (k-j)` for `0 ≤ j ≤ k`, where `choose` is defined by Pascal's rule.

| Theorem | Hypotheses and conclusion |
| --- | --- |
| `choose_mul_coeff_dual_raw` | For all `A,B,k`, `choose S A * coeff A B k = choose S k * coeff k (S-k) A`. |
| `coeff_swap` | For all `A,B,k`, `coeff B A k = (-1)^k * coeff A B k`. |
| `coeff_reflect` | For `k ≤ S`, `coeff A B (S-k) = (-1)^A * coeff A B k`. |
| `coeff_eq_reduced` | For `p < 2`, `coeff k (k+m) (2*a+p) = reduced k m a p`. |
| `choose_mul_coeff_dual` | For `A=2*a+p`, `p<2`, `S=2*k+m`, `choose S A * coeff A B k = choose S k * reduced k m a p`. |
| `coeff_eq_scaled_offset` | For `A=2*a+p`, `B=2*b+r`, `p,r<2`, `a+b=k+q`, the cleared identity below holds. |
| `coeff_eq_zero_iff_offset` | Under the same five conditions, `coeff A B k = 0` iff `offsetPoly a b (2*q+p+r) p q = 0`. |

`reduced k m a p` sums `(-1)^i choose k i * choose m (2*(a-i)+p)` for `0 ≤ i ≤ a`. Put `m = 2*q+p+r`. The polynomial `F = offsetPoly a b m p q` is `2^q` times the sum over `0 ≤ j ≤ q` of `(-1)^j choose m (p+2*j) * falling a j * falling b (q-j)`. Here `falling x j` is the product of `x-i` for `0 ≤ i < j`. The cleared identity is

```text
2^q * (a! * b!) * (choose S A * coeff A B k)
  = choose S k * ((-1)^a * k!) * F
```

## Small offsets in Lean

The hypothesis `S=2*k+m` fixes the offset without relying on truncated subtraction.

| Theorem | Additional hypotheses and conclusion |
| --- | --- |
| `coeff_midpoint_eq_zero_iff` | At `m=0`, `coeff A B k=0` iff `A%2=1`. |
| `coeff_ne_zero_offset_one` | At `m=1`, `coeff A B k≠0`. |
| `coeff_offset_two_eq_zero_iff` | At `m=2`, zero iff `A=B` and `A%2=0`. The diagonal has `k=A-1`. |
| `coeff_ne_zero_offset_two` | At `m=2`, `A≠B` implies nonvanishing. |
| `coeff_ne_zero_offset_two_ordered` | At `m=2`, `A≤k` implies nonvanishing. |
| `C6odd_ne_zero_ordered` | At `m=6` with `A≤k`, `C6odd A B≠0`. |
| `coeff_ne_zero_offset_six_odd` | At `m=6` with `A≤k` and `A%2=1`, `coeff A B k≠0`. |

The branch identities below hold for every pair of integers `a,b`. Set `d=B-A` and `s=A+B+1` in the conics.

```text
C4(A,B)    = s² - 2d² - 1
C5(A,B)    = 5A² - 10AB + B² - 4B + 3
C6(A,B)    = 3s² - 4d² - 11
C6odd(A,B) = s² - 4d² - 9
C8(A,B)    = s² - 2d² - 17
```

| Theorem | Value of `offsetPoly a b m p q` |
| --- | --- |
| `offset_three_even` | `(m,p,q)=(3,0,1)` gives `2*b-6*a`. |
| `offset_four_even` | `(4,0,2)` gives `-C4(2*a,2*b)`. |
| `offset_five_even` | `(5,0,2)` gives `C5(2*a,2*b+1)`. |
| `offset_six_even` | `(6,0,3)` gives `(2*a-2*b)*C6(2*a,2*b)`. |
| `offset_six_odd` | `(6,1,2)` gives `-2*C6odd(2*a+1,2*b+1)`. |
| `offset_eight_odd` | `(8,1,3)` gives `8*((2*a+1)-(2*b+1))*C8(2*a+1,2*b+1)`. |

## Infinite families in Lean

`OrderedZero m A B k` means `coeff A B k=0`, `A≤k`, and `A+B-2*k=m`. The recurrence theorems take the index `k=(A+B-m)/2` for each output pair. They prove the conic identities and maintain the parity and order inequalities by induction.

| Theorem | Index, seed and conclusion |
| --- | --- |
| `offset_three_family` | For `n>0`, the triple `(2*n,6*n+1,4*n-1)` is an ordered zero at offset 3. |
| `offset_three_family_all` | For every natural `n`, substitute `n+1` for the index in that triple. |
| `offset_four_family` | At every natural step `n` from `(14,84)`, `(a,b) ↦ (b,6*b+2-a)` gives an ordered zero at offset 4 with first coordinate at least `14+n`. |
| `offset_five_family` | At every natural step `n` from either `(O,E)=(23,44)` or `(61,116)`, set `o'=10*e+4-o` and `e'=2*o'-e`. Both `(o,e)` and `(e,o')` give ordered zeros at offset 5, and `O+n≤o`. |
| `offset_six_family` | At every natural step `n` from `(A,B)=(34,480)` or `(62,870)`, `(a,b) ↦ (b,14*b+6-a)` gives an ordered zero at offset 6 with first coordinate at least `A+n`. |
| `offset_eight_family` | At every natural step `n` from `(A,B)=(19,113)` or `(31,183)`, `(a,b) ↦ (b,6*b+2-a)` gives an ordered zero at offset 8 with first coordinate at least `A+n`. |
| `infinitely_many_offset_eight` | For every natural `L`, an ordered offset-eight zero has first coordinate at least `L`. |

The formula with index `n=0` in `offset_three_family` would give `(0,1,0)`, whose coefficient is 1. The theorem over all natural numbers starts at `n+1`.

## Offset seven

For integers `Y,X`, set `H(Y,X)=Y^3-21*Y^2*X+35*Y*X^2-7*X^3`.

- `offset_seven_even` gives `8*offsetPoly a b 7 0 3 = H(y,x)+32*(3*y-7*x)` for every pair of integers `a,b`, with `x=2*(2*a)+1` and `y=2*(2*b+1)+1`.

- `offset_seven_thue_even` assumes `S=2*k+7`, `A%2=0`, and `coeff A B k=0`. It produces integers `g,X,Y,t` with `g>0`, `2*A+1=g*X`, `2*B+1=g*Y`, and `gcd(X,Y)=1`. It proves `t=3*Y-7*X`, `g²*H(Y,X)=-32*t`, `H(Y,X)≠0`, and `H(Y,X) ∣ 23296`.

- `offset_seven_thue` assumes `A≤k`, `S=2*k+7`, and `coeff A B k=0`. It produces `(U,V)=(A,B)` or `(B,A)`, with `U` even and `V` odd. It proves the same integer conditions with `U,V` in place of `A,B`.

The standard-library Python check verifies the cubic identities, the factorization of 23296 and the two witnesses `(2,47,21)` and `(3,14,5)` by the original coefficient sum. [Offset-seven checker](search/thue_seven.py)

Lean proves the reduction to the finite Thue cases. The external completeness replay was tested with PARI/GP 2.19.1. It runs `thueinit` with flag `1` and solves the cubic for each positive divisor of 23296. Negation covers the negative divisors. The checker recovers `g` and filters for parity and order, yielding exactly the two ordered zeros above.

## Other Lean results

| Theorems | Statements |
| --- | --- |
| `choose_zero_right`, `choose_zero_succ`, `choose_succ_succ` | `choose n 0=1`, `choose 0 (j+1)=0`, and `choose (n+1) (j+1)=choose n j+choose n (j+1)`, for all natural inputs. |
| `choose_eq_zero_of_lt`, `choose_self`, `choose_ne_zero` | `n<j` implies `choose n j=0`. Always `choose n n=1`. If `j≤n`, `choose n j≠0`. |
| `choose_mul_factorial`, `choose_reflect` | If `j≤n`, then `choose n j * j! * (n-j)! = n!` and `choose n (n-j)=choose n j`. |
| `factorial_ne_zero`, `factorial_split`, `falling_eq_zero_of_lt` | Always `a!≠0`. If `j≤a`, `a! = falling a j * (a-j)!`. If `a<j`, `falling a j=0`. Here `a,j` are natural numbers. |
| `sumTo_succ`, `sumTo_succ_shift`, `sumTo_reverse` | For all `n,f`, a sum of length `n+1` can peel off its last or first term, or reverse `i` to `n-i`. |
| `sumTo_add`, `sumTo_neg`, `sumTo_mul` | For all lengths, the sum distributes over the addition and negation of functions and multiplication by an integer constant. |
| `sumTo_congr`, `sumTo_zero_fun`, `sumTo_extend` | Equal terms below `n` give equal sums of length `n`. Zero terms below `n` give a zero sum. If `l≤n` and terms at `l≤i<n` vanish, sums of lengths `l` and `n` agree. |
| `coeff_zero`, `coeff_zero_zero_succ` | `coeff A B 0=1` and `coeff 0 0 (k+1)=0`. |
| `coeff_succ_right`, `coeff_succ_left` | For all `A,B,k`, `coeff A (B+1) (k+1) = coeff A B (k+1) + coeff A B k` and `coeff (A+1) B (k+1) = coeff A B (k+1) - coeff A B k`. |
| `entry_mulAux_zero`, `entry_mulAux_succ` | For all `s,p,l`, entry zero of `mulAux s p l` is `entry l 0+s*p`. At index `k+1` it is `entry l (k+1)+s*entry l k`. |
| `entry_row_zero`, `coeff_eq_entry` | For all `A,B`, entry zero in `row A B` is 1. At every index `k`, the entry equals `coeff A B k`. |
| `coeff_parity`, `coeff_ne_zero_of_odd` | For all `A,B,k`, the coefficient equals `choose S k+2*t` for some integer `t`. If `choose S k%2=1`, the coefficient is nonzero. |
| `conjecture_of_odd` | Under `9≤A≤k`, `2*k+9≤S` and `choose S k%2=1`, the coefficient is nonzero. |
| `boundary`, `zero_A_B_k` | The boundary value is `coeff 9 18 9=-1709`. Each of the 13 named zero theorems evaluates the three natural numbers in its own name. |
| `sharp_m`, `sharp_A7` | There is a zero with `9≤A≤k` and `2*k+8=S`. There is also a zero with `A=7≤k` and `2*k+9≤S`. |

Eight of the zero certificates are `zero_19_113_62`, `zero_31_183_103`, `zero_113_661_383`, `zero_34_480_254`, `zero_23_44_31`, `zero_14_84_47`, `zero_10_31_19`, and `zero_9_9_9`.

The other five are `zero_2_79_36`, `zero_3_31_12`, `zero_5_62_28`, `zero_6_339_155`, and `zero_7_1022_496`.

The source theorem count includes private proof lemmas. The audit also checks generated declarations in every package module.

## Finite searches

The repaired Descartes search keeps the open interval when either endpoint is a root. Its regression test finds both `0` and `13` for `x(x-13)` on `[0,14]`. Each grid pair tests every integer `k≥A`, using an exact upper bound for roots of each polynomial.

| External check | Inclusive domain | Zeros |
| --- | --- | --- |
| Direct oracle box | `9≤A≤60`, `A≤B≤400`, `A≤k`, `2*k+9≤A+B` (1,673,711 triples) | 0 |
| Repaired root search | `9≤A≤40`, `9≤m≤3000`, every `k≥A` (95,744 pairs) | 0 |
| Repaired root search | `A=8`, `9≤m≤50000`, every `k≥8` (49,992 pairs) | 0 |
| Fixed-offset curve replay | `9≤A≤10000`, `9≤m≤20`, every `k≥A` | 0 |
| Degree-eight curve replay | `A=8`, `9≤m≤10000000`, every `k≥8` | 0 |

The last two rows use the companion curve checker and its exact residue sieve. The results cover the stated bounds. [Curve checker](search/curve_factor.py)

## Build and replay

The theorem modules use Lean 4.37.1 and its Init library. The audit reports `propext`, `Quot.sound` and `Classical.choice`. The strict two-axiom check fails because the proofs use standard arithmetic tactics and gcd lemmas that depend on `Classical.choice` in this toolchain.

```sh
lake build --wfail
lake env leanchecker --fresh KrawtchoukZero
lake env lean AxiomAudit.lean
KRAWTCHOUK_AUDIT_ALLOW_CHOICE=1 lake env lean AxiomAudit.lean
sha256sum -c --strict SHA256SUMS
```

Run each Python command with each flag set `-I -B`, `-I -O -B`, and `-I -B -W error`. The curve checker requires SymPy in that Python environment. The replay used SymPy 1.14.0.

```sh
python3 -I -B search/root_search.py self-test
python3 -I -B search/krawtchouk_oracle.py
python3 -I -B search/root_search.py grid 9 40 9 3000
python3 -I -B search/root_search.py grid 8 8 9 50000
python3 -I -B search/curve_factor.py --a-max 10000 --m-max 10000000
python3 -I -B search/thue_seven.py
```

When `gp` is on `PATH`, the offset-seven checker also replays the full enumeration. To require that replay, run `python3 -I -B search/thue_seven.py --require-gp`. Use `--gp /path/to/gp` to select an executable outside `PATH`.

With `gp` absent, the default command prints `PARI_GP_UNAVAILABLE` and exits zero after the Python checks pass. This status covers the Python checks alone. In that case `--require-gp` exits nonzero.
