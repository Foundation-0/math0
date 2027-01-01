# Why small digit sums restrict perfect powers

## T1. What does a small sum fix?

Writing each digit as a stack of identical powers turns a digit sum \(s\) into exactly \(s\) summands. For \(s<b\), no stack can reach \(b\). This turns a digit equation into an unconstrained multiset equation with positive terms. Positivity gives upper and lower bounds controlled by the largest exponent, and the least exponent determines the radix factor to extract.

The distinction is between the length of a proposed sum and the weight of its canonical expansion. If normalization sends \(h_i\) units into column \(i\), their total cost in digit sum is \((b-1)\sum_i h_i\). At length \(b\), \(b\) identical powers already compress to one. At length \(b+1\), different multisets can have equal value. At every length a choice of distinct positions avoids all carries. Thus no uniform assertion that every high-sum solution carries can be true.

For \(s=3\) in radix twelve this observation handles repeated positions, including two equal positive positions. The lower exponent bound is sharp because \(5^2=1+12+12\). A test restricted to distinct exponents would even miss this example.

A single carry can be reversed by splitting one digit unit at an occupied positive position. Through length \(2b-2\), at most one carry is possible. This counts all misleading representations and identifies their true weight \(r-b+1\). In radix twelve, excluding sums three and six for a class of powers makes raw lengths 14 and 17 reliable for that class. The transition at 12 is therefore a universal threshold for arbitrary inputs, with sharper conclusions possible on powers.

## T2. Why does a composite base help?

If \(n^k=b^tU\), each prime of the base imposes a simultaneous condition on the same shift \(t\). The valuation vector of \(U\) must be the negative of \(t\) times the valuation vector of \(b\) modulo \(k\). Dividing each congruence by its own gcd and comparing the resulting shift classes is exact. Taking differences alone can miss a common factor, as \(b=36,k=2,U=2\) demonstrates.

In radix twelve, \(v_2-2v_3\) eliminates the shift. A final digit three behaves differently according to the budget. At sum four the remaining term makes the core have 3-adic valuation one. At sum five the pair of terms \(12+12\) raises the core to 27. That one local exception produces both \(3^3=27\) and \(6^6=12^3\cdot27\). A residue test assuming every shift is divisible by six would lose the second family.

For sum three and \(k\ge3\) the nonunit cores have differences 1 and \(-2\). This leaves only \(1+12^b+12^a\) with positive exponents. The same argument cannot discard all nonunits at larger sums. At sum six the core \(27+12^u\) for \(u\ge3\) passes the valuation test for cubes with shift zero. The separate cubic cover is essential.

## T3. Why do finite tests give conclusions at arbitrary height?

Away from the primes of the radix, every power of the base is periodic. Witness primes constrain the same exponents, so the coordinate classes must survive jointly. Sorting removes permutations. Lifting each entry independently retains all possibilities, even when several entries previously coincided. Zero residues must survive a power test. A final empty row proves exclusion for every exponent tuple. A nonempty row gives necessary congruences only.

The three-unit proof tests fourth powers if the exponent has no odd prime divisor. Otherwise it tests an odd prime divisor. The small cases \(3,4,5,7\) have explicit proofs. The next 657 prime exponents use 2,589 primes. Three single-prime rows are already empty after the first test. Requiring every first test to have a survivor would reject valid certificates.

Intersecting projections modulo \(q\) drops the requirement that each prime see the same lift. For \(q=11\), \((1,6)\) survives this weaker test via \((1,6),(23,28),(34,28)\) at \(23,2377,3697\). Retaining the common period gives counts \(6,7,0\). Across the same lists, 219 projected rows are empty, 435 are nonempty and three have no eligible prime. All 657 joint rows are empty. The independent verifier rebuilds the orders and power sets, tests the small cases and searches for counterexamples. For primes from 4949 onward the upper gap plus \(Y/(qY-D)\) is below 0.822, with \(Y=\log13,\ D=\log4\). The factor \(Y\) in the numerator follows from \(b\log12<\log y\).

For the square problem a different finite reduction is needed because a true infinite family survives every modulus. An even top position far from the next term forces a long sequence of digits 11 in the square root by borrowing. At a bounded root digit sum this forces a short gap. Removing an even number of low positions then leaves finitely many leading blocks. Taking the integer square root of the block gives the exact root prefix. This is how a certificate covering a finite number of blocks can constrain roots with no height limit. The leading-block minima 421 and 810 exclude new roots of digit sum at most 418. The modular triple lift separately treats span through 34,559. Its final primes may ignore the period only after the residues have become the actual exponents. Large values of both parameters remain unresolved.

For large prime exponents, the congruence \(y^q\equiv1\bmod12^c\) forces \(y\equiv1\bmod12^c\). The logarithm of the leading ratio bounds one gap. Divisibility of \(y^q-(1+12^c)\) bounds a second gap. At four units the two ratios sum to one, so strict bounds summing to less than one are impossible. At five or six units extra positions can occupy the intervening space, and the conclusion becomes a separation inequality. The gain in the cutoff comes from specializing Laurent's full estimate and isolating dependent inputs to Bugeaud's estimate. Selecting a different tabulated row gives no gain at the old endpoint.

For sum four the two lowest terms determine the root modulo \(12^{144}\) when the second positive exponent is at least 144. The modulus has unit group order supported on 2 and 3. Raising to the prime exponent permutes this group. Inversion and Newton lifting agree on a lower bound of \(12^{128}\) for the root in the 71 new prime rows and at 7369. This raises the minimum height in the upper-gap calculation. A short second exponent instead gives an elementary bound on the lower gap. The cutoff is 4327, leaving 587 earlier four-term rows outside this calculation.

At sum five the limitations of this method are provable. For cubes, fourth powers and eighth powers one can satisfy any fixed finite set of congruences by placing four positive exponents far apart in suitable period classes. The local targets away from 2 and 3 are 27 or 16. Even 16 admits an eighth root at every odd prime power. Surviving these tests gives no integer solution.

The three cubic rows and the single quartic row have another use. Lifting only these rows permits periods far too large for a table indexed by every residue. The 67 further levels preserve the same patterns. An actual exponent one still contradicts the tests modulo 9 or 16. Thus the first positive exponent is at least half the final cubic period or the full quartic period. These constraints leave exactly the three small primitive pairs \((3,3),(4,2),(6,6)\) for sum five when \(3\le k\le40\) and the primitive root is at most \(12^{10^{26}}\). The upper bound on the root matters, since the surviving congruences do not settle eighth powers.

For both sums, eight further prime exponents have empty sets of lifts. In particular the possible prime factors at sum six are all at least 41. For primes from 4327 upwards, the two lower positions and the leading gap also give a minimum separation between the second and penultimate positive positions. One must retain the correction for six summands in both logarithms. The uniform separation exceeds one thousandth of the top position.

## T4. Which nonlinear condition is intrinsic?

Canonical digits remain a positive sum supported on the base primes at every weight. Allowing arbitrary coefficients requires a carry recurrence. In each prime component the first two Witt ghost polynomials force the integral correction
\[
 \frac{X^p+Y^p-(X+Y)^p}{p}.
\]
The mixed terms make that coordinate nonlinear. Ordinary radix representatives need an extra conversion. For instance three copies of one in the 3-component have a carry while their radix-twelve sum still fits one digit. Conversely, twelve copies normalize to one copy of twelve, which cannot be represented by a single ordinary prime carry across both components without accounting for the factors 4 and 3.

The practical obstruction is visible one level higher than reduction modulo \(p\). For \(p\mid k\), every lift of a fixed residue has the same \(k\)-th power modulo \(p^2\). This excludes the two possible single-column perturbations \(1+12\) and \(1+2\cdot12\) modulo 9 for cubes. It also explains why correct handling of repeated exponents and a check of the first surviving positions matter even when the output sum is below the radix.
