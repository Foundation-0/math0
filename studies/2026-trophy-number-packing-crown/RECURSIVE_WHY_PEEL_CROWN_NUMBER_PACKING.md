# Structural peel

Each step identifies a claim, the reason it holds and the condition that makes the next reduction valid. The two branches have separate inputs.

## Totient counts and coefficients

1. **Why does the count vanish?** Every counted value would be a seed. This reduces the count to the support of one strict inequality.

2. **Why is the inequality strict?** The window requires \(kx<\ell(d)\). Replacing it by a weak bound would count \(d=1\) at \(k=x=1\).

3. **Why can the threshold be lowered to \(kd\)?** For \(x\ge0\), \(d\le\lfloor x\rfloor_+\) gives \(d\le x\). Multiplication by the natural number \(k\) preserves order.

4. **Why is this criterion exact?** A seed is counted at \(x=\max(d,\ell(d)/(k+1))\). Both possible lower endpoints give \(kx<\ell(d)\).

5. **Why is this a positive test point?** Every attained totient is at least one since 1 is coprime to every positive integer.

6. **Why does the same support control the weight?** For \(r>k\) the difference of the clipped ratios is \(\min(r-k,1)/r>0\). For \(0<r\le k\) both clips equal one.

7. **Why is the zero ratio safe?** Division by zero gives zero in the statement. Both clipped ratios then vanish. This covers unattained values as well.

8. **Why do the tail sums disappear?** Every outer summand has a zero weight or is zero by its own guard. Multiplication by any real inner sum preserves zero.

9. **Why is no exchange of limits necessary?** The outer summand function has empty support at each height. The height sequence is identically zero before taking its limit.

10. **Why is the result uniform in the real parameter?** The argument uses no property of the inner factors. Restricting to the public interval only weakens the conclusion.

## The ring witness

11. **Why choose three variables?** The coordinate ideals supply three strict inclusions. The upper bound will remove exactly one variable at each induction step.

12. **Why do orders add?** The lowest homogeneous parts multiply without cancellation of their largest lexicographic product term. This also proves the domain property.

13. **Why is the ring local?** A nonzero constant term permits geometric inversion. Zero constant term is the kernel of a homomorphism onto a field.

14. **Why is the residue algebra map bijective?** Taking the constant term descends to the quotient and is inverse to the class of a constant series.

15. **Why do powers of the maximal ideal measure total degree?** Group each monomial of sufficiently high degree by a chosen divisor of the required degree. Only finitely many groups occur.

16. **Why does completeness follow?** Every compatible family fixes each coefficient once the precision exceeds its degree. These coefficients define a unique series.

17. **Why can an arbitrary nonzero nonunit be used for dimension reduction?** A nonzero lowest form has a nonvanishing direction over the infinite field. An invertible linear change makes that direction the last axis.

18. **Why normalise on that axis?** Removing the one-variable unit gives \(F=T^d+h\), with every coefficient of \(h\) in the ideal of the earlier variables.

19. **Why is division possible?** Dropping the first \(d\) coefficients converts the remainder condition into \(q=Sg-S(hq)\). Multiplication by \(h\) gains one power of the earlier ideal, and shifting preserves that gain.

20. **Why is the quotient unique?** Iteration converges coefficientwise by completeness. Two fixed points agree to every precision by the same gain, so separation forces equality.

21. **Why is a polynomial sufficient?** For \(g=T^d\), the quotient reduces to 1 and is a unit. Its product with \(F\) is monic of degree \(d\), reducing to \(T^d\).

22. **Why is the quotient ring finite free?** Unique series remainders and monic polynomial remainders coincide. The powers below \(d\) form a basis over the smaller ring.

23. **Why are all ideals finitely generated?** Reduce a nonzero proper ideal modulo a chosen element. Its image is a submodule of a finite free module over the smaller Noetherian ring. Lift generators and add that element.

24. **Why do irreducibles remain irreducible over the smaller fraction field after preparation?** Primitive factors descend by reduction modulo primes. Both monic factors of positive degree would reduce to powers of \(T\), hence be nonunits in the series ring.

25. **Why is the ring integrally closed?** The polynomial quotient embeds into a field, making each irreducible prime. Orders force termination of factorisation. A reduced integral fraction must have unit denominator by its monic equation.

26. **Why does dimension drop in the quotient?** Comparable primes with the same contraction would give a nonzero proper ideal in a finite-dimensional domain over a field after quotienting and localising. Such a domain is a field. Thus contraction preserves strict inclusions.

27. **Why does the induction close?** The field in zero variables has dimension zero. Each step can add only the inclusion from zero to the first nonzero prime. The coordinate chain attains the upper bound. At three variables all properties required of the witness hold.

## Evidence boundary

The finite computations test the steps on explicit data, including incorrect variants of key identities. The proofs in `CROWN_NUMBER_PACKING_SOLVES.md` supply the universal arguments. Formal sources are `uncompiled_source`. See `CROWN_NUMBER_PACKING_RECEIPT.md` for the status of each check.
