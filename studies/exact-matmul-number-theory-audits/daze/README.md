# DAZE: mathematical audit

**Exact/symbolic checks.** For `Z = true`, `K = false`, `L = false`, the implication `K ⇒ L` holds but `Z ⇒ L` fails. A separate bridge `Z ⇒ K` is needed; a one-way kernel statement alone does not establish it. The verifier enumerates the truth table.

For an arcsine-distributed variable on [0,1], the nth moment is `binom(2n,n)/4^n`; for the square of a uniform [0,1] variable it is `1/(2n+1)`. Their first nontrivial moments are 1/2 and 1/3. Their respective Laplace transforms are `exp(-t/2) I_0(t/2)` and `sqrt(pi) erf(sqrt(t))/(2 sqrt(t))`, with continuous values 1 at t=0. The verifier checks the exact moment recurrences through n=128 and symbolic transform identities. These are distinct distributions.

For `a>0`, the catenoid parametrized by `(sqrt(r²+a²) cos h, sqrt(r²+a²) sin h, a asinh(r/a))` has metric `dr²+(r²+a²)dh²`. With `G=sqrt(r²+a²)`, direct fundamental-form calculation and `-G''/G` both give Gaussian curvature `-a²/(r²+a²)²`. The script also checks the associated radial conjugation and compares angular conventions.

**OPEN:** source archive and private materials are excluded; their contents are not independently replayed here. Full Lean replay, operator domain and closure, and any claimed proof of RH remain open. Finite and symbolic checks do not establish those claims. This adapted verifier omits the original private-source and numerical audits; it requires SymPy and mpmath.
