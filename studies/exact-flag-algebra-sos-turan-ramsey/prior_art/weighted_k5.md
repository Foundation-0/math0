# Rational tuning on a known 512-part family

The [89b table](https://github.com/teorth/optimizationproblems/blob/65f2920919ad45b18dd35ab8c6c2d719f1ac4641/constants/89b.md) lists the construction and preceding evaluations. The masks come from [Pinho's round 4](https://github.com/rpinho/math-certificates/blob/1d38853f31112da873c632fb3d3bd05519eb832a/c89b/round4/PROOF.md), the lift from [nütz](https://github.com/cybergenesis621/erdos-c89b-k5-ramsey-lean4/tree/9b2c625), and the polynomial from [Kawane](https://doi.org/10.5281/zenodo.25226277). [Foundation-0](https://github.com/Foundation-0/math0/tree/20debb72ffabfb9757999f8292cf2c09cce3e13f/studies/ramsey-multiplicity-k5-k6) used \(q_0=70438/228317\).

Use the [witness](../witnesses/k5_512.json) with 512 equal parts \((x,a)\in\mathbb F_2^8\times\mathbb F_2\). Write \(z=x\oplus y\). The masks H and F are hexadecimal, with least significant bit indexed by 0. Off F use H's bit at \(z\) as the red probability. On F order the pair so that \(\langle x,73\rangle=0\) and \(\langle y,73\rangle=1\), using dot products of binary expansions over \(\mathbb F_2\). Set
\[
s=a+b+\langle x,142\rangle\langle y,135\rangle+
          \langle x,9\rangle\langle y,9\rangle \pmod2.
\]
Red has probability 1 if \(s=0\), and \(q\) otherwise. Blue has the complementary probability. Each vertex receives an independent uniform part, and edges receive conditionally independent colors, including between vertices in the same part. At every order \(N\ge5\), some coloring has monochromatic five-set density at most its expectation \(P(q)\), giving the same upper bound on the limit.

The verifier reconstructs the matrix. It lifts the eight basis translations by propagating compatible swaps along F edges and includes the global fiber swap. All nine permutations are checked on every pair, and the orbit of 0 must have size 512. Thus the first part can be fixed at 0. The four remaining labels run over all multisets, counting \(4!/\prod m_i!\) distinct orderings. Zero products are pruned. The last label is counted by bitset intersections grouped by the number of new fractional pairs. A tuple with \(j\) fractional pairs contributes \(q^j\) in red or \((1-q)^j\) in blue, divided by \(512^4\). This recovers
\[
P(q)=\frac{112279-10500q+16680q^2+600q^3+335q^4-60q^5+10q^6}{2^{26}}.
\]

The search bisects the derivative in rational arithmetic and approximates its root with denominator at most \(10^{12}\). The verifier checks both evaluations and their ordering, with
\[
q=\frac{301369313392}{976855355423},\qquad
P(q)<P(q_0)=\frac{15673714979759994163603416177079938391}
{9506253325201064188052898478602128982016}.
\]
The drop is about \(9.914\times10^{-28}\). On \([0,1]\), \(P''\ge(33360-1200)/2^{26}=\mu>0\), so \(0\le P(q)-\min_{[0,1]}P\le P'(q)^2/(2\mu)<10^{-48}\), also checked exactly. This refines a listed rational evaluation. The polynomial and its continuous optimum were already known. No improvement over that optimum or global priority is claimed.
