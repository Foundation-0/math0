# Quantitative diamond stability for $G_3$

This bundle proves a stability inequality for the seven-vertex pivot tournament $G_3$ of [Sikora and Kuc, arXiv:2612.14000v3, §5.5](https://arxiv.org/abs/2612.14000v3), who are credited with the $7/64$ lower bound in #507. A diamond is a cyclic triangle together with a vertex that beats all three or loses to all three.

The earlier tournament flag algebra certificate charges a fixed penalty whenever a seven-vertex tournament contains a diamond. Counting its diamond four-sets gives the coefficient $66534694309/829440000000$, more than ten times $1/125$. One seven-vertex class attains the new coefficient, so it is maximal for the pointwise comparison with the fixed matrices.

That earlier study is [merged #507, *Exact-rational flag-algebra certificates for small tournaments*, Section 1](https://github.com/Foundation-0/math0/blob/3b1e001de7378fb998bbaa77d67749af946a9642/studies/tournament-flag-algebra-certificates/REPORT.md) (30 December 2026). It already gives the $1/125$ coefficient and minimum nonzero slack $66534694309/7257600000000$. Mask 34961 attains that slack and contains 4 out of 35 possible diamond four-sets, so $\lambda=(35/4)\cdot66534694309/7257600000000$. The increment is counting incidence rather than charging an indicator; the matrices and unpenalized density are unchanged. Its $G_3$ certificate file has SHA-256 `4346c0b227d4ebf6370ef0f1abdfedd22bcf9476b177bbd305917008929757e3`.

The proof also retains the fourth power penalty for outdegree imbalance. Two independent exact calculations check every relabeling of each seven-vertex class and certify the matrix inequalities.

[Proof and reproduction](MANUSCRIPT.md) · [Integer certificate](CERTIFICATES.json)
