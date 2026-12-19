# ramanujan-certs

A cubic graph on 24 vertices has a nontrivial eigenvalue exactly equal to $\sqrt8$. Round that eigenvalue to the nearest binary64 number and square it. The rounded product is $8+2^{-49}$, enough to reject a Ramanujan graph. Adding a tolerance of $10^{-6}$ to the eigenvalue threshold accepts both of the non-Ramanujan graphs on 28 and 32 vertices [below](#three-tests-of-the-boundary).

This repository decides the inclusive inequality $\lambda^2\leq 4(d-1)$ with integers. The same graph determines an Ihara zeta certificate, a lower bound for the unsigned incidence energy, and, on seven bases, a complete signing census with an explicit Ramanujan double cover. [The proofs](THEORY.md) explain why the same branching number enters all four calculations.

## Run

Use Python 3.10 or later, a C11 compiler with checked `__int128` arithmetic, and Make. The replay uses `gcc` and `sha256sum` on Linux. There are no package dependencies, downloads or accelerators.

```sh
make
python3 -I -B run.py list
python3 -I -B run.py verify certs/Heawood.rc
build/verify < certs/Outside28.rc
make check
```

`verified` means the evidence agrees with the graph. The verdict in `Outside28.rc` is **negative**. Both verifiers check the embedded graph. The test runner also binds each filename to the corresponding construction, signing mode and verdict.

For a new graph, give the vertex count on the first line and one undirected edge per line. Vertices start at zero. Loops, duplicates and unequal degrees are rejected.

```sh
printf '4\n0 1\n0 2\n0 3\n1 2\n1 3\n2 3\n' > build/k4.edges
python3 -I -B run.py analyze < build/k4.edges
python3 -I -B run.py certify --lift < build/k4.edges > build/k4.rc
cmp build/k4.rc certs/K4.rc
build/verify < build/k4.rc
```

Use `certify` without `--lift` for spectral evidence alone. `analyze` uses arbitrary-precision integers for finite simple regular graphs. The [exchange format](FORMAT.md) has explicit bounds for the native verifier. Checked overflow, unsupported sizes and inconclusive modular tests cause rejection.

## Certified graphs

[Thirty records](certs/) contain 30 base graphs and seven additional covers. The following 23 connected graphs all pass the adjacency and graph Riemann hypothesis tests.

| Family | Instances |
|---|---|
| Complete | $K_4,K_5,K_6,K_7,K_8$ |
| Complete bipartite | $K_{3,3},K_{4,4},K_{5,5}$ |
| Cubic | Petersen, Heawood, Coxeter |
| Strongly regular | Hoffman–Singleton, Higman–Sims |
| Prime-field Paley | $q=5,13,17,29,37,41$ |
| LPS quaternion Cayley | $(p,q)=(13,5),(17,5)$ and variants with $q\equiv3\pmod4$, $(5,3),(29,7)$ |

The other seven records test exact equality, the two open tails and the component hypothesis. `Shear12` attains the signless bound. `Upper12` and `Lower12` fail on opposite sides. `Mixed10` is $K_4\sqcup K_{3,3}$ and has a signless zero mode despite containing triangles.

### Three tests of the boundary

For a cubic graph write $\Delta=\max_{\mathrm{nontrivial}}\lambda^2-8$. The integers in the last column give strict bounds except at equality.

| Graph | Ramanujan | $10^{15}\Delta$ |
|---|---|---|
| [Boundary24](certs/Boundary24.rc) | yes | $0$ |
| [Outside28](certs/Outside28.rc) | no | $(2516710785,2516710786)$ |
| [Outside32](certs/Outside32.rc) | no | $(1665889517,1665889518)$ |

[The tests](tests/test_spectral.py) prove both brackets and the binary64 rounding result with integer midpoint comparisons. Every graph is given by three explicit perfect matchings in [examples.py](ramcert/examples.py).

## All signings of seven bases

The census counts every edge signing, including disconnected covers and signings with a new eigenvalue equal to $\pm d$. Those values fail the **signed** two-sided test for $d\geq3$. Each row gives the inclusive upper count and the count passing both bounds. The mask is a two-sided witness. Bit $i$ crosses sheets on edge $i$ in lexicographic order, starting at bit zero.

| Base | All | Upper bound | Both bounds | Fraction passing both | Mask |
|---|---:|---:|---:|---:|---:|
| [$K_4$](certs/K4.rc) | 64 | 56 | 48 | 3/4 | 8 |
| [$K_5$](certs/K5.rc) | 1,024 | 1,008 | 992 | 31/32 | 16 |
| [$K_6$](certs/K6.rc) | 32,768 | 30,336 | 27,904 | 109/128 | 608 |
| [$K_{3,3}$](certs/K3_3.rc) | 512 | 480 | 480 | 15/16 | 16 |
| [$K_{4,4}$](certs/K4_4.rc) | 65,536 | 63,360 | 63,360 | 495/512 | 96 |
| [Petersen](certs/Petersen.rc) | 32,768 | 32,256 | 31,744 | 31/32 | 256 |
| [Heawood](certs/Heawood.rc) | 2,097,152 | 1,916,928 | 1,916,928 | 117/128 | 9216 |

Diagonal sign conjugation reduces 2,229,824 signings to 1,944 representatives with exact orbit weights. Python checks common interlacing at every sibling pair. Both verifiers recover the matching polynomial, conditional means along the selected path, signed spectrum and actual cover. The finite search gives no universal two-sided existence claim for nonbipartite bases.

The distinction is visible already on $K_6$. Negate every edge except the first. The largest signed eigenvalue is $-1+2\sqrt3<4$, while the smallest is $-1-2\sqrt3<-4$. This violation persists in the connected [double cover](certs/Lower12.rc).

## Signless energy

With one unsigned incidence row per edge, $Q=M^\top M=dI+A$. Its nullity counts bipartite components. For a Ramanujan graph **without a bipartite component**, and $d\geq3$,

$$
\lambda_{\min}(Q)\ \geq\ d-2\sqrt{d-1}
=(\sqrt{d-1}-1)^2\ >\ \frac{(d-2)^2}{2d}\ >0.
$$

[Shear12](certs/Shear12.rc) has $d=5$ and smallest signless eigenvalue exactly one. The [operator identities](THEORY.md#what-the-gap-measures) specify how the bound transfers to a Dirichlet energy and to a scalar crystal relaxation, including the physical normalisation required in the complete-graph model.

## Reproducibility

`make check` rebuilds from source, compares byte-for-byte stdout under `-I -B`, `-I -O -B` and `-I -B -W error`, runs an address and undefined-behaviour sanitizer replay, checks the Linux peak process RSS against 250 MiB and verifies [SHA256SUMS](SHA256SUMS). [Verification notes](verification/AUDIT_LOG.md) give the mutation counts and scope. The [C verifier](c/verify.c) reads a single certificate on standard input and needs no Python files at runtime.

[MIT licence](LICENSE)
