# Lonely Runner spectrum study

**Verdict — partial resolution, N2_provisional.** The computer-assisted argument proves the five-speed equality for $D\ge1/4$. It gives no counterexample and leaves $0<D<1/4$ unresolved in general. The full first-derivative conjecture for $n\ge5$ remains open in this study.

## Results

* **N0.** The Giri–Kravitz source indexes subtori by dimension. Thus $\mathcal S_2(5)$ denotes planes. The Lean diff permits repeated nonzero integer speeds. The involution is $D=1/2-L$ for maximum loneliness $L$.
* **N0.** Giri–Kravitz settle $n=2,3$. Yi–Gill–Kim–Bu settle $n=4$ and $n=5$ for $L<2/9$ (Theorems 1.8 and 1.7). Their Theorem 1.2 gives the four-speed list below $1/4$.
* **N2_provisional.** After splitting off free factors, every proper connected codimension-three subtorus with $L<1/4$ is, up to signed permutations, a four-speed circle or a plane
  \[
   (X,Y,X+Y,X+2Y,4(pX+qY)),\qquad (p,q)\in\mathbb Z^2\setminus\{0\}.
  \]
  The plane has $L=M/(4M+1)$ for $M=\max(|p+q|,|q-p|,|3p-q|,|p|,|2q-p|,|3p-2q|)$. All $M\ge2$ occur and $(1,2,3,4M)$ realizes the same value.
* **N2_provisional.** For $n\ge5$, in the range $0<L\le1/4$ the order $n-4$ derived set of the $n$-speed spectrum, the first derived set of the dimension $n-4$ spectrum and the dimension $n-3$ spectrum all coincide with the four-speed spectrum. Their common values are $1/4$ and $m/(4m+2)$ for integers $m\ge2$ except $3$.
* **N1.** For every ambient dimension a sufficient repeated-speed reduction uses two active signed rows whose difference has content coprime to the maximizing parameter's order. A full active row lattice and a denominator with at most two prime factors counted without multiplicity suffice.

## Exact verification

* **N1.** A reduced basis bound leaves 3,276 initial relation pairs. The unique unbounded case under the segment test gives the displayed plane family.
* The other pairs give 492,793 primitive characters. Outcomes comprise 344,575 quarter-grid witnesses, 15,678 improper cases, 53,494 small-support reductions, 136 graphs and 78,910 other rational witnesses.
* The six-coordinate argument checks 1,218 spanning multisets modulo two. Induction supplies the higher-dimensional reduction.
* The independent height-three census covers 25,038 representatives. All 78 distinct values have four-speed witnesses among 1,745 primitive increasing quadruples through 16 and 24 additional examples. The least plane value in this box is $1/4$.
* The ledger uses 67,878 covering intervals and 797,767 plane covering pieces. The standalone checker has 68 named checks with 1,185,527 successful invocations.
* The declared mutation suite has 322 tests, zero survivors and zero misattributed failures. It works in memory under a read-only root filesystem.
* `python3 -I -B run_r4.py --check` tests byte parity in the isolated, optimized and warnings-as-errors modes. `sha256sum -c SHA256SUMS.txt` checks the relative manifest. Only `--write` refreshes seals.

## Limits

`MANUSCRIPT.md` gives the proofs, algorithm and citations. The verifier checks arithmetic and finite certificates. The analytic proofs and the published four-speed exclusion theorem are outside its formal scope. Novelty is assessed only against the cited sources. No Lean proof or external review is claimed.

