# Non-normal contraction ratchets and feedback boundaries

This study gives finite-dimensional matrix proofs and exact arithmetic checks for damping, transport and feedback. It was motivated by the four December 31 manuscript families 388-391 in [openai/math](https://github.com/openai/math): Navier-Stokes, arithmetic tensor curves, vacuum collapse and Newtonian computation.

The matrices isolate particular mechanisms; they do not establish PDE blowup or transfer a theorem between those families. `NO_FORCED_LINK` marks specific boundaries throughout the study. The source review is not a formal Lean compilation, and the finite checks do not replace the proofs or certify the cited manuscripts.

## Results

For $R=U^{-1}DU$, $U=\begin{pmatrix}1&s\\0&1\end{pmatrix}$ and $D=\operatorname{diag}(r,t)$ with $0<r,t\le1$, shear gain occurs if and only if $s^2(r-t)^2>(1-r^2)(1-t^2)$. The report gives exact viscosity maxima and treats both orders of the two damping passes.

Normality of the transport does not suffice to rule out gain: $U=\begin{pmatrix}2&1\\1&1\end{pmatrix}$ gives squared output length $41/16$ in the stated example.

The audit proves necessary and sufficient uniform-diagonal no-gain criteria and checks 496 integer frames: 80 satisfy the one-pass norm criterion, 248 the two-pass norm criterion and 456 the two-pass spectral criterion. Alternating $U$ and $U^{-T}$ gives $R^TR=I$ at $\nu=0$; when $R$ has gain, the pair has spectral radius $\|R\|^2>1$.

The compensated register displacement is $D^{-1}U^{-1}[D,U]$. The physical pullback question has a further curl obstruction: $U^{-*}=Q_G$ forces $F=\mathrm{id}$ under the stated assumptions. The checks include 20,880 curl tests.

For the specified harmonic steering and feedback system, set $a>1$, $0\le q<1$, $L=(a-1)(1-q)$ and $V=1-aq$. Schur stability holds exactly when $L<g<V$. With $c=0$, strict improvement of the constant-input response requires $2L<g<V$. The condition $gc=1-a$ cancels the stated interval response, while the quarter-frequency test exposes an unavoidable frequency-gain cost.

The transfer comparisons separate scalar restoration, rotation, lattice observations and $p$-adic Hankel Smith splitting, and symplectic lifting.

The independent audit checks 48 distinct source labels at 49 locations. The [report](NON_NORMAL_RATCHET_REPORT.md) gives the hypotheses and proofs; the [source companion](NS_DEC31_BARE_OPERATOR_SPEC.md), [recursive questions](RECURSIVE_WHY_PEEL_RATCHET.md) and [audit](NS_RATCHET_INDEPENDENT_AUDIT.md) give the source boundaries and checks.

## Reproduce

Both scripts use only the Python standard library and exact integer or rational arithmetic. From this directory run:

```sh
python3 -I -B ns_ratchet_and_feedback_engine.py
python3 -I -O -B ns_ratchet_and_feedback_engine.py
python3 -I -B -W error ns_ratchet_and_feedback_engine.py
python3 -I -B verify_ns_ratchet_independent.py
python3 -I -O -B verify_ns_ratchet_independent.py
python3 -I -B -W error verify_ns_ratchet_independent.py
sha256sum -c SHA256SUMS.txt
```

The three outputs for each script are byte-identical. Their hashes and the original seal are recorded in [STUDY_RECEIPT.md](STUDY_RECEIPT.md); `SHA256SUMS.txt` covers the files as published.
