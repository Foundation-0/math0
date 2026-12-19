<!-- SPDX-License-Identifier: MIT -->
# Attribution

Copyright (c) 2026 The StrassenSpectrumDSI authors. Released under the MIT License (see `LICENSE`).

Every `.lean`, `.py`, `.toml` and `.md` file carries an `SPDX-License-Identifier: MIT` header.
`lean-toolchain` (a single-line toolchain pin) and `lake-manifest.json` (JSON, which has no
comment syntax) cannot carry a header; they are covered by `LICENSE`.

## Third-party code

None. The Lean sources use only the Lean 4 core library (`Init`; no Mathlib, no external
packages: `lake-manifest.json` lists `"packages": []`). The Python verifier uses only the
Python standard library.

## Prior art (mathematics, not code)

The formalized statements restate, specialize or give finite rational analogues of the
following published work. Novelty is limited to the exact-rational, `Init`-only Lean
formalization and the explicit certificates and witnesses.

Part A (preordered semirings, spectral points, Strassen's algorithm):
- V. Strassen, *Gaussian elimination is not optimal*, Numerische Mathematik 13 (1969) 354-356.
- V. Strassen, *The asymptotic spectrum of tensors*, Journal für die reine und angewandte
  Mathematik 384 (1988) 102-152.
- J. Zuiddam, *Algebraic complexity, asymptotic spectra and entanglement polytopes*,
  PhD thesis, University of Amsterdam (2018).

Only soundness directions are formalized (an explicit certificate implies spectral domination
for rational spectral points). Strassen's Positivstellensatz (the converse) is not.

Part B (chi^2 data processing, polymatroids, fibring):
- K. Pearson, *On the criterion that a given system of deviations from the probable in the case
  of a correlated system of variables is such that it can be reasonably supposed to have arisen
  from random sampling*, Philosophical Magazine 50 (1900) 157-175.
- I. Csiszár, *Information-type measures of difference of probability distributions and
  indirect observations*, Studia Scientiarum Mathematicarum Hungarica 2 (1967) 299-318.
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete
  Mathematics 58, Elsevier (2005).
- W. T. Gowers, B. Green, F. Manners, T. Tao, *On a conjecture of Marton*, arXiv:2311.05762
  (2023), whose entropic fibring identity is re-derived here for rational polymatroids.

Part C (classical doubly-stochastic channels). The channels are classical stochastic
matrices; the following quantum-information work motivates the three-class analogy only and
is not formalized:
- C. J. Riedel, W. H. Zurek, *Redundant information from thermal illumination: quantum
  Darwinism in scattered photons*, New Journal of Physics 13 (2011) 073038.
- R. Horodecki, J. K. Korbicz, P. Horodecki, *Quantum origins of objectivity*,
  Physical Review A 91 (2015) 032122.

Part D (betting trees, recurrences):
- J. Ville, *Étude critique de la notion de collectif*, Gauthier-Villars, Paris (1939).
- A. Ramdas, P. Grünwald, V. Vovk, G. Shafer, *Game-theoretic statistics and safe
  anytime-valid inference*, Statistical Science 38 (2023) 576-601.
- P. L. Chebyshev, *Théorie des mécanismes connus sous le nom de parallélogrammes*, Mémoires
  des savants étrangers présentés à l'Académie de Saint-Pétersbourg 7 (1854) 539-586
  (Chebyshev polynomials); I. Niven, *Irrational Numbers*, Carus Mathematical Monographs 11
  (1956) (rational values of `cos(2π/p)` occur only for `p ∈ {1, 2, 3, 4, 6}`).
- G. R. de Prony, *Essai expérimental et analytique*, Journal de l'École Polytechnique 1
  (1795) 24-76, and the classical rank deficiency of Hankel matrices of linear recurrent
  sequences (L. Kronecker, 1881).
