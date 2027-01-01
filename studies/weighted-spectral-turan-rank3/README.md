# Weighted spectral Turan, rank 3

See REPORT.md. Run from this directory: python3 -I -B verify_weighted_spectral_exact.py and verify_sturm_11vertex_independent.py.
The Lean file WeightedSpectralTuranCounterexample.lean compiles with plain lean and has no sorry.
The three Python modes give identical stdout and exit 0.

R4 (SHA-256 of stdout):
- verify_weighted_spectral_exact.py: ddae0cc0511a34b250561326586d994b2b99609f264f3a5e78b6393825d5c6cd
- verify_sturm_11vertex_independent.py: c736b6e10423afa6746ca4303648e5f199f07ebf4f8e7f55620252598274ecd1

Universal all-omega extension: see universal_all_omega/REPORT.md.
For every omega >= 3 there is a nonnegative weighted graph of clique number omega whose top three positive eigenvalues carry more than 1 - 1/omega of the squared Frobenius norm.
Its rank-3 moment lies exactly on the upper cubic at (E,F) = (5/16,1/32); 14 Lean theorems (BraidAUniversalRank3.lean) and verify_braid_a_exact.py check it.
