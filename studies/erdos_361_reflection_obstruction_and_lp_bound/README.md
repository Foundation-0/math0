# Erdős #361: distinct subset sums avoiding a target

For integers n and m, write F(n,m) for the largest size of a subset A
of {1,...,m} whose distinct subset sums never include n. This study
determines F exactly in several regimes and proves a reflection law
for the continuum capacity of additive submonoids.

## Results

- For every c >= 1, f(c,n) = floor(cn) - ceil(n/2). No divisor-driven
  drop occurs in this range.

- Reflection transfer: for 1/2 < d < 1 the continuum capacity V(d)
  equals d - 1/2 + V(1-d). The proof uses a measure preserving
  reflection with a fixed point correction.

- First strict distinct sum losses occur at (n,m) = (6,3), (8,5),
  (9,5). At half cutoff the maximum falls from 10 to 8 as n goes
  from 41 to 42.

- The repetition linear programme drops from 5/2 to 2 once an integral
  core constraint is added. The scalar continuum LP admits 3/8 against
  a sharp monoid capacity of 3/10.

- Explicit formulas hold for ranges near 0 and 1. A low interval can
  gain q-2 exceptional elements whose reflected extension loses the
  entire bonus.

## Files

- `MANUSCRIPT.md` gives the full proofs: the reflection transfer, the
  discrete recurrence with and without labels, the sharp ranges, the
  two LP cuts and the spectral obstruction.

- `verify_erdos361.py` checks every finite certificate by exhaustive
  search: integer profiles through n = 18, labelled grid identities,
  the LP dual, compact interval certificates, spectral autocorrelation
  pairs, Walsh identities and large n threshold conditions. Run
  `python3 -I -B verify_erdos361.py`; it prints PASS and exits 0.

- `SHA256SUMS.txt` lists the SHA-256 of each file in this directory.
