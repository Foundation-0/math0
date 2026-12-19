# Next experiments

**1 · Finish the corpus.** 1,623 populated pairs still carry the upstream certificate. The same search, resumed per case range, either proves their minima or reports the case as too heavy; the verifier already accepts partial coverage, so each batch can land independently.

**2 · Minimum L1 at minimum support.** On a fixed minimal support the certificate cone can still have several rays. A small exact LP over that support would give the primitive certificate of least L1 and least margin, and would show whether the margin-1 cases are rigid.

**3 · Shared cores.** Many pairs differ by one degree class. Group the minimal supports by the classes and edge balances they name and test whether a handful of support patterns, transported between neighbouring pairs, explains most of the corpus; a pattern that fails to transport is itself a witness of where the structure changes.

**4 · Lean-ready certificates.** Shorter certificates mean fewer type inequalities to discharge per pair. Measuring the inequality count before and after on the proved pairs would show whether this is worth carrying into the companion Lean file; it does not by itself imply faster compilation.
