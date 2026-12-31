# Exact purity gaps for absolutely maximally entangled states

This bundle gives 28 lower bounds on how far the marginals of a pure quantum state must depart from maximal mixing. Each fraction comes from one shadow inequality, a positivity condition on two copies of the state.

For 12 qutrits, some marginal on at most six sites has purity at least `80/248589` above the maximally mixed value for its size. The [manuscript](MANUSCRIPT.md) proves the bound, lists all 28 fractions, and explains why a signed moment of a rank-three projector can be negative.

[The primary verifier](verify_robust_ame.py) builds each polynomial by multiplying linear factors. [The independent oracle](independent_oracle.py) uses binomial sums and checks the projector in the computational basis. Both derive the values in [the certificates](CERTIFICATES.json).

[The bundle verifier](verify_bundle.py) checks the files, runs both calculations and the [mutation suite](mutate_robust_ame.py), and compares the live results with the [receipt](BUNDLE_RECEIPT.json). [SHA-256 sums](SHA256SUMS.txt) cover the eight other files. Replay commands are in the manuscript.
