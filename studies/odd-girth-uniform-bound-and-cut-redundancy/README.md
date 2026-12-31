# Odd girth uniform bound and cut redundancy

See REPORT.md. Run from this directory: python3 -I -B verify_odd_girth_exact.py (GCC needed for check_sym.c).
The modes -I -B, -I -O -B and -I -B -W error give identical stdout and exit 0.

R4 (SHA-256 of stdout of verify_odd_girth_exact.py): ff6d30a03e5970ff7e0c8550a87d8f4b8b5a0ddea4c3528f0b7e7792948fb387

Clebsch 2K2 cut and cone: see clebsch_2k2_cut_and_cone/REPORT.md (verifier verify_braid_b_exact.py with six_flag_squares.json).
Conditioning on an induced matching and pricing all four-root types separately recovers the Clebsch minimum 1/32 in the six-point relaxation.
Square-root stability: see SQRT_EPS_STABILITY_PROOF.md.
It proves ed(G) <= n^3 sqrt(2 M_n) sqrt(eps) N^2 for odd girth >= n, n in {7,9}, with C_7 < 12368 and C_9 < 55920.

The five-colour $1/121$ certificate is a reused control from [Math0 #311](https://github.com/Foundation-0/math0/pull/311), pinned at commit `456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec`: [`ERDOS23_K5_CERT.json`](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5/ERDOS23_K5_CERT.json), SHA-256 `9486070a64a341defddc8e3dd96d457e83449d86e7f29a1ad37bd7678309179a`. The local checker differs only in its filename and documentation; the exact bytes of the imported JSON and the normalized checker are checked against the pinned hashes. The copies keep this independent branch replayable before #311 lands.
