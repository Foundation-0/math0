# Hodge-Grothendieck exact-arithmetic certificates

This bundle gives reproducible examples in Seidel spectra, table positivity
and octonion geometry. Two Python programs derive the numerical results
from the defining equations. The manuscript gives the proofs and the scope
of each claim.

| Investigation | Status |
|---|---|
| Vector 1, Seidel spectra | PARTIAL. One spectrum is excluded by a trace congruence. Realizability of the passing spectrum remains open here. An independent numerical test of the full moment system using #543 moments passed, but no exact PSD certificate is provided; see the [review](https://github.com/Foundation-0/math0/pull/544#pullrequestreview-6575977854). |
| Vector 2, framed extensions and positivity | Exact framed recovery, a rank-two counterexample and background-dependent separation windows. |
| Vector 3, Coxeter cone and Albert algebra | Constructed facet normals, a sign test on a specified family and explicit skew forms. The full facet count uses the classical classification. |

## Verify the bundle

Use Python 3.11 or later on a POSIX system with `fcntl.flock` and
directory locks. Run these commands from the bundle directory.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
```

The check writes temporary data outside the bundle. If the selected
temporary parent resolves inside the bundle, the check refuses before
creating scratch files. The manifest covers
every regular file except itself. The check rejects extra directory entries
and symbolic links.

[Manuscript and numerical results](MANUSCRIPT.md)  
[Verification methods, probes and resealing procedure](STUDY_REPORT.md)  
[Exact tables, matrices and certificate data](hg_r4_certificates.json)
