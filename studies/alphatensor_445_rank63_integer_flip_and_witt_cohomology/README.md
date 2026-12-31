# Integer matrix multiplication from four binary flips

This study gives a 63-product integer scheme for multiplying a (4	imes4) matrix by a (4	imes5) matrix. Four flips on the shared third factor reach it from the supplied binary scheme. Every coefficient is in `{0, ±1, ±2}`.

| Result | Verified scope |
|---|---|
| `<4,4,5>` | The first liftable ordinary-flip vertex occurs at distance four and is unique in that ball. Exactly 127 of 553,190,400 vertices in the specified orbit product lift modulo four. All 127 lift over the integers and modulo 8 and 16. |
| `<4,4,4>` | The supplied 47-product scheme reaches 4,632,876 vertices at length 48 and only itself at length 47. Every vertex in this closure is obstructed. |
| `<5,5,5>` | The 96-product seed is obstructed throughout its ordinary-flip ball of radius four and a specified family of 3,037,376,633,760 vertices. |
| Dual certificates | The listed supports have weights 148, 181 and 235 and are inclusion-minimal. |
| Ternary cancellations | With the earlier exclusions assumed, a length-13 minimum can occur only in actual dimensions `(4,4,4)` with all pair ranks nine. |

The proofs and scope of the searches are in [MANUSCRIPT.md](MANUSCRIPT.md). The explicit multiplication scheme is the `integer_445` entry in [CERTIFICATES.json](CERTIFICATES.json).

Run on Linux with Python 3.11 or later. The bundle uses only the standard library, with exact arithmetic throughout.

```sh
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_bundle.py --root . --check
```
