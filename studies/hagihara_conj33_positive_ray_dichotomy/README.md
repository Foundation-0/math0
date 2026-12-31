# The positive ray on Hagihara's failure side

For Hagihara's third-order recurrence, a strict failure of the threshold leaves one open ray of ultimately positive initial data if \(Q\) is eventually positive. If \(Q\) is eventually negative, every nonzero solution takes both signs infinitely often.

The result assumes \(P,Q\in\mathbb R(x)\) with no poles at nonnegative integers and \(Q(n)\ne0\) at every such integer. The required range is \(-\tfrac13-\tfrac1{9x^2}\preceq_3 P(x)\prec_2 1-\tfrac2x\). These are comparisons as \(x\to+\infty\). The leading term of \(Q-R_P\) must be \(c_Dx^e\) with \(c_D<0\) and \(e>-d\).

The [manuscript](MANUSCRIPT.md) defines the comparisons and the three cases of \(R_P\) and \(d\). It restates the reductions from the [open, unmerged #515 manuscript](https://github.com/Foundation-0/math0/blob/709e2d541ed5607249ca1f0fb585a1067e695e09/studies/hagihara-conjecture-3-3-complete/HAGIHARA_CONJ33_COMPLETE_REPORT.md) and credits its dimension-at-most-one theorem, along with the earlier merged #511 and #512 studies. Relative to them, the extension is existence of the avoiding line in bounded failure, approach to the real coordinate along it, orientation by the sign of Q, and the double-root observation estimate. These steps strengthen the earlier one-dimensional bound to an exact oriented-ray dichotomy; no priority claim is made for reused arguments. The public #515 text already includes the draft corrections to the indicial boundary, coupling orders and verifier type check, so this study claims no errata to it. The two programs independently verify matrix identities, leading coefficients and finite recurrence witnesses in exact arithmetic.

## Reproduce the checks

Use Python 3.9 or newer on a POSIX system with a writable system temporary directory at `/tmp`. The scripts use the standard library. Run these commands from this directory.

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_bundle.py --check
python3 -I -O -B verify_bundle.py --check
python3 -I -B -W error verify_bundle.py --check
sha256sum -c SHA256SUMS.txt
```

Check mode accepts a relative or absolute root and refuses symbolic links in its path. It works on a read-only bundle and runs mutations and refusal probes in temporary copies outside that directory. The verification record gives the program output hashes and probe counts.

```sh
python3 -I -B verify_bundle.py --check --root .
python3 -I -B verify_conj33_dichotomy.py
python3 -I -B independent_oracle.py
python3 -I -B mutate_conj33_dichotomy.py
```

The primary verifier expands rational Laurent coefficients and steps the recurrence directly. The oracle composes change-of-basis matrices, expands determinants by permutations and computes trajectories using companion matrices. Both derive the same certificate from the recurrence.

A source mutation counts only if the verifier exits with status 3, prints `REJECT algebra` with the reason and leaves standard error empty. Certificate tampers count separately as `REJECT certificate` refusals. Exceptions injected into the computations test that crashes remain distinguishable from deliberate rejections.

## Seal a new copy

Run the first command on a source-only copy to create the certificate, verification record and manifest. The second command can generate the certificate alone.

```sh
python3 -I -B verify_bundle.py --write
python3 -I -B verify_conj33_dichotomy.py --write
```

Write mode verifies an existing seal before any writes. A matching seal makes the command idempotent. A partial or inconsistent seal causes refusal. A pre-existing certificate must already match the recomputed bytes. The manifest covers every other bundle file. Extra entries, directories and symbolic links cause refusal.
