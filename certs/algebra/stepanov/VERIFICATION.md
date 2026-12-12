# How to verify a certificate

A record supplies a mathematical witness. The verifiers check its
properties directly. Reproduction additionally pins the chosen search
order, examples and byte encoding. A different valid witness can pass
the first check without reproducing a benchmark file.

## Two implementations

| Check | Python | Standalone C11 |
|---|---|---|
| Field | digit convolution and quotient tables | integer digit extraction, modular reduction and inverse search |
| Curve auxiliary | repeated Frobenius and reduction | repeated multiplication by $Y$ in a free module |
| Norm | product of conjugates | determinant by expansion of minors |
| Local jets | reduced polynomial and implicit series, parity at a branch | original columns and coefficient lifting in a local parameter |
| Norm roots | division for each point in a fibre | synthetic division while scanning all pairs |
| Kakeya | count monomials and group projection fibres | quotient and remainder counts, all jets, all parallel lines |
| Slice identity | compare formal coefficients | evaluate all 19,683 or 15,625 ambient triples |
| Slice budgets | inclusion–exclusion | bounded composition convolution |

The [C entry point](verifier/main.c) includes three local headers. No
tables, generated code or Python source are imported into the binary.
The verifier accepts one file and exits zero with `verified` on success.
For an explicit release build run

```sh
mkdir -p build
gcc -std=c11 -O3 -Wall -Wextra -Werror verifier/main.c -o build/check
./build/check certificates/kloosterman-25-c1.json
```

## Wire format

Files are a restricted subset of JSON. The emitter writes one compact
object with sorted keys and a final LF. Both readers accept JSON
whitespace and any object key order. They reject duplicate or unknown
keys, escapes, non-ASCII text, floats, booleans, null, leading zeros,
negative zero and trailing data. Strings and keys contain 1–64 letters,
digits, underscores or hyphens. Integers have absolute value at most
$2^{31}-1$. Each object has at most 64 fields. Limits are 2 MiB per
file, 250,000 value nodes and depth 24 with the root at depth zero.

The `kind` field selects `curve`, [`kakeya`](KAKEYA.md) or
[`slice`](SLICE_RANK.md). Field elements are integers $0\le a<q$.
For $q=p^r$, digit $i$ in base $p$ is the coefficient of $z^i$ in
ascending order and `modulus` stores $c_i$ for $z^r=\sum_i c_i z^i$.
The prime field uses `[0]`. Both implementations check primality and
that every nonzero residue has an inverse. For example, in
[the genus-two example](certificates/jets-25-g2-m4.json) the modulus
`[2,0]` means $z^2=2$. The twist factor `5` represents $z$.

### Curve keys

- `family` is `quad` or `as`. The polynomial `f` is dense, low degree
  first. The distinct pole coefficient `c` is zero on polynomial charts.
  `p`, `modulus`, `m`, `genus` and `base` specify the field,
  multiplicity, genus and number of rational points above omitted poles.
- Each member of `twists` specifies `factor` and `shift`. Its right hand
  side is $\mathrm{factor}\cdot f+\mathrm{shift}+c/X$. Quadratic covers
  use factors one and a nonsquare with zero shifts. Artin–Schreier
  covers use unit factors and shifts of traces $0,\ldots,p-1$, starting
  with zero.
- Each row `[i,j,u,v,a]` of `terms` represents
  $a X^iY^j(X^uY^v)^q$. Both $Y$ indices are below the cover degree
  $h$, and $hi+dj<q$. All four indices are nonnegative. Rows are ordered
  by strictly increasing pole weight, all coefficients are nonzero
  and the last is one.
- `total` is the ordinary bivariate total degree as supplied. `pole` is
  the actual pole order at infinity. The Laurent norm is
  $X^{\mathrm{order}}\sum_k \mathrm{norm}[k]X^k$. For $c=0$ the array
  starts at exponent zero even if the constant coefficient vanishes.
  Otherwise it starts at the least nonzero exponent. `degree` equals
  `pole - order`. These three degrees need not agree.
- `upper` is the raw integer degree bound. `lower` follows from the
  other twists, rounding to whole trace fibres in the additive case.
  `actual` includes points over the poles. `weil` uses the integer
  square root of $4g^2q$, `gap` is `upper - actual` and `delta` is
  `upper - weil`.
- `additive2` is empty on quadratic covers. At $p=2,3$ it lists the
  exact squared magnitude and its upper bound. At $p=5$ the array
  `[A,B,C,D]` means $(A+B\sqrt5)/2$ and $(C+D\sqrt5)/2$.
  [The proof](THEORY.md) derives the trace histogram optimisation.

### Construct another curve

From the repository root the library can also emit an individual
certificate. This example uses a prime field and the full jet system.

```sh
mkdir -p build
python3 -B - <<'PY'
from pathlib import Path
from stepanov.codec import encode, verify
from stepanov.construct import construct

data = construct("quad", 29, [0], [1, 1, 0, 1], m=5)
raw = encode(data)
verify(raw)
Path("build/example.json").write_bytes(raw)
PY
./build/check build/example.json
```

For an additive example use `construct("as", 2, [1, 0, 1, 0, 0], [0, 1], m=6, c=1)`.
For a quadratic cover on a square field, `square=True` selects the
restricted search and requires $m^2=q$. The limits on accepted
witnesses do not guarantee that every input has a dependence in the
search window or that all systems will be cheap to solve.

## Arithmetic limits and negative tests

The bounded curve profile uses $q\le257$, $r\le8$, $1\le m\le\min(q,64)$,
$1\le d\le7$, $h\le5$ and pole weight at most 4096. The cover
conditions in [theory](THEORY.md) apply. The C reader accumulates each
decimal digit in `__int128` and rejects before narrowing. Kakeya powers
and binomial coefficients use checked wide intermediates. The sign of
a difference of quadratic radicals uses 128-bit products. For the
remaining operations ranges are established before arithmetic.

- Field digit products are at most $256^2$. The largest provisional
  pole weight before rejection is below six million. Laurent support
  writes are checked against fixed array limits. An out-of-range
  exponent causes rejection.
- Kakeya encodings are below $28^5$ and counts fit in 32 bits under
  the [stated limits](KAKEYA.md). Slice budgets are bounded by
  $3\cdot5^{12}<2^{31}$. Tensor entries are reduced after every update.
- The mutation harness hashes every invalid byte sequence and checks
  that labels and payloads are distinct. It expects a Python validation
  error and an explicit C rejection. A crash, timeout, sanitizer
  diagnostic or other exit status fails the run.

| Negative cases | Count |
|---|---:|
| Encoding, shape and resource limits | 27 |
| Curve, field, twists, norms, jets and character magnitudes | 83 |
| Kakeya support, jets, dimensions, lines and incidences | 94 |
| Progressions, slice factors, diagonal and product ranks | 60 |
| **Total per verifier per mode** | **264** |

Two curve faults add $(X^q-X)^e$ at $e=1,2$ in characteristic two
and recompute the entire norm. The tests check that every lower jet
survives the change and demand rejection at the local jet check.
A characteristic-three Kakeya fault first breaks order three.

`make check` runs `-I -B`, `-I -O -B` and `-I -B -W error`. Each
mode compares regenerated bytes with the repository, exercises both C
builds and emits a receipt in `build/mode-*.txt`. Progress messages and Linux
peak child RSS are excluded from the byte comparison. The manifest
covers all tracked files except itself. It checks reproducibility,
without authenticating the source of the manifest.
