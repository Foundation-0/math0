# Exact certificates for error-correcting codes

This repository checks Reed–Solomon decoding, binary Golay and Hamming codes,
and two BCH distance bounds. It includes a systematic Reed–Solomon encoder
and syndrome evaluator in C11. All algebra uses integers. Timings are the
only floating-point measurements.

The [certificate file](data/certificates.jsonl) contains 388 deterministic
records. The Python verifier rebuilds each claim. A separate C program
constructs its own fields and codes and solves the decoding problem by a
different method. Neither implementation imports tables or generated code
from the other.

## Run the checks

Use Python 3.10 or newer, a C11 compiler, Make and standard Unix utilities
on Linux. The full check needs the address and undefined-behavior sanitizer
runtimes. Python uses only the standard library. The build runs serially
with `OMP_NUM_THREADS=1` and `WEIGHTS=0`.

```sh
python3 -I -B src/certify.py        # verify the data without a compiler
make check                         # digests, native checks, Python modes, sanitizers
make bench                         # single-thread throughput
make clean
```

`make parity` runs every Python file under `-I -B`, `-I -O -B` and
`-I -B -W error`. It compares stdout across modes and checks each regenerated
corpus byte for byte. Run `make native` for the C verifier, the dispatched
kernels and a forced scalar-only build. All native targets use
`-std=c11 -O3 -Wall -Wextra -Werror`.

## Reed–Solomon results

The byte field uses the polynomial `0x11b` and primitive element `0x03`.
All 65,536 products, all 255 nonzero inverses and every element order are
checked. For each code, the first *k* evaluations carry the input symbols.
The checks establish $GH^T=0$, a nonzero determinant for every selection of
*k* columns, and a word of weight $n-k+1$. Together these certify Singleton
equality. A separate systematic Cauchy code over $\mathbb{F}_{17}$ attains
$[9,5,5]$ with all 126 maximal minors checked.

| RS code | Unknown-error radius | Maximal minors | Recovery traces |
|---|---:|---:|---:|
| [8,4,5] | 2 | 70 enumerated | 9 |
| [10,5,6] | 2 | 252 enumerated | 12 |
| [11,5,7] | 3 | 462 enumerated | 16 |
| [15,9,7] | 3 | 5,005 enumerated | 16 |
| [31,23,9] | 4 | Vandermonde proof | 25 |
| [255,223,33] | 16 | Vandermonde proof | 289 |

All **367 of 367** traces recover the original word. Each profile includes
one input for every pair of erasure and unknown-error counts satisfying
$e+2\nu\le n-k$. Berlekamp–Massey and the Sugiyama Euclidean algorithm
agree on the unknown locator. Chien search finds its roots together with the
declared erasures. Forney's formula recovers each magnitude. The C verifier
solves independent Hankel systems and recovers the same words.

Both implementations separately sweep all 8,850 legal support pairs for
[8,4] and [11,5], with one magnitude assignment per support. Python also
sweeps all 65,025 nonzero magnitude pairs at positions 0 and 7 of [8,4].
The general guarantee follows from the [algebra](docs/algebra.md). The tests
sample large codes and do not enumerate all messages and noise vectors.

### Decode a word

Run this from the repository root. Erasure indices start at zero. The byte
in an erased position can have any value.

```python
from src.rs import ReedSolomon

rs = ReedSolomon(11, 5)
received = rs.encode(b"hello")
for i in (0, 3, 6, 9):
    received[i] ^= 0x91
result = rs.decode(received, erasures=[0, 3])
print(bytes(result.word[:5]), result.positions)  # b'hello' (0, 3, 6, 9)
```

An inconsistent bounded-distance solution raises `DecodeError`. Beyond the
guarantee, a valid solution can be the wrong word. The [8,4] witness sends
zero and receives `[1,0,0,0,85,158,0,0]`. Three errors put it two symbols
from `[1,0,0,0,85,158,157,231]`. Decoding returns that second word with
zero residual syndrome. Applications needing integrity must check it separately.

## Binary results

| Code | Exact result |
|---|---|
| Extended Golay [24,12,8] | 4,096 words, self-dual, 2,325 masks of weight 0–3 corrected, 10,626 weight-four masks detected |
| Punctured Golay [23,12,7] | 2,048 syndrome leaders. Four flips change zero to `0x63`, which decodes to `0xae3` |
| Hamming [7,4,3] | 16 disjoint balls of size 8 cover 128 words |
| Hamming [15,11,3] | 2,048 disjoint balls of size 16 cover 32,768 words |
| BCH [15,7,5] | Generator `0x1d1`, 4 consecutive roots, 1,940 lighter nonempty supports excluded |
| BCH [15,5,7] | Generator `0x537`, 6 consecutive roots, 9,948 lighter nonempty supports excluded |

The extended Golay enumerator is
$1+759x^8+2576x^{12}+759x^{16}+x^{24}$. Linearity makes the syndrome of
each error mask independent of the transmitted word. The BCH convention uses
$\delta-1$ consecutive roots to prove distance at least $\delta$.

The corpus also exhibits a false Singleton claim, an impossible sphere
packing, an uncovered word of extended Hamming [8,4,4], generator-order
failures, and separate locator and evaluator forgeries.

## Native kernels

The [C interface](csrc/kernels.h) takes contiguous shards. Byte offset *j*
across the input shards forms one codeword. Encoding writes only the parity
shards. Syndrome evaluation reads all *n* shards. Buffers must be disjoint.
Plans are immutable and reusable. Automatic dispatch prefers AVX2, then
AVX-512F, then scalar. The AVX2 path shuffles two nibble tables with
`vpshufb`. The AVX-512F path permutes 16 four-byte lanes and needs no
byte-shuffle extension. Both use scalar tails.

On a machine supporting both vector paths, 102 layouts across four dispatch
choices produced **zero differing bits in 814,188 output bytes** against
Python. Native tests add 62 layouts with unaligned buffers and check every
nonzero multiplier on all 256 byte values. Unsupported vector paths are
skipped. No target-specific flags are required for the whole binary.

| Example input rate | Scalar | AVX2 | AVX-512F |
|---|---:|---:|---:|
| Encode | 279.3 MiB/s | 4,859.7 MiB/s (17.40×) | 1,261.9 MiB/s (4.52×) |
| Syndrome | 286.1 MiB/s | 4,337.2 MiB/s (15.16×) | 1,265.9 MiB/s (4.42×) |

These are local measurements on one x86-64 machine. The benchmark uses
[24,16] with 65,536 bytes per shard and reports the median of five CPU-time
samples of at least 50 ms each. Rates count 16 input shards for encoding
and 24 for syndromes. Plan construction and result checks are outside the
timed region. Cache behavior and instruction support affect throughput.

## Verification and maintenance

* 27 unit tests run per Python mode. The dedicated mutation suite killed
  130 of 130 distinct source edits. Of these, 85 changed a result and 45
  triggered an invariant check.
* The corruption suite rejected 1,422 of 1,422 cases, including 1,101
  altered decoding traces, 153 other algebraic changes and 168 schema,
  encoding or stream defects.
* `python3 -I -B src/certify.py PATH` verifies a replacement corpus. The
  format is ordered, one compact ASCII JSON object per line, with sorted
  keys and a final newline. The checker rejects missing, extra, duplicate
  and noncanonical data. This is a verifier for a fixed set of claims.
* `make regenerate` replaces the data after verification. Stage new files
  before running `make manifest`. `SHA256SUMS` covers every tracked file
  except itself. `make hashes` also checks the tracked inventory in a checkout.

Licensed under [Apache-2.0](LICENSE).
