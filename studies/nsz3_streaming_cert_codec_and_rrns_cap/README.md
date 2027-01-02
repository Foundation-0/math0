# NSZ3 Streaming Certificate Codec + RRNS CAP Acceleration

Pure-stdlib streaming codec and redundant-RNS computer-assisted proof acceleration for multi-terabyte Navier-Stokes certificate datasets. Designed for the public `tristanbuckmaster/navier-stokes-certificate` dataset (`alpha1.tar`, 7 parts, 1.363 TB) — stream-verify individual shards over HTTP range requests without local full-dataset storage.

## Contents

| File | Lines | Role |
| --- | ---: | --- |
| `ns_cert_stream_codec.py` | 705 | NSZ3 O(1)-RAM streaming codec CLI: bit-exact IEEE-754 `totalOrder` interval transform (`itotal_shuffle`), RFC-6962 Merkle range proofs, `lzma_lowmem`/`zlib`/`bz2` frame codecs, `alpha1.tar` 7-part HTTP range mapper. Run `python3 ns_cert_stream_codec.py selftest`. |
| `rrns_cap_bench.py` | 820 | Benchmark suite: NSZ3 codec stress tests + RRNS exact midpoint GEMM with outward-rounded CRT envelope certifying `||I - AB||_inf < 1` at 9.4x–18.8x over 40-digit Decimal interval arithmetic. Writes `rrns_cap_results.json`. |
| `verify_rrns_cap_stdlib.py` | 408 | Zero-shared-code pure-stdlib 3-mode verifier. Independently re-certifies all claims using exact `int`/`Fraction` arithmetic. Byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`. |
| `rrns_cap_results.json` | 431 | Immutable telemetry from the benchmark run (4/4 checks, 6/6 traps). |
| `REPORT.md` | — | Full technical report with benchmark tables, trap descriptions, and precision-floor law derivation. |

## Pillar 1 — O(1)-RAM Bit-Exact Streaming Certificate Codec (NSZ3)

Cures the **93.4 MiB** RAM spike of default `lzma-6` via a **256 KiB** LZMA2 dictionary (**3.23 MiB** `lzma_lowmem` / **0.70 MiB** `zlib` peak RAM, strictly `<< 8 MiB`). Features EOF trailer manifest + RFC-6962 Merkle range-proof frames for single-shard HTTP-206 verification. The bit-exact IEEE-754 `totalOrder` `itotal_shuffle` transform boosts Chebyshev interval compression **1.84x → 2.42x** (+32%) while preserving `-0.0` and subnormals bit-for-bit.

## Pillar 2 — Redundant-RNS (RRNS) Computer-Assisted Proof Acceleration

Exact RRNS midpoint GEMM (**0** drift) + outward-rounded CRT error envelope yields **9.4x** (N=32), **13.9x** (N=48), **18.8x** (N=64) speedup over 40-digit arbitrary-precision baseline (**1.0000x** tight). Includes polar coordinate rescue `x = 1 - u^2` (**24.60 → 2.51e-04**, 97,850x), exact `M_2(F_p)` quaternion/MHD channel checks (**18/18**), live silent false-rigor wrap catch (L8 false cert `0.893 < 1` vs true `8.11e-06` caught at Step 0 → auto-promoted L10), and exact precision-floor law `B_min^CAP = 1 + ceil(log2 n) + b_A + b_B` (**6/6** exact L8..L16 tier match).

## Verification

```bash
# 3-mode byte-identical verifier (zero shared code with bench)
python3 -I -B verify_rrns_cap_stdlib.py
python3 -I -O -B verify_rrns_cap_stdlib.py
python3 -I -B -W error verify_rrns_cap_stdlib.py

# Codec self-test
python3 -I -B ns_cert_stream_codec.py selftest

# Full benchmark suite (requires numpy)
python3 -I -B rrns_cap_bench.py
```

All three verifier modes exit `0` with empty stderr and byte-identical stdout SHA-256. **4/4 checks, 6/6 traps pass.** Zero bare `assert` statements across all `.py` files.

## Attribution

Built for the public Navier-Stokes certificate dataset by **Tristan Buckmaster et al.**:
- `tristanbuckmaster/navier-stokes-certificate` (Hugging Face)
- `tristanbuckmaster/navier-stokes-certificate-audit`
