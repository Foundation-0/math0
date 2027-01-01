# Zero-Bloat Streaming Codec and Header Index for the Navier-Stokes Blowup Certificate

This toolkit lets any researcher inspect, stream, compress, and bit-exact verify individual shards of the 1.363 TB Navier-Stokes blowup certificate (`alpha1.tar`, seven parts on Hugging Face Hub) on a standard laptop without downloading the full archive.

Instead of shipping raw binary `.npz` tensors, this package bundles a 151.5 KB compressed index of 7,643 real tar headers covering 141.45 GB of `alpha1.tar`, a standard-library HTTP/1.1 206 range indexer, a frame-chunked `.nsz` lossless codec with Merkle-root verification, and a post-order quadtree port-stack planner.

## Contents

| File | Size | Role |
| --- | ---: | --- |
| `ns_cert_codec_cli.py` | CLI + verifier | Offline member byte-range lookup (`part00..part06`), lossless `.nsz` `encode`/`decode`/`verify` (`zlib`, `bz2`, `lzma`), tamper checks, and synthetic multi-class benchmark |
| `ns_cert_stream.py` | 90 KB | Pure-stdlib HTTP/1.1 206 tar-header walker with PAX `typeflag x` size parsing (`count/hold_splines.npz` = 8,709,620,354 B), `probe`, `build_index`, `query_index`, and `extract` |
| `tree_stack_planner.py` + `mech_a_oracle.py` | 27 KB | Exact integer quadtree classifier and heavy-child post-order stack bound (`P(T) = 125` live port slots vs 75,799 total ports) |
| `header_index.ndjson.gz` | 151.5 KB | Recorded index of 7,643 real `alpha1.tar` headers (`141,445,959,495 B` of payload across all holds, all models, `hold_splines.npz`, and 3,748 interior ports in bands `000..005`) |
| `header_census_summary.json` | 5.7 KB | Exact byte sums and per-band statistics for the 7,643 indexed headers |
| `e2e_report.json` | 3.8 KB | Archived, not independently reproduced here, `zlib` and `zstd` 62-frame reconstruction receipt over 13 real hashed members (`15,452,160 B`, tar SHA-256 `50aa0acf...`, Merkle root `f9316e4e...`) |
| `cert_leaves.json` | 32.6 KB | Exact `[level, i, j, port_count]` table for all 2,548 mesh cells |
| `SHA256SUMS.txt` | Checksums | SHA-256 seals for every file in this study |

## Indexed header census (7,643 live headers)

The archived report says the byte totals below came from tar headers fetched via HTTP/1.1 206 range requests inside a 60 MB download cap (52,395,762 bytes across the two recorded fetch counters). They are recorded header sums rather than an archive-wide extrapolation; offline tests check only internal consistency, not remote provenance.

| Class | Indexed members | Payload bytes from tar headers |
| --- | ---: | ---: |
| `count/holds/*.npz` | 1,334 (complete) | 51,359,353,802 |
| `count/models/*.npz` | 2,548 (complete) | 6,753,160,024 |
| `count/ports/*.npz` (bands `000..005`) | 3,748 (interior prefix) | 74,579,604,000 |
| `count/hold_splines.npz` (PAX) | 1 | 8,709,620,354 |
| Other metadata | 12 | 44,221,315 |
| Total indexed | 7,643 | 141,445,959,495 |

The remaining 71,274 interior port files, 210 straddle port files, 567 strict-exterior port files, and 968 `orbit/fields/` files are unread in this prefix index and can be appended incrementally with `ns_cert_stream.py`.

## Archived externally measured compression (not replayed here)

The archived report records matching published `alpha1/SHA256SUMS` digests (no raw `.npz` files are committed here). The source and data to reproduce that external report are not shipped; zstd is not implemented in this CLI. The report is not part of the offline self-test verdict. Compression varies strongly by payload class, so port ratios are never extrapolated from sparse holds or boolean masks.

| Real member | Raw bytes | Payload class | Best codec | Compressed bytes | Ratio |
| --- | ---: | --- | --- | ---: | ---: |
| `count/errors_folded.npz` | 5,792,592 | Boolean mask | `bz2-9` | 12,202 | 474.72x |
| `count/leaf_ranges.json` | 267,683 | JSON | `lzma-6` | 3,700 | 72.35x |
| `count/holds/11_1_7.npz` | 2,231,756 | Sparse `complex64` hold | `lzma-6` | 251,900 | 8.86x |
| `count/holds/11_0_7.npz` | 2,789,810 | Sparse `complex64` hold | `lzma-6` | 346,972 | 8.04x |
| `count/cells.json` | 1,253,858 | JSON | `zstd-19` | 166,900 | 7.51x |
| `count/models/14_11_13.npz` | 329,696 | `complex128` model | `lzma-6` | 46,892 | 7.03x |
| `count/models/11_27_11.npz` | 593,240 | `complex128` model | `lzma-6` | 105,728 | 5.61x |
| `count/ports/000/14_0_10.npz` | 1,803,648 | Interior port | `lzma-6` | 1,169,508 | 1.54x |

## Verification boundary

Container hashes establish internal consistency, not authenticity against a published dataset. To compare decoded bytes with an independently trusted digest, pass `--expected-sha256` to `verify` or `decode`. Same-file and hard-link input/output aliases are rejected; output is written to a temporary sibling and replaced only after successful checks. Manifest and frame sizes are bounded. No remote member or external zstd report is replayed here.

## Quickstart CLI

Look up exact Hugging Face part URLs and `Range` headers offline:

```bash
python3 -I -B ns_cert_codec_cli.py lookup --member alpha1/count/ports/000/14_0_10.npz
```

Encode, verify, and bit-exact decode any local shard or tar slice:

```bash
python3 -I -B ns_cert_codec_cli.py encode --input shard.tar --output shard.nsz --codec lzma
python3 -I -B ns_cert_codec_cli.py verify --input shard.nsz
python3 -I -B ns_cert_codec_cli.py decode --input shard.nsz --output rebuilt.tar
```

Run the full offline verification suite across all three Python isolation modes:

```bash
python3 -I -B ns_cert_codec_cli.py
python3 -I -B ns_cert_stream.py
python3 -I -B tree_stack_planner.py
sha256sum -c SHA256SUMS.txt
```
