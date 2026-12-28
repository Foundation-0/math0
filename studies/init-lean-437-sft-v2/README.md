# Rebuilding the Lean 4.37.1 proof exercises, version 2

This directory holds the scripts, pinned inputs and receipts for 6,054 Lean proof exercises. The scripts rebuild the dataset from seven Lean libraries and compare every count with the saved receipt. There are no model weights here.

## Where the dataset lives

The live release is at https://huggingface.co/datasets/ahrazzle/init-lean-437-sft-v2, commit `8453673fc204cde6eb048c38b84b7235f768700d`. Its `SHA256SUMS` check passed 123/123 files.

The seven studies are Apache-2.0. Their Lean sources total 20,431 lines. The split check found 0 statements shared across splits.

## Dataset counts

The exercises cover 1,288 theorems in seven studies. Each proof uses only Lean's Init library and definitions from its own study.

| Split | Theorems | Exercises | Bytes |
| --- | ---: | ---: | ---: |
| train | 678 | 3171 | 46572185 |
| validation | 372 | 1689 | 31985414 |
| test | 238 | 1194 | 16261649 |
| Total | 1288 | 6054 | 94819248 |

| Task | Exercises |
| --- | ---: |
| full_proof | 1288 |
| proof_continuation | 952 |
| hinted_proof | 1201 |
| intermediate_lemma | 1325 |
| proof_repair | 1288 |

## Checks already recorded

The 97 proof modules from the seven included studies compiled with warnings as errors, and the restored files rebuilt cleanly. The axiom audit allowed only propext and Quot.sound. Six other candidate libraries relied on Classical.choice, so the receipt names a witness in each and excludes all six.

Lean rejected all 1,288 broken proofs and accepted their repairs. In 26 whole-file command line trials, the same errors and repairs reproduced. All 6,054 exercises reconstruct their source files byte for byte.

## Rebuilding

Run the commands in `RUN.md`. The checks read `miner/pins.json`, rebuild only the seven included packages and compare the output with `receipts/summary.json`. The test suite runs in three Python modes: `-I -B`, `-I -O -B`, and `-I -B -W error`. Each mode passes 9 tests, as recorded in `receipts/R4.log`.

The release directory holds the dataset card, Parquet and JSONL files, and the Lean sources. `SHA256SUMS` in this directory covers every file here except itself.
