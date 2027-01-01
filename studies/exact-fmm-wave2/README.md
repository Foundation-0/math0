# Exact matrix multiplication · Wave 2

[Study and full scorecard](REPORT.md) · [CSV](results/scorecard.csv) · [Verification receipt](results/r4.txt) · [Staging](PR_STAGING.md)

The study gives 202 explicit upper-bound certificates in 154 formats. The claims are relative to the 29 December 2026 audit. The 244 strict comparisons include transfers and the ternary coefficient restriction. They are not 244 independent algorithms. No optimality or global priority proof is claimed.

Run from this directory. The standard-library verifier works offline. Replay of the searches also needs Bash and a C11 compiler.

```sh
sha256sum -c SHA256SUMS
python3 -I -B -W error verify_fmm_wave2.py schemes/11x13x16_Q_r1413.json.gz
./run_r4.sh
./replay.sh
python3 -I -B -W error check_blocks.py | cmp - results/blocks.csv
```

The [source guide](data/README.md), [portal census](audit/README.md), [further comparisons](references/README.md) and [small-format results](frontier_a/README.md) document inputs, provenance and separate replay commands.
