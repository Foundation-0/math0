# Erdős problem 36: minimum overlap constant

Exact rational certificates for the minimum overlap constant μ. Seven theorems with machine-checked proofs. All arithmetic uses integers and fractions. The verifier runs 106 checks and kills 204 mutants. Related threads: #54 tracks exact-arithmetic witnesses, #527 and #531 propose further studies.

## Results

Bounds: 0.3806 < μ < 0.380882362. The public table lists 0.38076031 < μ < 0.380854837.

| Theorem | Statement |
|---|---|
| 1 | μ > 0.3806; 45 certificates, 203 leaves, five moments |
| 2 | ∫f cos πx = 0 implies max M_f > 0.41; covers f(x) + f(−x) = 1 |
| 3 | max M_f ≤ 0.38089 implies E ∈ [0, 0.006], a₂ ∈ [0.375, 0.403], b₂ ∈ [−0.0075, 0.015] |
| 4 | μ < 0.380882362; explicit step function with 1200 equal steps, not even |
| 5 | Random sets: exact values V_n for n = 2,…,8, all with dual proofs |
| 6 | Pair vs triple conditions for max_k 𝔼M_k at n = 5 and n = 6 |
| 7 | No single convex relaxation valid on a box of three moments proves 0.38072 |

See `MANUSCRIPT.md` for full statements and proofs. `STUDY_REPORT.md` has a summary and comparison with other bounds.

## Verification

```sh
python3 -I -B verify_erdos36.py --jobs 2    # 106 checks in 14 groups
python3 -I -B mutate_erdos36.py --jobs 2    # 204 mutants, each killed by its named check
python3 -I -B run_r4.py --check --jobs 2    # full replay against the receipt
```

`run_r4.py --check` runs the verifier in three interpreter modes, the mutation test, and a text gate that compares every printed number against its exact fraction. It verifies `R4_RECEIPT.json` and `SHA256SUMS.txt`.

## Files

- `verify_erdos36.py`: the verifier
- `mutate_erdos36.py`: 204 single-edit mutants
- `run_r4.py`: reproducibility runner
- `erdos36_certificates.json`: all certificates and step functions
- `MANUSCRIPT.md`: full paper with proofs
- `STUDY_REPORT.md`: summary report
- `R4_RECEIPT.json`: receipt of the last full run
- `SHA256SUMS.txt`: SHA-256 of every file

## Clean room

No code or data from other projects. Public pages were read for numbers and credits only. The search for earlier work was short. Nothing here has been refereed.
