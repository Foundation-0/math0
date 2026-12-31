# CliniSchur

CliniSchur is a research toolkit that picks groups of lab tests, simulates which test to run next in intensive care, and measures how much a score learns from its stated inputs.

> **Medical research only.** This mathematical research prototype was evaluated on synthetic cohorts only. It is **not a medical device**, is **not clinically validated**, and **must not be used for clinical diagnosis, triage, or treatment decisions**.

## How it works

- **Assay design.** Two tests can share background variation from the same sample or lab. A reference test can help separate that variation from the disease signal even when it carries no disease signal on its own. CliniSchur estimates the shared variation from controls and lets the search consider pairs. Its $D_s$ objective scores the information left about the disease signal after accounting for that variation.

- **Sequential testing.** After each simulated result, the planner updates the probability of the target condition and picks the test with the most expected information per unit of cost and time. It stops at a probability threshold or when tests run out.

- **Score audit.** Given a table of counts or rational probabilities, the audit measures what a follow-up adds, what the score discards, and whether the score carries information about the disease state beyond the declared inputs. It checks conditional independence and the information identity exactly.

## Verification

Run these commands from this directory in an activated virtual environment. The tests run on a CPU in isolated mode. The manifest covers all tracked project files except the manifest itself.

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -m pip install 'numpy>=1.26' 'scipy>=1.11'
sha256sum -c SHA256SUMS
python3 -I -B tests/verify_all.py --sums
python3 -I -O -B tests/verify_all.py --sums
python3 -I -B -W error tests/verify_all.py --sums
python3 -I -B -W error benchmarks/run_all.py --workers 4 --out "$(mktemp -d)"
python3 -I -B benchmarks/report.py
```

The tests use independent rational arithmetic to check the panel updates and the audit identity. In one two-assay example, adding a reference with zero direct signal multiplies the Fisher information for the signal by exactly $1002001/2001$. This ratio comes from the test case.

`benchmarks/report.py` reads the shipped JSON files in `results/`. The benchmark command writes a fresh run to a temporary directory.

## What the simulations measured

**Liquid biopsy.** Across 40 runs, 16-test panels found 67.56% of simulated cases at 95% specificity, compared with 52.36% for a design that ignored shared variation. The paired gain was 15.20 percentage points. All 40 CliniSchur panels included a working reference. The median precision gain for the signal assay helped most by each reference was 1.744 times under the simulated covariance.

**Intensive care.** Across 10 runs, the adaptive policy averaged 316.95 dollars per patient. Its median time averaged 76.1 minutes, and it classified 96.15% of patients correctly. The fixed order averaged 392.49 dollars, 95.2 median minutes, and 96.63% accuracy.

An unresolved case counts against accuracy. The adaptive policy ruled out 2.07% of simulated cases on the held-out cohort and 3.02% on the cohort with higher inflammation variance. Costs and times are simulation inputs.

**Score audit.** All 403 scores built from the same intake data stayed within its information and error limits. Keeping both inputs captured the full 0.214861 nats of added information. The best possible error fell from `739/2500` to `5237/25000`. A nat is a unit of information based on natural logarithms.

<details>
<summary>Full benchmark tables</summary>


| 16 assays | sens. at 95% spec. | at 98% spec. | AUC | Brier | cost | working references | CliniSchur lead at 95% spec., points |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **CliniSchur** | 67.6 | 57.9 | 0.907 | 0.090 | $536 | 3.0 |  |
| stepwise LDA | 66.2 | 55.9 | 0.905 | 0.092 | $515 | 2.5 | +1.4 [+0.4, +2.3] |
| L1 logistic | 58.0 | 46.8 | 0.877 | 0.108 | $517 | 0.6 | +9.5 [+7.9, +11.2] |
| sparse LDA | 57.9 | 46.5 | 0.876 | 0.109 | $513 | 0.7 | +9.7 [+8.0, +11.4] |
| D-optimal, unwhitened | 52.4 | 41.1 | 0.853 | 0.119 | $515 | 0.0 | +15.2 [+12.8, +17.6] |
| univariate AUC | 42.5 | 31.2 | 0.814 | 0.139 | $509 | 0.1 | +25.1 [+22.5, +27.7] |
| mRMR (quotient) | 31.7 | 21.0 | 0.763 | 0.161 | $509 | 0.2 | +35.8 [+32.8, +38.9] |
| mRMR (difference) | 28.1 | 17.8 | 0.742 | 0.169 | $516 | 0.1 | +39.5 [+36.2, +42.8] |
| known-parameter reference | 67.9 | 58.1 | 0.910 | 0.089 | $556 | 2.9 |  |
| ablation: one-step greedy | 66.6 | 56.9 | 0.905 | 0.092 | $530 | 3.0 |  |
| ablation: no shrinkage | 67.5 | 57.4 | 0.907 | 0.091 | $534 | 2.8 |  |

| sensitivity at 95% / 98% spec. | 4 assays | 8 assays | 12 assays | 16 assays |
| :--- | ---: | ---: | ---: | ---: |
| **CliniSchur** | 33.8 / 23.4 | 52.0 / 40.6 | 62.5 / 52.3 | 67.6 / 57.9 |
| stepwise LDA | 30.3 / 19.5 | 51.5 / 39.7 | 61.6 / 50.7 | 66.2 / 55.9 |
| L1 logistic | 20.5 / 11.7 | 35.6 / 24.2 | 50.7 / 38.6 | 58.0 / 46.8 |
| sparse LDA | 20.5 / 11.7 | 35.9 / 24.5 | 50.6 / 38.6 | 57.9 / 46.5 |
| D-optimal, unwhitened | 18.8 / 10.7 | 31.7 / 21.1 | 43.0 / 31.7 | 52.4 / 41.1 |
| univariate AUC | 16.5 / 8.9 | 25.1 / 15.6 | 33.8 / 23.0 | 42.5 / 31.2 |
| mRMR (quotient) | 18.1 / 10.2 | 23.8 / 14.1 | 27.1 / 17.1 | 31.7 / 21.0 |
| mRMR (difference) | 18.9 / 10.7 | 23.9 / 14.2 | 26.1 / 16.1 | 28.1 / 17.8 |
| known-parameter reference | 34.7 / 23.8 | 53.4 / 41.9 | 63.0 / 52.6 | 67.9 / 58.1 |

| equal budget | sens. at 95% spec. | at 98% spec. | AUC | spent | assays |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **CliniSchur budget** | 59.7 | 48.9 | 0.880 | $256 | 14.5 |
| stepwise LDA per dollar | 55.1 | 43.6 | 0.864 | $208 | 15.2 |
| univariate per dollar | 31.8 | 21.6 | 0.758 | $176 | 15.5 |
| L1 logistic, 8 assays | 35.6 | 24.2 | 0.786 | $258 | 8.0 |

| scenario, 16 assays | **CliniSchur** | stepwise LDA | L1 logistic | univariate AUC | mRMR (quotient) | known-parameter reference | CliniSchur minus stepwise LDA |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| as in the main table | 67.6 | 66.2 | 58.0 | 42.5 | 31.7 | 67.9 | +1.4 [+0.4, +2.3] |
| no shift at new sites | 73.0 | 71.8 | 68.2 | 50.6 | 39.3 | 73.0 | +1.2 [-0.0, +2.4] |
| batch variance cut to 10% | 68.2 | 69.6 | 66.0 | 56.4 | 42.9 | 69.7 | -1.4 [-2.7, -0.1] |
| no shared nuisance at all | 41.7 | 41.0 | 41.9 | 42.1 | 41.7 | 43.4 | +0.7 [-0.8, +2.2] |
| no heavily contaminated signal group | 48.1 | 47.3 | 43.6 | 39.3 | 36.1 | 50.1 | +0.8 [-1.1, +2.8] |
| nuisance shared by few assays | 62.3 | 71.0 | 61.2 | 40.1 | 21.6 | 71.0 | -8.7 [-11.8, -5.5] |
| inflammation imbalance in discovery | 66.3 | 64.8 | 53.9 | 31.4 | 19.6 | 66.7 | +1.5 [-0.6, +3.5] |
| 10% loading drift | 45.4 | 46.4 | 45.4 | 30.3 | 28.7 | 44.1 | -1.0 [-3.0, +1.1] |
| 30% loading drift | 27.2 | 30.1 | 31.0 | 21.9 | 25.5 | 25.9 | -2.9 [-5.3, -0.5] |
| 70% loading drift | 16.8 | 20.0 | 20.6 | 16.3 | 21.8 | 16.0 | -3.1 [-5.5, -0.7] |
| no calibration samples | 68.8 | 64.1 | 57.5 | 42.2 | 30.1 | 69.2 | +4.6 [+2.9, +6.3] |
| tiny study (90 + 90, no calibration) | 54.4 | 31.4 | 28.6 | 24.0 | 14.3 | 60.1 | +23.0 [+19.3, +26.6] |

| policy | mean cost | median min | 90th pct. min | correct % | missed % | false rule-in % | unresolved % | missed % at untuned 99%/95% | missed % at shifted site |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **CliniSchur adaptive** | $317 | 76 | 148 | 96.2 | 2.1 | 4.5 | 0.3 | 0.7 | 3.0 |
| fixed whitened order | $392 | 95 | 156 | 96.6 | 1.7 | 4.1 | 0.2 | 0.4 | 3.5 |
| unwhitened choice, whitened posterior | $389 | 92 | 187 | 96.6 | 1.7 | 3.8 | 0.4 | 0.5 | 2.8 |
| unwhitened greedy | $753 | 156 | 623 | 81.6 | 3.9 | 1.6 | 15.8 | 7.5 | 10.4 |
| fixed bundle, all at once | $1068 | 70 | 70 | 97.8 | 0.7 | 0.6 | 1.6 | 0.1 | 0.8 |
| cheapest first, in tiers | $1116 | 212 | 220 | 95.3 | 1.9 | 4.9 | 1.0 | 0.3 | 3.4 |
| cheapest first, one by one | $546 | 446 | 578 | 95.2 | 2.5 | 5.0 | 0.8 | 1.0 | 3.6 |
| all 30 assays at once | $1744 | 90 | 90 | 99.2 | 0.2 | 0.2 | 0.6 | 0.1 | 0.3 |
| CliniSchur, dollars only | $301 | 126 | 270 | 96.0 | 1.9 | 4.5 | 0.5 | 0.7 | 3.7 |
| CliniSchur, minutes only | $359 | 62 | 130 | 96.6 | 1.7 | 4.1 | 0.2 | 0.6 | 3.1 |
| known-parameter reference | $312 | 72 | 139 | 96.6 | 1.9 | 3.9 | 0.3 | 0.5 | 3.6 |

| score of (Y, E) | gain over Y, nats | I(X;E\|Y) | lost in the score | exact Bayes error |
| :--- | ---: | ---: | ---: | ---: |
| ignores the follow-up | 0.0000 | 0.2149 | 0.2149 | 739/2500 |
| best single call | 0.1460 | 0.2149 | 0.0689 | 5237/25000 |
| four-level risk | 0.1744 | 0.2149 | 0.0405 | 23831/100000 |
| preserves both inputs | 0.2149 | 0.2149 | 0.0000 | 5237/25000 |
| uses the disease label (flagged) | 0.1901 | 0.2149 | 0.0704 | 25663/125000 |

</details>

Apache-2.0. See [LICENSE](LICENSE).
