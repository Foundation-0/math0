# Head-to-Head BP+OSD Code-Capacity Thresholds and LLR Quantisation Cliffs on Weight-6 and Weight-8 qLDPC Codes

Algebraic parameters ($kd^2/n$) tell you the asymptotic slope of a quantum LDPC code's error floor, not whether a practical belief-propagation decoder actually survives its Tanner-graph cycles or its finite-precision arithmetic. This study benchmarks four high-figure-of-merit weight-6 and weight-8 girth-6 CSS codes against the published IBM Gross code `[[144,12,12]]` and its `[[288,12,18]]` sibling (Bravyi et al., *Nature* 627, 778–782, 2024; baseline `N0`), plus a matched-size, matched-girth, distance-6 null control, under an identical, zero-dependency ISO C11 normalised min-sum BP + OSD-0 / OSD-CS decoder (`alpha = 5/8`, `60` iterations, `lambda = 40`, no per-code tuning). Alongside `3,220,000` dual-channel Monte Carlo decoding shots, a `2,000,000`-shot paired precision audit isolates how floating-point and fixed-point log-likelihood-ratio (LLR) rounding perturbs the OSD Gaussian-elimination pivot order, and proves the exact Wilkinson-tube margin condition in Pure-`Init` Lean `4.36.0` (`24` theorems, `axioms ⊆ {propext}`, `leanchecker --fresh` exit `0`).

> **Scope and honesty notice (`N0`/`N1`):** All Monte Carlo curves here measure **code-capacity** noise (independent $X$/$Z$ bit/phase-flip noise and three-axis depolarising noise with ideal syndrome extraction), **not** circuit-level depolarising noise with CNOT hook errors, idle decoherence, or noisy syndrome measurements. The IBM Gross `[[144,12,12]]` and Bravyi `[[288,12,18]]` codes and the normalised min-sum BP + OSD-0 / OSD-CS decoder framework (Panteleev & Kalachev 2021; Roffe et al. 2020) are prior published baselines (`N0`). What is new here (`N1`) is the unified exact-integer C11/Python parity benchmark across the weight-6/8 girth-6 abelian and non-abelian codes, the empirical quantification of the weight-8 high-noise BP crossover, the paired 5-arithmetic separation of end-to-end vs pure OSD-input quantisation cliffs, and the machine-checked Pure-`Init` Lean `4.36.0` certificates for CSS syndrome invariance, min-sum scaling, and Wilkinson-tube OSD pivot preservation.

---

## 1. Exact Code Suite and Algebraic Invariants

Every parity-check matrix $(H_X, H_Z)$ is reconstructed directly from exact group-algebra generators in both the C11 decoder (`qldpc_bposd_engine.c`) and an independent zero-shared-code Python $\mathbb{F}_2$ verifier (`verify_bposd_oracle.py`), checking $H_X H_Z^\top = 0 \pmod 2$, constant row and column weights, exact $\mathbb{F}_2$ rank, logical dimension $k = n - \operatorname{rank}(H_X) - \operatorname{rank}(H_Z)$, and exact Tanner girth $g = 6$.

| Code | Role | Group Algebra | $[[n, k, d]]$ | $w$ | $g$ | Exact $kd^2/n$ |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: |
| `IBM_GROSS_144_12_12` | Published baseline (`N0`) | $\mathbb{Z}_{12} \times \mathbb{Z}_6$ | `[[144, 12, 12]]` | 6 | 6 | $12$ |
| `BRAVYI_288_12_18` | Same-$n$ baseline (`N0`) | $\mathbb{Z}_{12} \times \mathbb{Z}_{12}$ | `[[288, 12, 18]]` | 6 | 6 | $27/2 = 13.5$ |
| `BB_Z36xZ4_288_12_18` | Weight-6 abelian champion | $\mathbb{Z}_{36} \times \mathbb{Z}_4$ | `[[288, 12, 18]]` | 6 | 6 | $27/2 = 13.5$ |
| `NA_Z42rt25Z3_252_10_18` | Weight-6 non-abelian champion | $\mathbb{Z}_{42} \rtimes_{25} \mathbb{Z}_3$ | `[[252, 10, 18]]` | 6 | 6 | $90/7 \approx 12.857$ |
| `NA_Z15rt4Z6_180_12_15_w8` | Weight-8 non-abelian champion | $\mathbb{Z}_{15} \rtimes_4 \mathbb{Z}_6$ | `[[180, 12, 15]]` | 8 | 6 | $15$ |
| `BB_192_18_14_w8` | Weight-8 abelian champion | $\mathbb{Z}_{16} \times \mathbb{Z}_6$ | `[[192, 18, 14]]` | 8 | 6 | $147/8 = 18.375$ |
| `NULL_BB_144_12_6` | Matched null control | $\mathbb{Z}_{12} \times \mathbb{Z}_6$ | `[[144, 12, 6]]` | 6 | 6 | $3$ |

The matched null control `NULL_BB_144_12_6` shares the exact group, block length, logical dimension, check weight, and Tanner girth of `IBM_GROSS_144_12_12` but has exact certified distance $d_X = d_Z = 6$, verifying that the decoder cleanly separates distance differences at fixed $(n, k, w, g)$.

---

## 2. Head-to-Head Code-Capacity Decoding Results (`3,220,000` Shots)

All seven codes were evaluated at `20,000` dual-channel shots per noise point across `14` independent $X$/$Z$ noise rates ($p \in \{0.005, 0.01, 0.015, 0.02, 0.03, \dots, 0.12\}$, `1,960,000` shots) and `9` depolarising noise rates ($p \in \{0.005, 0.01, 0.015, 0.02, 0.03, 0.04, 0.05, 0.06, 0.07\}$, `1,260,000` shots). Per-logical-qubit error rates are computed from exact frame rates via $p_L^{(1)}(p) = 1 - (1 - p_L(p))^{1/k}$, with exact Clopper–Pearson and Wilson 95% confidence intervals and exact two-sided Fisher tests adjusted across all `144` head-to-head comparisons by exact rational Holm–Bonferroni step-down.

### 2.1 Independent $X$/$Z$ Frame Logical Error Rate $p_L(p)$ and Per-Logical-Qubit Rate $p_L^{(1)}(p)$ (BP + OSD-CS)

| $p$ | `NULL_144` (`d=6`) | `IBM_GROSS` (`d=12`) | `BRAVYI_288` (`d=18`) | `BB_Z36xZ4` (`d=18`) | `NA_Z42rt25Z3` (`d=18`) | `NA_180_w8` (`d=15`) | `BB_192_w8` (`d=14`) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `0.005` | `0.00005` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` |
| `0.010` | `0.00090` / `0.00008` | `0.00005` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` |
| `0.015` | `0.00245` / `0.00020` | `0.00010` / `0.00001` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` |
| `0.020` | `0.00610` / `0.00051` | `0.00065` / `0.00005` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00015` / `0.00001` | `0.00005` / `0.00000` |
| `0.030` | `0.02650` / `0.00224` | `0.00380` / `0.00032` | `0.00000` / `0.00000` | `0.00000` / `0.00000` | `0.00005` / `0.00001` | `0.00175` / `0.00015` | `0.00155` / `0.00009` |
| `0.040` | `0.07260` / `0.00626` | `0.01685` / `0.00142` | `0.00040` / `0.00003` | `0.00040` / `0.00003` | `0.00050` / `0.00005` | `0.01390` / `0.00117` | `0.01355` / `0.00076` |
| `0.050` | `0.16530` / `0.01494` | `0.05690` / `0.00487` | `0.00560` / `0.00047` | `0.00575` / `0.00048` | `0.00770` / `0.00077` | `0.06330` / `0.00543` | `0.06490` / `0.00372` |
| `0.060` | `0.29200` / `0.02837` | `0.14570` / `0.01304` | `0.03420` / `0.00290` | `0.03610` / `0.00306` | `0.03785` / `0.00385` | `0.18160` / `0.01656` | `0.20095` / `0.01239` |
| `0.070` | `0.44960` / `0.04854` | `0.29420` / `0.02862` | `0.13150` / `0.01168` | `0.14155` / `0.01264` | `0.12755` / `0.01355` | `0.37180` / `0.03800` | `0.42440` / `0.03022` |
| `0.080` | `0.61900` / `0.07726` | `0.48015` / `0.05306` | `0.32930` / `0.03274` | `0.34375` / `0.03449` | `0.31375` / `0.03695` | `0.59795` / `0.07312` | `0.64945` / `0.05657` |
| `0.090` | `0.76765` / `0.11452` | `0.65805` / `0.08554` | `0.58410` / `0.07050` | `0.59970` / `0.07346` | `0.54455` / `0.07563` | `0.78885` / `0.12155` | `0.82590` / `0.09255` |
| `0.100` | `0.86920` / `0.15592` | `0.80335` / `0.12674` | `0.80340` / `0.12676` | `0.79995` / `0.12550` | `0.75405` / `0.13087` | `0.90415` / `0.17751` | `0.93180` / `0.13859` |
| `0.110` | `0.93710` / `0.20588` | `0.90280` / `0.17655` | `0.92580` / `0.19487` | `0.93085` / `0.19958` | `0.90015` / `0.20579` | `0.96400` / `0.24196` | `0.97815` / `0.19137` |
| `0.120` | `0.97100` / `0.25550` | `0.95755` / `0.23148` | `0.98015` / `0.27865` | `0.98015` / `0.27865` | `0.96575` / `0.28638` | `0.98985` / `0.31786` | `0.99340` / `0.24340` |

### 2.2 Head-to-Head Significance vs `IBM_GROSS_144_12_12` (Independent $X$/$Z$, OSD-CS, `20,000` shots/point)

| Champion vs `IBM_GROSS` | $p = 0.03$ | $p = 0.04$ | $p = 0.05$ | $p = 0.06$ | $p = 0.07$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `BB_Z36xZ4_288_12_18` | `0` vs `76` (Holm $1.31\times 10^{-21}$) | `8` vs `337` (**42.1×**, Holm $2.96\times 10^{-87}$) | `115` vs `1138` (**9.90×**, Holm $6.85\times 10^{-216}$) | `722` vs `2914` (**4.04×**, $\log_{10} p_H = -335.41$) | `2831` vs `5884` (**2.08×**, Holm $4.32\times 10^{-302}$) |
| `NA_Z42rt25Z3_252_10_18` | `1` vs `76` (**76.0×**, Holm $4.82\times 10^{-20}$) | `10` vs `337` (**33.7×**, Holm $9.86\times 10^{-85}$) | `154` vs `1138` (**7.39×**, Holm $3.90\times 10^{-189}$) | `757` vs `2914` (**3.85×**, Holm $1.63\times 10^{-321}$) | `2551` vs `5884` (**2.31×**, $\log_{10} p_H = -369.82$) |
| `BRAVYI_288_12_18` (`N0`) | `0` vs `76` (Holm $1.31\times 10^{-21}$) | `8` vs `337` (**42.1×**, Holm $2.96\times 10^{-87}$) | `112` vs `1138` (**10.16×**, Holm $3.88\times 10^{-218}$) | `684` vs `2914` (**4.26×**, $\log_{10} p_H = -351.97$) | `2630` vs `5884` (**2.24×**, $\log_{10} p_H = -349.53$) |
| `NA_Z15rt4Z6_180_12_15_w8` | `35` vs `76` (**2.17× better**, Holm $3.54\times 10^{-3}$) | `278` vs `337` (`1.21×` better, Holm `0.239`) | `1266` vs `1138` (`0.90×` worse, Holm `0.128`) | `3632` vs `2914` (**0.80× worse**, Holm $1.56\times 10^{-20}$) | `7436` vs `5884` (**0.79× worse**, Holm $4.79\times 10^{-59}$) |
| `BB_192_18_14_w8` | `31` vs `76` (**2.45× better**, Holm $4.69\times 10^{-4}$) | `271` vs `337` (`1.24×` better, Holm `0.128`) | `1298` vs `1138` (**0.88× worse**, Holm $2.12\times 10^{-2}$) | `4019` vs `2914` (**0.73× worse**, Holm $1.73\times 10^{-46}$) | `8488` vs `5884` (**0.69× worse**, Holm $1.14\times 10^{-160}$) |

Under **depolarising code-capacity noise** ($p_X = p_Y = p_Z = p/3$, so each CSS sector sees marginal flip rate $2p/3$), the same hierarchy holds with even sharper separation at $p \in [0.04, 0.07]$: at $p = 0.06$, `BB_Z36xZ4_288_12_18` drops frame errors from `284/20000` (`IBM_GROSS`) to `7/20000` (**40.6×**, Holm $5.26 \times 10^{-73}$), and `NA_Z42rt25Z3_252_10_18` drops them to `14/20000` (**20.3×**, Holm $4.85 \times 10^{-65}$), while at $p = 0.05$ both log `1/20000` vs `96/20000` (**96×**, Holm $6.19 \times 10^{-26}$).

### 2.3 Pseudo-Thresholds, BP Convergence, Latency, and the Weight-8 Crossover

| Code | Pseudo-thresh. $p_L^{(1,X)} = p$ (OSD-0 / OSD-CS) | Frame $p_L^{(1)} = p$ (OSD-CS) | BP conv. at $p=0.04$ / $0.06$ | Latency at $p=0.04$ / $0.06$ |
| :--- | :---: | :---: | :---: | :---: |
| `NULL_BB_144_12_6` | `0.1016` / `0.1107` | `0.0810` | `91.36%` / `70.97%` | `107 µs` / `227 µs` |
| `IBM_GROSS_144_12_12` | `0.1077` / `0.1188` | `0.0914` | `93.76%` / `74.95%` | `69 µs` / `209 µs` |
| `BRAVYI_288_12_18` (`N0`) | `0.0993` / `0.1119` | `0.0942` | `92.31%` / `72.41%` | `191 µs` / `554 µs` |
| `BB_Z36xZ4_288_12_18` | `0.0995` / `0.1115` | `0.0939` | `91.76%` / `70.65%` | `195 µs` / `564 µs` |
| `NA_Z42rt25Z3_252_10_18` | `0.0970` / `0.1102` | `0.0932` | `92.51%` / `72.97%` | `159 µs` / `444 µs` |
| `NA_Z15rt4Z6_180_12_15_w8` | `0.0873` / `0.1028` | `0.0818` | `96.47%` / `73.24%` | `101 µs` / `345 µs` |
| `BB_192_18_14_w8` | `0.1007` / `0.1142` | `0.0890` | `97.19%` / `75.50%` | `108 µs` / `357 µs` |

Two structural conclusions come straight out of the data:
1. **Weight-6 non-abelian compactness:** `NA_Z42rt25Z3_252_10_18` uses `36` fewer physical qubits than `BB_Z36xZ4_288_12_18` (`252` vs `288`), runs `~20%` faster per shot (`444 µs` vs `564 µs` at $p=0.06$), and achieves statistically indistinguishable—and at $p=0.07$ slightly lower—frame error rates (`0.12755` vs `0.14155`), beating `IBM_GROSS` by `2.3×–76×` across the entire primary sweep.
2. **Honest weight-8 BP waterfall crossover:** Even though `NA_Z15rt4Z6_180_12_15_w8` ($kd^2/n = 15$) and `BB_192_18_14_w8` ($kd^2/n = 18.375$) hold higher algebraic figures of merit than every weight-6 code in the suite—and genuinely beat `IBM_GROSS` at low noise ($p \le 0.04$, with higher BP convergence `96.5%–100.0%`)—raising check degree from $d_c = 6$ to $d_c = 8$ lowers the BP waterfall threshold. Above $p \approx 0.045$ (`indep_xz`), both weight-8 codes cross above `IBM_GROSS` in frame logical error rate, confirming that algebraic $kd^2/n$ predicts the deep error floor rather than the high-noise BP waterfall.

---

## 3. LLR Quantisation and the OSD Wilkinson-Tube Cliff (`2,000,000` Paired Shots)

In BP+OSD decoding, posterior LLR values $\Lambda_1, \dots, \Lambda_n$ enter Gaussian elimination solely through their sort permutation $\pi$. Whenever two columns satisfy $|\Lambda_i - \Lambda_j| \le 2\varepsilon$, bounded rounding noise $|\tilde{\Lambda}_k - \Lambda_k| \le \varepsilon$ can invert their relative order, potentially switching which columns enter the rank-$r$ OSD pivot basis $S$. To measure whether this combinatorial cliff actually degrades logical error rates—and to separate BP-iteration rounding from pure OSD-ordering distortion—we ran `20,000` paired shots per cell across `5` codes (`IBM_GROSS`, `BB_Z36xZ4`, `NA_Z42rt25Z3`, `NA_Z15rt4Z6`, `BB_192_w8`), `4` noise points ($p \in \{0.02, 0.04, 0.05, 0.06\}$), and `5` arithmetics (`FP32`, `FP16`, `Q8` `s4.3`, `Q6` `s3.2`, `Q4` `s3.0`) against an exact scaled `int64` reference (`1/65536` quantum, exact round-half-to-even).

Aggregate results across all `20` code $\times$ noise cells (`400,000` paired shots and `46,081` OSD calls per arithmetic):

| Arithmetic | E2E Pivot-Set Flips | Pure-OSD Pivot Flips | E2E OSD-0 Errors (`ref → alt`, `n01/n10`, Holm-sig worse) | E2E OSD-CS Errors (`ref → alt`) | Pure-OSD OSD-0 (`n01/n10`, Holm-sig worse) | Wilkinson-Safe Comparisons | Guarded OSD Flips / Discord |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `fp32` | `7.8%` | `0.0%` | `18,986 → 18,978` (`11 / 19`, `0/20`) | `8,706 → 8,709` | `0 / 0` (`0/20`) | `100.0%` | `0` / `0` |
| `fp16` | `52.4%` | `10.8%` | `18,986 → 18,950` (`401 / 437`, `0/20`) | `8,706 → 8,718` | `7 / 7` (`0/20`) | `99.7%` | `0` / `0` |
| `q8_s4_3` | `97.4%` | `86.3%` | `18,986 → 18,868` (`1,402 / 1,520`, `0/20`) | `8,706 → 8,838` | `280 / 315` (`0/20`) | `87.5%` | `0` / `0` |
| `q6_s3_2` | `96.6%` | `98.4%` | `18,986 → 19,091` (`2,120 / 2,015`, `2/20`) | `8,706 → 9,120` | `745 / 514` (`3/20`) | `41.9%` | `0` / `0` |
| `q4_s3_0` | `98.5%` | `100.0%` | `18,986 → 22,221` (`5,962 / 2,727`, **`13/20`**) | `8,706 → 10,437` | `2,318 / 1,377` (**`11/20`**) | `19.3%` | `0` / `0` |

The experiment reveals a **sharp, regime-separated phase transition** rather than a uniform degradation:

1. **`FP32` and `FP16` — null net LER cliff despite high pivot turnover:** `FP32` causes zero pure-OSD pivot flips (`0/46,081`) and `0/20` Holm-significant cells. `FP16` induces `52.4%` end-to-end pivot-set flips (reaching `94.5%–97.3%` on weight-8 codes due to 10-bit significand rounding inside 8-way check sums), yet its discordant outcomes are symmetric (`401` worse vs `437` better in OSD-0; `7` vs `7` in pure OSD-0), leaving net logical error rate statistically indistinguishable from exact `int64` (`0/20` Holm-significant cells).
2. **`Q8` (`s4.3`) — pivot saturation without OSD-0 loss, mild OSD-CS drift:** `Q8` flips `97.4%` of end-to-end and `86.3%` of pure-OSD pivot sets, yet OSD-0 remains flat (`0/20` Holm-significant), while OSD-CS begins to drift (`8,706 → 8,838`, pure OSD-CS `319` worse vs `246` better) because OSD-CS searches over the exact ranking of the `40` low-reliability columns just outside the pivot basis.
3. **`Q6` (`s3.2`) — cliff onset on low-noise `d=18` champions:** Safe comparisons collapse from `87.5%` to `41.9%` (and to `1.1%–9.5%` on the `d=18` champions at $p=0.02\text{--}0.04$). On `BB_Z36xZ4_288_12_18` at $p=0.02$, OSD-0 errors jump from `0 → 20` (paired McNemar Holm $p = 1.68 \times 10^{-4}$); on `NA_Z42rt25Z3_252_10_18` at $p=0.02$, they jump from `1 → 20` (Holm $p = 1.80 \times 10^{-3}$; pure OSD-0 `21/1`, Holm $p = 9.98 \times 10^{-4}$), and at $p=0.04$ pure OSD-0 hits `33/4` (Holm $p = 1.01 \times 10^{-4}$).
4. **`Q4` (`s3.0`) — severe combinatorial cliff:** Aggregate OSD-0 errors rise `+17.0%` (`18,986 → 22,221`, `13/20` Holm-significant worse cells) and OSD-CS rises `+19.9%` (`8,706 → 10,437`). Isolating pure OSD-input quantisation alone (identical exact BP posteriors!) still triggers `11/20` Holm-significant degradations (`2,318` worse vs `1,377` better in OSD-0; e.g., `BB_Z36xZ4` at $p=0.04$: `82` worse vs `13` better, Holm $p = 2.06 \times 10^{-11}$; `NA_Z42rt25Z3` at $p=0.04$: `106` worse vs `13` better, Holm $p = 2.67 \times 10^{-17}$; `NA_Z15rt4Z6` at $p=0.06$ e2e OSD-0 `3,718 → 4,356`, Holm $p = 5.82 \times 10^{-72}$).
5. **Honest low-noise trapping-set exception on `IBM_GROSS_144_12_12`:** At $p=0.02$ and $p=0.04$, end-to-end `Q4` clipping *lowers* `IBM_GROSS` OSD-0 errors (`75 → 13`, Holm $p = 9.41 \times 10^{-11}$; `569 → 481`, Holm $p = 1.96 \times 10^{-4}$), whereas **pure OSD-input `Q4` yields zero improvement** (`43/22` and `75/72`, Holm $p = 1.0$) and high-noise $p=0.06$ degrades (`2,638 → 2,764`, Holm $p = 6.79 \times 10^{-3}$). Saturating BP messages at `[-8, +7]` acts as accidental message-clipping damping on small `n=144` girth-6 trapping sets; quantising the OSD reliability vector itself never helps and actively damages larger `d=18` codes.
6. **Wilkinson-tube margin-guarded OSD:** Comparing quantized LLRs whenever $|\tilde{\Lambda}_i - \tilde{\Lambda}_j| > 2\varepsilon$ and falling back to the exact `int64` LLR only inside the closed $2\varepsilon$ tube produces **0 outside-tube inversions**, **0 pivot-set flips**, and **0 logical discordances** across all `2,000,000` paired shots (`230,405` OSD calls), while resolving `100.0%` (`FP32`), `99.7%` (`FP16`), `87.5%` (`Q8`), `41.9%` (`Q6`), and `19.3%` (`Q4`) of pairwise comparisons in the low-precision register.

---

## 4. Formal Verification in Pure-`Init` Lean `4.36.0`

The directory `lean/` contains `40` public theorem declarations built strictly on Pure-`Init` Lean `4.36.0` (zero Mathlib, zero `sorry`, zero `axiom`, zero `Classical.choice`, zero `Quot.sound`, zero `Lean.ofReduceBool`/`trustCompiler`). `VerifyAxioms.lean` audits the `24` headline theorems (every one has `axioms ⊆ {propext}`, with `8` completely axiom-free `[]` and `16` depending only on `[propext]`); the counts describe that audited set, not the other `16` helper theorems. The build is verified by `leanchecker --fresh QldpcBposdCert`:

- **`QldpcBposdCert/CssSyndromeSoundness.lean` (6 exported theorems):** GF(2) inner-product and syndrome linearity (`dotBool_xor_right`, `syndrome_xor_linear`), stabiliser-coset syndrome invariance ($H_X (e \oplus c) = H_X e$ for $c \in \operatorname{im}(H_Z^\top)$ under CSS orthogonality), residual kernel membership for any syndrome-matching decoder correction, logical-parity invariance across stabiliser cosets, and exact integer $kd^2/n$ inequalities for all five non-baseline codes vs `IBM_GROSS_144_12_12`.
- **`QldpcBposdCert/MinSumAlgebra.lean` (11 exported theorems):** Check-node sign monoid associativity, commutativity, involution, and extrinsic edge-sign cancellation (`signProd_extrinsic_cancel`); sign–magnitude round-trip identity; non-negativity and exact lower bound of `listMinMag`; and exact zero-preservation, contractivity ($\mathrm{scale}_{5/8}(m) \le m$), and monotonicity of the exact `alpha = 5/8` round-half-to-even fixed-point operator used in the C11 engine.
- **`QldpcBposdCert/OsdWilkinsonTube.lean` (7 exported theorems):** Forward Wilkinson-tube priority preservation (`|Λ_i - Λ_j| > 2ε ⇒` no inversion under `|δ_k| ≤ ε`), runtime guard soundness (`Λ̃_j - Λ̃_i > 2ε ⇒ Λ_i < Λ_j`), exact boundary sharpness witnesses (tie at `2ε`, strict inversion at `2ε - 1`), global comparator invariance when all pairs are tube-separated, and unconditional extensional equality of the two-tier Wilkinson-tube guarded OSD comparator with the exact canonical integer comparator (`wilkinson_guarded_comparator_exact`).

---

## 5. Offline Reproduction and Verification

```bash
cd studies/qldpc_bposd_threshold_llr_cliff

# 1. Compile ISO C11 release (-O2) and ASan/UBSan decoders and replay all 35 deterministic vectors
cc -std=c11 -O2 -Wall -Wextra -Werror -pedantic qldpc_bposd_engine.c -lm -o qldpc_bposd_rel
cc -std=c11 -O2 -g -Wall -Wextra -Werror -pedantic -fsanitize=address,undefined -fno-omit-frame-pointer \
  qldpc_bposd_engine.c -lm -o qldpc_bposd_san
./qldpc_bposd_rel --mode vectors > "${TMPDIR:-/tmp}/vec_rel.json" && diff -u deterministic_vectors.json "${TMPDIR:-/tmp}/vec_rel.json"
./qldpc_bposd_san --mode vectors > "${TMPDIR:-/tmp}/vec_san.json" && diff -u deterministic_vectors.json "${TMPDIR:-/tmp}/vec_san.json"

# 2. Run 0-shared-code Python oracle verifier + 24 adversarial mutants across all 3 strict R4 modes
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_bposd_oracle.py --vectors deterministic_vectors.json --cert bposd_threshold_certificate.json
  python3 $flags test_bposd_mutations.py .
done

# 3. Regenerate the Monte Carlo and LLR-audit CSVs, then the certificate
#    (the engine's master seed 0x20261214CAFEBABE is compiled in)
./qldpc_bposd_rel --mode mc --shots 20000 --extended > mc_indep.csv
./qldpc_bposd_rel --mode mc --shots 20000 --channel depol > mc_depol.csv
# Five codes take part in the LLR audit: --code 1,3,4,5,6
{ ./qldpc_bposd_rel --mode llr_audit --shots 20000 --code 1
  for c in 3 4 5 6; do ./qldpc_bposd_rel --mode llr_audit --shots 20000 --code "$c" | tail -n +2; done
} > llr_audit.csv
python3 analyze_and_certify.py mc_indep.csv mc_depol.csv llr_audit.csv bposd_threshold_certificate.json

# 4. Verify SHA256SUMS integrity
sha256sum -c SHA256SUMS

# 4. Build Pure-Init Lean 4.36.0 proofs, audit axioms <= {propext}, and run fresh kernel check
cd lean && lake build && lake env lean VerifyAxioms.lean
LEAN_PATH=".lake/build/lib/lean" leanchecker --fresh QldpcBposdCert
```

---

## 6. File Manifest

- `qldpc_bposd_engine.c` — Self-contained ISO C11 normalised min-sum BP + OSD-0 + OSD-CS decoder, 7-code exact generator builder, deterministic vector exporter, dual-channel Monte Carlo engine, and 5-arithmetic paired LLR Wilkinson-tube auditor.
- `verify_bposd_oracle.py` — Zero-shared-code pure-Python exact $\mathbb{F}_2$ CSS + exact-`int` BP+OSD oracle, exact rational unimodal Fisher–Holm & McNemar verifier, and certificate checker (zero bare `assert`s).
- `analyze_and_certify.py` — Deterministic pure-Python statistical certifier producing `bposd_threshold_certificate.json` from raw C11 CSVs.
- `test_bposd_mutations.py` — 24-mutant adversarial test suite verifying every CSS, BP, OSD, statistical, and Wilkinson-tube check rejects corrupted inputs.
- `deterministic_vectors.json` — 35 bit-exact deterministic test vectors (`14` BP-converged + `21` OSD-fallback) spanning all 7 codes.
- `bposd_threshold_certificate.json` — Complete machine-verifiable statistical certificate (`3,220,000` MC shots, `144` Fisher–Holm comparisons, `2,000,000` paired LLR audit shots).
- `lean/` — Pure-`Init` Lean `4.36.0` formalisation (`24` theorems, `axioms ⊆ {propext}`, `leanchecker --fresh` clean).
- `SHA256SUMS` — Cryptographic manifest covering all committed study source, certificate, and Lean files.
