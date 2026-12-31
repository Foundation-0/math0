# Observer-in-medium deconvolution and flock consensus: which signal corrections and consensus laws survive inference?

**29 December 2026 · CPU study · 1 of 4 preregistered gates passed**

The clearest win was **inertia on large periodic grids**. At 4,096 vertices it reduced settling from 238 rounds to 80 and median time from 6.47 ms to 2.83 ms. On the degree-six random graph both methods settled in 24 rounds. Diffusion was faster there. When all values are locally accessible, a direct mean took just 5.405 μs.

**Keep the complex linear adapter as the inference baseline.** The phase-constrained observer recovered 5.40 dB against raw INT8 propagation on average. Yet an equally sized blind complex adapter achieved higher final SNR and lower KL on every one of the 60 paired trials. At INT4 the observer improved pooled reconstruction SNR while degrading mean angular fidelity. These results rule out the proposed across-the-board advantage in this protocol.

**The proposed diffusion citation fails the operator audit.** [Shin and Park, arXiv:2411.14449v2](https://arxiv.org/html/2411.14449v2) studies classifier parameter updates. It supplies no diffusion channel. Two explicit Gaussian couplings below explain why the missing data matter.

[Reproduction guide](STAGING.md) · [Exact audit](R4.txt) · [Theorem A](THEOREM_A.md) · [Theorem B](THEOREM_B.md) · [Theorem C](THEOREM_C.md)

## 1. Fixed decisions

The brief specified the gate names, dimensions and tolerance. I selected the numerical gate definitions, synthetic channel strengths, calibration budget, graph schedule and aggregation rules. All were written into [PREREGISTRATION.json](PREREGISTRATION.json) and [sealed locally](PREREGISTRATION.json.sha256) before spectrum extraction or trials. The public release scrub renamed the study and gate labels, so the plan was re-sealed; SHA-256 is now `5ef28b859d1ba04667acef810cd59871b23cbcd31cec6207e81519dee0a489b0`. The [seal log](evidence/seal.txt) records both the original seal at 20:02:12 UTC and the release re-seal. Graph and stream runs began at [20:04:37](evidence/graph_run.txt) and [20:05:26](evidence/stream_run.txt) UTC. The local timestamp is self-recorded. No external timestamp authority is claimed.

Verbatim [checker](verify_observer_flock_exact.py) decisions and sealed criteria follow. Counts refer to complete qualifying cells or sizes. A single failing comparison kills a conjunctive gate.

```text
Gate 1 KILL 6/12 | PASS iff in all 12 cells the observer beats both raw and RMS by >=0.5 dB SNR, strictly improves cosine and phase, and uses <=1% extra dense-dot FLOPs with zero extra dense matmuls.
Gate 2 KILL 0/12 | PASS iff in all 12 cells the observer beats each of blind_pair, blind_diag and shuffle by >=0.1 dB SNR and >=2% lower KL, with strictly higher top-1 agreement.
Gate 3 PASS 2/2 | PASS iff on each grid at N=1024 and 4096 critical uses at most half the diffusion settling rounds and strictly fewer FLOPs, and all graph methods settle across the sweep.
Gate 4 KILL 0/4 | PASS iff at every size the random regular gap is >=1 and critical on that graph has strictly lower median latency than diffusion there, both damping controls there and dense uniform attention diffusion.
```

* **Gate 1 KILL.** All six INT8 cells passed. Every INT4 cell failed the phase comparison. Even the closest miss, Gaussian width 256, was down 0.00013 in phase cosine. Four INT4 cells also missed the SNR threshold.
* **Gate 2 KILL.** The blind pair comparator alone defeats the conjunction in every cell. The observer beat shuffle in all 60 trials for all five metrics. Correct assignment carries information, but the prescribed phase is too restrictive.
* **Gate 3 PASS.** All 48 graph runs settled. Large-grid critical-to-diffusive round ratios were 80/249 and 80/238. FLOP reductions were factors of 2.46 and 2.35.
* **Gate 4 KILL.** Every random graph cleared the numerical gap requirement. Critical lost to same-graph diffusion on median time at every size. It beat both damping controls at every size and materialized uniform attention only at 4,096.

## 2. Exact transfer audit

### A · A calibrated projection can reduce MSE

**Stage A** is recovery from distorted measurements. **Stage B** is linear least-squares estimation given a specified joint law. For the fixed cascade let
$$
 H=B_L\cdots B_1,\quad B_i=I+A_i,\quad
 Y=HX+\sum_i B_L\cdots B_{i+1}\eta_i.
$$
With target covariance $P$, observation covariance $S\succ0$, cross-covariance $C$, and positive raw risk, the [Wiener–Schur proof](THEOREM_A.md) gives
$$
 W=CS^{-1},\qquad
 \frac{R_W}{R_I}=1-\frac{\|(I-W)S^{1/2}\|_F^2}
 {\operatorname{tr}(P+S-C-C^\top)} .
$$
Improvement is strict iff $C\ne S$. A new measurement improves a previous optimal linear estimate iff its innovation still has nonzero cross-covariance with the target on support. A downstream layer with fresh independent noise supplies no new information about the original input once its entire predecessor is known. The independent three-layer rational example gives $1064/1065$, illustrating the gap between strict and practically substantial improvement.

**The SNR wall depends on the receiver.** For $Y=hX+e$, $0<h<1$, input variance $p>0$ and uncorrelated noise variance $q$, the inverse amplifies noise power by $h^{-2}$. It loses to passive in total risk precisely above $q=h^2p(1-h)/(1+h)$. Correct Wiener gain exceeds one below $q=h(1-h)p$ and ties passive at equality. It never has higher MSE than passive under its own moments. Any nonzero scalar gain preserves intrinsic signal-to-additive-noise power ratio. Reported dB values below measure reconstruction against the clean state. Unknown covariance, clipped values, unobserved cache components and nonlinear normalization limit what can be recovered.

### B · A graph gap controls damping

**Stage A** takes its motivation from [topological flock neighborhoods](https://pubmed.ncbi.nlm.nih.gov/18227508/) and [Cavagna, Giardina and collaborators](https://arxiv.org/abs/1403.1202v2). **Stage B** freezes a symmetric graph and linearizes the angular dynamics. Define $m=\lambda_2, M=\lambda_{\max}, s=\sqrt{m/M}$. Each mode has roots
$$
 r_\pm=(-\gamma\pm\sqrt{\gamma^2-4J\lambda})/2.
$$
Continuous $\gamma^*=2\sqrt{Jm}$ maximizes the slowest exponential decay rate. Higher modes can still ring. All disagreement modes have real roots only at $\gamma\ge2\sqrt{JM}$. On equal-sided $p$-tori the slow-mode threshold is $N_c=[\pi/\arcsin(\gamma/(4\sqrt J))]^p$ when the crossing exists. Two degree-six graphs on 16 vertices already give opposite regimes at $J=1,\gamma=2$, with gaps 4 and at most 1/2. A universal $N^*(k,\gamma)$ is impossible.

For the centered step used here, the disagreement radii at continuous critical damping and optimized diffusion are $1/(1+s)$ and $(1-s^2)/(1+s^2)$. Their contraction gaps scale as $s$ and $s^2$. The first radius is smaller exactly for $m/M<3-2\sqrt2$. This is an asymptotic radius criterion. For example the 64-node grid is just below the threshold, yet takes two more rounds with inertia at the specified tolerance. The [complete proof](THEOREM_B.md) covers finite-time transients, stability, cycle and torus spectra, explicit degree-six and degree-seven Ramanujan Cayley witnesses, and the [two-lift family construction](https://annals.math.princeton.edu/2015/182-1/p07). The random benchmark graphs are separate numerical instances.

The centered recurrence is exactly [Polyak heavy ball](https://www.sciencedirect.com/science/article/pii/0041555364901375) with a particular tuning. Nesterov lookahead has a mode-dependent determinant. Thus it can share an accelerated order without being conjugate mode by mode to a single scalar-friction spin law. The discrete critical condition differs from the continuous one. The quadratic speedup concerns the small **spectral** ratio, with no universal quadratic improvement on an expander.

### C · Parameter updates do not identify a denoiser

A prior internal study on diffusion convergence already treated the Gaussian resolvent and Schur updates. After checking that work, we inspected [v2 §3](https://arxiv.org/html/2411.14449v2#S3.E1) and [§4.2](https://arxiv.org/html/2411.14449v2#S4.E4). Their update acts on parameters. Even adding the full separate laws of clean and observed scalars does not identify their coupling. For independent standard normal $X,Z$, both $Y=(3X+4Z)/5$ and $Y=(4X+3Z)/5$ are standard normal. They require different gains, $3/5$ and $4/5$. A common gain incurs worst-case excess risk at least $1/100$, attained at $7/10$.

[Theorem C](THEOREM_C.md) also supplies the narrower Gaussian conditional-mean reduction under a separately stipulated channel. Its deterministic mean misses the posterior variance needed to transport the entire marginal. No alternate identifier was inferred.

## 3. Benchmark 1 · Paired 32-layer propagation

For each of five seeds, two weight families and three widths, both precisions shared tokens, drift, gains, readout and clean trajectory. Every layer used one dense branch. With RMS stabilization $10^{-5}$ and $Q_b$ symmetric nearest rounding at $2^{b-1}-1$ positive levels,
$$
 x'=\mathrm{RMS}(x+0.12Wx),\qquad
 y'=Q_b\big(GR\,\mathrm{RMS}(y+0.12Q_b(W)y)\big).
$$
Weights use a per-row maximum and activations a per-token maximum. Signed integer codes are stored in INT8 and dequantized into binary64 arithmetic, including for the INT4 code range. This measures low-bit errors without claiming packed-kernel speed. Fixed pair gains are uniform in [0.98, 1.02] with signed phase increments of magnitudes [0.012, 0.028] radians.

**Weight provenance.** The second family uses all 32 [SmolLM2-360M output projection spectra](https://huggingface.co/HuggingFaceTB/SmolLM2-360M/tree/f8027fd0eaeea54caa13c31d31b9fdc459c38b49). [Extraction](extract_spectra.py) checked the local checkpoint digest, decoded each 960 × 960 BF16 matrix and preserved [30,720 singular values](spectra.npy). We interpolated the sorted values to the target width, randomized orthogonal DCT bases with signs and permutations and normalized the Frobenius norm to $\sqrt d$, as for the Gaussian control. The model's singular vectors, tokens, attention, KV cache and language head are outside this test.

**Comparison.** At every depth, 64 paired calibration probes fit each method before scoring 128 disjoint test probes. Readouts have no feedback. The observer uses accumulated inverse rotation and fits a scalar Wiener gain per pair. The blind pair fit learns both quadratures. The blind diagonal fit learns each real coefficient independently. Each deploys $d$ scalars. The observer uses only $d/2$ fitted degrees of freedom plus phase information. Shuffling circularly moves each complete coefficient by one pair. Unit RMS and raw use the identical uncorrected stream. Pre-fit [hashes and diagnostics](evidence/prefit.csv) precede the fits. Calibration orthogonality is a fitted identity, with no use as held-out evidence.

For a unit derotation $u$, the constrained coefficient is $u\operatorname{Re}(\bar u c_{\rm blind})$. Mixing matrices generally do not commute with the injected rotations. Knowing their phase increments need not identify the effective clean-to-observed phase at depth 32. The free coefficient can also compensate for phase error in this prior. This explains why an unrestricted population advantage would contradict the projection identity. The held-out comparison tests whether the phase prior reduces estimation error sufficiently.

**Metrics.** SNR is $10\log_{10}(\sum\|x\|^2/\sum\|x-\hat x\|^2)$. Cosine is averaged over tokens and phase cosine over coordinate pairs, with zero contribution for a zero pair. Final KL is clean-to-estimate in nats over a fixed Gaussian 128-way readout. Top-1 means agreement with its clean predictions. There are no ground-truth downstream labels. The following means over 30 paired trials per bit depth are descriptive. Gates use five-seed means separately in every width and family.

| Bits | Receiver | SNR dB ↑ | Cosine ↑ | Phase ↑ | KL ↓ | Top-1 ↑ |
|---|---|---:|---:|---:|---:|---:|
| 4 | observer | 3.51177 | 0.74452 | 0.64652 | 0.21822 | 0.24635 |
| 4 | blind_pair | 4.32576 | 0.79432 | 0.69248 | 0.18075 | 0.29870 |
| 4 | raw | 3.02673 | 0.75468 | 0.66561 | 0.24367 | 0.25755 |
| 4 | rms | 3.09430 | 0.75468 | 0.66561 | 0.23987 | 0.25755 |
| 4 | blind_diag | 3.71990 | 0.75866 | 0.66450 | 0.20767 | 0.25781 |
| 4 | shuffle | 1.66990 | 0.59475 | 0.52916 | 0.33201 | 0.14375 |
| 8 | observer | 8.87504 | 0.93306 | 0.87352 | 0.06319 | 0.55651 |
| 8 | blind_pair | 9.28564 | 0.93931 | 0.87944 | 0.05744 | 0.57448 |
| 8 | raw | 3.47068 | 0.77650 | 0.75641 | 0.21952 | 0.28047 |
| 8 | rms | 3.49816 | 0.77650 | 0.75641 | 0.21813 | 0.28047 |
| 8 | blind_diag | 4.57479 | 0.80705 | 0.75506 | 0.16988 | 0.31406 |
| 8 | shuffle | 0.61031 | 0.60032 | 0.60290 | 0.42455 | 0.14323 |

**Depth matters.** A small SNR lead over the blind pair fit at layer 1 had reversed by layer 8 in both aggregates. The [per-layer table](evidence/layer_means.csv) includes sample standard deviations across the five seeds, and the [individual scores](evidence/stream.csv) preserve all pairings. A strict win against the blind pair in top-1 occurred on 7 of 30 individual INT8 trials and 0 of 30 INT4 trials. The observer lost to blind pair on mean top-1 in all 12 cells.

| Depth | INT4 raw | INT4 observer | INT4 blind pair | INT8 raw | INT8 observer | INT8 blind pair |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 17.262 | 17.438 | 17.405 | 32.150 | 42.529 | 42.494 |
| 8 | 9.252 | 9.692 | 9.822 | 14.636 | 25.831 | 25.901 |
| 16 | 6.114 | 6.661 | 7.026 | 8.882 | 17.244 | 17.453 |
| 24 | 4.282 | 4.816 | 5.419 | 5.650 | 12.253 | 12.576 |
| 32 | 3.027 | 3.512 | 4.326 | 3.471 | 8.875 | 9.286 |

**Disaggregated final comparisons.** Each entry subtracts the listed comparator from the observer. A negative KL difference and positive differences elsewhere favor the observer. Top-1 differences use fractions.

| Family | Bits | Width | SNR vs RMS | Cos vs RMS | Phase vs RMS | SNR vs pair | KL vs pair | Top-1 vs pair |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| iid | 4 | 256 | +0.79209 | +0.01364 | -0.00013 | -0.65902 | +0.02838 | -0.04062 |
| iid | 4 | 512 | +0.37886 | -0.01249 | -0.02094 | -0.82406 | +0.03639 | -0.02813 |
| iid | 4 | 1024 | +0.07903 | -0.03179 | -0.03653 | -0.95773 | +0.04476 | -0.07969 |
| iid | 8 | 256 | +5.38401 | +0.15608 | +0.11777 | -0.41901 | +0.00546 | -0.01094 |
| iid | 8 | 512 | +5.34413 | +0.15594 | +0.11672 | -0.41761 | +0.00582 | -0.00625 |
| iid | 8 | 1024 | +5.38257 | +0.15668 | +0.11661 | -0.40727 | +0.00556 | -0.03125 |
| smol | 4 | 256 | +0.78556 | +0.01320 | -0.00080 | -0.66634 | +0.03002 | -0.05938 |
| smol | 4 | 512 | +0.40035 | -0.01099 | -0.01955 | -0.81781 | +0.03809 | -0.03281 |
| smol | 4 | 1024 | +0.06894 | -0.03251 | -0.03661 | -0.95898 | +0.04716 | -0.07344 |
| smol | 8 | 256 | +5.37608 | +0.15631 | +0.11604 | -0.41636 | +0.00607 | -0.02812 |
| smol | 8 | 512 | +5.39915 | +0.15775 | +0.11827 | -0.39468 | +0.00572 | -0.00938 |
| smol | 8 | 1024 | +5.37534 | +0.15662 | +0.11729 | -0.40868 | +0.00585 | -0.02187 |

**Arithmetic overhead per token.** The observer, shuffle and blind pair each take $3d$ real FLOPs per tapped layer. A diagonal fit takes $d$, unit RMS takes $3d+2$, and the raw tap takes zero. No receiver adds a dense multiplication. The reference dense dot count is $d(2d-1)$ per layer, with one operation per scalar add, subtraction, multiply, divide or square root. Coefficient construction, evaluation metrics, data movement and the shared stack are excluded. Storing every tap takes $32d$ real coefficients. A final-only deployment needs one tap. No speedup follows directly from these counts.

| Width | Observer FLOPs per tap | All 32 taps | One dense branch | Relative overhead |
|---:|---:|---:|---:|---:|
| 256 | 768 | 24,576 | 130,816 | 0.5871% |
| 512 | 1,536 | 49,152 | 523,776 | 0.2933% |
| 1024 | 3,072 | 98,304 | 2,096,128 | 0.1466% |

## 4. Benchmark 2 · A turn from one vertex

We used one pulse at vertex 0 with zero initial velocity and target $\mathbf1/N$. The sparse graphs were degree-six periodic grids of shapes 4×4×4, 4×8×8, 8×8×16 and 16×16×16 and one frozen random regular graph per size. The latter are topological proxies with measured gaps 1.80451, 1.49202, 1.54054 and 1.53843. They carry no metric embedding or assumption of optimal expansion. The fixed dense attention matrix $P=\mathbf1\mathbf1^\top/N$ mixes in one multiplication. This models the value-mixing stage of uniform attention. It omits content scores and softmax construction.

For $J=1$, diffusion used $x_{t+1}=x_t-2Lx_t/(m+M)$, allowing signed coefficients. Inertia used
$$
 (1+g)x_{t+1}=(2I-h^2L)x_t-(1-g)x_{t-1},\quad
 h=M^{-1/2},\quad g=\gamma h/2 .
$$
Critical, under and over denote $\gamma/\gamma^*$ of 1, 1/2 and 2 on the gap. The relative global $\ell_2$ error is measured against the initial disagreement norm. It need not bound relative error at each vertex to the same tolerance.

**Settling differs from first arrival.** The recorded round is the first after the last violation of $10^{-4}$. For inertia, monitoring continued until the [decreasing energy bound](THEOREM_B.md) guaranteed the remaining tail in exact arithmetic. For example dense underdamping first crossed at 15 and settled at 17. Monitored floating mean drift was below $2\times10^{-16}$. Numerical eigenpairs, arithmetic and timings are empirical. The analytic tail argument assumes exact mean preservation and correct spectral endpoints.

Each table cell shows **settling rounds / FLOPs / median μs**. The host was a Core i9-11900H running single-threaded NumPy/SciPy. After one warmup we timed five replays to the settled horizon with per-step temporaries and without setup, spectral estimation or error monitoring. Sparse implementations cost $15N$ FLOPs per diffusion round and $19N$ per wave round. Dense costs are $N(2N-1)$ and $N(2N+7)$, counting each dot product by its mathematical length. Timing noise and CPU implementation details affect these medians. [Original timing samples](evidence/graph.csv) and [error histories](evidence/trace.csv) are retained.

| Graph / N | Diffusion | Critical | Under | Over |
|---|---:|---:|---:|---:|
| grid/64 | 25 / 24,000 / 124.1 | 27 / 32,832 / 194.9 | 43 / 52,288 / 308.6 | 74 / 89,984 / 774.6 |
| regular/64 | 22 / 21,120 / 104.2 | 22 / 26,752 / 150.9 | 42 / 51,072 / 286.4 | 62 / 75,392 / 430.5 |
| dense/64 | 1 / 8,128 / 1.5 | 14 / 120,960 / 84.3 | 17 / 146,880 / 107.1 | 35 / 302,400 / 205.7 |
| grid/256 | 75 / 288,000 / 457.4 | 44 / 214,016 / 407.6 | 80 / 389,120 / 721.9 | 122 / 593,408 / 1,085.3 |
| regular/256 | 26 / 99,840 / 155.1 | 23 / 111,872 / 198.4 | 47 / 228,608 / 405.0 | 62 / 301,568 / 545.9 |
| dense/256 | 1 / 130,816 / 9.6 | 14 / 1,860,096 / 217.1 | 17 / 2,258,688 / 268.3 | 35 / 4,650,240 / 579.8 |
| grid/1024 | 249 / 3,824,640 / 2,679.7 | 80 / 1,556,480 / 1,196.1 | 158 / 3,074,048 / 2,315.4 | 204 / 3,969,024 / 2,891.4 |
| regular/1024 | 24 / 368,640 / 250.7 | 23 / 447,488 / 321.9 | 46 / 894,976 / 652.7 | 64 / 1,245,184 / 917.1 |
| dense/1024 | 1 / 2,096,128 / 200.6 | 14 / 29,460,480 / 2,827.3 | 17 / 35,773,440 / 3,433.9 | 35 / 73,651,200 / 7,238.3 |
| grid/4096 | 238 / 14,622,720 / 6,470.3 | 80 / 6,225,920 / 2,826.2 | 159 / 12,374,016 / 5,410.3 | 200 / 15,564,800 / 7,024.6 |
| regular/4096 | 24 / 1,474,560 / 585.2 | 24 / 1,867,776 / 773.9 | 46 / 3,579,904 / 1,423.1 | 65 / 5,058,560 / 2,188.4 |
| dense/4096 | 1 / 33,550,336 / 7,828.4 | 14 / 470,163,456 / 108,081.6 | 17 / 570,912,768 / 144,880.7 | 35 / 1,175,408,640 / 275,021.0 |

The 1,024 and 4,096 grids share their longest side and hence their gap. They differ in initial spectral weights. This explains why the study does not infer a scaling exponent from those two points. Random graph ratios $m/M$ were 0.1756, 0.1427, 0.1472 and 0.1469. Three lie below the asymptotic crossover, yet the small round savings did not repay the heavier update. Direct local [mean-and-fill](evidence/mean.csv) used $N$ FLOPs and took 3.351, 3.805, 3.864 and 5.405 μs. This control prevents attributing the cost of materializing dense uniform attention to averaging itself.

### Quantized and asynchronous limit

The [ungated stress test](evidence/stress.csv) compared immediate symmetric pair updates in a shuffled edge order for 256 sweeps. Floating updates reached relative errors at most $3.71\times10^{-13}$. Fixed-scale nearest rounding of the difference before splitting it equally preserved mass to roundoff, yet every quantized run failed the target.

| N | Grid relative error | Random regular relative error |
|---:|---:|---:|
| 64 | 0.01772 | 0.01481 |
| 256 | 0.05689 | 0.03204 |
| 1024 | 0.07166 | 0.05667 |
| 4096 | 0.07432 | 0.06179 |

The lattice obstruction is stronger than a finite timeout. Every exact coordinate is an integer multiple of $1/254$. With $r=254\bmod N$, squared relative error is at least $r(N-r)/(254^2(N-1))>10^{-8}$ at all four sizes. The argument covers the specified quantizer and pulse. A different scale or residual feedback changes the state space.

**Compute scope.** On a restricted network, a consensus mean approximates a sum after multiplying by $N$. For an MoE argmax, a gap exceeding twice a certified logit error protects the choice. A speculative decoder still needs exact verification when an acceptance interval straddles its random draw. Stale edges can destroy stability and asymmetric updates can change the mean. [Theorem B §4](THEOREM_B.md) gives counterexamples. There were no network collectives, trained routers or speculative-generation throughput measurements.

## 5. Architecture decisions

These are proposed changes to test, with no edits to sibling projects.

| Target and local integration point | Rule and rejection test |
|---|---|
| **Weft** · paired RoPE addresses (internal memory component) | Respect the existing split-half pairs. A common rotation cancels in the Hermitian product. Measure relative phase before the lift and maintain identical read/write conventions. Benchmark a free complex coefficient per pair first. Reject a calibration that reduces reconstruction error by shrinking amplitudes while degrading address angle or clean logits. |
| **Kalman filter** · prediction and update (internal architecture component) | Retain the FP32 prediction variance $v=\rho^2P+q$ and gain $v/(v+r)$. Add separately measured independent observation error to $r$ once. For correlated quantization error estimate joint moments instead. Compare per-head innovations before aggregation and check prefill/decode parity. A post-update reuse of the same observation needs a new orthogonal innovation. |
| **HoloSphere** · rank-four Cayley path after unit normalization (internal model component) | Positive global rescaling cancels under ideal normalization. Test directional residuals against the existing disabled-path control. Use real tangent coordinates in a shared frame for any neighbor exchange, preserve causal order and ordered SU(2) products. Enable inertia only when measured gap, settling and end-to-end cost support it. |

## 6. Evidence and novelty accounting

* **N0, established mathematics.** [Wiener filtering](https://ocw.mit.edu/courses/6-011-introduction-to-communication-control-and-signal-processing-spring-2010/MIT6_011S10_chap11.pdf), [Kalman filtering](https://doi.org/10.1115/1.3662552), Schur complements, the inertial spin model, [accelerated gossip](https://proceedings.mlr.press/v70/scaman17a.html), Polyak and Nesterov acceleration, Fourier and Walsh diagonalization, Ramanujan bounds and lifts. The biological observations motivate the model. They do not imply the graph hypotheses.
* **N1, local scope only.** The concrete refutations concern this brief and its fixed protocol. The citation mismatch has a two-coupling witness. The same-size degree-six and degree-seven counterexamples invalidate a graph-independent crossover. The fixed 254-unit mass lattice rules out the specified stress tolerance. The sealed comparison identifies a phase-prior failure versus the equal-storage adapter. No literature priority or universal empirical claim attaches to these cases.
* **Exact versus sampled.** [R4.txt](R4.txt) records 17 symbolic polynomial checks, direct rational risk enumeration, graph and coupling witnesses, arithmetic on the recorded decimals and 34 targeted mutation rejections. The formal arguments for arbitrary dimensions and graph families are in the theorem files. Hashes bind observations and coefficient labels. The exact checker cannot prove hardware timings, floating trajectories or the contents of a paper. The [independent stream](audit_stream.py) and [graph](audit_graph.py) replays checked those numerical trajectories and score calculations separately, with [three-mode parity](evidence/parity.txt). They do not reproduce an independent hardware measurement.
* **Formal status.** [ObserverFlockOperators.lean](ObserverFlockOperators.lean) targets v4.37.1, imports only Init and is **compiled and kernel-verified** (Lean v4.37.1: `lake build` exit 0 with zero warnings, `lake env leanchecker --fresh ObserverFlockOperators` exit 0). The 24 public theorems, with 8 definitions and 1 private lemma, cover cleared integer algebra including strict Wiener inequalities, the inverse wall, damping, heavy-ball endpoints, acceleration and the centered energy balance. The source contains zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` and `partial` occurrences. The machine-checked conclusions are the integer identities in this module; the empirical metrics remain sampled.
