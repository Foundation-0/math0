# Exact quantum code bounds in the quaternary Hamming scheme

**30 December 2026 · CPU only · all 350 records N0**

## Results

Two unrestricted stabilizer bounds improve the [retrieved Grassl table](https://www.codetables.de/QECC/Tables_color.php?q=4&n0=1&n1=25&k0=0&k1=25). Both have prior proofs. No research priority or change to the external website is claimed.

| Scope | Length | Distance | Retrieved k range | Range after this work | Evidence |
|---|---:|---:|---|---|---|
| stabilizer | 14 | 5 | 2–3 | **2** | [47 spectra and shadow collisions](certificates/s14_8_5_box_all.json), [attainment](certificates/s14_4_5_witness_all.json) |
| stabilizer | 17 | 5 | 4–6 | **4–5** | [additive SDP](certificates/s17_64_5_sdp_all.json), also [general K ≤ 59](certificates/q17_60_5_sdp_all.json) |
| stabilizer, impure only | 16 | 5 | 4–5 | no impure k=5 | [three conditional refutations](certificates/s16_32_5_box_impure.json) |
| stabilizer, impure only | 17 | 6 | 2–3 | no impure k=3 | [integral low weights](certificates/s17_8_6_impurity_impure.json) |
| pure_stabilizer | 6 | 3 | 1 | no pure k=1 | [PSD exclusion](certificates/p06_2_3_sdp_pure.json) and [impure witness](certificates/s06_2_3_witness_all.json) |

The first two results agree with [Lai, §§VII B–C](https://arxiv.org/pdf/2610.37894). The general bound at length 17 and the six-site purity separation also follow from [Anglès Munné and Huber, Table 1 and Eq. 40](https://arxiv.org/pdf/2603.19901). Both 2026 preprints were re-checked at abstract level on 30 December 2026 and confirmed to exist and cover the overlapping families; all 350 records remain tagged N0. See the [prior-art and table ledger](PRIOR_ART_QEC_TERWILLIGER.md) for the other precedents, all threshold ranges, individual gaps and the actual inventory of #509.

For positive k, a stabilizer can be restricted to any smaller positive logical dimension by adjoining commuting independent checks from the symplectic quotient. This shrinks the normalizer and preserves the lower bound on distance. Thus the two listed exclusions suffice to reduce the corresponding additive ceilings.

There are 77 attained lower endpoints for lengths through 25 and distance thresholds three through seven. **All 45 endpoints sharp in the retrieved table have check matrices here**, as do all 32 lower endpoints of gapped ranges. There are 68 individual missing (n,k,d) threshold tuples, including 35 at lengths 8–22. Each has an exact feasible vector for the general two-point test and an exact exclusion under the CSS restriction, including degenerate CSS codes. These two results are compatible. A vector of counts need not come from any physical code.

| Scope | Exclusions | Constructions | Two-point feasibility records | Total |
|---|---:|---:|---:|---:|
| general_quantum | 114 | 0 | 68 | 182 |
| stabilizer | 81 | 85 | 0 | 166 |
| pure_stabilizer | 2 | 0 | 0 | 2 |
| All scopes | **197** | **85** | **68** | **350** |

The 197 exclusions consist of 76 general two-point duals, 28 swap tests, 15 SDP duals with **1,166 PSD blocks**, 68 CSS families, six impure LP duals and four integer enumerations. Several statements imply weaker ones. Counts measure proof objects, not distinct discoveries. The eight state constructions beyond the 77 endpoints complete a separate qubit state survey. **N0 = 350, N1_provisional = 0, N2_provisional = 0.** The comparison key for exclusions is $(D,n,K,d)$. None repeats a #509 exclusion. Five positive-control parameter sets recur as requested witnesses.

## Where the moment test improves on two points

All 15 SDP records carry exact primal witnesses for the indicated scalar test at the very rank excluded by the moment proof. For the two pure rows this test includes the purity zeros. For the additive rows the baseline has no integer or group restrictions. Feasibility here is for real two-point counts. No claim isolates the contribution of one PSD layer from the other extra constraints.

| Scope | n | d | Grassl k | Two-point comparison | #509 | MNH v2 (2025) | March 2026 result | This release |
|---|---:|---:|---|---|---|---|---|---|
| pure_stabilizer | 6 | 3 | 1 | pure K=2 feasible | 2 | - | pure K ≤ 1 | [exclude k=1](certificates/p06_2_3_sdp_pure.json) |
| general_quantum | 11 | 3 | 5 | K=43 feasible | 53 | - | 42 | [K ≤ 42](certificates/q11_43_3_sdp_all.json) |
| general_quantum | 13 | 6 | - | K=1 feasible | - | - | state excluded | [state excluded](certificates/q13_1_6_sdp_all.json) |
| general_quantum | 14 | 3 | 8 | K=296 feasible | - | - | 295 | [K ≤ 295](certificates/q14_296_3_split_all.json) |
| general_quantum | 14 | 5 | 2–3 | K=10 feasible | - | - | 9 | [K ≤ 9](certificates/q14_10_5_sdp_all.json) |
| general_quantum | 15 | 4 | 6 | K=139 feasible | - | - | 138 | [K ≤ 138](certificates/q15_139_4_sdp_all.json) |
| general_quantum | 16 | 3 | 10 | K=1171 feasible | - | - | 1170 | [K ≤ 1170](certificates/q16_1171_3_sdp_all.json) |
| stabilizer | 16 | 4 | 7 | K=256 feasible | - | - | 256 | [exclude k=8](certificates/s16_256_4_sdp_all.json) |
| general_quantum | 17 | 5 | 4–6 | K=60 feasible | - | - | 59 | [K ≤ 59](certificates/q17_60_5_sdp_all.json) |
| stabilizer | 17 | 5 | 4–6 | K=64 feasible | - | - | 59 | [exclude k=6](certificates/s17_64_5_sdp_all.json) |
| pure_stabilizer | 17 | 5 | 4–6 | pure K=64 feasible | - | - | 59 | [exclude k=6](certificates/p17_64_5_sdp_pure.json) |
| stabilizer | 18 | 3 | 11 | K=4096 feasible | - | - | 4096 | [exclude k=12](certificates/s18_4096_3_sdp_all.json) |
| general_quantum | 18 | 4 | 9 | K=922 feasible | - | - | 921 | [K ≤ 921](certificates/q18_922_4_split_all.json) |
| general_quantum | 19 | 5 | 6–7 | K=250 feasible | - | - | 249 | [K ≤ 249](certificates/q19_250_5_split_all.json) |
| general_quantum | 19 | 8 | - | K=1 feasible | - | - | state excluded | [state excluded](certificates/q19_1_8_sdp_all.json) |

The MNH comparison uses [Anglès Munné, Nemec and Huber, v2](https://arxiv.org/pdf/2408.10323). A dash in its column means the row is outside its three headline exclusions. The March column uses upper bounds from [the later exact paper](https://arxiv.org/pdf/2603.19901). For example the length-11 distance-three bound goes from the #509 ceiling 53 to 42. The March result at length 19, distance three is **7420**. We verified the two-point ceiling 8426 and an additive obstruction at k=13 there. Our attempts to obtain a general SDP dual at 7421 did not yield an exact positive margin. The stronger published bound is external.

### General two-point comparisons

Each new binary LP row at rank $K>1$ includes a contradiction at K and a feasible point at $K-1$. The comparison value is $K-1$. This is an adjacent-rank check. No monotonicity assumption about an arbitrary LP relaxation is needed. Entries marked #509 use its earlier two-point result and are omitted from this portfolio. General upper bounds also apply to additive ranks $2^k$. The Grassl ranges are additive values of k. The other numeric columns are dimensions.

| Scope | n | d | Grassl k | LP cap | Best #509 | MNH v2 | March 2026 | SDP here |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| general_quantum | 5 | 3 | 1 | 2 (#509) | 2 | - | - | - |
| general_quantum | 6 | 3 | 1 | 2 (#509) | 2 | - | 2 | - |
| general_quantum | 6 | 4 | 0 | 1 (#509) | 1 | - | 1 | - |
| general_quantum | 7 | 3 | 1 | 3 (#509) | 3 | - | 3 | - |
| general_quantum | 8 | 3 | 3 | 9 (#509) | 8 | 8 | 8 | - |
| general_quantum | 8 | 4 | 0 | [1](certificates/q08_2_4_lp_all.json) | - | - | 1 | - |
| general_quantum | 9 | 3 | 3 | 13 (#509) | 13 | - | 13 | - |
| general_quantum | 9 | 4 | 0 | [1](certificates/q09_2_4_lp_all.json) | - | - | 1 | - |
| general_quantum | 10 | 3 | 4 | 24 (#509) | 24 | - | 24 | - |
| general_quantum | 10 | 4 | 2 | 5 (#509) | 4 | 4 | 4 | - |
| general_quantum | 11 | 3 | 5 | 53 (#509) | 53 | - | 42 | [42](certificates/q11_43_3_sdp_all.json) |
| general_quantum | 11 | 4 | 2 | 7 (#509) | 7 | - | 7 | - |
| general_quantum | 11 | 5 | 1 | [2](certificates/q11_3_5_lp_all.json) | - | - | 2 | - |
| general_quantum | 12 | 3 | 6 | [89](certificates/q12_90_3_lp_all.json) | - | - | 89 | - |
| general_quantum | 12 | 4 | 4 | [20](certificates/q12_21_4_lp_all.json) | - | - | 20 | - |
| general_quantum | 12 | 5 | 1 | 2 (#509) | 2 | - | 2 | - |
| general_quantum | 12 | 6 | 0 | [1](certificates/q12_2_6_lp_all.json) | - | - | 1 | - |
| general_quantum | 13 | 3 | 7 | [204](certificates/q13_205_3_lp_all.json) | - | - | 204 | - |
| general_quantum | 13 | 4 | 4 | [40](certificates/q13_41_4_lp_all.json) | - | - | 40 | - |
| general_quantum | 13 | 5 | 1 | [3](certificates/q13_4_5_lp_all.json) | - | - | 3 | - |
| general_quantum | 14 | 3 | 8 | [324](certificates/q14_325_3_lp_all.json) | - | - | 295 | [295](certificates/q14_296_3_split_all.json) |
| general_quantum | 14 | 4 | 6 | [102](certificates/q14_103_4_lp_all.json) | - | - | 102 | - |
| general_quantum | 14 | 5 | 2–3 | [10](certificates/q14_11_5_lp_all.json) | - | - | 9 | [9](certificates/q14_10_5_sdp_all.json) |
| general_quantum | 14 | 6 | 0 | [1](certificates/q14_2_6_lp_all.json) | - | - | 1 | - |
| general_quantum | 15 | 3 | 9 | [580](certificates/q15_581_3_lp_all.json) | - | - | 580 | - |
| general_quantum | 15 | 4 | 6 | [150](certificates/q15_151_4_lp_all.json) | - | - | 138 | [138](certificates/q15_139_4_sdp_all.json) |
| general_quantum | 15 | 5 | 3 | [18](certificates/q15_19_5_lp_all.json) | - | - | 18 | - |
| general_quantum | 15 | 6 | 0 | [1](certificates/q15_2_6_lp_all.json) | - | - | 1 | - |
| general_quantum | 16 | 3 | 10 | [1260](certificates/q16_1261_3_lp_all.json) | - | - | 1170 | [1170](certificates/q16_1171_3_sdp_all.json) |
| general_quantum | 16 | 4 | 7 | [256](certificates/q16_257_4_lp_all.json) | - | - | 256 | - |
| general_quantum | 16 | 5 | 4–5 | [42](certificates/q16_43_5_lp_all.json) | - | - | 42 | - |
| general_quantum | 16 | 6 | 2 | [6](certificates/q16_7_6_lp_all.json) | - | - | 6 | - |
| general_quantum | 17 | 3 | 11 | [2145](certificates/q17_2146_3_lp_all.json) | - | - | 2145 | - |
| general_quantum | 17 | 4 | 9 | [512](certificates/q17_513_4_lp_all.json) | - | - | 512 | - |
| general_quantum | 17 | 5 | 4–6 | [71](certificates/q17_72_5_lp_all.json) | - | - | 59 | [59](certificates/q17_60_5_sdp_all.json) |
| general_quantum | 17 | 6 | 2–3 | [8](certificates/q17_9_6_lp_all.json) | - | - | 8 | - |
| general_quantum | 17 | 7 | 1 | [2](certificates/q17_3_7_lp_all.json) | - | - | 2 | - |
| general_quantum | 18 | 3 | 11 | [4096](certificates/q18_4097_3_lp_all.json) | - | - | 4096 | - |
| general_quantum | 18 | 4 | 9 | [986](certificates/q18_987_4_lp_all.json) | - | - | 921 | [921](certificates/q18_922_4_split_all.json) |
| general_quantum | 18 | 5 | 6 | [113](certificates/q18_114_5_lp_all.json) | - | - | 113 | - |
| general_quantum | 18 | 6 | 2–4 | [22](certificates/q18_23_6_lp_all.json) | - | - | 22 | - |
| general_quantum | 18 | 7 | 1 | [2](certificates/q18_3_7_lp_all.json) | - | - | 2 | - |
| general_quantum | 19 | 3 | 12 | [8426](certificates/q19_8427_3_lp_all.json) | - | - | 7420 | - |
| general_quantum | 19 | 4 | 9–10 | [1804](certificates/q19_1805_4_lp_all.json) | - | - | 1804 | - |
| general_quantum | 19 | 5 | 6–7 | [276](certificates/q19_277_5_lp_all.json) | - | - | 249 | [249](certificates/q19_250_5_split_all.json) |
| general_quantum | 19 | 6 | 2–5 | [47](certificates/q19_48_6_lp_all.json) | - | - | 47 | - |
| general_quantum | 19 | 7 | 1 | [3](certificates/q19_4_7_lp_all.json) | - | - | 3 | - |
| general_quantum | 20 | 3 | 13 | [15213](certificates/q20_15214_3_lp_all.json) | - | - | - | - |
| general_quantum | 20 | 4 | 10–11 | [4025](certificates/q20_4026_4_lp_all.json) | - | - | - | - |
| general_quantum | 20 | 5 | 6–8 | [432](certificates/q20_433_5_lp_all.json) | - | - | - | - |
| general_quantum | 20 | 6 | 4–6 | [124](certificates/q20_125_6_lp_all.json) | - | - | - | - |
| general_quantum | 20 | 7 | 1–3 | [11](certificates/q20_12_7_lp_all.json) | - | - | - | - |
| general_quantum | 21 | 3 | 15 | [32768](certificates/q21_32769_3_lp_all.json) | - | - | - | - |
| general_quantum | 21 | 4 | 11–12 | [7168](certificates/q21_7169_4_lp_all.json) | - | - | - | - |
| general_quantum | 21 | 5 | 7–9 | [784](certificates/q21_785_5_lp_all.json) | - | - | - | - |
| general_quantum | 21 | 6 | 5–7 | [201](certificates/q21_202_6_lp_all.json) | - | - | - | - |
| general_quantum | 21 | 7 | 1–4 | [21](certificates/q21_22_7_lp_all.json) | - | - | - | - |
| general_quantum | 22 | 3 | 15 | [56433](certificates/q22_56434_3_lp_all.json) | - | - | - | - |
| general_quantum | 22 | 4 | 12–13 | [16384](certificates/q22_16385_4_lp_all.json) | - | - | - | - |
| general_quantum | 22 | 5 | 8–10 | [1710](certificates/q22_1711_5_lp_all.json) | - | - | - | - |
| general_quantum | 22 | 6 | 6–8 | [384](certificates/q22_385_6_lp_all.json) | - | - | - | - |
| general_quantum | 22 | 7 | 2–5 | [56](certificates/q22_57_7_lp_all.json) | - | - | - | - |
| general_quantum | 23 | 3 | 16 | [105585](certificates/q23_105586_3_lp_all.json) | - | - | - | - |
| general_quantum | 23 | 4 | 13–14 | [26948](certificates/q23_26949_4_lp_all.json) | - | - | - | - |
| general_quantum | 23 | 5 | 8–11 | [2816](certificates/q23_2817_5_lp_all.json) | - | - | - | - |
| general_quantum | 23 | 6 | 6–9 | [791](certificates/q23_792_6_lp_all.json) | - | - | - | - |
| general_quantum | 23 | 7 | 2–6 | [85](certificates/q23_86_7_lp_all.json) | - | - | - | - |
| general_quantum | 24 | 3 | 17 | [220752](certificates/q24_220753_3_lp_all.json) | - | - | - | - |
| general_quantum | 24 | 4 | 14–15 | [49152](certificates/q24_49153_4_lp_all.json) | - | - | - | - |
| general_quantum | 24 | 5 | 10–12 | [5819](certificates/q24_5820_5_lp_all.json) | - | - | - | - |
| general_quantum | 24 | 6 | 6–10 | [1255](certificates/q24_1256_6_lp_all.json) | - | - | - | - |
| general_quantum | 24 | 7 | 3–7 | [139](certificates/q24_140_7_lp_all.json) | - | - | - | - |
| general_quantum | 25 | 3 | 18 | [396128](certificates/q25_396129_3_lp_all.json) | - | - | - | - |
| general_quantum | 25 | 4 | 15–16 | [99189](certificates/q25_99190_4_lp_all.json) | - | - | - | - |
| general_quantum | 25 | 5 | 11–13 | [10177](certificates/q25_10178_5_lp_all.json) | - | - | - | - |
| general_quantum | 25 | 6 | 6–11 | [2405](certificates/q25_2406_6_lp_all.json) | - | - | - | - |
| general_quantum | 25 | 7 | 5–8 | [357](certificates/q25_358_7_lp_all.json) | - | - | - | - |

### Self-dual states and AME

Rank one always satisfies scalar compression of errors. Here and in the files a distance-d state additionally has zero expectation for every Pauli of weight 1 through $d-1$. This is equivalent to every reduction on at most $d-1$ sites being maximally mixed by the local Pauli expansion. AME requires $d=\lfloor n/2\rfloor+1$. A state with lower distance is not called AME. In particular, an exclusion of a uniform rank-one state alone places no bound on larger, possibly impure, codes.

| Scope of upper test | n | Stabilizer d attained | First d excluded here or #509 | AME d | AME |
| --- | --- | --- | --- | --- | --- |
| general_quantum | 6 | [4](certificates/s06_1_4_witness_all.json) | - | 4 | yes |
| general_quantum | 7 | [3](certificates/s07_1_3_witness_all.json) | 4 (#509) | 4 | excluded |
| general_quantum | 8 | [4](certificates/s08_1_4_witness_all.json) | [5](certificates/q08_1_5_lp_all.json) | 5 | excluded |
| general_quantum | 9 | [4](certificates/s09_1_4_witness_all.json) | [5](certificates/q09_1_5_lp_all.json) | 5 | excluded |
| general_quantum | 10 | [4](certificates/s10_1_4_witness_all.json) | [5](certificates/q10_1_5_lp_all.json) | 6 | excluded |
| general_quantum | 11 | [5](certificates/s11_1_5_witness_all.json) | [6](certificates/q11_1_6_lp_all.json) | 6 | excluded |
| general_quantum | 12 | [6](certificates/s12_1_6_witness_all.json) | [7](certificates/q12_1_7_lp_all.json) | 7 | excluded |
| general_quantum | 13 | [5](certificates/s13_1_5_witness_all.json) | [6](certificates/q13_1_6_sdp_all.json) | 7 | excluded |
| general_quantum | 14 | [6](certificates/s14_1_6_witness_all.json) | [7](certificates/q14_1_7_lp_all.json) | 8 | excluded |
| general_quantum | 15 | [6](certificates/s15_1_6_witness_all.json) | [7](certificates/q15_1_7_lp_all.json) | 8 | excluded |
| general_quantum | 16 | [6](certificates/s16_1_6_witness_all.json) | [7](certificates/q16_1_7_lp_all.json) | 9 | excluded |
| general_quantum | 17 | [7](certificates/s17_1_7_witness_all.json) | [8](certificates/q17_1_8_lp_all.json) | 9 | excluded |
| general_quantum | 18 | [8](certificates/s18_1_8_witness_all.json) | [9](certificates/q18_1_9_lp_all.json) | 10 | excluded |
| general_quantum | 19 | [7](certificates/s19_1_7_witness_all.json) | [8](certificates/q19_1_8_sdp_all.json) | 10 | excluded |

For the AME tests the local dimension D is explicit. The two-copy swap proof works for arbitrary D. The Pauli SDP and all stabilizer results in this release concern binary quantum codes only. No conclusion about unrestricted AME(8,4) or AME(11,3) follows.

## Soundness from first principles

### Two-point identities and normalization

Let $E_u$ be the Hermitian Pauli strings indexed modulo phase by $u\in(\mathbb F_2^2)^n$, $E_0=I$. They obey $\operatorname{tr}(E_uE_v)=2^n [u=v]$ and $E_w E_u E_w=(-1)^{[w,u]}E_u$ with the usual symplectic form. Let $P=P^\dagger=P^2$, $\operatorname{tr}P=K$, $\rho=P/K$, $g_u=\operatorname{tr}(\rho E_u)$. Write

$$
A_i=\sum_{|u|=i}g_u^2,\qquad
B_j=K^{-1}\sum_{|w|=j}\operatorname{tr}(P E_w P E_w).
$$

Both zeroth entries are one. The squared Hilbert–Schmidt norm of $PE_wP-g_wP$, divided by K, gives the termwise difference. Hence $B_j\ge A_j$ with equality below d by error detection. Expanding $\rho=2^{-n}\sum_u g_uE_u$ gives $\sum A_i=2^n/K$ and

$$
B_j=\frac{K}{2^n}\sum_i P_j(i)A_i,\qquad
P_j(i)=[z^j](1+3z)^{n-i}(1-z)^i .
$$

The two factors count commutation signs at unoccupied and occupied sites. A prefactor $1/K$ on this transform would generally violate $B_0=1$. Spin flip $\tilde P=Y^{\otimes n}P^T Y^{\otimes n}$ is PSD and negates all three local traceless Paulis. Thus the same expansion with $\tilde P$ in the second position gives $K2^{-n}H_j\ge0$, where $H_j=\sum_i(-1)^i P_j(i)A_i$, since the trace of a product of two PSD operators is nonnegative. We never impose a second signed transform on B. For the full single-qubit space $B=(1,3)$ its signed zeroth sum is $-2$.

The LP uses homogeneous coordinates with positive zeroth entry. `D_j` denotes $K\sum_i P_j(i)A_i-2^n A_j$. Below d these forms vanish. They vanish at every j for a rank-one projector by direct multiplication. Otherwise they are nonnegative. `P_j` row labels in the files denote purity zeros, distinct from the polynomial notation above. `H_j` is the shadow numerator. The checker permits signed multipliers on equalities and nonnegative multipliers on inequalities. A negative coefficient at the unit coordinate with all others nonpositive contradicts nonnegative A. Positive feasible vectors are stored as homogeneous integer lists and divided by their first entry.

For a rank-$K'$ code with $K'\ge K>1$, compressing its detection equations to any K-dimensional subspace preserves detection. Therefore an exclusion at K proves the upper bound $K-1$. This implication is never used to force purity of a one-dimensional subspace.

### The projector moment and its Fourier rows

For every such projector define
$$
G_{uv}=g_u g_v\,\operatorname{Re}\operatorname{tr}(\rho E_u E_v).
$$
For real coefficients $t_u$ the quadratic form is $\operatorname{tr}(\rho(\sum_u t_u g_u E_u)^2)\ge0$. Equivalently G is a real Gram matrix. Anticommuting pairs give zero. On commuting pairs $E_u E_v=\epsilon E_{u+v}$ with $\epsilon=\pm1$. Taking any two of the triple $u,v,u+v$ gives the same product sign in this relation. Consequently the real moment is symmetric under all permutations of those three labels. No entrywise sign is assumed for general projectors.

Average G by simultaneous permutations of sites and of the three nonzero letters at each site. These preserve commutation, addition modulo phase and the weight shells. Write $a,b,c,h$ for the counts of u-only, v-only, equal nonzero and distinct nonzero positions. The remaining positions are zero. The orbit size is
$$
m=\binom{n}{a,b,c,h,n-a-b-c-h}3^{a+b+c}6^h.
$$
The orbit average x depends only on sorted $(a,b,c)$ and h. Odd h gives zero. The shell sizes are $v_i=3^i\binom ni$, and $A_i=v_ix_{0,0,i,0}$. Purity permits deletion of a triple whenever any of the three weights lies strictly between zero and d. Using $\sum_v g_v E_v=2^n\rho$ and $\rho^2=\rho/K$ gives $K\sum_v G_{uv}=2^n g_u^2$. The `R` equations are its sums over fixed $|u|=i$.

Three proofs include a finer test. For a detected w, conjugating the expansion by $E_w$ yields
$$
K\sum_v(-1)^{[w,v]}G_{uv}
=2^n g_u\operatorname{Re}\operatorname{tr}(\rho E_u E_w P E_w)
=2^n G_{uw}.
$$
For the last equality, cyclically move $P E_w$ before $\rho$ and use $P E_w \rho=g_w\rho$. Sum over u of weight i and w agreeing on x occupied letters, differing on y, and using t external sites, with $0<x+y+t<d$. For a fixed pair $(u,v)$ the signed count of w is
$$
2^y P^{(2)}_y(c;a+c)P^{(2)}_x(h;i-y)P^{(4)}_t(b;n-i).
$$
Here $P^{(q)}_j(i;n)$ replaces 3 by $q-1$ in the polynomial above. The two choices of a differing w cancel on a differing v. On a zero or equal v they sum to $2$ or $-2$. Equal w sites give a minus sign exactly on differing v. The right side is $2^n m(i-x-y,t,x,y)x_{i-x-y,t,x,y}$ in unsorted count notation. The checkers use the same identity in opposite counting directions. Only even y is used.

**A signed control.** Take the four-qubit common $+1$ space of XXXX and ZZZZ, then remove the line fixed also by XXII and ZZII. The remaining dimension is three and the distance is at least two by single-Pauli detection in the parent code. Use the signs of the four-generator state to label Paulis in its 16-element group. Expectations are 1 on the four parent labels, $-1/3$ on the other twelve and zero elsewhere. In the orbit $(a,b,c,h)=(0,0,0,2)$, the nonzero contributions come from two different repeated Pauli labels on the same Bell pair. There are 12 ordered choices, each giving $-1/27$, among $\binom42 6^2=216$ pairs. Thus the average is **$-1/486$**. Imposing classical nonnegativity would drop a real code. An auxiliary exact evaluation gave all 13 linear equalities, eight inequalities and nine PSD compressions for this example. A separate small-length check enumerated all ordered string pairs at lengths 1 through 5 and compared orbit sizes and the two coefficient formulas. These checks illustrate the reduction and do not enter the certificate totals.

### Exact quaternary compressions

At one site let X,Y,Z,W mark the four occupied types above, and let the zero-zero entry be 1. This is a formal matrix of monomials. Its restriction to the orthonormal basis consisting of the zero letter and the normalized sum of the other three is
$$
\begin{pmatrix}1&\sqrt3Y\\\sqrt3X&Z+2W\end{pmatrix}.
$$
On any normalized contrast of the three occupied letters the eigenvalue is $Z-W$. Use r contrast sites and s disjoint pairs of other sites carrying the normalized antisymmetric tensor of the displayed two-dimensional basis. Each pair contributes the determinant $Z+2W-3XY$. For the remaining $f=n-r-2s$ sites take the tensor product of the sums of all four letters, then resolve into weight layers. Its bilinear polynomial is $(1+3X+3Y+3Z+6W)^f$.

Thus for $r,s\ge0$, $r+2s\le n$, take coefficients of
$$
(Z-W)^r (Z+2W-3XY)^s (1+3X+3Y+3Z+6W)^f.
$$
The coefficient of $X^aY^bZ^cW^h$ multiplies the orbit **average** in entry $(a+c+h,b+c+h)$ of the compressed block, indexed by weights $r+s$ through $n-s$. This follows by expanding the bilinear form on the indicated tensor vectors and applying the linear map from each monomial to its corresponding entry of the averaged matrix. The two weights are determined by the monomial, so resolving the layers before taking coefficients gives the same result. Every such compression and every retained principal submatrix is PSD. This implication suffices. Completeness of an irreducible decomposition is unnecessary. One checker multiplies polynomials. The other selects p determinant singletons, counts unused positions, and evaluates the remaining equal/different coefficient via a ternary recurrence.

For each supplied dual block Y the verifiers check symmetry and PSD including zero pivots. A zero pivot requires an entire zero residual row. The first uses primitive integer Schur complements, the second reverses the order and uses fraction-free Bareiss elimination. Summing the trace pairings (twice off diagonal) and the linear rows with their signed or nonnegative multipliers gives $\sum_o c_o x_o\ge0$. The following exact error budget is part of the dual certificate.

Each Pauli expectation has absolute value at most one. In a fixed orbit, each of u, v and their sum is uniform on its own shell by transitivity. For any two of their shell sizes $V,W$, Cauchy–Schwarz on the absolute product and $\sum A=2^n/K$ imply
$$
|x_o|\le \min(1, 2^n/(K\lfloor\sqrt{VW}\rfloor)).
$$
Use the largest two shell sizes. For nonnegative variables ignore a negative coefficient when taking an upper bound. For others pay its absolute value times this bound. The origin has value 1. Each file records the exact positive rational opposite of this final upper bound as `margin`. Hence the certified linear form is also strictly negative. This absorbs all rounding errors with valid box inequalities and avoids any numerical tolerance. Margins depend on arbitrary positive dual scaling.

### Stabilizers and exact witnesses

A commuting independent set of $n-k$ binary symplectic rows spans an isotropic space $S$. The check phases can be chosen consistently because independence forbids a nontrivial product with identity label. The stabilizer projector is the average of these signed products. Its trace is $2^k$ by Pauli orthogonality. Forgetting the phases loses the choice of eigenspace. Thus the unsigned S alone does not specify a unique subspace.

The normalizer labels are $N=S^\perp$, containing S, of size $2^{n+k}$. A Pauli outside N takes the code to an orthogonal syndrome. One in S is scalar. One in $N\setminus S$ acts unitarily with zero compressed trace, hence cannot be scalar. The distance for $k>0$ is the least weight in $N\setminus S$. For $k=0$, $N=S$ and we use the minimum nonzero weight in S. Purity through distance d means S has no nonzero word below d. Combined with detection this gives the same zero condition on N. In particular impure codes cannot be tested by forcing the minimum distance of N to be d.

For a stabilizer, $g_u$ vanishes off S and is a sign on S. The unsymmetrized real moment is precisely $1_S(u)1_S(v)$, so its orbit averages are nonnegative. These are the classical rooted triples of S because translation by any root in S preserves S. We use this matrix on S and the MacWilliams distribution on N. We did not require a second full classical SDP for N. The optional impure inequality $\sum_{1\le j<d}A_j\ge1$ follows from integer counts. Even weight is not imposed on every generator. Weight parity restricted to S is a linear functional because
$\operatorname{wt}(u+v)\equiv\operatorname{wt}(u)+\operatorname{wt}(v)+[u,v]\pmod2$.
Consequently S is either all even or half odd.

Each linked construction is an explicit list of strings `HX|HZ`. Both checkers test binary widths, $H_XH_Z^T+H_ZH_X^T=0$ and full rank by the multiplicity of zero. The primary walks the span by Gray code and the second uses two half-spans. They count S exactly and obtain N via the character sum
$$
1_N(w)=|S|^{-1}\sum_{s\in S}(-1)^{[w,s]}.
$$
This verifies the exact minimum using $B_i-A_i$ for positive k and $A_i$ for states. All derived distances are recomputed, including impure rows.

For CSS checks let X and Z be the two binary row spaces, orthogonal to each other, with ranks r and $n-k-r$. Each is contained in the other's binary dual. The dual-minus-primal counts for each inclusion vanish below d, and are nonnegative everywhere. The verifier computes each dual by the binary Krawtchouk transform divided by the source size. These are necessary conditions even in the presence of mixed errors. A transversal Hadamard exchanges X and Z. All ranks $0\le r\le\lfloor(n-k)/2\rfloor$ are covered. Excluding the entire family only excludes CSS codes.

### Integer enumeration and shadow packing

Let $M=2^{n-k}$. There exists a vector y representing the weight-parity functional on S under the nondegenerate symplectic pairing. Then $T=y+N$ is the shadow coset, including $T=N$ in the all-even case. Its shell counts are $T_j=H_j/M$ by the character sum. Both $B_j$ and $T_j$ are integers. Two distinct elements of T have nonzero difference in N. If it has weight below d it lies in S. Translation by s in S preserves the weight parity of a word in T, by the defining pairing with y.

Each `box` file selects enough integer $A_i$ and $T_i$ to complement $A_0=1$ and the d detection equations to a square system. Every upper cap c has a Farkas refutation of the additional inequality that the selected count is at least $c+1$. The checkers certify opposite sides of the supplied matrix inverse identity and enumerate every tuple from zero to its cap inclusive. They reject negative or fractional counts, test the shadow and normalizer conditions and compare the full sorted list of surviving spectra with the file. For the impure branch they require at least one low word. The detection numerator must be divisible by $2^n$ and each shadow numerator by M. The two checkers agree on the retained lists.

| Scope | n,k,d | Integer tuples | Spectra after filtering | Last step |
|---|---|---:|---:|---|
| stabilizer | 14,3,5 | 9072 | 47 | low shadow collisions |
| stabilizer | 15,7,4 | 1890 | 0 | enumeration |
| stabilizer, impure | 16,5,5 | 82944 | 3 | weight-four conditional dual |
| stabilizer | 19,13,3 | 8 | 1 | at most one weight-one shadow word |

At (19,13,3) the remaining spectrum has $A_1=A_2=0$ and $T_1=3$. Two distinct weight-one shadow words would differ by a nonzero normalizer word of weight at most two.

At (14,3,5) the enumerated spectra have $A_1=A_3=0$. If $A_2>0$, the file checks $A_2=A_4=1$ and $A_6=0$. Adding those unique words would give a third nonzero even word of weight at most six, impossible. Otherwise N has minimum weight at least four.

* Then $T_1\le1$. If a weight-one shadow word exists, addition to each weight-three shadow word gives a distinct weight-four stabilizer, so $T_3\le A_4$.
* If a weight-two shadow word exists, weight-three shadow words must avoid its two sites. Any overlap would give a difference of weight at most four, hence in S, although the two parities differ.
* Count the occurrences of the three nonzero labels at each available site among the weight-three words. There are $3T_3$ occurrences and at most $3n$ distinct labels with site included, or $3(n-2)$ if two sites were removed. Each repeat beyond the first contributes at most the number of unordered pairs sharing a label. A sharing pair has distance at most four and thus exactly four. It has one common label and disjoint remaining two-site parts. Their union, with labels, is one weight-four element s of S.
* For a fixed s there are at most three unordered partitions of its support into pairs. The same partition cannot recur because then two words with the same half would be equal or differ on at most two sites. If $A_4=1$, at most one partition occurs. For distinct partitions one can choose halves intersecting at one site. Their words agree there, hence differ by a weight-four element of S vanishing on that site, different from s. This proves the sharper collision allowance of one. The verifier therefore allows $A_4$ collisions when $A_4\le1$ and $3A_4$ otherwise. All 47 spectra fail one of these tests.

For the three impure spectra at (16,5,5), fix $u\in S$ of weight i=4. Count pairs $\{v,u+v\}$ in S by the same $(a,b,c,h)$ relative to u, with $c\le a$ and h even. Translation swaps a and c. The pair containing zero has count one. The shell equations count both members, and types needing more words than A supplies are deleted, allowing separately for u. For each output type $(x,y,t)$ relative to u the signed sum over w is the same character coefficient as in the Fourier rows. The second pair member contributes the same sign for even y. Summing over S gives M times the count of N in that output type. Below distance five this equals M times the count in S, read directly from the pairs. Multiplying the input by $(-1)^{|v|}$ gives the shadow sum, nonnegative and zero on empty shadow shells. In this application u is even so the two pair members have equal parity. The second checker counts in the reverse direction and divides by the input orbit size. A separate exact Farkas combination refutes each spectrum.

### Two copies for general AME

Let $F_i$ swap site i between two copies. The commuting operators $I\pm F_i$ are PSD, hence so is any product using one sign at each site. A product of swaps on a subset U has expectation $\operatorname{tr}\rho_U^2$ on two identical copies, by contracting the paired indices. For an AME pure state this is $D^{-\min(|U|,n-|U|)}$ by maximal mixing and the Schmidt decomposition. With t minus signs the expectation multiplied by $D^{\lfloor n/2\rfloor}$ is
$$
\sum_j P^{(2)}_j(t;n) D^{\lfloor n/2\rfloor-\min(j,n-j)}.
$$
The first calculation sums over the sizes of the intersections with the minus and plus sets. The second uses a recurrence for the binary polynomial. Each AME proof records a strictly negative integer.

This two-copy product test is the generalized shadow inequality, and the direct method precedent for all 28 `ame2`, `ame3` and `ame4` swap exclusions in this release is Felix Huber, Christopher Eltschka, Jens Siewert and Otfried Gühne, *Bounds on absolutely maximally entangled states from shadow inequalities, and the quantum MacWilliams identity*, J. Phys. A: Math. Theor. 51, 175301 (2018), arXiv:1708.06298. Individual $(n, D)$ exclusions may already appear in that paper. The generalized shadow inequalities originate with Eric M. Rains, *Polynomial invariants of quantum codes*, IEEE Trans. Inform. Theory 46(1), 54–59 (2000). Background on qubit AME non-existence: A. J. Scott, *Multipartite entanglement, quantum-error-correcting codes, and entangling power of quantum evolutions*, Phys. Rev. A 69, 052330 (2004).

## Verification and reproduction

Run these commands inside the extracted release with a recent Python 3 interpreter. The exact checkers and adversarial harness import only the standard library and, for the harness, the two local checkers. They require no numerical packages. The generator was run separately with NumPy 2.5.5, SciPy 1.18.1 and Clarabel 0.11.1. All runs disabled CUDA and set WEIGHTS to zero.

```sh
export CUDA_VISIBLE_DEVICES="" WEIGHTS=0 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
sha256sum -c SHA256SUMS
python3 -I -B verify_qec_terwilliger.py -
python3 -I -B independent_recheck.py -
python3 -I -B mutate_qec_terwilliger.py
python3 -I -B run_r4.py -
```

Both verifiers accept an optional report path, including `--report PATH`. No argument or `-` writes only to stdout. Report output is a one-line JSON summary. The R4 runner copies the release to temporary storage, sets files to mode 0444 and directories to 0555, inspects the AST and executes all nine subprocesses. The mutation harness makes private writable scratch files. The runner can write a new receipt outside the release with a filename in place of `-`.

The [receipt](R4.json) records each stdout digest, actual stdout, flags, exit status and stderr size. The three modes are `-I -B`, `-I -O -B` and `-I -B -W error`. In each row stdout was byte-identical across modes.

| Script | Runs | Exit | Stderr bytes each | Stdout bytes each | Stdout SHA-256 |
| --- | --- | --- | --- | --- | --- |
| independent_recheck.py | 3 | 0 | 0 | 148 | `95ddbc342afd4196860225b0412e7b82ad462d28895ee55f2da6c011055d37e2` |
| mutate_qec_terwilliger.py | 3 | 0 | 0 | 505 | `12afbde3b030c3ec28b2979b3e0cbffd10c2acdbf8113761981d017db75446ea` |
| verify_qec_terwilliger.py | 3 | 0 | 0 | 144 | `686f43f8e6978e253c64f7e8a1c1b5ca7c33fc1815cfba7a7c93f15a69aaa9af` |

**Mutations.** 605/605 killed by each checker, 1210 checker verdicts, 0 survivors and 0 crashes. Tests cover sign and weight errors, negative pivots, PSD symmetry and dimensions, altered moment rows and margins, CSS rank coverage, integer caps, branch certificates, witness rank, commutation and distance, scope changes, novelty, file substitutions, duplicate keys, non-integral literals and deep nesting. The suite digest commits to checksum edit rules instead of the changing checksum text to avoid a circular dependency on the receipt. The suite exercises the mathematical entry points directly as well as the pinned file boundary. The release checkers reject oversized objects and noncanonical bytes, traverse JSON structure iteratively and translate parser recursion failures into ValueError. The secondary also rejects duplicate keys by comparing the canonical reserialization against the original bytes.

The trust root is the independently obtained verifier source with its embedded SHA-256 of [manifest.json](manifest.json), `5b3139324e790628b3536dd2cea699c13dea75a7af873dbc1e4386f807661b79`. The manifest binds all record names, metadata, statement text, payload digests and the Grassl snapshot. [SHA256SUMS](SHA256SUMS) covers 360 release files and omits itself. Checkers match the complete expected sums list and reject added or missing files in the certificates directory. They do not authenticate a wholesale replacement of checker and release or independently establish the historical provenance of the table. The checksum file covers ancillary materials without a circular self-pin. Working notes and logs are excluded.

To rediscover the proof data use `python3 -I -B generate_qec_terwilliger.py NEW_DIRECTORY` in an environment with the numerical dependencies. Choose an empty destination separate from the release. The numerical search uses basis discovery with exact linear reconstruction, or a conic dual followed by rounding and, where needed, affine correction. Several useful dual iterates came from runs reporting numerical errors or iteration limits. Only the final exact residual and PSD tests are evidence. Byte equality across different numerical builds is not assumed. A fresh CPU regeneration reproduced the complete manifest and every certificate byte for byte in this environment.

## Boundary of the search

The table, CSS and scalar checks cover the stated finite range. Full moment discovery was selective. Additional numerical attempts at the 14-, 16-, 17-, 18- and 19-site gaps did not close the remaining unrestricted cases. No solver status or rounded primal point establishes SDP feasibility. We do not derive the stronger external general bound at (19,3), reproduce the three #509 SDP exclusions, or furnish independent upper proofs for every existing table equality. In particular, the retrieved sharp additive endpoints at (13,4) and (15,5) use external upper bounds. Exact lower witnesses are supplied for all 45 sharp endpoints. The code verifies arithmetic conditional on the mathematical reductions above. This is not a formalization in a proof assistant.

## Witness index

The scope here is stabilizer. Each link opens the complete binary check matrix. “Table sharp” refers to the additive k endpoints on the retrieved page. $d_S$ is the minimum nonzero weight in S. A witness is impure for its displayed distance precisely when $d_S<d$.

| Scope | Source n,k | d | Rows | d_S | Role | Proof |
| --- | --- | --- | --- | --- | --- | --- |
| stabilizer | [5,1](https://www.codetables.de/QECC.php?q=4&n=5&k=1) | 3 | 4 | 4 | table sharp | [matrix](certificates/s05_2_3_witness_all.json) |
| stabilizer | [6,1](https://www.codetables.de/QECC.php?q=4&n=6&k=1) | 3 | 5 | 1 | table sharp | [matrix](certificates/s06_2_3_witness_all.json) |
| stabilizer | [6,0](https://www.codetables.de/QECC.php?q=4&n=6&k=0) | 4 | 6 | 4 | table sharp | [matrix](certificates/s06_1_4_witness_all.json) |
| stabilizer | [7,0](https://www.codetables.de/QECC.php?q=4&n=7&k=0) | 3 | 7 | 3 | additional state | [matrix](certificates/s07_1_3_witness_all.json) |
| stabilizer | [7,1](https://www.codetables.de/QECC.php?q=4&n=7&k=1) | 3 | 6 | 4 | table sharp | [matrix](certificates/s07_2_3_witness_all.json) |
| stabilizer | [8,3](https://www.codetables.de/QECC.php?q=4&n=8&k=3) | 3 | 5 | 6 | table sharp | [matrix](certificates/s08_8_3_witness_all.json) |
| stabilizer | [8,0](https://www.codetables.de/QECC.php?q=4&n=8&k=0) | 4 | 8 | 4 | table sharp | [matrix](certificates/s08_1_4_witness_all.json) |
| stabilizer | [9,3](https://www.codetables.de/QECC.php?q=4&n=9&k=3) | 3 | 6 | 1 | table sharp | [matrix](certificates/s09_8_3_witness_all.json) |
| stabilizer | [9,0](https://www.codetables.de/QECC.php?q=4&n=9&k=0) | 4 | 9 | 4 | table sharp | [matrix](certificates/s09_1_4_witness_all.json) |
| stabilizer | [10,4](https://www.codetables.de/QECC.php?q=4&n=10&k=4) | 3 | 6 | 6 | table sharp | [matrix](certificates/s10_16_3_witness_all.json) |
| stabilizer | [10,0](https://www.codetables.de/QECC.php?q=4&n=10&k=0) | 4 | 10 | 4 | additional state | [matrix](certificates/s10_1_4_witness_all.json) |
| stabilizer | [10,2](https://www.codetables.de/QECC.php?q=4&n=10&k=2) | 4 | 8 | 6 | table sharp | [matrix](certificates/s10_4_4_witness_all.json) |
| stabilizer | [11,5](https://www.codetables.de/QECC.php?q=4&n=11&k=5) | 3 | 6 | 6 | table sharp | [matrix](certificates/s11_32_3_witness_all.json) |
| stabilizer | [11,2](https://www.codetables.de/QECC.php?q=4&n=11&k=2) | 4 | 9 | 1 | table sharp | [matrix](certificates/s11_4_4_witness_all.json) |
| stabilizer | [11,0](https://www.codetables.de/QECC.php?q=4&n=11&k=0) | 5 | 11 | 5 | additional state | [matrix](certificates/s11_1_5_witness_all.json) |
| stabilizer | [11,1](https://www.codetables.de/QECC.php?q=4&n=11&k=1) | 5 | 10 | 6 | table sharp | [matrix](certificates/s11_2_5_witness_all.json) |
| stabilizer | [12,6](https://www.codetables.de/QECC.php?q=4&n=12&k=6) | 3 | 6 | 8 | table sharp | [matrix](certificates/s12_64_3_witness_all.json) |
| stabilizer | [12,4](https://www.codetables.de/QECC.php?q=4&n=12&k=4) | 4 | 8 | 6 | table sharp | [matrix](certificates/s12_16_4_witness_all.json) |
| stabilizer | [12,1](https://www.codetables.de/QECC.php?q=4&n=12&k=1) | 5 | 11 | 1 | table sharp | [matrix](certificates/s12_2_5_witness_all.json) |
| stabilizer | [12,0](https://www.codetables.de/QECC.php?q=4&n=12&k=0) | 6 | 12 | 6 | table sharp | [matrix](certificates/s12_1_6_witness_all.json) |
| stabilizer | [13,7](https://www.codetables.de/QECC.php?q=4&n=13&k=7) | 3 | 6 | 8 | table sharp | [matrix](certificates/s13_128_3_witness_all.json) |
| stabilizer | [13,4](https://www.codetables.de/QECC.php?q=4&n=13&k=4) | 4 | 9 | 1 | table sharp | [matrix](certificates/s13_16_4_witness_all.json) |
| stabilizer | [13,0](https://www.codetables.de/QECC.php?q=4&n=13&k=0) | 5 | 13 | 5 | additional state | [matrix](certificates/s13_1_5_witness_all.json) |
| stabilizer | [13,1](https://www.codetables.de/QECC.php?q=4&n=13&k=1) | 5 | 12 | 1 | table sharp | [matrix](certificates/s13_2_5_witness_all.json) |
| stabilizer | [14,8](https://www.codetables.de/QECC.php?q=4&n=14&k=8) | 3 | 6 | 10 | table sharp | [matrix](certificates/s14_256_3_witness_all.json) |
| stabilizer | [14,6](https://www.codetables.de/QECC.php?q=4&n=14&k=6) | 4 | 8 | 8 | table sharp | [matrix](certificates/s14_64_4_witness_all.json) |
| stabilizer | [14,2](https://www.codetables.de/QECC.php?q=4&n=14&k=2) | 5 | 12 | 6 | lower endpoint | [matrix](certificates/s14_4_5_witness_all.json) |
| stabilizer | [14,0](https://www.codetables.de/QECC.php?q=4&n=14&k=0) | 6 | 14 | 6 | table sharp | [matrix](certificates/s14_1_6_witness_all.json) |
| stabilizer | [15,9](https://www.codetables.de/QECC.php?q=4&n=15&k=9) | 3 | 6 | 10 | table sharp | [matrix](certificates/s15_512_3_witness_all.json) |
| stabilizer | [15,6](https://www.codetables.de/QECC.php?q=4&n=15&k=6) | 4 | 9 | 1 | table sharp | [matrix](certificates/s15_64_4_witness_all.json) |
| stabilizer | [15,3](https://www.codetables.de/QECC.php?q=4&n=15&k=3) | 5 | 12 | 8 | table sharp | [matrix](certificates/s15_8_5_witness_all.json) |
| stabilizer | [15,0](https://www.codetables.de/QECC.php?q=4&n=15&k=0) | 6 | 15 | 6 | table sharp | [matrix](certificates/s15_1_6_witness_all.json) |
| stabilizer | [16,10](https://www.codetables.de/QECC.php?q=4&n=16&k=10) | 3 | 6 | 12 | table sharp | [matrix](certificates/s16_1024_3_witness_all.json) |
| stabilizer | [16,7](https://www.codetables.de/QECC.php?q=4&n=16&k=7) | 4 | 9 | 8 | table sharp | [matrix](certificates/s16_128_4_witness_all.json) |
| stabilizer | [16,4](https://www.codetables.de/QECC.php?q=4&n=16&k=4) | 5 | 12 | 6 | lower endpoint | [matrix](certificates/s16_16_5_witness_all.json) |
| stabilizer | [16,0](https://www.codetables.de/QECC.php?q=4&n=16&k=0) | 6 | 16 | 6 | additional state | [matrix](certificates/s16_1_6_witness_all.json) |
| stabilizer | [16,2](https://www.codetables.de/QECC.php?q=4&n=16&k=2) | 6 | 14 | 8 | table sharp | [matrix](certificates/s16_4_6_witness_all.json) |
| stabilizer | [17,11](https://www.codetables.de/QECC.php?q=4&n=17&k=11) | 3 | 6 | 12 | table sharp | [matrix](certificates/s17_2048_3_witness_all.json) |
| stabilizer | [17,9](https://www.codetables.de/QECC.php?q=4&n=17&k=9) | 4 | 8 | 12 | table sharp | [matrix](certificates/s17_512_4_witness_all.json) |
| stabilizer | [17,4](https://www.codetables.de/QECC.php?q=4&n=17&k=4) | 5 | 13 | 1 | lower endpoint | [matrix](certificates/s17_16_5_witness_all.json) |
| stabilizer | [17,2](https://www.codetables.de/QECC.php?q=4&n=17&k=2) | 6 | 15 | 1 | lower endpoint | [matrix](certificates/s17_4_6_witness_all.json) |
| stabilizer | [17,0](https://www.codetables.de/QECC.php?q=4&n=17&k=0) | 7 | 17 | 7 | additional state | [matrix](certificates/s17_1_7_witness_all.json) |
| stabilizer | [17,1](https://www.codetables.de/QECC.php?q=4&n=17&k=1) | 7 | 16 | 8 | table sharp | [matrix](certificates/s17_2_7_witness_all.json) |
| stabilizer | [18,11](https://www.codetables.de/QECC.php?q=4&n=18&k=11) | 3 | 7 | 1 | table sharp | [matrix](certificates/s18_2048_3_witness_all.json) |
| stabilizer | [18,9](https://www.codetables.de/QECC.php?q=4&n=18&k=9) | 4 | 9 | 1 | table sharp | [matrix](certificates/s18_512_4_witness_all.json) |
| stabilizer | [18,6](https://www.codetables.de/QECC.php?q=4&n=18&k=6) | 5 | 12 | 10 | table sharp | [matrix](certificates/s18_64_5_witness_all.json) |
| stabilizer | [18,2](https://www.codetables.de/QECC.php?q=4&n=18&k=2) | 6 | 16 | 1 | lower endpoint | [matrix](certificates/s18_4_6_witness_all.json) |
| stabilizer | [18,1](https://www.codetables.de/QECC.php?q=4&n=18&k=1) | 7 | 17 | 1 | table sharp | [matrix](certificates/s18_2_7_witness_all.json) |
| stabilizer | [18,0](https://www.codetables.de/QECC.php?q=4&n=18&k=0) | 8 | 18 | 8 | table sharp | [matrix](certificates/s18_1_8_witness_all.json) |
| stabilizer | [19,12](https://www.codetables.de/QECC.php?q=4&n=19&k=12) | 3 | 7 | 11 | table sharp | [matrix](certificates/s19_4096_3_witness_all.json) |
| stabilizer | [19,9](https://www.codetables.de/QECC.php?q=4&n=19&k=9) | 4 | 10 | 1 | lower endpoint | [matrix](certificates/s19_512_4_witness_all.json) |
| stabilizer | [19,6](https://www.codetables.de/QECC.php?q=4&n=19&k=6) | 5 | 13 | 1 | lower endpoint | [matrix](certificates/s19_64_5_witness_all.json) |
| stabilizer | [19,2](https://www.codetables.de/QECC.php?q=4&n=19&k=2) | 6 | 17 | 1 | lower endpoint | [matrix](certificates/s19_4_6_witness_all.json) |
| stabilizer | [19,0](https://www.codetables.de/QECC.php?q=4&n=19&k=0) | 7 | 19 | 7 | additional state | [matrix](certificates/s19_1_7_witness_all.json) |
| stabilizer | [19,1](https://www.codetables.de/QECC.php?q=4&n=19&k=1) | 7 | 18 | 1 | table sharp | [matrix](certificates/s19_2_7_witness_all.json) |
| stabilizer | [20,13](https://www.codetables.de/QECC.php?q=4&n=20&k=13) | 3 | 7 | 11 | table sharp | [matrix](certificates/s20_8192_3_witness_all.json) |
| stabilizer | [20,10](https://www.codetables.de/QECC.php?q=4&n=20&k=10) | 4 | 10 | 10 | lower endpoint | [matrix](certificates/s20_1024_4_witness_all.json) |
| stabilizer | [20,6](https://www.codetables.de/QECC.php?q=4&n=20&k=6) | 5 | 14 | 1 | lower endpoint | [matrix](certificates/s20_64_5_witness_all.json) |
| stabilizer | [20,4](https://www.codetables.de/QECC.php?q=4&n=20&k=4) | 6 | 16 | 8 | lower endpoint | [matrix](certificates/s20_16_6_witness_all.json) |
| stabilizer | [20,1](https://www.codetables.de/QECC.php?q=4&n=20&k=1) | 7 | 19 | 1 | lower endpoint | [matrix](certificates/s20_2_7_witness_all.json) |
| stabilizer | [21,15](https://www.codetables.de/QECC.php?q=4&n=21&k=15) | 3 | 6 | 16 | table sharp | [matrix](certificates/s21_32768_3_witness_all.json) |
| stabilizer | [21,11](https://www.codetables.de/QECC.php?q=4&n=21&k=11) | 4 | 10 | 12 | lower endpoint | [matrix](certificates/s21_2048_4_witness_all.json) |
| stabilizer | [21,7](https://www.codetables.de/QECC.php?q=4&n=21&k=7) | 5 | 14 | 10 | lower endpoint | [matrix](certificates/s21_128_5_witness_all.json) |
| stabilizer | [21,5](https://www.codetables.de/QECC.php?q=4&n=21&k=5) | 6 | 16 | 9 | lower endpoint | [matrix](certificates/s21_32_6_witness_all.json) |
| stabilizer | [21,1](https://www.codetables.de/QECC.php?q=4&n=21&k=1) | 7 | 20 | 1 | lower endpoint | [matrix](certificates/s21_2_7_witness_all.json) |
| stabilizer | [22,15](https://www.codetables.de/QECC.php?q=4&n=22&k=15) | 3 | 7 | 13 | table sharp | [matrix](certificates/s22_32768_3_witness_all.json) |
| stabilizer | [22,12](https://www.codetables.de/QECC.php?q=4&n=22&k=12) | 4 | 10 | 12 | lower endpoint | [matrix](certificates/s22_4096_4_witness_all.json) |
| stabilizer | [22,8](https://www.codetables.de/QECC.php?q=4&n=22&k=8) | 5 | 14 | 10 | lower endpoint | [matrix](certificates/s22_256_5_witness_all.json) |
| stabilizer | [22,6](https://www.codetables.de/QECC.php?q=4&n=22&k=6) | 6 | 16 | 8 | lower endpoint | [matrix](certificates/s22_64_6_witness_all.json) |
| stabilizer | [22,2](https://www.codetables.de/QECC.php?q=4&n=22&k=2) | 7 | 20 | 8 | lower endpoint | [matrix](certificates/s22_4_7_witness_all.json) |
| stabilizer | [23,16](https://www.codetables.de/QECC.php?q=4&n=23&k=16) | 3 | 7 | 14 | table sharp | [matrix](certificates/s23_65536_3_witness_all.json) |
| stabilizer | [23,13](https://www.codetables.de/QECC.php?q=4&n=23&k=13) | 4 | 10 | 12 | lower endpoint | [matrix](certificates/s23_8192_4_witness_all.json) |
| stabilizer | [23,8](https://www.codetables.de/QECC.php?q=4&n=23&k=8) | 5 | 15 | 1 | lower endpoint | [matrix](certificates/s23_256_5_witness_all.json) |
| stabilizer | [23,6](https://www.codetables.de/QECC.php?q=4&n=23&k=6) | 6 | 17 | 1 | lower endpoint | [matrix](certificates/s23_64_6_witness_all.json) |
| stabilizer | [23,2](https://www.codetables.de/QECC.php?q=4&n=23&k=2) | 7 | 21 | 8 | lower endpoint | [matrix](certificates/s23_4_7_witness_all.json) |
| stabilizer | [24,17](https://www.codetables.de/QECC.php?q=4&n=24&k=17) | 3 | 7 | 15 | table sharp | [matrix](certificates/s24_131072_3_witness_all.json) |
| stabilizer | [24,14](https://www.codetables.de/QECC.php?q=4&n=24&k=14) | 4 | 10 | 14 | lower endpoint | [matrix](certificates/s24_16384_4_witness_all.json) |
| stabilizer | [24,10](https://www.codetables.de/QECC.php?q=4&n=24&k=10) | 5 | 14 | 10 | lower endpoint | [matrix](certificates/s24_1024_5_witness_all.json) |
| stabilizer | [24,6](https://www.codetables.de/QECC.php?q=4&n=24&k=6) | 6 | 18 | 12 | lower endpoint | [matrix](certificates/s24_64_6_witness_all.json) |
| stabilizer | [24,3](https://www.codetables.de/QECC.php?q=4&n=24&k=3) | 7 | 21 | 6 | lower endpoint | [matrix](certificates/s24_8_7_witness_all.json) |
| stabilizer | [25,18](https://www.codetables.de/QECC.php?q=4&n=25&k=18) | 3 | 7 | 15 | table sharp | [matrix](certificates/s25_262144_3_witness_all.json) |
| stabilizer | [25,15](https://www.codetables.de/QECC.php?q=4&n=25&k=15) | 4 | 10 | 14 | lower endpoint | [matrix](certificates/s25_32768_4_witness_all.json) |
| stabilizer | [25,11](https://www.codetables.de/QECC.php?q=4&n=25&k=11) | 5 | 14 | 12 | lower endpoint | [matrix](certificates/s25_2048_5_witness_all.json) |
| stabilizer | [25,6](https://www.codetables.de/QECC.php?q=4&n=25&k=6) | 6 | 19 | 1 | lower endpoint | [matrix](certificates/s25_64_6_witness_all.json) |
| stabilizer | [25,5](https://www.codetables.de/QECC.php?q=4&n=25&k=5) | 7 | 20 | 12 | lower endpoint | [matrix](certificates/s25_32_7_witness_all.json) |

## Full record inventory

Every entry below is N0. The mode specifies any further restriction. For general_quantum the dimension is K. For stabilizer and pure_stabilizer the index k is displayed, with $K=2^k$. “Point” is a relaxation witness only. “LP” includes an adjacent point for positive-dimensional code exclusions. “SDP” and “split” include a same-rank point. “Box” is the finite enumeration followed where necessary by a counting or conditional linear argument. “CSS” ranges over all rank splits, and “impurity” requires a low-weight stabilizer. The `ame` suffix gives the local dimension.

| Scope | Mode | D | n | K or k | d | Record | Result | Tag |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| stabilizer | all | 2 | 5 | 1 | 3 | [`s05_2_3_witness_all`](certificates/s05_2_3_witness_all.json) | exists | N0 |
| pure_stabilizer | pure | 2 | 6 | 1 | 3 | [`p06_2_3_sdp_pure`](certificates/p06_2_3_sdp_pure.json) | rank excluded, 16 blocks | N0 |
| stabilizer | all | 2 | 6 | 1 | 3 | [`s06_2_3_witness_all`](certificates/s06_2_3_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 6 | 0 | 4 | [`s06_1_4_witness_all`](certificates/s06_1_4_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 7 | 0 | 3 | [`s07_1_3_witness_all`](certificates/s07_1_3_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 7 | 1 | 3 | [`s07_2_3_witness_all`](certificates/s07_2_3_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 8 | 3 | 3 | [`s08_8_3_witness_all`](certificates/s08_8_3_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 8 | 0 | 4 | [`s08_1_4_witness_all`](certificates/s08_1_4_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 8 | 2 | 4 | [`q08_2_4_lp_all`](certificates/q08_2_4_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 8 | 1 | 5 | [`q08_1_5_lp_all`](certificates/q08_1_5_lp_all.json) | uniform state excluded | N0 |
| stabilizer | all | 2 | 9 | 3 | 3 | [`s09_8_3_witness_all`](certificates/s09_8_3_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 9 | 0 | 4 | [`s09_1_4_witness_all`](certificates/s09_1_4_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 9 | 2 | 4 | [`q09_2_4_lp_all`](certificates/q09_2_4_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 9 | 1 | 5 | [`q09_1_5_lp_all`](certificates/q09_1_5_lp_all.json) | uniform state excluded | N0 |
| stabilizer | all | 2 | 10 | 4 | 3 | [`s10_16_3_witness_all`](certificates/s10_16_3_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 10 | 0 | 4 | [`s10_1_4_witness_all`](certificates/s10_1_4_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 10 | 2 | 4 | [`s10_4_4_witness_all`](certificates/s10_4_4_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 10 | 1 | 5 | [`q10_1_5_lp_all`](certificates/q10_1_5_lp_all.json) | uniform state excluded | N0 |
| stabilizer | all | 2 | 11 | 5 | 3 | [`s11_32_3_witness_all`](certificates/s11_32_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 11 | 43 | 3 | [`q11_43_3_sdp_all`](certificates/q11_43_3_sdp_all.json) | rank excluded, 42 blocks | N0 |
| stabilizer | all | 2 | 11 | 2 | 4 | [`s11_4_4_witness_all`](certificates/s11_4_4_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 11 | 0 | 5 | [`s11_1_5_witness_all`](certificates/s11_1_5_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 11 | 1 | 5 | [`s11_2_5_witness_all`](certificates/s11_2_5_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 11 | 3 | 5 | [`q11_3_5_lp_all`](certificates/q11_3_5_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 11 | 1 | 6 | [`q11_1_6_lp_all`](certificates/q11_1_6_lp_all.json) | uniform state excluded | N0 |
| stabilizer | all | 2 | 12 | 6 | 3 | [`s12_64_3_witness_all`](certificates/s12_64_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 12 | 90 | 3 | [`q12_90_3_lp_all`](certificates/q12_90_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 12 | 4 | 4 | [`s12_16_4_witness_all`](certificates/s12_16_4_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 12 | 21 | 4 | [`q12_21_4_lp_all`](certificates/q12_21_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 12 | 1 | 5 | [`s12_2_5_witness_all`](certificates/s12_2_5_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 12 | 0 | 6 | [`s12_1_6_witness_all`](certificates/s12_1_6_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 12 | 2 | 6 | [`q12_2_6_lp_all`](certificates/q12_2_6_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 12 | 1 | 7 | [`q12_1_7_lp_all`](certificates/q12_1_7_lp_all.json) | uniform state excluded | N0 |
| general_quantum | all | 3 | 12 | 1 | 7 | [`q12_1_7_ame3_all`](certificates/q12_1_7_ame3_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 13 | 7 | 3 | [`s13_128_3_witness_all`](certificates/s13_128_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 13 | 205 | 3 | [`q13_205_3_lp_all`](certificates/q13_205_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 13 | 4 | 4 | [`s13_16_4_witness_all`](certificates/s13_16_4_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 13 | 41 | 4 | [`q13_41_4_lp_all`](certificates/q13_41_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 13 | 0 | 5 | [`s13_1_5_witness_all`](certificates/s13_1_5_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 13 | 1 | 5 | [`s13_2_5_witness_all`](certificates/s13_2_5_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 13 | 4 | 5 | [`q13_4_5_lp_all`](certificates/q13_4_5_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 13 | 1 | 6 | [`q13_1_6_sdp_all`](certificates/q13_1_6_sdp_all.json) | uniform state excluded, 56 blocks | N0 |
| general_quantum | all | 2 | 13 | 1 | 7 | [`q13_1_7_ame2_all`](certificates/q13_1_7_ame2_all.json) | AME excluded | N0 |
| general_quantum | all | 3 | 13 | 1 | 7 | [`q13_1_7_ame3_all`](certificates/q13_1_7_ame3_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 14 | 8 | 3 | [`s14_256_3_witness_all`](certificates/s14_256_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 14 | 296 | 3 | [`q14_296_3_split_all`](certificates/q14_296_3_split_all.json) | rank excluded, 64 blocks | N0 |
| general_quantum | all | 2 | 14 | 325 | 3 | [`q14_325_3_lp_all`](certificates/q14_325_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 14 | 6 | 4 | [`s14_64_4_witness_all`](certificates/s14_64_4_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 14 | 103 | 4 | [`q14_103_4_lp_all`](certificates/q14_103_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 14 | 2 | 5 | [`s14_4_5_witness_all`](certificates/s14_4_5_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 14 | 3 | 5 | [`s14_8_5_box_all`](certificates/s14_8_5_box_all.json) | excluded | N0 |
| stabilizer | css | 2 | 14 | 3 | 5 | [`s14_8_5_css_css`](certificates/s14_8_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 14 | 8 | 5 | [`q14_8_5_point_all`](certificates/q14_8_5_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 14 | 10 | 5 | [`q14_10_5_sdp_all`](certificates/q14_10_5_sdp_all.json) | rank excluded, 64 blocks | N0 |
| general_quantum | all | 2 | 14 | 11 | 5 | [`q14_11_5_lp_all`](certificates/q14_11_5_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 14 | 0 | 6 | [`s14_1_6_witness_all`](certificates/s14_1_6_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 14 | 2 | 6 | [`q14_2_6_lp_all`](certificates/q14_2_6_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 14 | 1 | 7 | [`q14_1_7_lp_all`](certificates/q14_1_7_lp_all.json) | uniform state excluded | N0 |
| general_quantum | all | 3 | 14 | 1 | 8 | [`q14_1_8_ame3_all`](certificates/q14_1_8_ame3_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 15 | 9 | 3 | [`s15_512_3_witness_all`](certificates/s15_512_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 15 | 581 | 3 | [`q15_581_3_lp_all`](certificates/q15_581_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 15 | 6 | 4 | [`s15_64_4_witness_all`](certificates/s15_64_4_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 15 | 7 | 4 | [`s15_128_4_box_all`](certificates/s15_128_4_box_all.json) | excluded | N0 |
| general_quantum | all | 2 | 15 | 139 | 4 | [`q15_139_4_sdp_all`](certificates/q15_139_4_sdp_all.json) | rank excluded, 72 blocks | N0 |
| general_quantum | all | 2 | 15 | 151 | 4 | [`q15_151_4_lp_all`](certificates/q15_151_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 15 | 3 | 5 | [`s15_8_5_witness_all`](certificates/s15_8_5_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 15 | 19 | 5 | [`q15_19_5_lp_all`](certificates/q15_19_5_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 15 | 0 | 6 | [`s15_1_6_witness_all`](certificates/s15_1_6_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 15 | 2 | 6 | [`q15_2_6_lp_all`](certificates/q15_2_6_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 15 | 1 | 7 | [`q15_1_7_lp_all`](certificates/q15_1_7_lp_all.json) | uniform state excluded | N0 |
| general_quantum | all | 2 | 15 | 1 | 8 | [`q15_1_8_ame2_all`](certificates/q15_1_8_ame2_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 16 | 10 | 3 | [`s16_1024_3_witness_all`](certificates/s16_1024_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 16 | 1171 | 3 | [`q16_1171_3_sdp_all`](certificates/q16_1171_3_sdp_all.json) | rank excluded, 81 blocks | N0 |
| general_quantum | all | 2 | 16 | 1261 | 3 | [`q16_1261_3_lp_all`](certificates/q16_1261_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 16 | 7 | 4 | [`s16_128_4_witness_all`](certificates/s16_128_4_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 16 | 8 | 4 | [`s16_256_4_sdp_all`](certificates/s16_256_4_sdp_all.json) | rank excluded, 81 blocks | N0 |
| general_quantum | all | 2 | 16 | 257 | 4 | [`q16_257_4_lp_all`](certificates/q16_257_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 16 | 4 | 5 | [`s16_16_5_witness_all`](certificates/s16_16_5_witness_all.json) | exists | N0 |
| stabilizer | impure | 2 | 16 | 5 | 5 | [`s16_32_5_box_impure`](certificates/s16_32_5_box_impure.json) | impure excluded | N0 |
| stabilizer | css | 2 | 16 | 5 | 5 | [`s16_32_5_css_css`](certificates/s16_32_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 16 | 32 | 5 | [`q16_32_5_point_all`](certificates/q16_32_5_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 16 | 43 | 5 | [`q16_43_5_lp_all`](certificates/q16_43_5_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 16 | 0 | 6 | [`s16_1_6_witness_all`](certificates/s16_1_6_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 16 | 2 | 6 | [`s16_4_6_witness_all`](certificates/s16_4_6_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 16 | 7 | 6 | [`q16_7_6_lp_all`](certificates/q16_7_6_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 16 | 1 | 7 | [`q16_1_7_lp_all`](certificates/q16_1_7_lp_all.json) | uniform state excluded | N0 |
| general_quantum | all | 3 | 16 | 1 | 9 | [`q16_1_9_ame3_all`](certificates/q16_1_9_ame3_all.json) | AME excluded | N0 |
| general_quantum | all | 4 | 16 | 1 | 9 | [`q16_1_9_ame4_all`](certificates/q16_1_9_ame4_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 17 | 11 | 3 | [`s17_2048_3_witness_all`](certificates/s17_2048_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 17 | 2146 | 3 | [`q17_2146_3_lp_all`](certificates/q17_2146_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 17 | 9 | 4 | [`s17_512_4_witness_all`](certificates/s17_512_4_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 17 | 513 | 4 | [`q17_513_4_lp_all`](certificates/q17_513_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 17 | 4 | 5 | [`s17_16_5_witness_all`](certificates/s17_16_5_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 17 | 5 | 5 | [`s17_32_5_css_css`](certificates/s17_32_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 17 | 32 | 5 | [`q17_32_5_point_all`](certificates/q17_32_5_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 17 | 60 | 5 | [`q17_60_5_sdp_all`](certificates/q17_60_5_sdp_all.json) | rank excluded, 90 blocks | N0 |
| stabilizer | css | 2 | 17 | 6 | 5 | [`s17_64_5_css_css`](certificates/s17_64_5_css_css.json) | CSS excluded | N0 |
| stabilizer | impure | 2 | 17 | 6 | 5 | [`s17_64_5_impurity_impure`](certificates/s17_64_5_impurity_impure.json) | impure excluded | N0 |
| general_quantum | all | 2 | 17 | 64 | 5 | [`q17_64_5_point_all`](certificates/q17_64_5_point_all.json) | LP point | N0 |
| stabilizer | all | 2 | 17 | 6 | 5 | [`s17_64_5_sdp_all`](certificates/s17_64_5_sdp_all.json) | rank excluded, 90 blocks | N0 |
| pure_stabilizer | pure | 2 | 17 | 6 | 5 | [`p17_64_5_sdp_pure`](certificates/p17_64_5_sdp_pure.json) | rank excluded, 90 blocks | N0 |
| general_quantum | all | 2 | 17 | 72 | 5 | [`q17_72_5_lp_all`](certificates/q17_72_5_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 17 | 2 | 6 | [`s17_4_6_witness_all`](certificates/s17_4_6_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 17 | 3 | 6 | [`s17_8_6_css_css`](certificates/s17_8_6_css_css.json) | CSS excluded | N0 |
| stabilizer | impure | 2 | 17 | 3 | 6 | [`s17_8_6_impurity_impure`](certificates/s17_8_6_impurity_impure.json) | impure excluded | N0 |
| general_quantum | all | 2 | 17 | 8 | 6 | [`q17_8_6_point_all`](certificates/q17_8_6_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 17 | 9 | 6 | [`q17_9_6_lp_all`](certificates/q17_9_6_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 17 | 0 | 7 | [`s17_1_7_witness_all`](certificates/s17_1_7_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 17 | 1 | 7 | [`s17_2_7_witness_all`](certificates/s17_2_7_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 17 | 3 | 7 | [`q17_3_7_lp_all`](certificates/q17_3_7_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 17 | 1 | 8 | [`q17_1_8_lp_all`](certificates/q17_1_8_lp_all.json) | uniform state excluded | N0 |
| general_quantum | all | 2 | 17 | 1 | 9 | [`q17_1_9_ame2_all`](certificates/q17_1_9_ame2_all.json) | AME excluded | N0 |
| general_quantum | all | 3 | 17 | 1 | 9 | [`q17_1_9_ame3_all`](certificates/q17_1_9_ame3_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 18 | 11 | 3 | [`s18_2048_3_witness_all`](certificates/s18_2048_3_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 18 | 12 | 3 | [`s18_4096_3_sdp_all`](certificates/s18_4096_3_sdp_all.json) | rank excluded, 100 blocks | N0 |
| general_quantum | all | 2 | 18 | 4097 | 3 | [`q18_4097_3_lp_all`](certificates/q18_4097_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 18 | 9 | 4 | [`s18_512_4_witness_all`](certificates/s18_512_4_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 18 | 922 | 4 | [`q18_922_4_split_all`](certificates/q18_922_4_split_all.json) | rank excluded, 100 blocks | N0 |
| general_quantum | all | 2 | 18 | 987 | 4 | [`q18_987_4_lp_all`](certificates/q18_987_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 18 | 6 | 5 | [`s18_64_5_witness_all`](certificates/s18_64_5_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 18 | 114 | 5 | [`q18_114_5_lp_all`](certificates/q18_114_5_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 18 | 2 | 6 | [`s18_4_6_witness_all`](certificates/s18_4_6_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 18 | 3 | 6 | [`s18_8_6_css_css`](certificates/s18_8_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 18 | 8 | 6 | [`q18_8_6_point_all`](certificates/q18_8_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 18 | 4 | 6 | [`s18_16_6_css_css`](certificates/s18_16_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 18 | 16 | 6 | [`q18_16_6_point_all`](certificates/q18_16_6_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 18 | 23 | 6 | [`q18_23_6_lp_all`](certificates/q18_23_6_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 18 | 1 | 7 | [`s18_2_7_witness_all`](certificates/s18_2_7_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 18 | 3 | 7 | [`q18_3_7_lp_all`](certificates/q18_3_7_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 18 | 0 | 8 | [`s18_1_8_witness_all`](certificates/s18_1_8_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 18 | 1 | 9 | [`q18_1_9_lp_all`](certificates/q18_1_9_lp_all.json) | uniform state excluded | N0 |
| general_quantum | all | 2 | 18 | 1 | 10 | [`q18_1_10_ame2_all`](certificates/q18_1_10_ame2_all.json) | AME excluded | N0 |
| general_quantum | all | 3 | 18 | 1 | 10 | [`q18_1_10_ame3_all`](certificates/q18_1_10_ame3_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 19 | 12 | 3 | [`s19_4096_3_witness_all`](certificates/s19_4096_3_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 19 | 13 | 3 | [`s19_8192_3_box_all`](certificates/s19_8192_3_box_all.json) | excluded | N0 |
| general_quantum | all | 2 | 19 | 8427 | 3 | [`q19_8427_3_lp_all`](certificates/q19_8427_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 19 | 9 | 4 | [`s19_512_4_witness_all`](certificates/s19_512_4_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 19 | 10 | 4 | [`s19_1024_4_css_css`](certificates/s19_1024_4_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 19 | 1024 | 4 | [`q19_1024_4_point_all`](certificates/q19_1024_4_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 19 | 1805 | 4 | [`q19_1805_4_lp_all`](certificates/q19_1805_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 19 | 6 | 5 | [`s19_64_5_witness_all`](certificates/s19_64_5_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 19 | 7 | 5 | [`s19_128_5_css_css`](certificates/s19_128_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 19 | 128 | 5 | [`q19_128_5_point_all`](certificates/q19_128_5_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 19 | 250 | 5 | [`q19_250_5_split_all`](certificates/q19_250_5_split_all.json) | rank excluded, 110 blocks | N0 |
| general_quantum | all | 2 | 19 | 277 | 5 | [`q19_277_5_lp_all`](certificates/q19_277_5_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 19 | 2 | 6 | [`s19_4_6_witness_all`](certificates/s19_4_6_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 19 | 3 | 6 | [`s19_8_6_css_css`](certificates/s19_8_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 19 | 8 | 6 | [`q19_8_6_point_all`](certificates/q19_8_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 19 | 4 | 6 | [`s19_16_6_css_css`](certificates/s19_16_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 19 | 16 | 6 | [`q19_16_6_point_all`](certificates/q19_16_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 19 | 5 | 6 | [`s19_32_6_css_css`](certificates/s19_32_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 19 | 32 | 6 | [`q19_32_6_point_all`](certificates/q19_32_6_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 19 | 48 | 6 | [`q19_48_6_lp_all`](certificates/q19_48_6_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 19 | 0 | 7 | [`s19_1_7_witness_all`](certificates/s19_1_7_witness_all.json) | exists | N0 |
| stabilizer | all | 2 | 19 | 1 | 7 | [`s19_2_7_witness_all`](certificates/s19_2_7_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 19 | 4 | 7 | [`q19_4_7_lp_all`](certificates/q19_4_7_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 19 | 1 | 8 | [`q19_1_8_sdp_all`](certificates/q19_1_8_sdp_all.json) | uniform state excluded, 110 blocks | N0 |
| general_quantum | all | 2 | 19 | 1 | 10 | [`q19_1_10_ame2_all`](certificates/q19_1_10_ame2_all.json) | AME excluded | N0 |
| general_quantum | all | 3 | 19 | 1 | 10 | [`q19_1_10_ame3_all`](certificates/q19_1_10_ame3_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 20 | 13 | 3 | [`s20_8192_3_witness_all`](certificates/s20_8192_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 20 | 15214 | 3 | [`q20_15214_3_lp_all`](certificates/q20_15214_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 20 | 10 | 4 | [`s20_1024_4_witness_all`](certificates/s20_1024_4_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 20 | 11 | 4 | [`s20_2048_4_css_css`](certificates/s20_2048_4_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 20 | 2048 | 4 | [`q20_2048_4_point_all`](certificates/q20_2048_4_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 20 | 4026 | 4 | [`q20_4026_4_lp_all`](certificates/q20_4026_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 20 | 6 | 5 | [`s20_64_5_witness_all`](certificates/s20_64_5_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 20 | 7 | 5 | [`s20_128_5_css_css`](certificates/s20_128_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 20 | 128 | 5 | [`q20_128_5_point_all`](certificates/q20_128_5_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 20 | 8 | 5 | [`s20_256_5_css_css`](certificates/s20_256_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 20 | 256 | 5 | [`q20_256_5_point_all`](certificates/q20_256_5_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 20 | 433 | 5 | [`q20_433_5_lp_all`](certificates/q20_433_5_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 20 | 4 | 6 | [`s20_16_6_witness_all`](certificates/s20_16_6_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 20 | 5 | 6 | [`s20_32_6_css_css`](certificates/s20_32_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 20 | 32 | 6 | [`q20_32_6_point_all`](certificates/q20_32_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 20 | 6 | 6 | [`s20_64_6_css_css`](certificates/s20_64_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 20 | 64 | 6 | [`q20_64_6_point_all`](certificates/q20_64_6_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 20 | 125 | 6 | [`q20_125_6_lp_all`](certificates/q20_125_6_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 20 | 1 | 7 | [`s20_2_7_witness_all`](certificates/s20_2_7_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 20 | 2 | 7 | [`s20_4_7_css_css`](certificates/s20_4_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 20 | 4 | 7 | [`q20_4_7_point_all`](certificates/q20_4_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 20 | 3 | 7 | [`s20_8_7_css_css`](certificates/s20_8_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 20 | 8 | 7 | [`q20_8_7_point_all`](certificates/q20_8_7_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 20 | 12 | 7 | [`q20_12_7_lp_all`](certificates/q20_12_7_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 20 | 1 | 11 | [`q20_1_11_ame2_all`](certificates/q20_1_11_ame2_all.json) | AME excluded | N0 |
| general_quantum | all | 3 | 20 | 1 | 11 | [`q20_1_11_ame3_all`](certificates/q20_1_11_ame3_all.json) | AME excluded | N0 |
| general_quantum | all | 4 | 20 | 1 | 11 | [`q20_1_11_ame4_all`](certificates/q20_1_11_ame4_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 21 | 15 | 3 | [`s21_32768_3_witness_all`](certificates/s21_32768_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 21 | 32769 | 3 | [`q21_32769_3_lp_all`](certificates/q21_32769_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 21 | 11 | 4 | [`s21_2048_4_witness_all`](certificates/s21_2048_4_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 21 | 12 | 4 | [`s21_4096_4_css_css`](certificates/s21_4096_4_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 21 | 4096 | 4 | [`q21_4096_4_point_all`](certificates/q21_4096_4_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 21 | 7169 | 4 | [`q21_7169_4_lp_all`](certificates/q21_7169_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 21 | 7 | 5 | [`s21_128_5_witness_all`](certificates/s21_128_5_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 21 | 8 | 5 | [`s21_256_5_css_css`](certificates/s21_256_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 21 | 256 | 5 | [`q21_256_5_point_all`](certificates/q21_256_5_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 21 | 9 | 5 | [`s21_512_5_css_css`](certificates/s21_512_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 21 | 512 | 5 | [`q21_512_5_point_all`](certificates/q21_512_5_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 21 | 785 | 5 | [`q21_785_5_lp_all`](certificates/q21_785_5_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 21 | 5 | 6 | [`s21_32_6_witness_all`](certificates/s21_32_6_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 21 | 6 | 6 | [`s21_64_6_css_css`](certificates/s21_64_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 21 | 64 | 6 | [`q21_64_6_point_all`](certificates/q21_64_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 21 | 7 | 6 | [`s21_128_6_css_css`](certificates/s21_128_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 21 | 128 | 6 | [`q21_128_6_point_all`](certificates/q21_128_6_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 21 | 202 | 6 | [`q21_202_6_lp_all`](certificates/q21_202_6_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 21 | 1 | 7 | [`s21_2_7_witness_all`](certificates/s21_2_7_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 21 | 2 | 7 | [`s21_4_7_css_css`](certificates/s21_4_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 21 | 4 | 7 | [`q21_4_7_point_all`](certificates/q21_4_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 21 | 3 | 7 | [`s21_8_7_css_css`](certificates/s21_8_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 21 | 8 | 7 | [`q21_8_7_point_all`](certificates/q21_8_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 21 | 4 | 7 | [`s21_16_7_css_css`](certificates/s21_16_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 21 | 16 | 7 | [`q21_16_7_point_all`](certificates/q21_16_7_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 21 | 22 | 7 | [`q21_22_7_lp_all`](certificates/q21_22_7_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 21 | 1 | 11 | [`q21_1_11_ame2_all`](certificates/q21_1_11_ame2_all.json) | AME excluded | N0 |
| general_quantum | all | 3 | 21 | 1 | 11 | [`q21_1_11_ame3_all`](certificates/q21_1_11_ame3_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 22 | 15 | 3 | [`s22_32768_3_witness_all`](certificates/s22_32768_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 22 | 56434 | 3 | [`q22_56434_3_lp_all`](certificates/q22_56434_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 22 | 12 | 4 | [`s22_4096_4_witness_all`](certificates/s22_4096_4_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 22 | 13 | 4 | [`s22_8192_4_css_css`](certificates/s22_8192_4_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 22 | 8192 | 4 | [`q22_8192_4_point_all`](certificates/q22_8192_4_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 22 | 16385 | 4 | [`q22_16385_4_lp_all`](certificates/q22_16385_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 22 | 8 | 5 | [`s22_256_5_witness_all`](certificates/s22_256_5_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 22 | 9 | 5 | [`s22_512_5_css_css`](certificates/s22_512_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 22 | 512 | 5 | [`q22_512_5_point_all`](certificates/q22_512_5_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 22 | 10 | 5 | [`s22_1024_5_css_css`](certificates/s22_1024_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 22 | 1024 | 5 | [`q22_1024_5_point_all`](certificates/q22_1024_5_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 22 | 1711 | 5 | [`q22_1711_5_lp_all`](certificates/q22_1711_5_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 22 | 6 | 6 | [`s22_64_6_witness_all`](certificates/s22_64_6_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 22 | 7 | 6 | [`s22_128_6_css_css`](certificates/s22_128_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 22 | 128 | 6 | [`q22_128_6_point_all`](certificates/q22_128_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 22 | 8 | 6 | [`s22_256_6_css_css`](certificates/s22_256_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 22 | 256 | 6 | [`q22_256_6_point_all`](certificates/q22_256_6_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 22 | 385 | 6 | [`q22_385_6_lp_all`](certificates/q22_385_6_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 22 | 2 | 7 | [`s22_4_7_witness_all`](certificates/s22_4_7_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 22 | 3 | 7 | [`s22_8_7_css_css`](certificates/s22_8_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 22 | 8 | 7 | [`q22_8_7_point_all`](certificates/q22_8_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 22 | 4 | 7 | [`s22_16_7_css_css`](certificates/s22_16_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 22 | 16 | 7 | [`q22_16_7_point_all`](certificates/q22_16_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 22 | 5 | 7 | [`s22_32_7_css_css`](certificates/s22_32_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 22 | 32 | 7 | [`q22_32_7_point_all`](certificates/q22_32_7_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 22 | 57 | 7 | [`q22_57_7_lp_all`](certificates/q22_57_7_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 22 | 1 | 12 | [`q22_1_12_ame2_all`](certificates/q22_1_12_ame2_all.json) | AME excluded | N0 |
| general_quantum | all | 3 | 22 | 1 | 12 | [`q22_1_12_ame3_all`](certificates/q22_1_12_ame3_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 23 | 16 | 3 | [`s23_65536_3_witness_all`](certificates/s23_65536_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 23 | 105586 | 3 | [`q23_105586_3_lp_all`](certificates/q23_105586_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 23 | 13 | 4 | [`s23_8192_4_witness_all`](certificates/s23_8192_4_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 23 | 14 | 4 | [`s23_16384_4_css_css`](certificates/s23_16384_4_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 23 | 16384 | 4 | [`q23_16384_4_point_all`](certificates/q23_16384_4_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 23 | 26949 | 4 | [`q23_26949_4_lp_all`](certificates/q23_26949_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 23 | 8 | 5 | [`s23_256_5_witness_all`](certificates/s23_256_5_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 23 | 9 | 5 | [`s23_512_5_css_css`](certificates/s23_512_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 23 | 512 | 5 | [`q23_512_5_point_all`](certificates/q23_512_5_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 23 | 10 | 5 | [`s23_1024_5_css_css`](certificates/s23_1024_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 23 | 1024 | 5 | [`q23_1024_5_point_all`](certificates/q23_1024_5_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 23 | 11 | 5 | [`s23_2048_5_css_css`](certificates/s23_2048_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 23 | 2048 | 5 | [`q23_2048_5_point_all`](certificates/q23_2048_5_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 23 | 2817 | 5 | [`q23_2817_5_lp_all`](certificates/q23_2817_5_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 23 | 6 | 6 | [`s23_64_6_witness_all`](certificates/s23_64_6_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 23 | 7 | 6 | [`s23_128_6_css_css`](certificates/s23_128_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 23 | 128 | 6 | [`q23_128_6_point_all`](certificates/q23_128_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 23 | 8 | 6 | [`s23_256_6_css_css`](certificates/s23_256_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 23 | 256 | 6 | [`q23_256_6_point_all`](certificates/q23_256_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 23 | 9 | 6 | [`s23_512_6_css_css`](certificates/s23_512_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 23 | 512 | 6 | [`q23_512_6_point_all`](certificates/q23_512_6_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 23 | 792 | 6 | [`q23_792_6_lp_all`](certificates/q23_792_6_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 23 | 2 | 7 | [`s23_4_7_witness_all`](certificates/s23_4_7_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 23 | 3 | 7 | [`s23_8_7_css_css`](certificates/s23_8_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 23 | 8 | 7 | [`q23_8_7_point_all`](certificates/q23_8_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 23 | 4 | 7 | [`s23_16_7_css_css`](certificates/s23_16_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 23 | 16 | 7 | [`q23_16_7_point_all`](certificates/q23_16_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 23 | 5 | 7 | [`s23_32_7_css_css`](certificates/s23_32_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 23 | 32 | 7 | [`q23_32_7_point_all`](certificates/q23_32_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 23 | 6 | 7 | [`s23_64_7_css_css`](certificates/s23_64_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 23 | 64 | 7 | [`q23_64_7_point_all`](certificates/q23_64_7_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 23 | 86 | 7 | [`q23_86_7_lp_all`](certificates/q23_86_7_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 23 | 1 | 12 | [`q23_1_12_ame2_all`](certificates/q23_1_12_ame2_all.json) | AME excluded | N0 |
| general_quantum | all | 3 | 23 | 1 | 12 | [`q23_1_12_ame3_all`](certificates/q23_1_12_ame3_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 24 | 17 | 3 | [`s24_131072_3_witness_all`](certificates/s24_131072_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 24 | 220753 | 3 | [`q24_220753_3_lp_all`](certificates/q24_220753_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 24 | 14 | 4 | [`s24_16384_4_witness_all`](certificates/s24_16384_4_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 24 | 15 | 4 | [`s24_32768_4_css_css`](certificates/s24_32768_4_css_css.json) | CSS excluded | N0 |
| stabilizer | impure | 2 | 24 | 15 | 4 | [`s24_32768_4_impurity_impure`](certificates/s24_32768_4_impurity_impure.json) | impure excluded | N0 |
| general_quantum | all | 2 | 24 | 32768 | 4 | [`q24_32768_4_point_all`](certificates/q24_32768_4_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 24 | 49153 | 4 | [`q24_49153_4_lp_all`](certificates/q24_49153_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 24 | 10 | 5 | [`s24_1024_5_witness_all`](certificates/s24_1024_5_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 24 | 11 | 5 | [`s24_2048_5_css_css`](certificates/s24_2048_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 24 | 2048 | 5 | [`q24_2048_5_point_all`](certificates/q24_2048_5_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 24 | 12 | 5 | [`s24_4096_5_css_css`](certificates/s24_4096_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 24 | 4096 | 5 | [`q24_4096_5_point_all`](certificates/q24_4096_5_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 24 | 5820 | 5 | [`q24_5820_5_lp_all`](certificates/q24_5820_5_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 24 | 6 | 6 | [`s24_64_6_witness_all`](certificates/s24_64_6_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 24 | 7 | 6 | [`s24_128_6_css_css`](certificates/s24_128_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 24 | 128 | 6 | [`q24_128_6_point_all`](certificates/q24_128_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 24 | 8 | 6 | [`s24_256_6_css_css`](certificates/s24_256_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 24 | 256 | 6 | [`q24_256_6_point_all`](certificates/q24_256_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 24 | 9 | 6 | [`s24_512_6_css_css`](certificates/s24_512_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 24 | 512 | 6 | [`q24_512_6_point_all`](certificates/q24_512_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 24 | 10 | 6 | [`s24_1024_6_css_css`](certificates/s24_1024_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 24 | 1024 | 6 | [`q24_1024_6_point_all`](certificates/q24_1024_6_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 24 | 1256 | 6 | [`q24_1256_6_lp_all`](certificates/q24_1256_6_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 24 | 3 | 7 | [`s24_8_7_witness_all`](certificates/s24_8_7_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 24 | 4 | 7 | [`s24_16_7_css_css`](certificates/s24_16_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 24 | 16 | 7 | [`q24_16_7_point_all`](certificates/q24_16_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 24 | 5 | 7 | [`s24_32_7_css_css`](certificates/s24_32_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 24 | 32 | 7 | [`q24_32_7_point_all`](certificates/q24_32_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 24 | 6 | 7 | [`s24_64_7_css_css`](certificates/s24_64_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 24 | 64 | 7 | [`q24_64_7_point_all`](certificates/q24_64_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 24 | 7 | 7 | [`s24_128_7_css_css`](certificates/s24_128_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 24 | 128 | 7 | [`q24_128_7_point_all`](certificates/q24_128_7_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 24 | 140 | 7 | [`q24_140_7_lp_all`](certificates/q24_140_7_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 24 | 1 | 13 | [`q24_1_13_ame2_all`](certificates/q24_1_13_ame2_all.json) | AME excluded | N0 |
| general_quantum | all | 3 | 24 | 1 | 13 | [`q24_1_13_ame3_all`](certificates/q24_1_13_ame3_all.json) | AME excluded | N0 |
| general_quantum | all | 4 | 24 | 1 | 13 | [`q24_1_13_ame4_all`](certificates/q24_1_13_ame4_all.json) | AME excluded | N0 |
| stabilizer | all | 2 | 25 | 18 | 3 | [`s25_262144_3_witness_all`](certificates/s25_262144_3_witness_all.json) | exists | N0 |
| general_quantum | all | 2 | 25 | 396129 | 3 | [`q25_396129_3_lp_all`](certificates/q25_396129_3_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 25 | 15 | 4 | [`s25_32768_4_witness_all`](certificates/s25_32768_4_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 25 | 16 | 4 | [`s25_65536_4_css_css`](certificates/s25_65536_4_css_css.json) | CSS excluded | N0 |
| stabilizer | impure | 2 | 25 | 16 | 4 | [`s25_65536_4_impurity_impure`](certificates/s25_65536_4_impurity_impure.json) | impure excluded | N0 |
| general_quantum | all | 2 | 25 | 65536 | 4 | [`q25_65536_4_point_all`](certificates/q25_65536_4_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 25 | 99190 | 4 | [`q25_99190_4_lp_all`](certificates/q25_99190_4_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 25 | 11 | 5 | [`s25_2048_5_witness_all`](certificates/s25_2048_5_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 25 | 12 | 5 | [`s25_4096_5_css_css`](certificates/s25_4096_5_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 25 | 4096 | 5 | [`q25_4096_5_point_all`](certificates/q25_4096_5_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 25 | 13 | 5 | [`s25_8192_5_css_css`](certificates/s25_8192_5_css_css.json) | CSS excluded | N0 |
| stabilizer | impure | 2 | 25 | 13 | 5 | [`s25_8192_5_impurity_impure`](certificates/s25_8192_5_impurity_impure.json) | impure excluded | N0 |
| general_quantum | all | 2 | 25 | 8192 | 5 | [`q25_8192_5_point_all`](certificates/q25_8192_5_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 25 | 10178 | 5 | [`q25_10178_5_lp_all`](certificates/q25_10178_5_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 25 | 6 | 6 | [`s25_64_6_witness_all`](certificates/s25_64_6_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 25 | 7 | 6 | [`s25_128_6_css_css`](certificates/s25_128_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 25 | 128 | 6 | [`q25_128_6_point_all`](certificates/q25_128_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 25 | 8 | 6 | [`s25_256_6_css_css`](certificates/s25_256_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 25 | 256 | 6 | [`q25_256_6_point_all`](certificates/q25_256_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 25 | 9 | 6 | [`s25_512_6_css_css`](certificates/s25_512_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 25 | 512 | 6 | [`q25_512_6_point_all`](certificates/q25_512_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 25 | 10 | 6 | [`s25_1024_6_css_css`](certificates/s25_1024_6_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 25 | 1024 | 6 | [`q25_1024_6_point_all`](certificates/q25_1024_6_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 25 | 11 | 6 | [`s25_2048_6_css_css`](certificates/s25_2048_6_css_css.json) | CSS excluded | N0 |
| stabilizer | impure | 2 | 25 | 11 | 6 | [`s25_2048_6_impurity_impure`](certificates/s25_2048_6_impurity_impure.json) | impure excluded | N0 |
| general_quantum | all | 2 | 25 | 2048 | 6 | [`q25_2048_6_point_all`](certificates/q25_2048_6_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 25 | 2406 | 6 | [`q25_2406_6_lp_all`](certificates/q25_2406_6_lp_all.json) | rank excluded | N0 |
| stabilizer | all | 2 | 25 | 5 | 7 | [`s25_32_7_witness_all`](certificates/s25_32_7_witness_all.json) | exists | N0 |
| stabilizer | css | 2 | 25 | 6 | 7 | [`s25_64_7_css_css`](certificates/s25_64_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 25 | 64 | 7 | [`q25_64_7_point_all`](certificates/q25_64_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 25 | 7 | 7 | [`s25_128_7_css_css`](certificates/s25_128_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 25 | 128 | 7 | [`q25_128_7_point_all`](certificates/q25_128_7_point_all.json) | LP point | N0 |
| stabilizer | css | 2 | 25 | 8 | 7 | [`s25_256_7_css_css`](certificates/s25_256_7_css_css.json) | CSS excluded | N0 |
| general_quantum | all | 2 | 25 | 256 | 7 | [`q25_256_7_point_all`](certificates/q25_256_7_point_all.json) | LP point | N0 |
| general_quantum | all | 2 | 25 | 358 | 7 | [`q25_358_7_lp_all`](certificates/q25_358_7_lp_all.json) | rank excluded | N0 |
| general_quantum | all | 2 | 25 | 1 | 13 | [`q25_1_13_ame2_all`](certificates/q25_1_13_ame2_all.json) | AME excluded | N0 |
| general_quantum | all | 3 | 25 | 1 | 13 | [`q25_1_13_ame3_all`](certificates/q25_1_13_ame3_all.json) | AME excluded | N0 |
| general_quantum | all | 4 | 25 | 1 | 13 | [`q25_1_13_ame4_all`](certificates/q25_1_13_ame4_all.json) | AME excluded | N0 |
