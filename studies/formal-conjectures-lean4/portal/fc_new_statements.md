# New declarations from the FC tree

The Formal Conjectures Authors, Apache-2.0. Extracted declaration headers, with proofs omitted. See FC_LICENSE.

## [FormalConjectures/Arxiv/1709.08119/MaximumTangleCrossingNumber.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/1709.08119/MaximumTangleCrossingNumber.lean)

```lean
@[category research open, question value, AMS 5 92]
theorem maximum_crossing_number (n : ℕ) (hn : 1 ≤ n) :
    (∀ T : Tanglegram (Fin n), ∃ L : T.Layout,
      L.crossingCount ≤ maximum_crossing_number.answer n) ∧
    ∃ T : Tanglegram (Fin n), ∀ L : T.Layout,
      maximum_crossing_number.answer n ≤ L.crossingCount 
```

## [FormalConjectures/Arxiv/1901.03883/PolynomiallyBoundedUchiyama.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/1901.03883/PolynomiallyBoundedUchiyama.lean)

```lean
@[category research open, question, AMS 47]
theorem uchiyama_criterion_polynomially_bounded :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : H →L[ℂ] H) (X : H →L[ℂ] H2),
      PolyBounded T → Function.Injective X → DenseRange X → ShiftIntertwines T X →
      (∃ c > 0, ∀ l : ℂ, ‖l‖ < 1 → ∃ x : H, ‖x‖ ≤ 1 ∧
        c / Real.sqrt (1 - ‖l‖ ^ 2) ≤ ‖∑' n, X x n * l ^ n‖) →
      ∃ Y : H ≃L[ℂ] H2, ShiftIntertwines T Y 
```

## [FormalConjectures/Arxiv/1907.07733/QuantumMDS.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/1907.07733/QuantumMDS.lean)

```lean
@[category research open, AMS 81 94]
theorem quantum_mds (p : ℕ) [Finite F] [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k d : ℕ) :
    p.Prime → 3 ≤ d → IsStabilizerQMDS p C k d → WithinBound (Nat.card F) n k d 
```

## [FormalConjectures/Arxiv/1908.03647/BoundaryConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/1908.03647/BoundaryConjecture.lean)

```lean
@[category research open, AMS 15]
theorem boundary_conjecture (n : ℕ) (hn : 0 < n) {z : ℂ} (hz : z ∈ frontier (eigenvalueRegion n)) :
    ∃ (σ τ : Equiv.Perm (Fin n)) (t : ℝ), t ∈ Set.Icc 0 1 ∧
      z ∈ spectrum ℂ (t • σ.permMatrix ℂ + (1 - t) • τ.permMatrix ℂ) 
```

## [FormalConjectures/Arxiv/2005.02797/ZeroPermanent.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2005.02797/ZeroPermanent.lean)

```lean
@[category research open, AMS 15 60]
theorem vu_permanent : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
    (permanentProbability n 0 : ℝ) ≤ Real.exp (-c * n) 

@[category research solved, AMS 15 60]
theorem vu_permanent.variants.exponential : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ x : ℤ,
    (permanentProbability n x : ℝ) ≤ Real.exp (-c * n) 

@[category research solved, AMS 5 15]
theorem vu_permanent.variants.zero_probability_iff {n : ℕ} (hn : 0 < n) :
    permanentProbability n 0 = 0 ↔ ∃ k : ℕ, n + 1 = 2 ^ k 
```

## [FormalConjectures/Arxiv/2010.01789/ShiftedExponentials.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2010.01789/ShiftedExponentials.lean)

```lean
@[category research open, AMS 11]
theorem two_pow_add_five_composite_almost_all :
    {n : ℕ | (2 ^ n + 5).Prime}.HasDensity 0 
```

## [FormalConjectures/Arxiv/2010.14273/DominationGame.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2010.14273/DominationGame.lean)

```lean
@[category research open, AMS 5 91]
theorem rall_half_conjecture (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsTraceable G) :
    gameDominationNumber G ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ 

@[category research open, AMS 5 91]
theorem half_conjecture_min_degree_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ v, 2 ≤ G.degree v) :
    gameDominationNumber G ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ 
```

## [FormalConjectures/Arxiv/2011.07097/FKSConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2011.07097/FKSConjecture.lean)

```lean
@[category research open, AMS 5]
theorem fks_conjecture {V : Type*} [DecidableEq V] (E : Finset (Finset V))
    (hE : ∀ e ∈ E, e.Nonempty) (x w : Finset V → ℝ)
    (hx : ∀ e ∈ E, 0 ≤ x e) (hw : ∀ e ∈ E, 0 ≤ w e)
    (hxv : ∀ v : V, ∑ e ∈ E with v ∈ e, x e ≤ 1) :
    ∃ M ⊆ E, (M : Set (Finset V)).PairwiseDisjoint id ∧
      ∑ e ∈ E, w e * x e ≤ ∑ e ∈ M, ((e.card : ℝ) - 1 + 1 / e.card) * w e 
```

## [FormalConjectures/Arxiv/2012.05075/NumericalSemigroupGenus.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2012.05075/NumericalSemigroupGenus.lean)

```lean
@[category research open, AMS 11 20]
theorem numSemigroups_fibonacci_lt (g : ℕ) (hg : 2 < g) :
    numSemigroups (g - 1) + numSemigroups (g - 2) < numSemigroups g 
```

## [FormalConjectures/Arxiv/2103.14594/CommutatorTraces.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2103.14594/CommutatorTraces.lean)

```lean
@[category research open, AMS 11 20]
theorem admissible_not_trace_iff :
    {t : ℤ | IsAdmissible t ∧ t ∉ traceSet} = {-1006, -1726, -2558, -4718} 
```

## [FormalConjectures/Arxiv/2108.03664/TrottNumbers.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2108.03664/TrottNumbers.lean)

```lean
@[category research open, AMS 11]
theorem trott_numbers_disjoint (b b' : ℕ) (hb : 2 ≤ b) (hb' : 2 ≤ b') (hne : b ≠ b') :
    trottNumbers b ∩ trottNumbers b' = ∅ 
```

## [FormalConjectures/Arxiv/2205.12017/WeakSequenceability.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2205.12017/WeakSequenceability.lean)

```lean
@[category research open, AMS 5 20]
theorem weak_sequenceable (t : ℕ) (ht : 0 < t) (A : Finset G) (h0 : 0 ∉ A) (hk : t < A.card) :
    IsWeakSequenceable t A 
```

## [FormalConjectures/Arxiv/2207.00045/PillaiGaussianLines.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2207.00045/PillaiGaussianLines.lean)

```lean
@[category research open, AMS 11]
theorem gL_unbounded (N : ℕ) :
    ∃ α δ : GaussianInt, IsPrimitiveLine α δ ∧ ∀ n < N, ∀ k : ℤ, ¬ IsPillaiRun α δ n k 

@[category research open, AMS 11]
theorem GL_unbounded (N : ℕ) :
    ∃ α δ : GaussianInt, IsPrimitiveLine α δ ∧ ∃ n ≥ N, ∀ k : ℤ, ¬ IsPillaiRun α δ n k 
```

## [FormalConjectures/Arxiv/2208.08809/LocalIrregularity2Multigraphs.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2208.08809/LocalIrregularity2Multigraphs.lean)

```lean
@[category research open, AMS 5]
theorem local_irregularity_two_multigraphs (G : SimpleGraph V) (hG : G.Connected)
    (hK2 : Fintype.card V ≠ 2) :
    ∃ c : Sym2 V → Fin 2 → Fin 2, IsLocallyIrregularColouring G c 
```

## [FormalConjectures/Arxiv/2209.08507/SteadySquareFreeWords.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2209.08507/SteadySquareFreeWords.lean)

```lean
@[category research open, AMS 5 68]
theorem steady_words_from_lists (A : ℕ → Finset ℕ) (hA : ∀ i, (A i).card = 4) (n : ℕ) :
    ∃ w : List ℕ, w.length = n ∧ (∀ (i : ℕ) (h : i < w.length), w[i] ∈ A i) ∧ IsSteady w 
```

## [FormalConjectures/Arxiv/2212.03100/MultiplicityRyserBrualdiStein.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2212.03100/MultiplicityRyserBrualdiStein.lean)

```lean
@[category research open, AMS 5]
theorem multiplicity_ryser_brualdi_stein (n : ℕ) (L : LatinSquare n) (a : Fin n → ℕ)
    (ha : ∑ c, a c = n - 1) :
    ∃ M : Finset (Fin n × Fin n), IsCellMatching M ∧
      ∀ c, (M.filter fun x => L.mat x.1 x.2 = c).card = a c 
```

## [FormalConjectures/Arxiv/2302.00757/AperyLikeFourTerm.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2302.00757/AperyLikeFourTerm.lean)

```lean
@[category research open, AMS 11]
theorem T_supercongruence :
    ∃ t : ℕ → ℤ, (∀ n, (t n : ℚ) = T n) ∧
      ∀ p ∈ ({2, 59, 5581} : Set ℕ), ∀ n : ℕ, 0 < n → t (p * n) ≡ t n [ZMOD (p : ℤ) ^ 2] 
```

## [FormalConjectures/Arxiv/2302.04986/HittingMaximumStableSets.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2302.04986/HittingMaximumStableSets.lean)

```lean
@[category research open, AMS 5]
theorem eta_bounded_of_isAcyclic :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      H.IsAcyclic → ∃ f : ℕ → ℕ, IsEtaBoundedBy H f 
```

## [FormalConjectures/Arxiv/2304.14167/SumIntersectingFamilies.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2304.14167/SumIntersectingFamilies.lean)

```lean
@[category research open, AMS 5 11]
theorem sum_intersecting_card_le (n : ℕ) (ℱ : Finset (Finset ℕ))
    (hsub : ℱ ⊆ (Finset.Icc 1 n).powerset) (h : IsSumIntersecting ℱ) :
    4 * ℱ.card ≤ 2 ^ n 
```

## [FormalConjectures/Arxiv/2401.00270/BCCPrimes.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2401.00270/BCCPrimes.lean)

```lean
@[category research open, AMS 11]
theorem infinite_bcc_primes : {p : ℕ | IsBCCPrime p}.Infinite 

@[category research open, AMS 11]
theorem bcc_primes_asymptotic :
    (fun x : ℕ => ({p : ℕ | p ≤ x ∧ IsBCCPrime p}.ncard : ℝ)) ~[atTop]
      fun x : ℕ => bccConstant * ∫ t in (2 : ℝ)..x, Real.log t ^ (-(3 / 2 : ℝ)) 
```

## [FormalConjectures/Arxiv/2407.05827/ReedConjectureDigraphs.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2407.05827/ReedConjectureDigraphs.lean)

```lean
@[category research open, AMS 5]
theorem dichromatic_number_le (D : Digraph V) (hD : ∀ v, ¬ D.Adj v v) :
    ∃ c : V → Fin ⌈(deltaTilde D + 1 + bicliqueNumber D) / 2⌉₊,
      ∀ i, D.IsAcyclicSet {v | c v = i} 
```

## [FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean)

```lean
@[category research open, AMS 5 11]
theorem oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n 
```

## [FormalConjectures/Arxiv/2409.04042/RamseyTuranK3K6.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2409.04042/RamseyTuranK3K6.lean)

```lean
@[category research open, AMS 5]
theorem ramsey_turan_k3_k6_upper_bound :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n),
        (∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧ (G \ R).CliqueFree 6) →
        (G.indepNum : ℝ) ≤ δ * n →
        (G.edgeFinset.card : ℝ) ≤ (5 / 12 + δ / 2 + 2 * δ ^ 2 + ε) * n ^ 2 
```

## [FormalConjectures/Arxiv/2409.14621/HypercubeDomination.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2409.14621/HypercubeDomination.lean)

```lean
@[category research open, AMS 5 94]
theorem hypercube_dominationNumber_lt_double (m n : ℕ)
    (hl : 2 ^ m ≤ n) (hu : n + 3 ≤ 2 ^ (m + 1)) :
    (hypercube (n + 1)).dominationNumber < 2 * (hypercube n).dominationNumber 
```

## [FormalConjectures/Arxiv/2412.05750/CoprimeBurattiHorakRosa.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2412.05750/CoprimeBurattiHorakRosa.lean)

```lean
@[category research open, AMS 5]
theorem buratti_horak_rosa (v : ℕ) (hv : 0 < v) (L : Multiset ℕ) (hL : Multiset.card L = v - 1)
    (hsupp : ∀ x ∈ L, 1 ≤ x ∧ x ≤ v / 2)
    (hdiv : ∀ d, d ∣ v → Multiset.card (L.filter (d ∣ ·)) ≤ v - d) :
    Realizable v L 

@[category research open, AMS 5]
theorem coprime_buratti_horak_rosa (v : ℕ) (hv : 0 < v) (L : Multiset ℕ)
    (hL : Multiset.card L = v - 1) (hsupp : ∀ x ∈ L, 1 ≤ x ∧ x ≤ v / 2)
    (hcop : ∀ x ∈ L, Nat.Coprime v x) :
    Realizable v L 
```

## [FormalConjectures/Arxiv/2501.03754/PerfectPowersRepelPartitionNumbers.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2501.03754/PerfectPowersRepelPartitionNumbers.lean)

```lean
@[category research open, AMS 5 11]
theorem partition_not_perfect_power (n : ℕ) (hn : 1 < n) (k : ℕ) (hk : 1 < k) :
    ¬ ∃ m : ℕ, Nat.card (Nat.Partition n) = m ^ k 

@[category research open, AMS 5 11]
theorem finite_partition_near_perfect_power (k : ℕ) (hk : 1 < k) (d : ℕ) :
    {n : ℕ | distToPower k n ≤ d}.Finite 
```

## [FormalConjectures/Arxiv/2501.13670/TanglegramReconstruction.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2501.13670/TanglegramReconstruction.lean)

```lean
@[category research open, question, AMS 5 92]
theorem reconstruction :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ T U : Tanglegram (Fin n),
      T.HasSameMultideck U → T.Isomorphic U 
```

## [FormalConjectures/Arxiv/2502.11929/PrimeDivisorsOrbitX2Minus1.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2502.11929/PrimeDivisorsOrbitX2Minus1.lean)

```lean
@[category research open, question, AMS 11 37]
theorem primeDivisorsOfOrbit_injective :
    ∀ n m : ℕ, 2 ≤ n → 2 ≤ m → (¬ ∃ a : ℕ, 2 ≤ a ∧ n = a ^ 2 - 1) →
      (¬ ∃ a : ℕ, 2 ≤ a ∧ m = a ^ 2 - 1) →
      primeDivisorsOfOrbit n = primeDivisorsOfOrbit m → n = m 
```

## [FormalConjectures/Arxiv/2503.12223/PosetSaturation.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2503.12223/PosetSaturation.lean)

```lean
@[category research open, AMS 5 6]
theorem satStar_bounded_or_ge (P : Type) [PartialOrder P] [Fintype P] [Nonempty P] :
    (∃ C : ℕ, ∀ n, satStar n P ≤ C) ∨ ∀ n, n + 1 ≤ satStar n P 

@[category research open, AMS 5 6]
theorem satStar_le_linear (P : Type) [PartialOrder P] [Fintype P] [Nonempty P] :
    ∃ C : ℕ, ∀ n, 0 < n → satStar n P ≤ C * n 
```

## [FormalConjectures/Arxiv/2504.10927/NIPLocalRingsHenselian.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2504.10927/NIPLocalRingsHenselian.lean)

```lean
@[category research open, AMS 3 13]
theorem nip_localRing_henselian (R : Type) [CommRing R] [IsLocalRing R]
    (h : letI := FirstOrder.Ring.compatibleRingOfRing R; IsNIP Language.ring R) :
    HenselianLocalRing R 
```

## [FormalConjectures/Arxiv/2505.02767/SunSeriesForOneOverPi.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2505.02767/SunSeriesForOneOverPi.lean)

```lean
@[category research open, AMS 11 40]
theorem sun_series_one_eleventh :
    HasSum (fun k : ℕ ↦ (7 * k + 1) * S 2 k (1 / 11) / 9 ^ k)
      (5445 / (104 * √39 * π)) 

@[category research open, AMS 11 40]
theorem sun_series_one_eighteenth :
    HasSum (fun k : ℕ ↦ (1365 * k + 181) * S 2 k (1 / 18) / 16 ^ k)
      (1377 / (√2 * π)) 
```

## [FormalConjectures/Arxiv/2505.13639/Z2FreeZInSL3Z.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2505.13639/Z2FreeZInSL3Z.lean)

```lean
@[category research open, question, AMS 20]
theorem exists_subgroup_z2_free_z_sl3z :
    ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ),
      Nonempty (H ≃* (Monoid.Coprod (Multiplicative (ℤ × ℤ)) (Multiplicative ℤ))) 
```

## [FormalConjectures/Arxiv/2506.00360/TilingTranspositions.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2506.00360/TilingTranspositions.lean)

```lean
@[category research open, AMS 5 20]
theorem not_exists_tiling_T (n : ℕ) (hn : 4 ≤ n) :
    ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (T n) Y 

@[category research open, AMS 5 20]
theorem not_exists_tiling_Tstar (n : ℕ) (hn : 4 ≤ n) :
    ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (Tstar n) Y 
```

## [FormalConjectures/Arxiv/2510.00020/FermatPolynomialsIrreducible.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2510.00020/FermatPolynomialsIrreducible.lean)

```lean
@[category research open, question, AMS 11 12]
theorem irreducible_K :
    ∀ (a : ℚ), a ≠ 0 → a ≠ 1 → a ≠ -1 → ∀ n : ℕ, 1 < n → Irreducible (K a n) 
```

## [FormalConjectures/Arxiv/2510.15919/SymmetricSpread.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2510.15919/SymmetricSpread.lean)

```lean
@[category research open, AMS 15]
theorem fallat_xing (n : ℕ) (hn : 2 ≤ n) (a b : ℝ) (hab : a < b) :
    HasRankTwoMaximizer n a b 

@[category research solved, AMS 15]
theorem fallat_xing.variants.order_two {a b : ℝ} (hab : a < b) :
    HasRankTwoMaximizer 2 a b 
```

## [FormalConjectures/Arxiv/2511.19744/TodaPrimes.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2511.19744/TodaPrimes.lean)

```lean
@[category research open, question, AMS 11]
theorem exists_todaPrime : ∀ n : ℕ, 0 < n → ∃ p, IsTodaPrime n p 

@[category research open, AMS 11]
theorem exists_two_todaPrimes (n : ℕ) (hn : 0 < n) :
    ∃ p q, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q 
```

## [FormalConjectures/Arxiv/2512.22413/SierpinskiH1.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2512.22413/SierpinskiH1.lean)

```lean
@[category research open, AMS 11]
theorem sierpinski_hypothesis_H1 (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
    ∃ p, p.Prime ∧ (k - 1) * n < p ∧ p ≤ k * n 
```

## [FormalConjectures/Arxiv/2603.29973/TrinomialSeries.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2603.29973/TrinomialSeries.lean)

```lean
@[category research open, AMS 11 33]
theorem series_one : HasSum
    (fun k : ℕ => (24 * k + 5 : ℝ) / ((76 : ℝ) ^ 2) ^ k *
      (((Nat.centralBinom k : ℤ) * T k 1 (-12) * T (2 * k) 8 (-3) : ℤ) : ℝ))
    (√(38 * (120 + 73 * √3)) / (6 * π)) 

@[category research open, AMS 11 33]
theorem series_two : HasSum
    (fun k : ℕ => (585 * k + 136 : ℝ) / (-(85 : ℝ) ^ 2) ^ k *
      (((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9) : ℤ) : ℝ))
    (85 * √255 / (6 * π)) 

@[category research open, AMS 11 33]
theorem series_three : HasSum
    (fun k : ℕ => (16 * k + 3 : ℝ) / (-(202 : ℝ) ^ 2) ^ k *
      (((Nat.centralBinom k : ℤ) * T k 19 (-20) * T (2 * k) 9 (-5) : ℤ) : ℝ))
    (43 * √101 / (75 * π)) 

@[category research open, AMS 11]
theorem integrality_one (n : ℕ) (hn : 1 < n) : ∃ z : ℤ, 0 < z ∧
    ∑ k ∈ Finset.range n, (24 * k + 5 : ℤ) * 76 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 1 (-12) * T (2 * k) 8 (-3)) =
    (n * Nat.centralBinom n : ℤ) * z 

@[category research open, AMS 11]
theorem integrality_two (n : ℕ) (hn : 0 < n) : ∃ z : ℤ, 0 < z ∧
    ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (585 * k + 136) * 85 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9)) =
    (2 * n * Nat.centralBinom n : ℤ) * z 
```

## [FormalConjectures/Arxiv/2604.23188/AbelianSquares.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2604.23188/AbelianSquares.lean)

```lean
@[category research open, AMS 5 68]
theorem fici_saarela_abelian_squares (w : List Bool) :
    ((w.length / 4 : ℕ) : ℕ∞) ≤ (abelianSquareFactors w).encard 
```

## [FormalConjectures/Arxiv/2608.25989/LeeConstants.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2608.25989/LeeConstants.lean)

```lean
@[category research open, question value, AMS 15 47]
theorem sharp_lee_constant {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) {m : ℕ} (hm : 0 < m) :
    IsLUB (⋃ n : ℕ, leeRatios p m (n + 1)) (sharp_lee_constant.answer p m) 

@[category research open, question value, AMS 15 47]
theorem sharp_lee_constant.variants.fixed_dimension {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsLUB (leeRatios p m n) (fixed_dimension.answer p m n) 
```

## [FormalConjectures/Arxiv/2609.30302/CouplesAreForever.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2609.30302/CouplesAreForever.lean)

```lean
@[category research open, question, AMS 5 91]
theorem couples_are_forever_eventually_periodic :
    ∃ p, 0 < p ∧ ∃ N, ∀ n ≥ N, grundy (n + p) = grundy n 
```

## [FormalConjectures/Arxiv/2611.21726/HolographicSuperbalance.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/2611.21726/HolographicSuperbalance.lean)

```lean
@[category research open, question, AMS 5 52 81]
theorem exists_non_superbalanced_facet_witness :
    ∃ (n : ℕ) (G : BoundaryWeightedGraph (Fin n) (Fin 7))
      (a b : Fin 7) (c : Finset (Fin 7) → ℝ),
      a ≠ b ∧ IsValidInequality c ∧
      0 < entropyPairing c (bellEntropy a b) ∧
      entropyPairing c G.entropy = 0 ∧
      0 < mutualInformation G.entropy a b 
```

## [FormalConjectures/Arxiv/math.0207197/VTOptimality.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Arxiv/math.0207197/VTOptimality.lean)

```lean
@[category research open, AMS 5 94]
theorem vtZero_optimal (n : ℕ) :
    CorrectsSingleDeletion (vtZero n) ∧
      ∀ C : Finset (Fin n → Bool), CorrectsSingleDeletion C → C.card ≤ (vtZero n).card 
```

## [FormalConjectures/ErdosProblems/1143.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1143.lean)

```lean
@[category research open, question value, AMS 11]
theorem erdos_1143 (α : ℝ) (hα : 3 ≤ α) :
    (fun u ↦ (extremal α u : ℝ)) =Θ[atTop] erdos_1143.answer α 

@[category research solved, AMS 11]
theorem erdos_1143.variants.lower (P : Finset ℕ) (k M : ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ p ≤ M) (hk : 2 * M ≤ k) : 4 * P.card ≤ (F P k) ^ 2 

@[category research solved, AMS 11]
theorem erdos_1143.variants.short (α : ℝ) (hα : 2 ≤ α) (hα' : α < 3)
    (u : ℕ) (hu : 0 < u) : extremal α u = ⌈2 * Real.sqrt u⌉₊ 

@[category research solved, AMS 11]
theorem erdos_1143.variants.ruzsa (r : ℕ) (hr : 3 ≤ r) :
    (fun u ↦ (extremal r u : ℝ)) =O[atTop]
      fun u ↦ ((u : ℝ) * Real.log u) ^ (1 - (r : ℝ)⁻¹) 
```

## [FormalConjectures/ErdosProblems/1153.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/1153.lean)

```lean
@[category research solved, question, AMS 41, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000196"]
theorem erdos_1153 :
    ∀ a b : ℝ,
      -1 ≤ a → a < b → b ≤ 1 →
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, 2 ≤ N ∧
          ∀ n : ℕ, N ≤ n → ∀ nodes : NodeFamily n,
            ∃ x ∈ Set.Icc a b,
              (2 / Real.pi - ε) * Real.log (n : ℝ) < lebesgueFunction nodes x 
```

## [FormalConjectures/ErdosProblems/27.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/27.lean)

```lean
@[category research solved, AMS 11, question]
theorem erdos_27 : ¬ (∃ C > (1 : ℝ), ∀ ε > (0 : ℝ), ∀ N ≥ 1, ∃ (S : Finset ℕ) (a : ℕ → ℕ),
      (∀ n ∈ S, N ≤ n ∧ (n : ℝ) ≤ C * N) ∧ IsAlmostCovering ε S a) 
```

## [FormalConjectures/ErdosProblems/531.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/531.lean)

```lean
@[category research open, question value, AMS 5 11]
theorem erdos_531 : (fun k ↦ (F k : ℝ)) =Θ[atTop] erdos_531.answer 

@[category research solved, AMS 5 11]
theorem erdos_531.variants.folkman (k : ℕ) : ∃ N, Forces k N 

@[category research solved, AMS 5 11]
theorem erdos_531.variants.erdos_spencer :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (c * k ^ 2 / Real.log k) ≤ F k 

@[category research solved, AMS 5 11]
theorem erdos_531.variants.bentw (k : ℕ) (hk : 2 ≤ k) :
    (2 : ℝ) ^ ((2 : ℝ) ^ ((k : ℝ) - 1) / k) ≤ F k 
```

## [FormalConjectures/ErdosProblems/631.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/631.lean)

```lean
@[category research solved, question, AMS 5]
theorem erdos_631.parts.i :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hG : HasPlanarDrawing G),
      G.listChromaticNumber ≤ 5 

@[category research solved, question, AMS 5]
theorem erdos_631.parts.ii :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), HasPlanarDrawing G ∧ G.listChromaticNumber = 5 
```

## [FormalConjectures/ErdosProblems/638.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/638.lean)

```lean
@[category research solved, question, AMS 3 5]
theorem erdos_638.{u} :
    ¬ ∀ S : (n : ℕ) → Set (SimpleGraph (Fin n)), IsoClosed S → FiniteRamseyRich S →
      ∀ C : Type u, Infinite C → ∃ (V : Type (u + 1)) (G : SimpleGraph V),
        FiniteSubgraphsIn S G ∧ ArrowsTriangle G C 

@[category research solved, question, AMS 3 5]
theorem erdos_638.variants.subgraph_closed.{u} :
    ¬ ∀ S : (n : ℕ) → Set (SimpleGraph (Fin n)), SubgraphClosed S → FiniteRamseyRich S →
      ∀ C : Type u, Infinite C → ∃ (V : Type (u + 1)) (G : SimpleGraph V),
        FiniteSubgraphsIn S G ∧ ArrowsTriangle G C 
```

## [FormalConjectures/ErdosProblems/956.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/956.lean)

```lean
@[category research solved, question, AMS 5 52, formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-04-000008&version=1"]
theorem erdos_956 :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 + c) < (h n : ℝ) 

@[category research solved, AMS 5 52, formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-04-000008&version=1"]
theorem erdos_956.variants.omega_four_thirds :
    ∀ n : ℕ, 80 ≤ n → (1 / 26 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) < (h n : ℝ) 

@[category research solved, AMS 5 52, formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-04-000008&version=1"]
theorem erdos_956.variants.eventual_two_fifths :
    ∀ᶠ n : ℕ in atTop, (2 / 5 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) < (h n : ℝ) 

@[category research solved, AMS 5 52]
theorem erdos_956.variants.erdos_pach_upper :
    (fun n : ℕ ↦ (h n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((4 : ℝ) / 3) 

@[category research solved, AMS 5 52]
theorem erdos_956.variants.valtr_theta :
    (fun n : ℕ ↦ (h n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((4 : ℝ) / 3) 
```

## [FormalConjectures/GreensOpenProblems/11.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/11.lean)

```lean
@[category research solved, question, AMS 5 11]
theorem green_11_i :
    ∃ c > (0 : ℝ), (fun N ↦ (r IsSquareMinusOne N : ℝ)) ≪
      fun N ↦ N * Real.exp (-(Real.log (Real.log N) ^ c)) 

@[category research solved, AMS 5 11]
theorem green_11_i.variants.iterated_log :
    ∃ m : ℕ, (fun N ↦ (r IsSquareMinusOne N : ℝ)) ≪
      fun N ↦ N / Real.log^[m] (N : ℝ) 

@[category research open, question, AMS 5 11]
theorem green_11_ii :
    ∃ c > (0 : ℝ), (fun N ↦ (r IsPrimeMinusOne N : ℝ)) ≪
      fun N ↦ N * Real.exp (-(Real.log (Real.log N) ^ c)) 

@[category research solved, AMS 5 11]
theorem green_11_ii.variants.tao_teravainen :
    ∃ c > (0 : ℝ), (fun N ↦ (r IsPrimeMinusOne N : ℝ)) ≪
      fun N ↦ N * Real.exp (-(Real.log (Real.log (Real.log N)) ^ c)) 
```

## [FormalConjectures/GreensOpenProblems/8.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/8.lean)

```lean
@[category research open, question, AMS 5 11]
theorem green_8 :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ ε ∈ Set.Ioc 0 (1 / 2 : ℝ),
      RemovalBound ε (K / (Real.log ε⁻¹) ^ c) 

@[category research solved, AMS 5 11]
theorem green_8.variants.qualitative :
    ∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), RemovalBound ε η 

@[category research solved, AMS 5 11]
theorem green_8.variants.fox_tower :
    ∃ K > (0 : ℕ), ∀ k : ℕ,
      RemovalBound (1 / (twoTower (K * (k + 1)) : ℝ)) (1 / (2 : ℝ) ^ k) 

@[category research solved, AMS 5 11]
theorem green_8.variants.behrend_lower :
    ∃ C > (0 : ℝ), ∀ M : ℕ, ∃ N ≥ max M 2, ∃ A ⊆ Finset.Icc 1 N,
      schurCount A ≤ N ∧
        (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (minDeletions A : ℝ) 
```

## [FormalConjectures/GreensOpenProblems/80.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/80.lean)

```lean
@[category research open, question value, AMS 20]
theorem green_80 :
    Computable green_80.answer ∧
      ∀ (K : ℕ), 1 ≤ K → ∀ (G : Type*) [Group G] (A : Finset G),
        IsApproximateSubgroup (K : ℝ) (A : Set G) → HasStructure A (green_80.answer K) 

@[category research solved, AMS 20]
theorem green_80.variants.qualitative :
    ∀ (K : ℕ), 1 ≤ K → ∃ B : ℕ, ∀ (G : Type*) [Group G] (A : Finset G),
      IsApproximateSubgroup (K : ℝ) (A : Set G) → HasStructure A B 
```

## [FormalConjectures/GreensOpenProblems/89.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/89.lean)

```lean
@[category research open, question, AMS 5 11]
theorem green_89 :
    ∃ C > (0 : ℝ), ∃ k : ℕ, 0 < k ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsCodimBound ε (C * ε⁻¹ ^ k) 

@[category research solved, AMS 5 11]
theorem green_89.variants.exponential :
    ∃ C > (0 : ℝ), ∃ k : ℕ, 0 < k ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsCodimBound ε ((2 : ℝ) ^ (C * ε⁻¹ ^ k)) 

@[category research solved, AMS 5 11]
theorem green_89.variants.majority_lower_bound :
    ∃ c > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ε ∈ Set.Ioo (0 : ℝ) δ, ∃ n : ℕ, Odd n ∧
      ∀ V : Submodule (ZMod 2) (𝔽₂ n),
        IsCodimOneStable {x | n < 2 * (Finset.univ.filter fun i ↦ x i = 1).card} V ε →
          c / ε ≤ ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) 
```

## [FormalConjectures/GreensOpenProblems/90.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/GreensOpenProblems/90.lean)

```lean
@[category research solved, AMS 11]
theorem green_90.variants.construction (K : Nat.Primes → ℕ+)
    (hK : (fun p ↦ (K p : ℝ)) =o[primesAtTop] (fun p ↦ Real.log (p : ℝ))) :
    AdmitsAlmostInvariantSets K 

@[category research solved, AMS 11]
theorem green_90.variants.obstruction (c : ℝ) (hc : 0 < c) :
    ∃ ε > (0 : ℝ), ∀ᶠ (p : Nat.Primes) in primesAtTop, ∀ (K : ℕ+) (A : Finset (ZMod p)),
      c * Real.log (p : ℝ) ≤ (K : ℝ) → |(A.card : ℝ) / (p : ℝ) - 1 / 2| ≤ ε →
      ε < (maxAffineError A K : ℝ) / (p : ℝ) 

@[category research solved, question value, AMS 11]
theorem green_90 (K : Nat.Primes → ℕ+) : AdmitsAlmostInvariantSets K ↔ green_90.answer K 
```

## [FormalConjectures/HilbertProblems/7.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/HilbertProblems/7.lean)

```lean
@[category research solved, AMS 11]
theorem hilbert_7th_problem
  (a b : ℂ)
  (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
  (hb : IsAlgebraic ℚ b) (hb' : ∀ q : ℚ, (q : ℂ) ≠ b) :
  ∀ w : ℂ, Complex.exp w = a → Transcendental ℚ (Complex.exp (b * w)) 

@[category research solved, AMS 11]
theorem hilbert_7th_problem_real
  (a b : ℝ)
  (ha : IsAlgebraic ℚ a) (ha0 : 0 < a) (ha1 : a ≠ 1)
  (hb : IsAlgebraic ℚ b) (hb' : Irrational b) :
  Transcendental ℚ (a ^ b) 
```

## [FormalConjectures/Kourovka/10_60.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/10_60.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_10_60 :
    ∀ (A : Type) (_ : Group A) (V : Type) (_ : AddCommGroup V) (_ : DistribMulAction A V),
      FaithfulSMul A V → IsMulTorsion A → Nontrivial A →
        (∀ (a : A) (v : V), a • v = v → a = 1 ∨ v = 0) → Subgroup.center A ≠ ⊥ 

@[category research open, question, AMS 20]
theorem kourovka_10_60.variants.p_group :
    ∀ (p : ℕ), p.Prime → ∀ (A : Type) (_ : Group A) (V : Type) (_ : AddCommGroup V)
      (_ : DistribMulAction A V), FaithfulSMul A V → IsPGroup p A → Nontrivial A →
        (∀ (a : A) (v : V), a • v = v → a = 1 ∨ v = 0) → Subgroup.center A ≠ ⊥ 
```

## [FormalConjectures/Kourovka/10_77a.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/10_77a.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_10_77a :
    ∀ (G : Type) (_ : Group G), IsMulTorsion G → ∀ R : Subgroup G, Nat.card R = 4 →
      (∀ x ∈ R, x ^ 2 = 1) → Finite (Subgroup.centralizer (R : Set G)) →
        ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)) 
```

## [FormalConjectures/Kourovka/11_48.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/11_48.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_11_48 :
    (fun c => nbComm c (FreeGroup.of (1 : Fin 2)))^[6] (FreeGroup.of 0) ∈
      Subgroup.closure {g : FreeGroup (Fin 2) | ∃ h, g = h ^ 5} 
```

## [FormalConjectures/Kourovka/11_56a.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/11_56a.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_11_56a :
    ∀ (G : Type) (_ : Group G), Infinite G → Group.ResiduallyFinite G →
      ∃ H : Subgroup G, Infinite H ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x 
```

## [FormalConjectures/Kourovka/12_63.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/12_63.lean)

```lean
@[category research open, AMS 20]
theorem kourovka_12_63 :
    ∀ (Ω : Type), Infinite Ω → ∀ G : Subgroup (Equiv.Perm Ω), Group.IsSolvable G →
      Infinite (MulAction.orbitRel.Quotient G (Fin 3 → Ω)) 
```

## [FormalConjectures/Kourovka/14_76.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/14_76.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_14_76 :
    ∃ c : ℕ, ∀ (p : ℕ), p.Prime → ∀ (P : Type) (_ : Group P), Finite P → IsPGroup p P →
      1 < Nat.card P → ∃ H N : Subgroup P, N ≤ H ∧
        (∀ x ∈ H, ∀ y ∈ H, x * y * x⁻¹ * y⁻¹ ∈ N) ∧ Nat.card P < N.relIndex H ^ c 
```

## [FormalConjectures/Kourovka/15_100.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/15_100.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_15_100 :
    ∀ (G : Type) (_ : Group G), IsMulTorsion G → ∀ H : Subgroup G, Nat.card H = 4 →
      ¬ IsCyclic H → Subgroup.centralizer (H : Set G) = H →
        ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)) 
```

## [FormalConjectures/Kourovka/17_120.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/17_120.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_17_120 :
    ∀ (G : Type) (_ : Group G), Group.ResiduallyFinite G →
      (∀ H : Subgroup G, H.index = 0 → Finite H) →
        ∃ C : Subgroup G, IsCyclic C ∧ C.FiniteIndex 
```

## [FormalConjectures/Kourovka/18_4a.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/18_4a.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_18_4a :
    ∀ (G : Type) (_ : Group G) (a b : G),
      (∀ g : G, ∃ i j k : ℤ, g = a ^ i * b ^ j * a ^ k) → Group.IsSolvable G 
```

## [FormalConjectures/Kourovka/18_58.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/18_58.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_18_58.parts.i :
    ∀ (G : Type) (_ : Group G) (s : Finset G), (∀ u ∈ s, orderOf u = 2) →
      Subgroup.closure (s : Set G) = ⊤ →
        (∀ u v : G, orderOf u = 2 → orderOf v = 2 → (u * v) ^ 4 = 1) → Finite G 

@[category research open, question, AMS 20]
theorem kourovka_18_58.parts.ii :
    ∀ (G : Type) (_ : Group G) (s : Finset G), (∀ u ∈ s, orderOf u = 2) →
      Subgroup.closure (s : Set G) = ⊤ →
        (∀ u v : G, orderOf u = 2 → orderOf v = 2 → (u * v) ^ 4 = 1) → IsPGroup 2 G 
```

## [FormalConjectures/Kourovka/19_108.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/19_108.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_19_108 :
    ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup p P →
      ∀ V : FDRep ℂ P, CategoryTheory.Simple V → ∀ x : P, V.character x ≠ 0 →
        orderOf x ∣ Nat.card P / Module.finrank ℂ V ^ 2 
```

## [FormalConjectures/Kourovka/19_13.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/19_13.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_19_13 :
    ∀ (p : ℕ), p.Prime → 2 < p → ∀ (G : Type) (_ : Group G), IsMulTorsion G → ∀ a : G,
      (∀ g : G, Finite (Subgroup.closure {a, g⁻¹ * a * g}) ∧
        IsPGroup p (Subgroup.closure {a, g⁻¹ * a * g})) →
          ∃ N : Subgroup G, N.Normal ∧ IsPGroup p N ∧ a ∈ N 
```

## [FormalConjectures/Kourovka/20_70b.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/20_70b.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_20_70b :
    ∀ (n : ℕ) (G : Type) (_ : Group G),
      (∀ a b : G, Finite (Subgroup.closure {a, b}) ∧ Nat.card (Subgroup.closure {a, b}) ≤ n) →
        ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)) 
```

## [FormalConjectures/Kourovka/6_21.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/6_21.lean)

```lean
@[category research open, question, AMS 20]
theorem kourovka_6_21 :
    ∀ p : ℕ, p.Prime → 2 < p → ∀ (G : Type) (_ : Group G), Finite G → ∀ φ : MulAut G,
      orderOf φ = p → (∀ g : G, φ g = g → g = 1) →
        (⊤ : Subgroup G).lowerCentralSeries ((p ^ 2 - 1) / 4) = ⊥ 
```

## [FormalConjectures/Mathoverflow/196154.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Mathoverflow/196154.lean)

```lean
@[category research open, question, AMS 20 22]
theorem exists_profinite_power_mem_closed_infinite_index :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G),
      (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
      ∃ K : Subgroup G, IsClosed (K : Set G) ∧ ¬ K.FiniteIndex ∧
        ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K 

@[category research open, question, AMS 20 22]
theorem exists_pro_p_power_mem_closed_infinite_index :
    ∃ (p : ℕ) (_ : p.Prime) (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G)
      (_ : TotallyDisconnectedSpace G),
      (∀ U : Subgroup G, IsOpen (U : Set G) → U.Normal → ∃ k : ℕ, U.index = p ^ k) ∧
      (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
      ∃ K : Subgroup G, IsClosed (K : Set G) ∧ ¬ K.FiniteIndex ∧
        ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K 
```

## [FormalConjectures/Mathoverflow/343742.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Mathoverflow/343742.lean)

```lean
@[category research open, question, AMS 20]
theorem exists_classSum_separating :
    ∀ (n : ℕ) (V : FDRep ℂ (Equiv.Perm (Fin n))), Simple V →
      ∃ g : Equiv.Perm (Fin n), ∀ (W : FDRep ℂ (Equiv.Perm (Fin n))), Simple W →
        ¬ Nonempty (W ≅ V) → classSumScalar W g ≠ classSumScalar V g 
```

## [FormalConjectures/Mathoverflow/352937.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Mathoverflow/352937.lean)

```lean
@[category research open, question, AMS 57 58]
theorem exists_equivariant_flow :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (EG : Type) [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
      (G : Type) [Group G] [TopologicalSpace G] [ChartedSpace EG G]
      [LieGroup 𝓘(ℝ, EG) ∞ G] [T2Space G] [SecondCountableTopology G] [MulAction G M],
      ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : G × M => p.1 • p.2) →
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
      (∀ (g : G) (x : M), f (g • x) = f x) →
      (∀ I J : Set ℝ, IsOpenInterval I → IsOpenInterval J → SlabIso (E := E) (G := G) f I J) →
      ∃ Fl : ℝ × M → M,
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ Fl ∧
        (∀ x, Fl (0, x) = x) ∧
        (∀ (s t : ℝ) (x : M), Fl (s, Fl (t, x)) = Fl (s + t, x)) ∧
        (∀ (t : ℝ) (x : M), f (Fl (t, x)) = f x + t) ∧
        (∀ (g : G) (t : ℝ) (x : M), Fl (t, g • x) = g • Fl (t, x)) 
```

## [FormalConjectures/Mathoverflow/394457.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Mathoverflow/394457.lean)

```lean
@[category research open, question, AMS 11 14]
theorem exists_prime_card_eq :
    ∀ A B A' B' : ℤ, IsMinimalShortModel A B → IsMinimalShortModel A' B' →
      ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
        ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧ ¬ (p : ℤ) ∣ 4 * A' ^ 3 + 27 * B' ^ 2 ∧
        affineCount p A B = affineCount p A' B' 
```

## [FormalConjectures/Mathoverflow/469155.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Mathoverflow/469155.lean)

```lean
@[category research open, question value, AMS 11]
theorem proportion_zetaIsUnitNorm :
    Tendsto
      (fun x : ℕ => (countPrimes ZetaIsUnitNorm x : ℝ) / (countPrimes (fun _ => True) x : ℝ))
      atTop (𝓝 proportion_zetaIsUnitNorm.answer) 
```

## [FormalConjectures/Mathoverflow/470376.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Mathoverflow/470376.lean)

```lean
@[category research open, question, AMS 5 91]
theorem exists_edgeTemplate : ∀ N : ℕ, 1 ≤ N → ∃ S : List Cell, IsEdgeTemplate N S 
```

## [FormalConjectures/Mathoverflow/484861.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Mathoverflow/484861.lean)

```lean
@[category research open, AMS 11 14]
theorem fermat_quintic_ratPoints_not_dense : RatPointsNotDense fermatQuintic 

@[category research open, AMS 11 14]
theorem fermat_quintic_ratPoints_not_dense.variants.equalSums (d : ℕ) (hd : 6 ≤ d) :
    RatPointsNotDense (equalSums d) 
```

## [FormalConjectures/OEIS/116086.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/OEIS/116086.lean)

```lean
@[category research open, AMS 11]
theorem conjecture_finite : {n | A n}.Finite 

@[category research open, AMS 11]
theorem redmond_sun (m n : ℕ) (hm : m.IsPerfectPower) (hn : n.IsPerfectPower) (hmn : m < n)
    (hex : (m, n) ∉ exceptions) : ∃ p, p.Prime ∧ m < p ∧ p < n 
```

## [FormalConjectures/OEIS/142.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/OEIS/142.lean)

```lean
@[category research open, AMS 11]
theorem triangular_factorials (n : ℕ) :
    (a n).IsTriangular ↔ a n = 1 ∨ a n = 6 ∨ a n = 120 
```

## [FormalConjectures/OEIS/182590.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/OEIS/182590.lean)

```lean
@[category research open, AMS 11]
theorem conjecture : ∀ n : ℕ, 2 ≤ n → a n = A46800 n → n.Prime 

@[category research open, question, AMS 11]
theorem conjecture_lt : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → a n < A46800 n 
```

## [FormalConjectures/OEIS/336957.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/OEIS/336957.lean)

```lean
@[category research open, AMS 11]
theorem twice_prime_inversions (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hpq : p < q) :
    (∃ i j : ℕ, 0 < i ∧ i < j ∧ a i = 2 * q ∧ a j = 2 * p) ↔ (p, q) ∈ exceptions 
```

## [FormalConjectures/OEIS/371823.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/OEIS/371823.lean)

```lean
@[category research open, AMS 5]
theorem T_sub_two (n : ℕ) (hn : 6 < n) : T n (n - 2) = n * (n - 1) / 2 
```

## [FormalConjectures/OEIS/45917.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/OEIS/45917.lean)

```lean
@[category research open, AMS 11]
theorem every_count_occurs : ∀ m : ℕ, ∃ n ≥ 1, a n = m 
```

## [FormalConjectures/OEIS/6450.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/OEIS/6450.lean)

```lean
@[category research open, AMS 11]
theorem superprime_firoozbakht (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) ^ n < a n ^ (n + 1) 
```

## [FormalConjectures/OEIS/6716.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/OEIS/6716.lean)

```lean
@[category research open, AMS 11]
theorem finite_squares : {n : ℕ | A n}.Finite 
```

## [FormalConjectures/OpenQuantumProblems/34.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/OpenQuantumProblems/34.lean)

```lean
@[category research solved, question, AMS 14 46 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000059&version=1"]
theorem oqp_34 :
    ¬ ∀ (n : ℕ) (X A : Fin n → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (A i)],
      IsSemialgebraicTables (Cqa X A) 

@[category research solved, AMS 14 46 81]
theorem oqp_34.variants.two_binary_settings (n : ℕ) :
    IsSemialgebraicTables (Cqa (fun _ : Fin n => Fin 2) (fun _ : Fin n => Fin 2)) 

@[category research solved, AMS 14 46 81]
theorem oqp_34.variants.four_binary_settings
    (C : Set (Table (fun _ : Fin 2 => Fin 4) (fun _ : Fin 2 => Fin 2)))
    (hq : Cq _ _ ⊆ C) (hqc : C ⊆ Cqc _ _) : ¬ IsSemialgebraicTables C 

@[category research solved, AMS 14 46 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000059&version=1"]
theorem oqp_34.variants.three_settings_three_outcomes
    (C : Set (Table (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 3)))
    (hq : Cq _ _ ⊆ C) (hqc : C ⊆ Cqc _ _) : ¬ IsSemialgebraicTables C 

@[category research solved, AMS 14 46 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000059&version=1"]
theorem oqp_34.variants.three_settings_three_outcomes_closure :
    ¬ IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 3)) 

@[category research solved, AMS 14 46 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000059&version=1"]
theorem oqp_34.variants.many_parties {m : ℕ} {X A : Fin (m + 2) → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j))
    (C : Set (Table X A)) (hq : Cq X A ⊆ C) (hqc : C ⊆ Cqc X A) :
    ¬ IsSemialgebraicTables C 

@[category research solved, AMS 14 46 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000059&version=1"]
theorem oqp_34.variants.many_parties_closure {m : ℕ} {X A : Fin (m + 2) → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j)) :
    ¬ IsSemialgebraicTables (Cqa X A) 

@[category research open, question, AMS 14 46 81]
theorem oqp_34.variants.three_settings_two_outcomes :
    IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 2)) 

@[category research open, question, AMS 14 46 81]
theorem oqp_34.variants.two_settings_three_outcomes :
    IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 2) (fun _ : Fin 2 => Fin 3)) 
```

## [FormalConjectures/Other/AdamConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Other/AdamConjecture.lean)

```lean
@[category research open, AMS 5]
theorem adam_conjecture.variants.tournament :
    ∀ {V : Type} [Fintype V] (G : Digraph V),
      G.IsTournament → 0 < numDirectedCycles G →
        ∃ u v, G.Adj u v ∧ numDirectedCycles (reverseArc G u v) < numDirectedCycles G 
```

## [FormalConjectures/Other/FictitiousPlay.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Other/FictitiousPlay.lean)

```lean
@[category research open, question value, AMS 37 91]
theorem classification :
    ∀ (n : ℕ+) (m : Fin n → ℕ+),
      {u : Payoff m | UniversallyConvergent u} = classification.answer n m 
```

## [FormalConjectures/Other/LovaszPathRemoval.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Other/LovaszPathRemoval.lean)

```lean
@[category research open, AMS 5]
theorem lovasz_path_removal :
    ∃ f : ℕ → ℕ, ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      IsKConnected G (f k) → ∀ x y : V, ∃ P : G.Walk x y,
        P.IsPath ∧ P.toSubgraph.IsInduced ∧ IsKConnected (G.induce {v | v ∉ P.support}) k 

@[category research open, AMS 5]
theorem lovasz_path_removal.variants.not_induced :
    ∃ f : ℕ → ℕ, ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      IsKConnected G (f k) → ∀ x y : V, ∃ P : G.Walk x y,
        P.IsPath ∧ IsKConnected (G.induce {v | v ∉ P.support}) k 
```

## [FormalConjectures/Other/PentagonProblem.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Other/PentagonProblem.lean)

```lean
@[category research open, question, AMS 5]
theorem pentagon_problem :
    ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → (g : ℕ∞) ≤ G.egirth → Nonempty (G →g cycleGraph 5) 

@[category research open, question, AMS 5]
theorem pentagon_problem.variants.petersen :
    ∃ g : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → (g : ℕ∞) ≤ G.egirth → Nonempty (G →g petersenGraph) 
```

## [FormalConjectures/Other/ThreePrimitiveRoot.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Other/ThreePrimitiveRoot.lean)

```lean
@[category research open, AMS 11]
theorem three_primitive_root (p q : ℕ) (hq : q.Prime) (hq3 : 3 < q) (hp : p.Prime)
    (hpq : p = 16 * q ^ 4 + 1) : orderOf (3 : ZMod p) = p - 1 

@[category research open, AMS 11]
theorem three_primitive_root.variants.not_qth_power_residue (p q : ℕ) (hq : q.Prime)
    (hq3 : 3 < q) (hp : p.Prime) (hpq : p = 16 * q ^ 4 + 1) :
    (3 : ZMod p) ^ (16 * q ^ 3) ≠ 1 
```

## [FormalConjectures/Paper/AlonJaegerTarsiConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/AlonJaegerTarsiConjecture.lean)

```lean
@[category research open, AMS 5 15]
theorem alon_jaeger_tarsi_conjecture :
    ∀ (F : Type) [Field F] [Fintype F], 4 ≤ Fintype.card F →
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F), IsUnit A.det → HasNowhereZeroPair A 

@[category research open, AMS 5 15]
theorem alon_jaeger_tarsi_conjecture.variants.prime_field :
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod p)),
        IsUnit A.det → HasNowhereZeroPair A 

@[category research open, AMS 5 15]
theorem alon_jaeger_tarsi_conjecture.variants.f5 :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 5)),
      IsUnit A.det → HasNowhereZeroPair A 
```

## [FormalConjectures/Paper/BaranyLarmanColoredTverbergConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/BaranyLarmanColoredTverbergConjecture.lean)

```lean
@[category research open, AMS 52]
theorem barany_larman_colored_tverberg_conjecture {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (C : Fin (d + 1) → Fin r → EuclideanSpace ℝ (Fin d)) :
    HasColoredTverbergPartition C 

@[category research solved, AMS 52]
theorem hasColoredTverbergPartition_dim_one {r : ℕ} (hr : 1 ≤ r)
    (C : Fin 2 → Fin r → EuclideanSpace ℝ (Fin 1)) :
    HasColoredTverbergPartition C 
```

## [FormalConjectures/Paper/BergmanToeplitzZeroProductProblem.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/BergmanToeplitzZeroProductProblem.lean)

```lean
@[category research open, question, AMS 30 47]
theorem bergman_toeplitz_zero_product_problem :
    ∀ f g : ℂ → ℂ, MemLp f ⊤ diskAreaMeasure → MemLp g ⊤ diskAreaMeasure →
      (∀ h : ℂ → ℂ, IsInBergmanSpace h → ∀ z ∈ unitDisk,
        bergmanToeplitz f (bergmanToeplitz g h) z = 0) →
          f =ᵐ[diskAreaMeasure] 0 ∨ g =ᵐ[diskAreaMeasure] 0 
```

## [FormalConjectures/Paper/BerryTaborLevelSpacingConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/BerryTaborLevelSpacingConjecture.lean)

```lean
@[category research open, AMS 11 81]
theorem berry_tabor_level_spacing_conjecture :
    ∀ᵐ α ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ s : ℝ, 0 ≤ s →
        Tendsto (fun N : ℕ => levelSpacingCDF α N s) atTop (𝓝 (1 - Real.exp (-s))) 
```

## [FormalConjectures/Paper/CayleyGraphHamiltonicity.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/CayleyGraphHamiltonicity.lean)

```lean
@[category research open, AMS 5]
theorem cayley_graph_hamiltonicity :
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (S : Set G),
      3 ≤ Fintype.card G → (mulCayley S).Connected →
      (mulCayley S).IsHamiltonian 
```

## [FormalConjectures/Paper/ChowlaNonvanishingConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/ChowlaNonvanishingConjecture.lean)

```lean
@[category research open, AMS 11]
theorem chowla_nonvanishing_conjecture :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → χ ^ 2 = 1 → χ.LFunction (1 / 2) ≠ 0 
```

## [FormalConjectures/Paper/DavenportConstantRankThree.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/DavenportConstantRankThree.lean)

```lean
@[category research open, AMS 11 20]
theorem davenport_constant_rank_three (n₁ n₂ n₃ : ℕ)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn₃ : 1 ≤ n₃) (h12 : n₁ ∣ n₂) (h23 : n₂ ∣ n₃) :
    davenportConstant (ZMod n₁ × ZMod n₂ × ZMod n₃) = n₁ + n₂ + n₃ - 2 

@[category research solved, AMS 11 20]
theorem davenport_constant_rank_three.variants.prime_power (p a b c : ℕ)
    (hp : p.Prime) (hab : a ≤ b) (hbc : b ≤ c) :
    davenportConstant (ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)) =
      p ^ a + p ^ b + p ^ c - 2 

@[category research solved, AMS 11 20]
theorem davenport_constant_rank_three.variants.rank_two (n₁ n₂ : ℕ)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h12 : n₁ ∣ n₂) :
    davenportConstant (ZMod n₁ × ZMod n₂) = n₁ + n₂ - 1 
```

## [FormalConjectures/Paper/EnomotoOtaConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/EnomotoOtaConjecture.lean)

```lean
@[category research open, AMS 5]
theorem enomoto_ota_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (k : ℕ), 1 ≤ k →
      ∀ (v : Fin k → V), Function.Injective v →
      ∀ (m : Fin k → ℕ) (hm : ∀ i, 0 < m i),
        (∑ i, m i = Fintype.card V) →
        OreDegreeCondition G (Fintype.card V + k - 1) →
        ∃ p : (i : Fin k) → Fin (m i) → V,
          IsEndvertexPathPartition G v m hm p 

@[category research solved, AMS 5]
theorem enomoto_ota_conjecture.variants.large_n :
    ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ n : ℕ in atTop,
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (v : Fin k → Fin n), Function.Injective v →
        ∀ (m : Fin k → ℕ) (hm : ∀ i, 0 < m i),
          (∑ i, m i = n) →
          OreDegreeCondition G (n + k - 1) →
          ∃ p : (i : Fin k) → Fin (m i) → Fin n,
            IsEndvertexPathPartition G v m hm p 

@[category research solved, AMS 5]
theorem enomoto_ota_conjecture.variants.k_eq_one :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v : Fin 1 → V) (m : Fin 1 → ℕ) (hm : ∀ i, 0 < m i),
      (∑ i, m i = Fintype.card V) →
      OreDegreeCondition G (Fintype.card V) →
      ∃ p : (i : Fin 1) → Fin (m i) → V,
        IsEndvertexPathPartition G v m hm p 
```

## [FormalConjectures/Paper/FourierRestrictionConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/FourierRestrictionConjecture.lean)

```lean
@[category research open, AMS 42]
theorem fourier_restriction_conjecture (n : ℕ) (hn : 3 ≤ n) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (q : ℝ) (hq : (2 * n : ℝ) / (n - 1 : ℝ) < q)
    (hpq : (n + 1 : ℝ) / q ≤ (n - 1 : ℝ) * (1 - p⁻¹.toReal)) :
    ∃ C : NNReal, ∀ f : EuclideanSpace ℝ (Fin (n - 1)) → ℂ,
      IntegrableOn f (Metric.ball 0 1) →
      eLpNorm (fun z : EuclideanSpace ℝ (Fin (n - 1)) × ℝ => paraboloidExtension f z.1 z.2)
          (ENNReal.ofReal q) volume ≤
        (C : ℝ≥0∞) * eLpNorm f p (volume.restrict (Metric.ball 0 1)) 

@[category research open, AMS 42]
theorem fourier_restriction_conjecture.variants.dim_three_linfty (q : ℝ) (hq : 3 < q) :
    ∃ C : NNReal, ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ,
      IntegrableOn f (Metric.ball 0 1) →
      eLpNorm (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => paraboloidExtension f z.1 z.2)
          (ENNReal.ofReal q) volume ≤
        (C : ℝ≥0∞) * eLpNorm f ⊤ (volume.restrict (Metric.ball 0 1)) 
```

## [FormalConjectures/Paper/FoxSliceRibbonConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/FoxSliceRibbonConjecture.lean)

```lean
@[category research open, AMS 57]
theorem fox_slice_ribbon_conjecture (K : SmoothKnot) (hK : IsSmoothlySlice K) : IsRibbon K 
```

## [FormalConjectures/Paper/FppFluctuationExponentConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/FppFluctuationExponentConjecture.lean)

```lean
@[category research open, AMS 60]
theorem fpp_fluctuation_exponent_conjecture :
    Tendsto (fun n : ℕ => Real.log (axialVariance n) / Real.log n) atTop (𝓝 (2 / 3)) 
```

## [FormalConjectures/Paper/GonekConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/GonekConjecture.lean)

```lean
@[category research open, AMS 11 30]
theorem gonek_conjecture (hRH : RiemannHypothesis) (hSimple : SimpleZetaZeros) :
    gonekSum ~[atTop] fun T ↦ (3 / π ^ 3) * T 
```

## [FormalConjectures/Paper/GoreinovTyrtyshnikovZamarashkin.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/GoreinovTyrtyshnikovZamarashkin.lean)

```lean
@[category research open, AMS 15 65]
theorem submatrix_inverse_bound {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (U : Matrix (Fin n) (Fin r) ℝ) (hU : U.transpose * U = 1) :
    HasSubmatrixWithBoundedInverse U 
```

## [FormalConjectures/Paper/HalvingLines.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/HalvingLines.lean)

```lean
@[category research open, question value, AMS 5 52]
theorem halving_lines :
    (fun m : ℕ ↦ (h (2 * m) : ℝ)) =Θ[atTop] halving_lines.answer 
```

## [FormalConjectures/Paper/HardnessVsRandomness.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/HardnessVsRandomness.lean)

```lean
@[category research open, AMS 68]
theorem exists_polyTime_prg : HasPolyTimePRG 

@[category research open, AMS 68]
theorem impagliazzo_wigderson_exp_circuit_lower_bound : ExpHardFunctionExists 
```

## [FormalConjectures/Paper/KleitmanWestProblem.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/KleitmanWestProblem.lean)

```lean
@[category research open, question value, AMS 5]
theorem kleitman_west_problem {n r m : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hm : m ≤ n.choose r) :
    kleitmanWestMax n r m = kleitman_west_problem.answer n r m 
```

## [FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/KoldobskyDiscreteSlicing.lean)

```lean
@[category research open, AMS 52]
theorem koldobsky_discrete_slicing_linear :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        Convex ℝ K → IsCompact K → (∀ x ∈ K, -x ∈ K) →
        Submodule.span ℝ (K ∩ intLattice n) = ⊤ →
        ∃ y : EuclideanSpace ℝ (Fin n), y ≠ 0 ∧
          ((K ∩ intLattice n).ncard : ℝ) ≤
            C * (n : ℝ) * (volume.real K) ^ ((1 : ℝ) / n) *
              ((K ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) 

@[category research open, AMS 52]
theorem koldobsky_discrete_slicing_general_lattice :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        Convex ℝ K → IsCompact K → (∀ x ∈ K, -x ∈ K) →
        Submodule.span ℝ (K ∩ (T '' intLattice n)) = ⊤ →
        ∃ y : EuclideanSpace ℝ (Fin n), y ≠ 0 ∧
          ((K ∩ (T '' intLattice n)).ncard : ℝ) ≤
            C * (n : ℝ) *
              (volume.real K / |LinearMap.det T.toLinearMap|) ^ ((1 : ℝ) / n) *
              ((K ∩ centralHyperplane y ∩ (T '' intLattice n)).ncard : ℝ) 

@[category research solved, AMS 52]
theorem koldobsky_discrete_slicing_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∃ (K : Set (EuclideanSpace ℝ (Fin n))),
        Convex ℝ K ∧ IsCompact K ∧ (∀ x ∈ K, -x ∈ K) ∧
        Submodule.span ℝ (K ∩ intLattice n) = ⊤ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
          c * (n : ℝ) * (volume.real K) ^ ((1 : ℝ) / n) *
            ((K ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) ≤
            ((K ∩ intLattice n).ncard : ℝ) 

@[category research solved, AMS 52]
theorem koldobsky_discrete_slicing_freyer_henk :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        Convex ℝ K → IsCompact K → (∀ x ∈ K, -x ∈ K) →
        Submodule.span ℝ (K ∩ intLattice n) = ⊤ →
        ∃ y : EuclideanSpace ℝ (Fin n), y ≠ 0 ∧
          ((K ∩ intLattice n).ncard : ℝ) ≤
            C * (n : ℝ) ^ 3 * (Real.log n) ^ 2 * (volume.real K) ^ ((1 : ℝ) / n) *
              ((K ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) 
```

## [FormalConjectures/Paper/LiebPermanentalDominance.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/LiebPermanentalDominance.lean)

```lean
@[category research open, AMS 15 20]
theorem permanental_dominance (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (G : Subgroup (Equiv.Perm (Fin n))) (V : FDRep ℂ G) [Nontrivial V] :
    A.generalizedMatrixFunction V.character / V.character 1 ≤ A.permanent 
```

## [FormalConjectures/Paper/LiebThirring3DConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/LiebThirring3DConjecture.lean)

```lean
@[category research open, AMS 35]
theorem lieb_thirring_3d_conjecture :
    ∀ (N : ℕ) (ψ : Fin N → EuclideanSpace ℝ (Fin 3) → ℂ),
      (∀ i, ContDiff ℝ ⊤ (ψ i) ∧ HasCompactSupport (ψ i)) →
        IsL2Orthonormal ψ →
          thomasFermiConstant3D * ∫ x, totalDensity ψ x ^ ((5 : ℝ) / 3) ≤
            kineticEnergy ψ 
```

## [FormalConjectures/Paper/LihWang.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/LihWang.lean)

```lean
@[category research open, AMS 15]
theorem permanent_convexity (n : ℕ) (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (t : ℝ) (ht : t ∈ Set.Icc (1 / 2) 1) :
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (n : ℝ)⁻¹
    (t • J + (1 - t) • A).permanent ≤ t * J.permanent + (1 - t) * A.permanent 
```

## [FormalConjectures/Paper/MakowskiSchinzelConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/MakowskiSchinzelConjecture.lean)

```lean
@[category research open, AMS 11]
theorem makowski_schinzel_conjecture :
    ∀ n : ℕ, 1 ≤ n → n ≤ 2 * ArithmeticFunction.sigma 1 (Nat.totient n) 
```

## [FormalConjectures/Paper/MarcusBlockPermanent.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/MarcusBlockPermanent.lean)

```lean
@[category research open, AMS 15]
theorem marcus_block_permanent (hm : 2 ≤ m) (hk : 2 ≤ k) (hA : A.PosSemidef) :
    (Matrix.of fun i j : Fin m ↦ (A.submatrix (Prod.mk i) (Prod.mk j)).permanent).permanent ≤
      A.permanent 
```

## [FormalConjectures/Paper/MixedLogitVanishingDerivatives.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/MixedLogitVanishingDerivatives.lean)

```lean
@[category research open, AMS 12 26]
theorem unique_vanishing_order (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmx : Polynomial.aeval x (Polynomial.sigmoidDerivPoly m) = 0)
    (hnx : Polynomial.aeval x (Polynomial.sigmoidDerivPoly n) = 0) : m = n 
```

## [FormalConjectures/Paper/ModularIsomorphismProblemOddPrime.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/ModularIsomorphismProblemOddPrime.lean)

```lean
@[category research open, question, AMS 20]
theorem modular_isomorphism_problem_odd_prime :
    ∀ (p : ℕ), p.Prime → p ≠ 2 →
      ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H],
        IsPGroup p G → IsPGroup p H →
          Nonempty (MonoidAlgebra (ZMod p) G ≃ₐ[ZMod p] MonoidAlgebra (ZMod p) H) →
            Nonempty (G ≃* H) 
```

## [FormalConjectures/Paper/NavarroTiepCharacterFieldsConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/NavarroTiepCharacterFieldsConjecture.lean)

```lean
@[category research open, AMS 20]
theorem navarro_tiep_character_fields_conjecture :
    ∀ (p : ℕ), p.Prime → p ≠ 2 →
      ∀ (G : Type) [Group G] [Fintype G], IsQuasisimple G →
        ∀ (V : FDRep ℂ G), Simple V → ¬ p ∣ Module.finrank ℂ V →
          ∃ g : G, IsPElement p g ∧
            IntermediateField.adjoin ℚ {V.character g} ≤
              cyclotomicSubfield (p ^ (characterConductor V).factorization p) ∧
            ¬ p ∣ Module.finrank ℚ
                (cyclotomicSubfield (p ^ (characterConductor V).factorization p)) /
              Module.finrank ℚ (IntermediateField.adjoin ℚ {V.character g}) 
```

## [FormalConjectures/Paper/OnceReinforcedRandomWalkZ2Conjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/OnceReinforcedRandomWalkZ2Conjecture.lean)

```lean
@[category research open, AMS 60]
theorem sidoravicius_orrw_z2_recurrence_conjecture (δ : ℝ) (hδ : 0 < δ)
    (μ : Measure (ℕ → ℤ × ℤ)) (hμ : IsOrrwLaw δ μ) :
    ∀ᵐ X ∂μ, Set.Infinite {n : ℕ | X n = (0, 0)} 
```

## [FormalConjectures/Paper/OrientableFiveCycleDoubleCover.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/OrientableFiveCycleDoubleCover.lean)

```lean
@[category research open, AMS 5]
theorem orientable_five_cycle_double_cover_conjecture
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsBridgeless) :
    HasOrientableFiveCycleDoubleCover G 
```

## [FormalConjectures/Paper/PiatetskiShapiroConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/PiatetskiShapiroConjecture.lean)

```lean
@[category research open, AMS 11]
theorem piatetski_shapiro_conjecture (c : ℝ) (hc1 : 1 < c) (hc2 : c < 2) :
    (fun x : ℝ => (piatetskiShapiroPrimeCounting c x : ℝ)) ~[atTop]
      (fun x : ℝ => x / (c * Real.log x)) 

@[category research open, AMS 11]
theorem piatetski_shapiro_conjecture.variants.infinitely_many
    (c : ℝ) (hc1 : 1 < c) (hc2 : c < 2) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ Nat.Prime (piatetskiShapiroSeq c n)} 
```

## [FormalConjectures/Paper/PolygonExtensionComplexity.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/PolygonExtensionComplexity.lean)

```lean
@[category research open, AMS 52]
theorem polygon_extension_complexity_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n → ℝ²),
      IsConvexPolygon p →
      (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤
        C * Real.sqrt (n : ℝ) 
```

## [FormalConjectures/Paper/PoonenQuadraticPeriodicPoints.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/PoonenQuadraticPeriodicPoints.lean)

```lean
@[category research open, AMS 11 37]
theorem poonen_conjecture (c z : ℚ) :
    Function.minimalPeriod (quadMap c) z ≤ 3 

@[category research open, AMS 11 37]
theorem poonen_conjecture.variants.preperiodic_bound (c : ℚ) :
    {z : ℚ | IsPreperiodic c z}.encard ≤ 8 
```

## [FormalConjectures/Paper/PosaSeymourConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/PosaSeymourConjecture.lean)

```lean
@[category research open, AMS 5]
theorem posa_seymour_conjecture :
    ∀ (k : ℕ), 1 ≤ k →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      3 ≤ Fintype.card V →
      (∀ v : V, k * Fintype.card V ≤ (k + 1) * G.degree v) →
      ContainsHamiltonCyclePower G k 

@[category research open, AMS 5]
theorem posa_seymour_conjecture.variants.posa :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      3 ≤ Fintype.card V →
      (∀ v : V, 2 * Fintype.card V ≤ 3 * G.degree v) →
      ContainsHamiltonCyclePower G 2 

@[category research solved, AMS 5]
theorem posa_seymour_conjecture.variants.large_n :
    ∀ (k : ℕ), 1 ≤ k → ∃ n₀ : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      (∀ v : V, k * Fintype.card V ≤ (k + 1) * G.degree v) →
      ContainsHamiltonCyclePower G k 

@[category research solved, AMS 5]
theorem posa_seymour_conjecture.variants.posa_large :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      2 * 10 ^ 8 ≤ Fintype.card V →
      (∀ v : V, 2 * Fintype.card V ≤ 3 * G.degree v) →
      ContainsHamiltonCyclePower G 2 
```

## [FormalConjectures/Paper/SampleCompression.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/SampleCompression.lean)

```lean
@[category research open, question, AMS 5 68]
theorem sample_compression_conjecture :
    ∃ K : ℕ, ∀ (α : Type*) (𝒞 : Set (Set α)) (d : ℕ), HasVCDimAtMost 𝒞 d →
      HasSampleCompression 𝒞 (K * d) 0 

@[category research open, AMS 5 68]
theorem sample_compression_conjecture.variants.vc_dimension_many :
    ∀ (α : Type*) (𝒞 : Set (Set α)) (d : ℕ), HasVCDimAtMost 𝒞 d →
      HasSampleCompression 𝒞 d 0 

@[category research open, AMS 5 68]
theorem sample_compression_conjecture.variants.side_information :
    ∃ K : ℕ, ∀ (α : Type*) (𝒞 : Set (Set α)) (d : ℕ), HasVCDimAtMost 𝒞 d →
      HasSampleCompression 𝒞 (K * d) (K * d) 

@[category research solved, AMS 5 68]
theorem sample_compression_conjecture.variants.exponential :
    ∃ K : ℕ, ∀ (α : Type*) (𝒞 : Set (Set α)) (d : ℕ), HasVCDimAtMost 𝒞 d →
      HasSampleCompression 𝒞 (2 ^ (K * d)) (2 ^ (K * d)) 
```

## [FormalConjectures/Paper/SimonsGlobalExistence.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/SimonsGlobalExistence.lean)

```lean
@[category research open, AMS 34 37 70]
theorem almost_everywhere_global (n : ℕ) (hn : 0 < n) (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : Configuration (Fin n) × Configuration (Fin n),
      ∃ q v : ℝ → Configuration (Fin n),
        q 0 = z.1 ∧ v 0 = z.2 ∧ IsGlobalSolution m q v 
```

## [FormalConjectures/Paper/SmoothSchoenfliesFour.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/SmoothSchoenfliesFour.lean)

```lean
@[category research open, AMS 57]
theorem smooth_schoenflies_four :
    ∀ f : Sphere 3 → Sphere 4, IsSmoothEmbedding (𝓡 3) (𝓡 4) ∞ f → IsUnknotted f 
```

## [FormalConjectures/Wikipedia/AanderaaKarpRosenbergConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/AanderaaKarpRosenbergConjecture.lean)

```lean
@[category research open, AMS 5 68]
theorem aanderaa_karp_rosenberg_conjecture (n : ℕ) (P : SimpleGraph (Fin n) → Prop)
    (hprop : IsGraphProperty P) (hmono : IsMonotoneProperty P)
    (hnontriv : IsNontrivialProperty P) :
    IsEvasive P 
```

## [FormalConjectures/Wikipedia/AntimagicGraph.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/AntimagicGraph.lean)

```lean
@[category research open, AMS 5]
theorem hartsfield_ringel_antimagic {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hK2 : ¬ Nonempty (G ≃g completeGraph (Fin 2))) :
    IsAntimagic G 
```

## [FormalConjectures/Wikipedia/BellPrimes.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/BellPrimes.lean)

```lean
@[category research open, question, AMS 11]
theorem infinite_bell_primes : {n : ℕ | (Nat.bell n).Prime}.Infinite 
```

## [FormalConjectures/Wikipedia/CarmichaelPrimeFactors.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/CarmichaelPrimeFactors.lean)

```lean
@[category research open, AMS 11]
theorem infinite_carmichael_three_prime_factors :
    {n : ℕ | IsCarmichael n ∧ n.primeFactors.card = 3}.Infinite 

@[category research open, AMS 11]
theorem infinite_carmichael_card_primeFactors (R : ℕ) (hR : 3 ≤ R) :
    {n : ℕ | IsCarmichael n ∧ n.primeFactors.card = R}.Infinite 

@[category research open, AMS 11]
theorem infinite_carmichael_card_primeFactors.variants.exists (R : ℕ) (hR : 3 ≤ R) :
    ∃ n : ℕ, IsCarmichael n ∧ n.primeFactors.card = R 

@[category research open, AMS 11]
theorem infinite_carmichael_three_prime_factors.variants.chernick :
    {k : ℕ | (6 * k + 1).Prime ∧ (12 * k + 1).Prime ∧ (18 * k + 1).Prime}.Infinite 

@[category research open, AMS 11]
theorem granville_pomerance (R : ℕ) (hR : 3 ≤ R) :
    Tendsto (fun x : ℝ ↦ Real.log (carmichaelCount R x) / Real.log x) atTop (𝓝 (1 / R)) 
```

## [FormalConjectures/Wikipedia/CerecedaConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/CerecedaConjecture.lean)

```lean
@[category research open, AMS 5]
theorem cereceda_conjecture :
    ∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ 2) 

@[category research solved, AMS 5]
theorem cereceda_conjecture.variants.connected :
    ∀ (d n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ∃ m, ReachableIn G α β m 

@[category research solved, AMS 5]
theorem cereceda_conjecture.variants.polynomial :
    ∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsDegenerate d →
      ∀ α β : Fin n → Fin (d + 2), IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ (d + 1)) 

@[category research solved, AMS 5]
theorem cereceda_conjecture.variants.many_colours :
    ∃ C : ℕ, ∀ d ℓ : ℕ, 3 * d + 3 ≤ 2 * ℓ → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsDegenerate d → ∀ α β : Fin n → Fin ℓ, IsProper G α → IsProper G β →
        ReachableIn G α β (C * n ^ 2) 

@[category research open, question, AMS 5]
theorem cereceda_conjecture.variants.linear :
    ∀ d ℓ : ℕ, d + 3 ≤ ℓ → ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsDegenerate d → ∀ α β : Fin n → Fin ℓ, IsProper G α → IsProper G β →
        ReachableIn G α β (C * n) 
```

## [FormalConjectures/Wikipedia/CompositeMersenneNumbers.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/CompositeMersenneNumbers.lean)

```lean
@[category research open, question, AMS 11]
theorem infinitely_many_composite_mersenne_prime_exponent :
    {p : ℕ | p.Prime ∧ ¬ (mersenne p).Prime}.Infinite 
```

## [FormalConjectures/Wikipedia/CubicPathwidth.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/CubicPathwidth.lean)

```lean
@[category research open, question value, AMS 5]
theorem cubic_pathwidth :
    limsup (fun n : ℕ ↦ (maxCubicPathwidth n : ℝ) / n) atTop = cubic_pathwidth.answer 

@[category research solved, AMS 5]
theorem cubic_pathwidth.variants.upper_bound :
    ∃ f : ℕ → ℝ, f =o[atTop] (fun n ↦ (n : ℝ)) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (∀ v, G.degree v ≤ 3) →
        (pathwidth G : ℝ) ≤ n / 6 + f n 

@[category research solved, AMS 5]
theorem cubic_pathwidth.variants.lower_bound :
    ∃ᶠ n : ℕ in atTop, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ (0.082 : ℝ) * n ≤ pathwidth G 
```

## [FormalConjectures/Wikipedia/EdgeGracefulTree.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/EdgeGracefulTree.lean)

```lean
@[category research open, AMS 5]
theorem lee_edge_graceful_tree {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (hodd : Odd (Fintype.card V)) :
    IsEdgeGraceful T 
```

## [FormalConjectures/Wikipedia/GoldwasserKilianConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/GoldwasserKilianConjecture.lean)

```lean
@[category research open, AMS 11]
theorem goldwasser_kilian_short_intervals :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ x : ℝ in atTop,
      c₂ * Real.sqrt x / Real.log x ^ c₁ ≤
        {p : ℕ | p.Prime ∧ x ≤ p ∧ (p : ℝ) < x + Real.sqrt x}.ncard 
```

## [FormalConjectures/Wikipedia/GoodPrime.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/GoodPrime.lean)

```lean
@[category research open, question, AMS 11]
theorem good_primes_density_zero :
    {p : ℕ | IsGoodPrime p}.HasDensity 0 {p : ℕ | p.Prime} 
```

## [FormalConjectures/Wikipedia/HappyBase.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/HappyBase.lean)

```lean
@[category research open, question, AMS 11]
theorem happy_bases : ∀ b : ℕ, IsHappyBase b ↔ b = 2 ∨ b = 4 
```

## [FormalConjectures/Wikipedia/LeastQuadraticNonresidue.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/LeastQuadraticNonresidue.lean)

```lean
@[category research open, AMS 11]
theorem leastQuadNonresidue_lt_rpow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in atTop, p.Prime → p ≠ 2 → (Nat.leastNonresidue 2 p : ℝ) < (p : ℝ) ^ ε 
```

## [FormalConjectures/Wikipedia/LebesgueUniversalCovering.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/LebesgueUniversalCovering.lean)

```lean
@[category research open, question value, AMS 52]
theorem lebesgue_universal_covering_problem :
    lebesgueCoveringConstant = lebesgue_universal_covering_problem.answer 
```

## [FormalConjectures/Wikipedia/LessFortunateNumber.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/LessFortunateNumber.lean)

```lean
@[category research open, AMS 11]
theorem carpenter_conjecture : ∀ n, (lessFortunateNumber n).Prime 
```

## [FormalConjectures/Wikipedia/LeylandPrime.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/LeylandPrime.lean)

```lean
@[category research open, question, AMS 11]
theorem infinite_leyland_primes : {n : ℕ | IsLeylandPrime n}.Infinite 
```

## [FormalConjectures/Wikipedia/MapFolding.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/MapFolding.lean)

```lean
@[category research open, question value, AMS 5]
theorem map_folding_count (h w : ℕ) : mapFoldings h w = map_folding_count.answer h w 

@[category research open, question, AMS 5 68]
theorem square_map_folding_count_poly_time :
    ComplexityTheory.IsPolyTime (fun l : List Bool => mapFoldings l.length l.length) 
```

## [FormalConjectures/Wikipedia/MillerRabinWitness.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/MillerRabinWitness.lean)

```lean
@[category research open, AMS 11]
theorem maxLeastWitness_order :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ᶠ N : ℕ in atTop,
      c₁ * Real.log N * Real.log (Real.log N) ≤ (maxLeastWitness N : ℝ) ∧
      (maxLeastWitness N : ℝ) ≤ c₂ * Real.log N * Real.log (Real.log N) 

@[category research open, AMS 11]
theorem maxLeastWitness_order.variants.lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * Real.log N * Real.log (Real.log N) ≤ (maxLeastWitness N : ℝ) 

@[category research open, AMS 11]
theorem maxLeastWitness_order.variants.upper :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (maxLeastWitness N : ℝ) ≤ c * Real.log N * Real.log (Real.log N) 
```

## [FormalConjectures/Wikipedia/MooreGraph.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/MooreGraph.lean)

```lean
@[category research open, question, AMS 5]
theorem moore_graph_degree_57 :
    ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 57 ∧ G.diam = 2 ∧ G.girth = 5 

@[category research solved, AMS 5]
theorem moore_graph_degree_57.variants.hoffman_singleton {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : G.IsRegularOfDegree d)
    (hdiam : G.diam = 2) (hgirth : G.girth = 5) : d ∈ ({2, 3, 7, 57} : Finset ℕ) 

@[category research solved, AMS 5]
theorem moore_graph_degree_57.variants.card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : G.IsRegularOfDegree d)
    (hdiam : G.diam = 2) (hgirth : G.girth = 5) : Fintype.card V = d ^ 2 + 1 
```

## [FormalConjectures/Wikipedia/OddGracefulTree.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/OddGracefulTree.lean)

```lean
@[category research open, AMS 5]
theorem gnanajothi_odd_graceful_tree {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) : IsOddGraceful T 
```

## [FormalConjectures/Wikipedia/OddGreedyExpansion.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/OddGreedyExpansion.lean)

```lean
@[category research open, AMS 11]
theorem odd_greedy_expansion_conjecture (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1)
    (hodd : Odd q.den) :
    ∃ k : ℕ, (oddGreedyIter q k).1 = 0 
```

## [FormalConjectures/Wikipedia/OneFactorization.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/OneFactorization.lean)

```lean
@[category research open, AMS 5]
theorem one_factorization_conjecture (n k : ℕ) (G : SimpleGraph (Fin (2 * n)))
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree k)
    (hk : (Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) : G.lineGraph.Colorable k 

@[category research solved, AMS 5]
theorem one_factorization_conjecture.variants.chetwynd_hilton (n k : ℕ)
    (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree k)
    (hk : 12 * n ≤ 7 * k) : G.lineGraph.Colorable k 

@[category research solved, AMS 5]
theorem one_factorization_conjecture.variants.large_n :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (k : ℕ) (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) →
        G.lineGraph.Colorable k 

@[category research open, AMS 5]
theorem perfect_one_factorization_conjecture (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : Sym2 (Fin (2 * n)) → Fin (2 * n - 1), IsPerfectOneFactorization c 

@[category research solved, AMS 5]
theorem perfect_one_factorization_conjecture.variants.prime_add_one (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) : ∃ c : Sym2 (Fin (p + 1)) → Fin (p + 1 - 1), IsPerfectOneFactorization c 

@[category research solved, AMS 5]
theorem perfect_one_factorization_conjecture.variants.two_mul_prime (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) : ∃ c : Sym2 (Fin (2 * p)) → Fin (2 * p - 1), IsPerfectOneFactorization c 
```

## [FormalConjectures/Wikipedia/PiPrime.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/PiPrime.lean)

```lean
@[category research open, question, AMS 11]
theorem infinitely_many_pi_primes : {n : ℕ | IsPiPrimeIndex n}.Infinite 
```

## [FormalConjectures/Wikipedia/PiltzDivisorProblem.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/PiltzDivisorProblem.lean)

```lean
@[category research open, AMS 11]
theorem piltz_divisor_problem (k : ℕ) (hk : 2 ≤ k) :
    ∀ ε > (0 : ℝ),
      piltzError k =O[atTop] fun x => x ^ (((k : ℝ) - 1) / (2 * k) + ε) 
```

## [FormalConjectures/Wikipedia/QuartanPrime.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/QuartanPrime.lean)

```lean
@[category research open, question, AMS 11]
theorem infinite_quartan_primes : {p : ℕ | IsQuartanPrime p}.Infinite 
```

## [FormalConjectures/Wikipedia/RadoCoveringProblem.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/RadoCoveringProblem.lean)

```lean
@[category research open, question value, AMS 52]
theorem rado_covering_problem : radoConstant = rado_covering_problem.answer 
```

## [FormalConjectures/Wikipedia/RuthAaronPair.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/RuthAaronPair.lean)

```lean
@[category research open, question, AMS 11]
theorem ruth_aaron_pairs_infinite :
    {n : ℕ | 0 < n ∧ sumDistinctPrimeFactors n = sumDistinctPrimeFactors (n + 1)}.Infinite 

@[category research open, question, AMS 11]
theorem ruth_aaron_pairs_infinite.variants.multiplicity :
    {n : ℕ | 0 < n ∧ sumPrimeFactors n = sumPrimeFactors (n + 1)}.Infinite 
```

## [FormalConjectures/Wikipedia/SafePrimeGenerator.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/SafePrimeGenerator.lean)

```lean
@[category research open, AMS 11]
theorem infinite_safe_primes_two_generates_subgroup :
    {p : ℕ | p.Prime ∧ ((p - 1) / 2).Prime ∧ orderOf (2 : ZMod p) = (p - 1) / 2}.Infinite 

@[category research open, AMS 11]
theorem infinite_safe_primes_two_primitive_root :
    {p : ℕ | p.Prime ∧ ((p - 1) / 2).Prime ∧ orderOf (2 : ZMod p) = p - 1}.Infinite 
```

## [FormalConjectures/Wikipedia/SophieGermainDensity.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/SophieGermainDensity.lean)

```lean
@[category research open, AMS 11]
theorem sophie_germain_asymptotic :
    (fun x : ℝ => ({p : ℕ | p.Prime ∧ (2 * p + 1).Prime ∧ (p : ℝ) ≤ x}.ncard : ℝ))
      ~[atTop] fun x : ℝ => 2 * twinPrimeConstant * x / Real.log x ^ 2 
```

## [FormalConjectures/Wikipedia/SuperEdgeMagicTree.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/SuperEdgeMagicTree.lean)

```lean
@[category research open, AMS 5]
theorem super_edge_magic_tree {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) : HasSuperEdgeMagicTotalLabeling T 
```

## [FormalConjectures/Wikipedia/SylverCoinage.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/SylverCoinage.lean)

```lean
@[category research open, question, AMS 11 91]
theorem isWinningOpening_sixteen : IsWinningOpening 16 

@[category research open, question, AMS 11 91]
theorem exists_three_smooth_winning_opening :
    ∃ i j : ℕ, IsWinningOpening (2 ^ i * 3 ^ j) 
```

## [FormalConjectures/Wikipedia/WagstaffPrime.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/WagstaffPrime.lean)

```lean
@[category research open, question, AMS 11]
theorem infinitely_many_wagstaff_primes :
    {p : ℕ | p.Prime ∧ Odd p ∧ ((2 ^ p + 1) / 3).Prime}.Infinite 
```

## [FormalConjectures/Wikipedia/WieferichPseudoprime.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/WieferichPseudoprime.lean)

```lean
@[category research open, question, AMS 11]
theorem exists_composite_wieferich_pseudoprime :
    ∃ c : ℕ, 1 < c ∧ ¬ c.Prime ∧ c ^ 2 ∣ 2 ^ (c - 1) - 1 
```

## [FormalConjectures/WrittenOnTheWallII/GraphConjecture66.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/WrittenOnTheWallII/GraphConjecture66.lean)

```lean
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000026"]
theorem conjecture66 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenMode Gᶜ d →
      2 * ⌈ratio G d⌉ ≤ (G.largestInducedForestSize : ℤ) 

@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000026"]
theorem conjecture66_global :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenModeGlobal Gᶜ d →
      2 * ⌈ratio G d⌉ ≤ (G.largestInducedForestSize : ℤ) 

@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000026"]
theorem conjecture66_floor :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenMode Gᶜ d →
      2 * ⌊ratio G d⌋ ≤ (G.largestInducedForestSize : ℤ) 

@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000026"]
theorem conjecture66_floor_global :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (_ : G.Connected) (d : ℕ), IsEvenModeGlobal Gᶜ d →
      2 * ⌊ratio G d⌋ ≤ (G.largestInducedForestSize : ℤ) 
```

