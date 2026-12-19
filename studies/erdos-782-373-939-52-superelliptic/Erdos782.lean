import UniformHyperelliptic

/-!
# Formal proof (over abc-lean, no further hypotheses) of Erdős Problem #782 (Parts I and II)

Both open questions of Erdős Problem #782 (Brown–Erdős–Freedman 1990; Solymosi 2007;
Cilleruelo–Granville 2007) are answered in the negative with explicit quantitative upper bounds:

1. **Part I (`not_erdos_782_parts_i`):** For every diameter `C : ℕ`, every quasi-progression of
   diameter `C` in the squares `{n : ℕ | IsSquare n}` has length at most
   `ack 9 6 * (C + 1) ^ 4 + 4`. In particular, no `C > 0` admits arbitrarily long
   quasi-progressions of squares.
2. **Part II (`not_erdos_782_parts_ii`):** Every Hilbert cube `a₀ + {∑_{i ∈ ε} bᵢ}` with nonzero
   generators `b : Fin d → ℤ` contained in `{n : ℤ | IsSquare n}` has dimension
   `d ≤ 2 * ack 9 6 + 7`. In particular, the squares do not contain arbitrarily large Hilbert cubes.

Both bounds follow from a single shared hyperelliptic obstruction (`card_five_shift_squares_le`):
for any five strictly increasing integer shifts `s₀ < s₁ < s₂ < s₃ < s₄`, at most `ack 9 6`
integers `x` have all five translates `x + sᵢ` simultaneous squares, since each such `x` produces a
rational point on the genus-2 hyperelliptic curve `y² = ∏ (X + sᵢ)`.

Sharp non-vacuity controls verify a 3-term arithmetic progression (`{1, 25, 49}`), a 4-term
quasi-progression of diameter 4 (`{1, 4, 9, 16}`), a 2-dimensional Hilbert cube (`{0, 9, 16, 25}`),
and an explicit 3-dimensional Hilbert cube (`4 + {0, 4485} + {0, 7392} + {0, 20160}`) in the
squares.
-/

open Finset Polynomial

namespace Erdos782

/-- `ContainsQuasiProgression S C k` says that `S` contains a `k`-term quasi-progression of
diameter `C`: terms `x 0, ..., x (k - 1) ∈ S` and a step `d ≥ 1` with
`x i + d ≤ x (i + 1) ≤ x i + d + C` for all `i + 1 < k`. Intended to match (the upstream file is not in this repository; not checked)
`FormalConjectures/ErdosProblems/782.lean`. -/
def ContainsQuasiProgression (S : Set ℕ) (C k : ℕ) : Prop :=
  ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < k, x i ∈ S) ∧
    ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + C

/-- The Hilbert cube with presentation `(a₀; b₁, ..., b_d)`. Intended to match (the upstream file is not in this repository; not checked)
`FormalConjectures/ErdosProblems/782.lean`. -/
def hilbertCube {d : ℕ} (a₀ : ℤ) (b : Fin d → ℤ) : Set ℤ :=
  {x | ∃ ε : Finset (Fin d), x = a₀ + ∑ i ∈ ε, b i}

/-- **Shared genus-2 hyperelliptic obstruction.** For any five strictly increasing integer shifts
`s : Fin 5 → ℤ`, at most `ack 9 6` integers `x` make all five translates `x + s m` squares. -/
theorem card_five_shift_squares_le {s : Fin 5 → ℤ} (hs : StrictMono s) {T : Finset ℤ}
    (hT : ∀ x ∈ T, ∀ m : Fin 5, IsSquare (x + s m)) : T.card ≤ ack 9 6 := by
  let f : ℚ[X] := ∏ m : Fin 5, (Polynomial.X - Polynomial.C (-(s m : ℚ)))
  have hmonic : f.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : f.natDegree = 5 := by
    have h1 : f.natDegree = ∑ m : Fin 5, (Polynomial.X - Polynomial.C (-(s m : ℚ))).natDegree :=
      Polynomial.natDegree_prod_of_monic _ _ fun m _ ↦ Polynomial.monic_X_sub_C _
    rw [h1]
    have hlin : ∀ m : Fin 5, (Polynomial.X - Polynomial.C (-(s m : ℚ))).natDegree = 1 :=
      fun _ ↦ Polynomial.natDegree_X_sub_C _
    simp_rw [hlin]
    simp
  have hsep : f.Separable := by
    rw [Polynomial.separable_prod_X_sub_C_iff]
    intro a b hab
    have hq : (s a : ℚ) = (s b : ℚ) := neg_inj.mp hab
    exact hs.injective (Int.cast_injective hq)
  have hbound : {(x, y) : ℚ × ℚ | y ^ 2 = f.eval x}.encard ≤ ack 9 6 :=
    PostAbcErdos.uniform_hyperelliptic_five_encard_le hsep.squarefree hdeg
  -- Choose a square root `y(x)` for each `x ∈ T` giving a rational point on `y^2 = f(x)`.
  have hex : ∀ x : T, ∃ y : ℚ, y ^ 2 = f.eval (x.1 : ℚ) := by
    rintro ⟨x, hx⟩
    have hsq : ∀ m : Fin 5, ∃ r : ℤ, x + s m = r * r := fun m ↦ hT x hx m
    choose r hr using hsq
    refine ⟨((∏ m : Fin 5, r m : ℤ) : ℚ), ?_⟩
    simp only [f, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_neg_eq_add, Int.cast_prod]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hm : ((x + s m : ℤ) : ℚ) = ((r m * r m : ℤ) : ℚ) := congrArg Int.cast (hr m)
    push_cast at hm
    rw [sq, hm]
  choose y hy using hex
  let φ : T → ℚ × ℚ := fun x ↦ ((x.1 : ℚ), y x)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hq : (a.1 : ℚ) = (b.1 : ℚ) := congrArg Prod.fst hab
    exact Subtype.ext (Int.cast_injective hq)
  have hφ_maps : Set.MapsTo φ Set.univ {(x, y) : ℚ × ℚ | y ^ 2 = f.eval x} :=
    fun x _ ↦ hy x
  have hcard : (T.card : ℕ∞) ≤ ack 9 6 := by
    calc (T.card : ℕ∞) = (Set.univ : Set T).encard := by simp [Set.encard_univ]
      _ ≤ {(x, y) : ℚ × ℚ | y ^ 2 = f.eval x}.encard :=
        Set.encard_le_encard_of_injOn hφ_maps hφ_inj.injOn
      _ ≤ ack 9 6 := hbound
  exact_mod_cast hcard

/-- **Explicit quantitative bound for Erdős Problem #782 (Part I).** Every quasi-progression of
diameter `C` in the squares has length at most `ack 9 6 * (C + 1) ^ 4 + 4`. -/
theorem quasiProgression_squares_length_le {C k : ℕ}
    (h : ContainsQuasiProgression {n : ℕ | IsSquare n} C k) :
    k ≤ ack 9 6 * (C + 1) ^ 4 + 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, d, hd, hsq, hstep⟩ := h
  set M := ack 9 6
  set N := M * (C + 1) ^ 4 + 1
  have hNk : N + 4 ≤ k := by omega
  -- `x` is strictly increasing on `[0, k)`.
  have hinc : ∀ i j, i < j → j < k → x i < x j := by
    intro i j hij hjk
    induction j with
    | zero => omega
    | succ j ih =>
      have hprev : x j < x (j + 1) := by
        have := (hstep j hjk).1
        omega
      by_cases hlt' : i < j
      · exact (ih hlt' (by omega)).trans hprev
      · have heq : i = j := by omega
        subst heq
        exact hprev
  -- Record the 4 consecutive step offsets in `Fin 4 → Fin (C + 1)` for each start `i < N`.
  let tag : ℕ → (Fin 4 → Fin (C + 1)) := fun i m ↦
    if hi : i < N then
      ⟨x (i + m.1 + 1) - (x (i + m.1) + d), by
        have hlt_k : i + m.1 + 1 < k := by omega
        have := (hstep (i + m.1) hlt_k).2
        omega⟩
    else ⟨0, Nat.succ_pos C⟩
  have hmaps : ∀ i ∈ Finset.range N, tag i ∈ (Finset.univ : Finset (Fin 4 → Fin (C + 1))) :=
    fun _ _ ↦ Finset.mem_univ _
  have hcard_mul : (Finset.univ : Finset (Fin 4 → Fin (C + 1))).card * M < (Finset.range N).card := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Finset.card_range, N]
    rw [mul_comm]
    omega
  obtain ⟨r, -, hF_card⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard_mul
  set F := (Finset.range N).filter (fun i ↦ tag i = r)
  -- Cumulative shifts determined by the 4-tuple `r` and step `d ≥ 1`.
  let s : Fin 5 → ℤ := fun m ↦
    match m with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => (d + (r 0).1 : ℕ)
    | ⟨2, _⟩ => (2 * d + (r 0).1 + (r 1).1 : ℕ)
    | ⟨3, _⟩ => (3 * d + (r 0).1 + (r 1).1 + (r 2).1 : ℕ)
    | ⟨4, _⟩ => (4 * d + (r 0).1 + (r 1).1 + (r 2).1 + (r 3).1 : ℕ)
  have hs : StrictMono s := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [s] <;> omega
  have hstep_eq : ∀ i ∈ F, ∀ m : Fin 4,
      x (i + m.1 + 1) = x (i + m.1) + d + (r m).1 := by
    intro i hi m
    have hiN : i < N := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have htag : tag i m = r m := congrFun (Finset.mem_filter.mp hi).2 m
    have hval : (tag i m).1 = (r m).1 := congrArg Fin.val htag
    simp only [tag, hiN, ↓reduceDIte] at hval
    have hle := (hstep (i + m.1) (by omega)).1
    omega
  have hshift_eq : ∀ i ∈ F, ∀ m : Fin 5, (x i : ℤ) + s m = (x (i + m.1) : ℤ) := by
    intro i hi m
    have h0 : x (i + 1) = x i + d + (r 0).1 := by simpa using hstep_eq i hi 0
    have h1 : x (i + 2) = x (i + 1) + d + (r 1).1 := by simpa using hstep_eq i hi 1
    have h2 : x (i + 3) = x (i + 2) + d + (r 2).1 := by simpa using hstep_eq i hi 2
    have h3 : x (i + 4) = x (i + 3) + d + (r 3).1 := by simpa using hstep_eq i hi 3
    fin_cases m <;> simp only [s, Nat.add_zero] <;> omega
  -- Map `F` injectively to integers `T` where all 5 translates are squares.
  let T : Finset ℤ := F.image (fun i ↦ (x i : ℤ))
  have hT_card : T.card = F.card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
    have haN : a < N := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hbN : b < N := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hxeq : x a = x b := Int.ofNat.inj hab
    rcases lt_trichotomy a b with h1 | rfl | h2
    · exact False.elim ((hinc a b h1 (by omega)).ne hxeq)
    · rfl
    · exact False.elim ((hinc b a h2 (by omega)).ne hxeq.symm)
  have hT_sq : ∀ z ∈ T, ∀ m : Fin 5, IsSquare (z + s m) := by
    intro z hz m
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hiN : i < N := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [hshift_eq i hi m]
    obtain ⟨u, hu⟩ := hsq (i + m.1) (by omega)
    exact ⟨(u : ℤ), by exact_mod_cast hu⟩
  have hle : T.card ≤ M := card_five_shift_squares_le hs hT_sq
  omega

/-- **Formal disproof (over abc-lean, no further hypotheses) of Erdős Problem #782 (Part I).** There is no diameter `C > 0` for
which the squares contain arbitrarily long quasi-progressions of diameter `C`. -/
theorem not_erdos_782_parts_i :
    ¬ (∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ContainsQuasiProgression {n : ℕ | IsSquare n} C k) := by
  rintro ⟨C, -, hC⟩
  have hle := quasiProgression_squares_length_le (hC (ack 9 6 * (C + 1) ^ 4 + 5))
  omega

/-- Any set of at least `2 * m + 1` nonzero integers contains `m + 2` strictly increasing subset
sums. -/
theorem exists_strictMono_subset_sums {α : Type*} [DecidableEq α] {U : Finset α}
    {b : α → ℤ} (hb : ∀ i ∈ U, b i ≠ 0) {m : ℕ} (hU : 2 * m + 1 ≤ U.card) :
    ∃ (u : Fin (m + 2) → ℤ) (E : Fin (m + 2) → Finset α),
      StrictMono u ∧ (∀ k, E k ⊆ U) ∧ ∀ k, u k = ∑ i ∈ E k, b i := by
  let Upos := U.filter (fun i ↦ 0 < b i)
  let Uneg := U.filter (fun i ↦ b i < 0)
  have hdisj : Disjoint Upos Uneg := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hunion : Upos ∪ Uneg = U := by
    ext i
    simp only [Upos, Uneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      have hne := hb i hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hi, hlt⟩
      · exact Or.inl ⟨hi, hgt⟩
  have hsum_card : Upos.card + Uneg.card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Extract `m + 1` elements of the same sign and take nested prefix sums.
  have hsame : m + 1 ≤ Upos.card ∨ m + 1 ≤ Uneg.card := by omega
  rcases hsame with hpos | hneg
  · obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq hpos
    let e : Fin (m + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let E : Fin (m + 2) → Finset α := fun k ↦
      (Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < k.1)).image (fun j ↦ (e j).1)
    let u : Fin (m + 2) → ℤ := fun k ↦ ∑ i ∈ E k, b i
    refine ⟨u, E, ?_, ?_, fun _ ↦ rfl⟩
    · refine strictMono_nat_of_lt_succ_aux (n := m + 2) (f := u) ?_
      intro k hk
      have hmem_k : (e ⟨k, by omega⟩).1 ∈ Upos := hSU (e ⟨k, by omega⟩).2
      have hb_pos : 0 < b (e ⟨k, by omega⟩).1 := (Finset.mem_filter.mp hmem_k).2
      have hnotmem : (e ⟨k, by omega⟩).1 ∉ E ⟨k, by omega⟩ := by
        simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and]
        intro j hjk heq
        have hj : j = ⟨k, by omega⟩ := e.injective (Subtype.ext heq)
        have hjval : j.1 = k := congrArg Fin.val hj
        omega
      have hE_succ : E ⟨k + 1, hk⟩ = insert (e ⟨k, by omega⟩).1 (E ⟨k, by omega⟩) := by
        ext x
        simp only [E, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨j, hjk, rfl⟩
          change j.1 < k + 1 at hjk
          by_cases hlt : j.1 < k
          · exact Or.inr ⟨j, hlt, rfl⟩
          · left
            have : j = ⟨k, by omega⟩ := Fin.ext (show j.1 = k by omega)
            rw [this]
        · rintro (rfl | ⟨j, hjk, rfl⟩)
          · exact ⟨⟨k, by omega⟩, by change k < k + 1; omega, rfl⟩
          · change j.1 < k at hjk
            exact ⟨j, by omega, rfl⟩
      simp only [u, hE_succ, Finset.sum_insert hnotmem]
      linarith
    · intro k x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp (hSU (e j).2)).1
  · obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq hneg
    let e : Fin (m + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    -- Take suffix sums so that removing negative elements increases the sum strictly.
    let E : Fin (m + 2) → Finset α := fun k ↦
      (Finset.univ.filter (fun j : Fin (m + 1) ↦ k.1 ≤ j.1)).image (fun j ↦ (e j).1)
    let u : Fin (m + 2) → ℤ := fun k ↦ ∑ i ∈ E k, b i
    refine ⟨u, E, ?_, ?_, fun _ ↦ rfl⟩
    · refine strictMono_nat_of_lt_succ_aux (n := m + 2) (f := u) ?_
      intro k hk
      have hmem_k : (e ⟨k, by omega⟩).1 ∈ Uneg := hSU (e ⟨k, by omega⟩).2
      have hb_neg : b (e ⟨k, by omega⟩).1 < 0 := (Finset.mem_filter.mp hmem_k).2
      have hnotmem : (e ⟨k, by omega⟩).1 ∉ E ⟨k + 1, hk⟩ := by
        simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and]
        intro j hjk heq
        have hj : j = ⟨k, by omega⟩ := e.injective (Subtype.ext heq)
        have hjval : j.1 = k := congrArg Fin.val hj
        omega
      have hE_eq : E ⟨k, by omega⟩ = insert (e ⟨k, by omega⟩).1 (E ⟨k + 1, hk⟩) := by
        ext x
        simp only [E, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨j, hjk, rfl⟩
          change k ≤ j.1 at hjk
          by_cases hgt : k + 1 ≤ j.1
          · exact Or.inr ⟨j, hgt, rfl⟩
          · left
            have : j = ⟨k, by omega⟩ := Fin.ext (show j.1 = k by omega)
            rw [this]
        · rintro (rfl | ⟨j, hjk, rfl⟩)
          · exact ⟨⟨k, by omega⟩, by change k ≤ k; omega, rfl⟩
          · change k + 1 ≤ j.1 at hjk
            exact ⟨j, by omega, rfl⟩
      simp only [u, hE_eq, Finset.sum_insert hnotmem]
      linarith
    · intro k x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp (hSU (e j).2)).1
where
  strictMono_nat_of_lt_succ_aux {n : ℕ} {f : Fin n → ℤ}
      (h : ∀ k (hk : k + 1 < n), f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩) : StrictMono f := by
    intro a b hab
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    change a < b at hab
    induction b with
    | zero => omega
    | succ b ih =>
      have hstep := h b hb
      by_cases hlt : a < b
      · exact (ih (by omega) hlt).trans hstep
      · have heq : a = b := by omega
        subst heq
        exact hstep

/-- **Explicit quantitative bound for Erdős Problem #782 (Part II).** Every Hilbert cube with
nonzero generators contained in the squares has dimension at most `2 * ack 9 6 + 7`. -/
theorem hilbertCube_squares_dim_le {d : ℕ} {a : ℤ} {b : Fin d → ℤ} (hb : ∀ i, b i ≠ 0)
    (hcube : hilbertCube a b ⊆ {n : ℤ | IsSquare n}) : d ≤ 2 * ack 9 6 + 7 := by
  by_contra hlt
  push Not at hlt
  set M := ack 9 6
  let U₁ : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ i.1 < 7)
  let U₂ : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ 7 ≤ i.1)
  have hdisj : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hU₁_card : U₁.card = 7 := by
    have hbij : U₁ = Finset.univ.image (fun j : Fin 7 ↦ (⟨j.1, by omega⟩ : Fin d)) := by
      ext i
      simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.2
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact Fin.ext (by simpa using congrArg Fin.val hxy)
  have hU₂_card : 2 * M + 1 ≤ U₂.card := by
    have hunion : U₁ ∪ U₂ = Finset.univ := by
      ext i
      simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hsum : U₁.card + U₂.card = d := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  -- Extract 5 strictly increasing shifts from `U₁` (`7 = 2 * 3 + 1`) and `M + 2` distinct base
  -- points from `U₂` (`2 * M + 1`).
  obtain ⟨s, E₁, hs, hE₁_sub, hs_eq⟩ :=
    exists_strictMono_subset_sums (U := U₁) (fun i _ ↦ hb i) (m := 3) (by omega)
  obtain ⟨u, E₂, hu, hE₂_sub, hu_eq⟩ :=
    exists_strictMono_subset_sums (U := U₂) (fun i _ ↦ hb i) (m := M) hU₂_card
  let T : Finset ℤ := Finset.univ.image (fun j : Fin (M + 2) ↦ a + u j)
  have hT_card : T.card = M + 2 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact hu.injective (add_left_cancel hxy)
  have hT_sq : ∀ x ∈ T, ∀ m : Fin 5, IsSquare (x + s m) := by
    intro x hx m
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    have hdj : Disjoint (E₂ j) (E₁ m) := Disjoint.mono (hE₂_sub j) (hE₁_sub m) hdisj.symm
    have hmem : a + u j + s m ∈ hilbertCube a b := by
      refine ⟨E₂ j ∪ E₁ m, ?_⟩
      rw [Finset.sum_union hdj, ← hu_eq j, ← hs_eq m, add_assoc]
    exact hcube hmem
  have hle : T.card ≤ M := card_five_shift_squares_le hs hT_sq
  omega

/-- **Formal disproof (over abc-lean, no further hypotheses) of Erdős Problem #782 (Part II).** The squares do not contain
arbitrarily large Hilbert cubes with nonzero generators. -/
theorem not_erdos_782_parts_ii :
    ¬ (∀ d : ℕ, ∃ (a : ℤ) (b : Fin d → ℤ),
      (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n}) := by
  intro h
  obtain ⟨a, b, hb, hcube⟩ := h (2 * ack 9 6 + 8)
  have hle := hilbertCube_squares_dim_le hb hcube
  omega

/-! ### Sharp non-vacuity controls -/

/-- Non-vacuity control 1: `{1, 25, 49}` is a 3-term arithmetic progression (diameter `0`) of
squares. -/
theorem containsQuasiProgression_squares_three :
    ContainsQuasiProgression {n : ℕ | IsSquare n} 0 3 := by
  refine ⟨fun i ↦ 1 + 24 * i, 24, by norm_num, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact ⟨1, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨7, by norm_num⟩
  · intro i _
    show 1 + 24 * i + 24 ≤ 1 + 24 * (i + 1) ∧ 1 + 24 * (i + 1) ≤ 1 + 24 * i + 24 + 0
    omega

/-- Non-vacuity control 2: `{1, 4, 9, 16}` is a 4-term quasi-progression of diameter `4` in the
squares (`d = 3`, steps `3, 5, 7`), confirming `C > 0` admits length `≥ 4` despite the impossibility
of 4-term APs. -/
theorem containsQuasiProgression_squares_four :
    ContainsQuasiProgression {n : ℕ | IsSquare n} 4 4 := by
  refine ⟨fun i ↦ (i + 1) ^ 2, 3, by norm_num, ?_, ?_⟩
  · intro i _
    exact ⟨i + 1, by ring⟩
  · intro i hi
    have hi3 : i < 3 := by omega
    interval_cases i <;> norm_num

/-- Non-vacuity control 3: `0 + {0, 9} + {0, 16} = {0, 9, 16, 25}` is a 2-dimensional Hilbert cube
of squares. -/
theorem hilbertCube_squares_dim_two :
    ∃ (a : ℤ) (b : Fin 2 → ℤ), (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n} := by
  refine ⟨0, ![9, 16], ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · rintro x ⟨ε, rfl⟩
    have hε : ε ∈ (Finset.univ : Finset (Finset (Fin 2))) := Finset.mem_univ ε
    fin_cases ε
    · exact ⟨0, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩

/-- Non-vacuity control 4: `4 + {0, 4485} + {0, 7392} + {0, 20160}` is an explicit 3-dimensional
Hilbert cube of squares (`2², 67², 86², 109², 142², 157², 166², 179²`), certifying that the finite
dimension ceiling of `hilbertCube_squares_dim_le` is at least `3`. -/
theorem hilbertCube_squares_dim_three :
    ∃ (a : ℤ) (b : Fin 3 → ℤ), (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n} := by
  refine ⟨4, ![4485, 7392, 20160], ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · rintro x ⟨ε, rfl⟩
    have hcheck : ∀ S : Finset (Fin 3),
        IsSquare (4 + ∑ i ∈ S, (![4485, 7392, 20160] : Fin 3 → ℤ) i) := by
      intro S
      fin_cases S
      · exact ⟨2, by decide⟩
      · exact ⟨67, by decide⟩
      · exact ⟨86, by decide⟩
      · exact ⟨109, by decide⟩
      · exact ⟨142, by decide⟩
      · exact ⟨157, by decide⟩
      · exact ⟨166, by decide⟩
      · exact ⟨179, by decide⟩
    exact hcheck ε

end Erdos782
