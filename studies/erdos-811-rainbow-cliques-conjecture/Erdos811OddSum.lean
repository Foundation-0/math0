import Erdos811Blowup
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Odd-$\ell$ One-Layer Cyclic Sum Colouring (Lemma 2 & Strengthened Axenovich–Clemen)

For any odd $\ell \ge 1$, defines the balanced $1$-factorization `oddSumLab ℓ` of $K_{\ell+1}$
on `Option (ZMod ℓ)`:
- `C(some x, some y) = x + y` ($x \neq y$),
- `C(some x, none) = 2 * x`.

Proves the general 3-AP excess counting bound (`oddSumLab_noRainbowClique`):
for any odd $\ell \ge 3$ and any $p \ge 4$ with $\ell \le p^2 - 3p$, `oddSumLab ℓ` contains
no rainbow copy of $K_p$.

Immediate corollaries:
1. `not_hasRainbowProperty_odd_m`: `¬ HasRainbowProperty K_q` for ALL $q \ge 6$ with
   $q \equiv 2, 3 \pmod 4$ (including $q = 6, 7$).
2. `erdos_811_variants_cliques`: verbatim statement of Axenovich–Clemen Theorem 1.4.
3. `axenovich_clemen_strengthened`: for all odd $\ell \ge 3$, $k \ge 1$, and $p \ge 4$ with
   $p^2 - 3p \ge \ell$, $K_{(\ell+1)^k}$ admits a balanced $\ell$-colouring avoiding rainbow $K_p$
   (improving the threshold from $\lfloor \sqrt{\ell} + 7/2 \rfloor$ to $\approx \sqrt{\ell} + 3/2$).
4. `erdos_811_variants_axenovich_clemen`: verbatim statement of Axenovich–Clemen Theorem 3.3.
-/

open SimpleGraph

namespace Erdos811

section OddSumColoring

/-- The cyclic 1-factorization colouring of $K_{\ell+1}$ on `Option (ZMod ℓ)`. -/
def oddSumFun (ℓ : ℕ) : Option (ZMod ℓ) → Option (ZMod ℓ) → ZMod ℓ
  | some x, some y => x + y
  | some x, none => 2 * x
  | none, some y => 2 * y
  | none, none => 0

theorem oddSumFun_comm (ℓ : ℕ) (u v : Option (ZMod ℓ)) :
    oddSumFun ℓ u v = oddSumFun ℓ v u := by
  cases u <;> cases v <;> simp [oddSumFun, add_comm]

/-- `oddSumFun ℓ` packaged as a `TopEdgeLabeling`. -/
def oddSumLab (ℓ : ℕ) : TopEdgeLabeling (Option (ZMod ℓ)) (ZMod ℓ) :=
  EdgeLabeling.mk (fun u v _ => oddSumFun ℓ u v) (fun u v _ => oddSumFun_comm ℓ v u)

/-- For odd `ℓ`, multiplication by `2` on `ZMod ℓ` has explicit inverse `((ℓ + 1) / 2 : ZMod ℓ)`. -/
lemma two_mul_half_odd {ℓ : ℕ} (hodd : Odd ℓ) :
    (2 : ZMod ℓ) * (((ℓ + 1) / 2 : ℕ) : ZMod ℓ) = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv]
  have h1 : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1))
      = (((2 * k + 1) + 1 : ℕ) : ZMod (2 * k + 1)) := by
    push_cast; ring
  rw [h1, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

/-- For odd `ℓ`, `2 * x = 2 * y` in `ZMod ℓ` implies `x = y`. -/
lemma mul_two_injective_of_odd {ℓ : ℕ} (hodd : Odd ℓ) {x y : ZMod ℓ}
    (h : 2 * x = 2 * y) : x = y := by
  have hinv := two_mul_half_odd hodd
  calc x = 1 * x := (one_mul x).symm
    _ = (((ℓ + 1) / 2 : ℕ) : ZMod ℓ) * (2 * x) := by
        rw [← hinv]; ring
    _ = (((ℓ + 1) / 2 : ℕ) : ZMod ℓ) * (2 * y) := by rw [h]
    _ = 1 * y := by rw [← mul_assoc, mul_comm _ (2 : ZMod ℓ), hinv]
    _ = y := one_mul y

/-- For every odd `ℓ ≥ 1`, `oddSumLab ℓ` is 1-balanced on `Option (ZMod ℓ)`. -/
theorem oddSumLab_isBalancedDeg {ℓ : ℕ} [NeZero ℓ] (hodd : Odd ℓ) :
    IsBalancedDeg (oddSumLab ℓ) 1 := by
  intro c v
  cases v with
  | none =>
    let w : Option (ZMod ℓ) := some ((((ℓ + 1) / 2 : ℕ) : ZMod ℓ) * c)
    have hset : ((oddSumLab ℓ).labelGraph c).neighborSet none = {w} := by
      ext u
      simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
        Set.mem_singleton_iff, oddSumLab, EdgeLabeling.get_mk]
      cases u with
      | none => simp [w]
      | some y =>
        simp only [oddSumFun, ne_eq, reduceCtorEq, not_false_eq_true, exists_true_left,
          Option.some.injEq, w]
        constructor
        · intro hy
          apply mul_two_injective_of_odd hodd
          rw [hy, ← mul_assoc, two_mul_half_odd hodd, one_mul]
        · intro hy
          rw [hy, ← mul_assoc, two_mul_half_odd hodd, one_mul]
    rw [hset, Set.ncard_singleton]
  | some x =>
    by_cases hcx : c = 2 * x
    · have hset : ((oddSumLab ℓ).labelGraph c).neighborSet (some x) = {none} := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
          Set.mem_singleton_iff, oddSumLab, EdgeLabeling.get_mk]
        cases u with
        | none =>
          simp [oddSumFun, hcx]
        | some y =>
          simp only [oddSumFun, ne_eq, Option.some.injEq, reduceCtorEq, iff_false, not_exists]
          intro hxy hsum
          apply hxy
          have : x + y = x + x := by rw [hsum, hcx, two_mul]
          exact (add_left_cancel this).symm
      rw [hset, Set.ncard_singleton]
    · have hne : x ≠ c - x := by
        intro h
        apply hcx
        have : x + x = c := by
          calc x + x = x + (c - x) := by nth_rw 2 [h]
            _ = c := add_sub_cancel x c
        rw [two_mul, this]
      have hset : ((oddSumLab ℓ).labelGraph c).neighborSet (some x) = {some (c - x)} := by
        ext u
        simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
          Set.mem_singleton_iff, oddSumLab, EdgeLabeling.get_mk]
        cases u with
        | none =>
          simp only [oddSumFun, ne_eq, reduceCtorEq, not_false_eq_true, exists_true_left,
            iff_false]
          exact fun h => hcx h.symm
        | some y =>
          simp only [oddSumFun, ne_eq, Option.some.injEq]
          constructor
          · rintro ⟨_, hsum⟩
            exact eq_sub_of_add_eq' hsum
          · intro hy
            subst hy
            exact ⟨hne, add_sub_cancel x c⟩
      rw [hset, Set.ncard_singleton]

/-- General 3-AP excess counting obstruction for `oddSumLab ℓ`:
if `ℓ` is odd, `p ≥ 4`, and `ℓ ≤ p ^ 2 - 3 * p`, then `oddSumLab ℓ` contains no rainbow `K_p`. -/
theorem oddSumLab_noRainbowClique {ℓ p : ℕ} [NeZero ℓ] (hodd : Odd ℓ) (hp : 4 ≤ p)
    (hbound : ℓ ≤ p * p - 3 * p) :
    ∀ f : (⊤ : SimpleGraph (Fin p)).Copy ⊤, ¬ IsRainbow f.toHom (oddSumLab ℓ) := by
  classical
  intro f hf
  rw [isRainbow_top_iff] at hf
  let S : Finset (Option (ZMod ℓ)) := Finset.univ.image f
  have hScard : S.card = p := by
    dsimp only [S]
    have hf_inj : Function.Injective (⇑f) := f.injective'
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  -- Extract the finite vertices A ⊆ ZMod ℓ
  let A : Finset (ZMod ℓ) := Finset.univ.filter (fun x => some x ∈ S)
  -- Helper: recover preimage in Fin p for any vertex in S
  have mem_S_iff : ∀ v, v ∈ S ↔ ∃ i : Fin p, f i = v := by
    intro v; simp [S]
  -- Rainbow distinctness of unordered sums inside A
  have hsum_inj : ∀ {u1 v1 u2 v2 : ZMod ℓ},
      u1 ∈ A → v1 ∈ A → u2 ∈ A → v2 ∈ A → u1 ≠ v1 → u2 ≠ v2 →
      u1 + v1 = u2 + v2 → (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2) := by
    intro u1 v1 u2 v2 hu1 hv1 hu2 hv2 hne1 hne2 hsum
    obtain ⟨i1, hi1⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hu1).2
    obtain ⟨j1, hj1⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hv1).2
    obtain ⟨i2, hi2⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hu2).2
    obtain ⟨j2, hj2⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hv2).2
    have hij1 : i1 ≠ j1 := fun h => hne1 (Option.some.inj (hi1.symm.trans ((congrArg f h).trans hj1)))
    have hij2 : i2 ≠ j2 := fun h => hne2 (Option.some.inj (hi2.symm.trans ((congrArg f h).trans hj2)))
    have hcol : (oddSumLab ℓ).get (f i1) (f j1) (f.injective'.ne hij1)
        = (oddSumLab ℓ).get (f i2) (f j2) (f.injective'.ne hij2) := by
      simp only [oddSumLab, hi1, hj1, hi2, hj2, oddSumFun]
      exact hsum
    have hsym := hf i1 j1 i2 j2 hij1 hij2 hcol
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      exact ⟨Option.some.inj (hi1.symm.trans hi2), Option.some.inj (hj1.symm.trans hj2)⟩
    · right
      exact ⟨Option.some.inj (hi1.symm.trans hj2), Option.some.inj (hj1.symm.trans hi2)⟩
  -- Nonzero difference map on A.offDiag
  let diff : ZMod ℓ × ZMod ℓ → ZMod ℓ := fun p => p.1 - p.2
  let Im : Finset (ZMod ℓ) := A.offDiag.image diff
  have hIm_sub : Im ⊆ Finset.univ.erase (0 : ZMod ℓ) := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_offDiag] at hxy
    rw [Finset.mem_erase]
    exact ⟨sub_ne_zero.mpr hxy.2.2, Finset.mem_univ _⟩
  have hIm_card : Im.card ≤ ℓ - 1 := by
    have h1 := Finset.card_le_card hIm_sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at h1
    exact h1
  -- Key collision dichotomy for two distinct ordered pairs with the same difference
  have hpair_dich : ∀ {x1 y1 x2 y2 : ZMod ℓ},
      (x1, y1) ∈ A.offDiag → (x2, y2) ∈ A.offDiag →
      (x1, y1) ≠ (x2, y2) → x1 - y1 = x2 - y2 → x1 = y2 ∨ x2 = y1 := by
    intro x1 y1 x2 y2 h1 h2 hne hdiff
    rw [Finset.mem_offDiag] at h1 h2
    have hsum : x1 + y2 = x2 + y1 := by linear_combination hdiff
    by_cases ha : x1 = y2
    · exact Or.inl ha
    · by_cases hb : x2 = y1
      · exact Or.inr hb
      · exfalso
        rcases hsum_inj h1.1 h2.2.1 h2.1 h1.2.1 ha hb hsum with ⟨hx, hy⟩ | ⟨hx, _⟩
        · exact hne (Prod.ext hx hy.symm)
        · exact h1.2.2 hx
  -- Partition A by membership of none in S
  have hA_image : S.erase none = A.image some := by
    ext v
    cases v with
    | none => simp
    | some x => simp [A]
  by_cases hnone : none ∈ S
  · -- Case 1: ∞ ∈ S, so A.card = p - 1 and diff is injective on A.offDiag!
    have hAcard : A.card = p - 1 := by
      have h1 : (S.erase none).card = p - 1 := by rw [Finset.card_erase_of_mem hnone, hScard]
      rw [hA_image, Finset.card_image_of_injective _ (Option.some_injective _)] at h1
      exact h1
    obtain ⟨iInf, hiInf⟩ := (mem_S_iff none).mp hnone
    -- No 3-AP u + w = 2 * v in A when ∞ ∈ S
    have hno_ap : ∀ {u v w : ZMod ℓ}, u ∈ A → v ∈ A → w ∈ A → u ≠ w → u + w ≠ 2 * v := by
      intro u v w hu hv hw huw heq
      obtain ⟨iu, hiu⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hu).2
      obtain ⟨iv, hiv⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hv).2
      obtain ⟨iw, hiw⟩ := (mem_S_iff _).mp (Finset.mem_filter.mp hw).2
      have hiuw : iu ≠ iw := fun h => huw (Option.some.inj (hiu.symm.trans ((congrArg f h).trans hiw)))
      have hivInf : iv ≠ iInf := fun h =>
        Option.some_ne_none v (hiv.symm.trans ((congrArg f h).trans hiInf))
      have hcol : (oddSumLab ℓ).get (f iu) (f iw) (f.injective'.ne hiuw)
          = (oddSumLab ℓ).get (f iv) (f iInf) (f.injective'.ne hivInf) := by
        simp only [oddSumLab, hiu, hiw, hiv, hiInf, oddSumFun]
        exact heq
      have hsym := hf iu iw iv iInf hiuw hivInf hcol
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hwi⟩ | ⟨hui, _⟩
      · exact Option.some_ne_none w (hiw.symm.trans ((congrArg f hwi).trans hiInf))
      · exact Option.some_ne_none u (hiu.symm.trans ((congrArg f hui).trans hiInf))
    have hinj : Set.InjOn diff (A.offDiag : Set (ZMod ℓ × ZMod ℓ)) := by
      rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 hdiff
      by_contra hne
      have h1' : (x1, y1) ∈ A.offDiag := h1
      have h2' : (x2, y2) ∈ A.offDiag := h2
      have h1m := Finset.mem_offDiag.mp h1'
      have h2m := Finset.mem_offDiag.mp h2'
      rcases hpair_dich h1' h2' hne hdiff with hxy | hxy
      · -- x1 = y2 ⇒ y1 + x2 = 2 * x1
        have hne_yx : y1 ≠ x2 := by
          intro heq
          apply h1m.2.2
          apply mul_two_injective_of_odd hodd
          have : 2 * x1 = 2 * y1 := by linear_combination hdiff + hxy - heq
          exact this
        exact hno_ap h1m.2.1 h1m.1 h2m.1 hne_yx (by linear_combination -hdiff - hxy)
      · -- x2 = y1 ⇒ y2 + x1 = 2 * x2
        have hne_yx : y2 ≠ x1 := by
          intro heq
          apply h2m.2.2
          apply mul_two_injective_of_odd hodd
          have : 2 * x2 = 2 * y2 := by linear_combination -hdiff + hxy - heq
          exact this
        exact hno_ap h2m.2.1 h2m.1 h1m.1 hne_yx (by linear_combination hdiff - hxy)
    have hcard_eq : Im.card = A.offDiag.card := Finset.card_image_of_injOn hinj
    rw [Finset.offDiag_card, hAcard] at hcard_eq
    have hle : (p - 1) * (p - 1) - (p - 1) ≤ ℓ - 1 := by omega
    have hcalc : (p - 1) * (p - 1) - (p - 1) = p * p - 3 * p + 2 := by
      have hp1 : 1 ≤ p := by omega
      have hsq1 : p - 1 ≤ (p - 1) * (p - 1) := by nlinarith
      have hsq3 : 3 * p ≤ p * p := by nlinarith
      zify [hp1, hsq1, hsq3]
      ring
    omega
  · -- Case 2: ∞ ∉ S, so A.card = p and excess ≤ |T| ≤ 2 * p!
    have hAcard : A.card = p := by
      have h1 : S.erase none = S := Finset.erase_eq_of_notMem hnone
      rw [h1] at hA_image
      have h2 := congrArg Finset.card hA_image
      rw [hScard, Finset.card_image_of_injective _ (Option.some_injective _)] at h2
      exact h2.symm
    -- Define the set T of ordered 3-APs (u, v, w) in A with u ≠ w and u + w = 2 * v
    let T : Finset (ZMod ℓ × ZMod ℓ × ZMod ℓ) :=
      (A ×ˢ A ×ˢ A).filter (fun t => t.1 ≠ t.2.2 ∧ t.1 + t.2.2 = 2 * t.2.1)
    -- Step 2a: Upper bound T.card ≤ 2 * A.card
    have hT_le : T.card ≤ 2 * A.card := by
      have hpart : T.card = ∑ v ∈ A, (T.filter (fun t => t.2.1 = v)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext t
          simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_product]
          constructor
          · intro ht
            exact ⟨t.2.1, ht.1.2.1, ht, rfl⟩
          · rintro ⟨_, _, ht, _⟩; exact ht
        · intro v1 _ v2 _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          exact hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
      rw [hpart]
      calc ∑ v ∈ A, (T.filter (fun t => t.2.1 = v)).card
          ≤ ∑ _v ∈ A, 2 := by
            apply Finset.sum_le_sum
            intro v hv
            by_cases hne : (T.filter (fun t => t.2.1 = v)).Nonempty
            · obtain ⟨⟨u0, v0, w0⟩, h0⟩ := hne
              have h0T := (Finset.mem_filter.mp h0).1
              have hv0 : v0 = v := (Finset.mem_filter.mp h0).2
              subst hv0
              have h0m := Finset.mem_filter.mp h0T
              have h0A := Finset.mem_product.mp h0m.1
              have h0A2 := Finset.mem_product.mp h0A.2
              have hsub : T.filter (fun t => t.2.1 = v0)
                  ⊆ {(u0, v0, w0), (w0, v0, u0)} := by
                intro ⟨u, v', w⟩ ht
                have htT := (Finset.mem_filter.mp ht).1
                have hv' : v' = v0 := (Finset.mem_filter.mp ht).2
                subst hv'
                have htm := Finset.mem_filter.mp htT
                have htA := Finset.mem_product.mp htm.1
                have htA2 := Finset.mem_product.mp htA.2
                have hsum : u + w = u0 + w0 := htm.2.2.trans h0m.2.2.symm
                rcases hsum_inj htA.1 htA2.2 h0A.1 h0A2.2 htm.2.1 h0m.2.1 hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp
                · simp
              exact (Finset.card_le_card hsub).trans Finset.card_le_two
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
              omega
        _ = 2 * A.card := by simp [mul_comm]
    -- Step 2b: Lower bound A.offDiag.card - Im.card ≤ T.card via direct injection per fibre!
    have hT_ge : A.offDiag.card - Im.card ≤ T.card := by
      -- For each d ∈ Im, pick one representative p0 d ∈ A.offDiag with diff (p0 d) = d
      have hex : ∀ d ∈ Im, ∃ q ∈ A.offDiag, diff q = d := fun d hd => Finset.mem_image.mp hd
      let pick : ∀ d, d ∈ Im → ZMod ℓ × ZMod ℓ := fun d hd => (hex d hd).choose
      have hpick_mem : ∀ d (hd : d ∈ Im), pick d hd ∈ A.offDiag := fun d hd => (hex d hd).choose_spec.1
      have hpick_diff : ∀ d (hd : d ∈ Im), diff (pick d hd) = d := fun d hd => (hex d hd).choose_spec.2
      -- Excess pairs E = A.offDiag \ image(pick)
      let Pset : Finset (ZMod ℓ × ZMod ℓ) := Im.attach.image (fun d => pick d.1 d.2)
      have hPsub : Pset ⊆ A.offDiag := by
        intro q hq
        obtain ⟨⟨d, hd⟩, _, rfl⟩ := Finset.mem_image.mp hq
        exact hpick_mem d hd
      have hPcard : Pset.card = Im.card := by
        rw [Finset.card_image_of_injOn]
        · exact Finset.card_attach
        · rintro ⟨d1, hd1⟩ _ ⟨d2, hd2⟩ _ heq
          ext
          calc d1 = diff (pick d1 hd1) := (hpick_diff d1 hd1).symm
            _ = diff (pick d2 hd2) := congrArg diff heq
            _ = d2 := hpick_diff d2 hd2
      let E : Finset (ZMod ℓ × ZMod ℓ) := A.offDiag \ Pset
      have hEcard : E.card = A.offDiag.card - Im.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPsub, hPcard]
      -- Define injection φ : E → T
      let φ : ZMod ℓ × ZMod ℓ → ZMod ℓ × ZMod ℓ × ZMod ℓ := fun q =>
        if hq : diff q ∈ Im then
          let p0 := pick (diff q) hq
          if q.1 = p0.2 then (q.2, q.1, p0.1) else (p0.2, p0.1, q.1)
        else (0, 0, 0)
      have hφ_mem : ∀ q ∈ E, φ q ∈ T := by
        intro q hq
        have hqA : q ∈ A.offDiag := (Finset.mem_sdiff.mp hq).1
        have hqNP : q ∉ Pset := (Finset.mem_sdiff.mp hq).2
        have hd : diff q ∈ Im := Finset.mem_image_of_mem diff hqA
        let p0 := pick (diff q) hd
        have hp0A : p0 ∈ A.offDiag := hpick_mem (diff q) hd
        have hp0d : diff p0 = diff q := hpick_diff (diff q) hd
        have hne : q ≠ p0 := fun heq => hqNP (Finset.mem_image.mpr ⟨⟨diff q, hd⟩, Finset.mem_attach _ _, heq.symm⟩)
        have hqm := Finset.mem_offDiag.mp hqA
        have hp0m := Finset.mem_offDiag.mp hp0A
        have hdich := hpair_dich hqA hp0A hne hp0d.symm
        simp only [φ, dite_eq_left hd]
        change (if q.1 = p0.2 then (q.2, q.1, p0.1) else (p0.2, p0.1, q.1)) ∈ T
        by_cases hc : q.1 = p0.2
        · rw [ite_eq_left hc]
          simp only [T, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨hqm.2.1, hqm.1, hp0m.1⟩, ?_, ?_⟩
          · intro heq
            apply hqm.2.2
            apply mul_two_injective_of_odd hodd
            have : 2 * q.1 = 2 * q.2 := by
              have hd' : q.1 - q.2 = p0.1 - p0.2 := hp0d.symm
              linear_combination hd' + hc - heq
            exact this
          · have hd' : q.1 - q.2 = p0.1 - p0.2 := hp0d.symm
            linear_combination -hd' - hc
        · rw [ite_eq_right hc]
          have hc2 : p0.1 = q.2 := hdich.resolve_left hc
          simp only [T, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨hp0m.2.1, hp0m.1, hqm.1⟩, ?_, ?_⟩
          · intro heq
            apply hp0m.2.2
            apply mul_two_injective_of_odd hodd
            have : 2 * p0.1 = 2 * p0.2 := by
              have hd' : q.1 - q.2 = p0.1 - p0.2 := hp0d.symm
              linear_combination -hd' + hc2 - heq
            exact this
          · have hd' : q.1 - q.2 = p0.1 - p0.2 := hp0d.symm
            linear_combination hd' - hc2
      -- Step recovery: for any q ∈ E, (φ q).2.1 - (φ q).1 = diff q!
      have hφ_step : ∀ q ∈ E, (φ q).2.1 - (φ q).1 = diff q := by
        intro q hq
        have hqA : q ∈ A.offDiag := (Finset.mem_sdiff.mp hq).1
        have hd : diff q ∈ Im := Finset.mem_image_of_mem diff hqA
        simp only [φ, dite_eq_left hd]
        split_ifs
        · rfl
        · exact hpick_diff (diff q) hd
      have hφ_inj : Set.InjOn φ (E : Set (ZMod ℓ × ZMod ℓ)) := by
        intro q1 hq1 q2 hq2 heq
        have hdiff_eq : diff q1 = diff q2 := by
          rw [← hφ_step q1 hq1, ← hφ_step q2 hq2, heq]
        have hq1A : q1 ∈ A.offDiag := (Finset.mem_sdiff.mp hq1).1
        have hq2A : q2 ∈ A.offDiag := (Finset.mem_sdiff.mp hq2).1
        have hq1NP : q1 ∉ Pset := (Finset.mem_sdiff.mp hq1).2
        have hq2NP : q2 ∉ Pset := (Finset.mem_sdiff.mp hq2).2
        have hd1 : diff q1 ∈ Im := Finset.mem_image_of_mem diff hq1A
        have hd2 : diff q2 ∈ Im := Finset.mem_image_of_mem diff hq2A
        let p0 := pick (diff q1) hd1
        have hp0_eq : pick (diff q2) hd2 = p0 := by
          simp only [p0]; congr 1; exact hdiff_eq.symm
        have hp0A : p0 ∈ A.offDiag := hpick_mem (diff q1) hd1
        have hp0m := Finset.mem_offDiag.mp hp0A
        have hp0d1 : diff p0 = diff q1 := hpick_diff (diff q1) hd1
        have hp0d2 : diff p0 = diff q2 := hp0d1.trans hdiff_eq
        have hne1 : q1 ≠ p0 := fun h => hq1NP (Finset.mem_image.mpr ⟨⟨diff q1, hd1⟩, Finset.mem_attach _ _, h.symm⟩)
        have hne2 : q2 ≠ p0 := fun h => hq2NP (Finset.mem_image.mpr ⟨⟨diff q2, hd2⟩, Finset.mem_attach _ _, by rw [hp0_eq]; exact h.symm⟩)
        have hdich1 := hpair_dich hq1A hp0A hne1 hp0d1.symm
        have hdich2 := hpair_dich hq2A hp0A hne2 hp0d2.symm
        simp only [φ, dite_eq_left hd1, dite_eq_left hd2, hp0_eq] at heq
        change (if q1.1 = p0.2 then (q1.2, q1.1, p0.1) else (p0.2, p0.1, q1.1))
             = (if q2.1 = p0.2 then (q2.2, q2.1, p0.1) else (p0.2, p0.1, q2.1)) at heq
        by_cases c1 : q1.1 = p0.2 <;> by_cases c2 : q2.1 = p0.2
        · rw [ite_eq_left c1, ite_eq_left c2] at heq
          have h2 : q1.2 = q2.2 := congrArg Prod.fst heq
          exact Prod.ext (c1.trans c2.symm) h2
        · rw [ite_eq_left c1, ite_eq_right c2] at heq
          have hm : q1.1 = p0.1 := congrArg (fun t => t.2.1) heq
          exact absurd (hm.symm.trans c1) hp0m.2.2
        · rw [ite_eq_right c1, ite_eq_left c2] at heq
          have hm : p0.1 = q2.1 := congrArg (fun t => t.2.1) heq
          exact absurd (hm.trans c2) hp0m.2.2
        · rw [ite_eq_right c1, ite_eq_right c2] at heq
          have h1 : q1.1 = q2.1 := congrArg (fun t => t.2.2) heq
          have hy1 : p0.1 = q1.2 := hdich1.resolve_left c1
          have hy2 : p0.1 = q2.2 := hdich2.resolve_left c2
          exact Prod.ext h1 (hy1.symm.trans hy2)
      calc A.offDiag.card - Im.card = E.card := hEcard.symm
        _ = (E.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
        _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.mpr hφ_mem)
    rw [Finset.offDiag_card, hAcard] at hT_ge
    rw [hAcard] at hT_le
    have hℓpos : 1 ≤ ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
    have hpp : 3 * p ≤ p * p := by nlinarith
    omega

/-- Transport `oddSumLab ℓ` onto `Fin (ℓ + 1)` with labels in `Fin ℓ`. -/
theorem oddSum_base_exists {ℓ p : ℕ} (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ) (hp : 4 ≤ p)
    (hbound : ℓ ≤ p * p - 3 * p) :
    ∃ C : TopEdgeLabeling (Fin (ℓ + 1)) (Fin ℓ),
      IsBalancedDeg C 1 ∧ ∀ f : (⊤ : SimpleGraph (Fin p)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  have : NeZero ℓ := ⟨by omega⟩
  let eZ : Fin ℓ ≃ ZMod ℓ := (ZMod.finEquiv ℓ).toEquiv
  let eV : Fin (ℓ + 1) ≃ Option (ZMod ℓ) :=
    finSuccEquivLast.trans (Equiv.optionCongr eZ)
  let eK : ZMod ℓ ≃ Fin ℓ := eZ.symm
  let C0 : TopEdgeLabeling (Option (ZMod ℓ)) (Fin ℓ) := (oddSumLab ℓ).compRight eK
  have hbal0 : IsBalancedDeg C0 1 := by
    intro k v
    have heq : (C0.labelGraph k).neighborSet v = ((oddSumLab ℓ).labelGraph (eK.symm k)).neighborSet v := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj, C0,
        EdgeLabeling.compRight_get]
      constructor
      · rintro ⟨hne, hc⟩; exact ⟨hne, by rw [← hc, Equiv.symm_apply_apply]⟩
      · rintro ⟨hne, hc⟩; exact ⟨hne, by rw [hc, Equiv.apply_symm_apply]⟩
    rw [heq]
    exact oddSumLab_isBalancedDeg hodd (eK.symm k) v
  have hno0 : ∀ f : (⊤ : SimpleGraph (Fin p)).Copy ⊤, ¬ IsRainbow f.toHom C0 := by
    intro f hf
    apply oddSumLab_noRainbowClique hodd hp hbound f
    intro e1 e2 heq
    apply hf
    exact congrArg eK heq
  exact ⟨C0.pullback eV.toEmbedding,
    transport_isBalancedDeg eV C0 1 hbal0,
    transport_noRainbow eV C0 hno0⟩

/-- Strengthened Axenovich–Clemen Theorem 3.3:
for every odd `ℓ ≥ 3`, `k ≥ 1`, and `p ≥ 4` with `p^2 - 3p ≥ ℓ`, `K_{(ℓ+1)^k}` admits a
balanced `ℓ`-colouring avoiding rainbow `K_p`. -/
theorem axenovich_clemen_strengthened (ℓ k p : ℕ) (hℓ : 3 ≤ ℓ) (hodd : Odd ℓ)
    (hk : 1 ≤ k) (hp : 4 ≤ p) (hbound : ℓ ≤ p * p - 3 * p) :
    ∃ C : TopEdgeLabeling (Fin ((ℓ + 1) ^ k)) (Fin ℓ), IsBalanced C ∧
      ∀ f : (⊤ : SimpleGraph (Fin p)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  obtain ⟨C0, hbal0, hno0⟩ := oddSum_base_exists hodd hℓ hp hbound
  exact lexPower_exists (by omega : 0 < ℓ) (by omega : ℓ + 1 = 1 * ℓ + 1) C0 hbal0 hno0 k hk

/-- Verbatim statement of `erdos_811.variants.axenovich_clemen` (Axenovich–Clemen Theorem 3.3). -/
theorem erdos_811_variants_axenovich_clemen (ℓ k : ℕ) (hℓ : 3 ≤ ℓ) (hodd : Odd ℓ) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin ((ℓ + 1) ^ k)) (Fin ℓ), IsBalanced C ∧
      ∀ f : (⊤ : SimpleGraph (Fin ⌊Real.sqrt ℓ + 7 / 2⌋₊)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  set p := ⌊Real.sqrt (ℓ : ℝ) + 7 / 2⌋₊
  have hsq1 : (1 : ℝ) < Real.sqrt (ℓ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    exact_mod_cast (by omega : (1 : ℕ) ^ 2 < ℓ)
  have hp_real_gt : Real.sqrt (ℓ : ℝ) + 5 / 2 < (p : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (ℓ : ℝ) + 7 / 2)
    linarith
  have hp4 : 4 ≤ p := by
    have : (3 : ℝ) < (p : ℝ) := by linarith
    have : 3 < p := by exact_mod_cast this
    omega
  have hbound : ℓ ≤ p * p - 3 * p := by
    have hsq : (Real.sqrt (ℓ : ℝ)) ^ 2 = (ℓ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg ℓ)
    have h1 : (ℓ : ℝ) < (p : ℝ) * (p : ℝ) - 3 * (p : ℝ) := by
      have hdiff : 0 < (p : ℝ) - (Real.sqrt (ℓ : ℝ) + 5 / 2) := by linarith
      nlinarith [hsq, hsq1, hdiff]
    have h2 : (ℓ : ℝ) + 3 * (p : ℝ) < (p : ℝ) * (p : ℝ) := by linarith
    have h3 : ℓ + 3 * p < p * p := by exact_mod_cast h2
    omega
  exact axenovich_clemen_strengthened ℓ k p hℓ hodd hk hp4 hbound

/-- Odd-$m$ resolution of `¬ HasRainbowProperty K_q` for ALL `q ≥ 6` with `q ≡ 2, 3 (mod 4)`. -/
theorem not_hasRainbowProperty_odd_m {q : ℕ} (hq : 6 ≤ q)
    (hq4 : q % 4 = 2 ∨ q % 4 = 3) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  have hm_eq : q.choose 2 = q * (q - 1) / 2 := Nat.choose_two_right q
  have hodd : Odd (q.choose 2) := by
    rw [hm_eq]
    rcases hq4 with h2 | h3
    · obtain ⟨k, rfl⟩ : ∃ k, q = 4 * k + 2 := ⟨q / 4, by omega⟩
      refine ⟨k * (4 * k + 3), ?_⟩
      have h1 : (4 * k + 2) * (4 * k + 2 - 1) = 2 * (2 * (k * (4 * k + 3)) + 1) := by
        have : 4 * k + 2 - 1 = 4 * k + 1 := by omega
        rw [this]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by omega)]
    · obtain ⟨k, rfl⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
      refine ⟨k * (4 * k + 5) + 1, ?_⟩
      have h1 : (4 * k + 3) * (4 * k + 3 - 1) = 2 * (2 * (k * (4 * k + 5) + 1) + 1) := by
        have : 4 * k + 3 - 1 = 4 * k + 2 := by omega
        rw [this]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by omega)]
  have hm3 : 3 ≤ q.choose 2 := by
    rw [hm_eq]
    have : 6 * 5 ≤ q * (q - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have hbound : q.choose 2 ≤ q * q - 3 * q := by
    rw [hm_eq]
    have h1 : q * (q - 1) + 6 * q ≤ 2 * (q * q) := by
      have : q * (q - 1) = q * q - q := by rw [Nat.mul_sub_left_distrib, mul_one]
      rw [this]
      have : 5 * q ≤ q * q := by nlinarith
      omega
    omega
  obtain ⟨C0, hbal0, hno0⟩ := oddSum_base_exists hodd hm3 (by omega : 4 ≤ q) hbound
  exact not_hasRainbowProperty_of_base (by omega : 2 ≤ q) (by omega : 1 ≤ 1)
    (by omega : q.choose 2 + 1 = 1 * q.choose 2 + 1) C0 hbal0 hno0

/-- Verbatim statement of `erdos_811.variants.cliques` (Axenovich–Clemen Theorem 1.4). -/
theorem erdos_811_variants_cliques (q : ℕ) (hq : 10 ≤ q) (hq4 : q % 4 = 2 ∨ q % 4 = 3) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) :=
  not_hasRainbowProperty_odd_m (by omega) hq4

end OddSumColoring

end Erdos811
