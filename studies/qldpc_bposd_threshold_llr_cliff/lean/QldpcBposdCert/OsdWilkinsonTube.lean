/-!
Exact Wilkinson-tube margin theorems for OSD reliability-column ordering:
1. Forward tube preservation: if |Λ_i - Λ_j| > 2ε and |δ_i|, |δ_j| ≤ ε,
   quantization noise cannot invert column priority Λ_i + δ_i vs Λ_j + δ_j.
2. Runtime guard soundness: if observed quantized LLRs satisfy
   Λ̃_j - Λ̃_i > 2ε, then exact Λ_i < Λ_j holds unconditionally.
3. Exact boundary sharpness: at gap 2ε a tie is achievable, and at gap 2ε - 1
   strict priority inversion is achievable.
4. Extensional equivalence of the Wilkinson-tube guarded OSD comparator with
   the exact integer canonical comparator (implying identical column permutation
   and identical OSD pivot set S).
Pure-Init Lean 4 proofs with axioms ⊆ {propext}.
-/

namespace QldpcBposdCert.OsdWilkinsonTube

/-- Exact canonical OSD column comparator (ascending LLR, tie-break by ascending index). -/
def exactBefore (L : Nat → Int) (i j : Nat) : Bool :=
  if L i < L j then true
  else if L i = L j then decide (i < j)
  else false

/-- Perturbed OSD column comparator using quantized LLRs Ltilde. -/
def quantBefore (Ltilde : Nat → Int) (i j : Nat) : Bool :=
  if Ltilde i < Ltilde j then true
  else if Ltilde i = Ltilde j then decide (i < j)
  else false

/-- Two-tier Wilkinson-tube guarded comparator:
    uses quantized Ltilde outside the closed 2ε tube, falling back to exact L inside. -/
def guardedBefore (L Ltilde : Nat → Int) (eps : Int) (i j : Nat) : Bool :=
  if Ltilde j - Ltilde i > 2 * eps then true
  else if Ltilde i - Ltilde j > 2 * eps then false
  else exactBefore L i j

/-- Bounded perturbation predicate |Ltilde k - L k| ≤ eps. -/
def BoundedPerturb (L Ltilde : Nat → Int) (eps : Int) : Prop :=
  ∀ k, -eps ≤ Ltilde k - L k ∧ Ltilde k - L k ≤ eps

private theorem add_two_mul_add_neg (a eps : Int) : a + 2 * eps + -eps = a + eps := by
  rw [Int.two_mul, ← Int.add_assoc, Int.add_assoc (a + eps) eps (-eps), Int.add_right_neg, Int.add_zero]

private theorem two_mul_nonneg_of_interval {d eps : Int} (hd : -eps ≤ d ∧ d ≤ eps) :
    0 ≤ 2 * eps := by
  have h1 : -eps ≤ eps := Int.le_trans hd.1 hd.2
  have h2 : eps + -eps ≤ eps + eps := Int.add_le_add_left h1 eps
  rw [Int.add_right_neg, ← Int.two_mul] at h2
  exact h2

private theorem lt_of_sub_gt_two_mul {a b d eps : Int}
    (hgap : b - a > 2 * eps) (hd : -eps ≤ d ∧ d ≤ eps) : a < b := by
  have h0 : 0 ≤ 2 * eps := two_mul_nonneg_of_interval hd
  have hpos : 0 < b - a := Int.lt_of_le_of_lt h0 hgap
  exact Int.lt_of_sub_pos hpos

private theorem neg_bounds_of_sub {a b eps : Int}
    (h : -eps ≤ b - a ∧ b - a ≤ eps) :
    -eps ≤ a - b ∧ a - b ≤ eps := by
  have hswap : a - b = -(b - a) := by
    rw [Int.neg_sub]
  rw [hswap]
  constructor
  · exact Int.neg_le_neg h.2
  · have hneg := Int.neg_le_neg h.1
    rw [Int.neg_neg] at hneg
    exact hneg

/-- Forward Wilkinson-tube theorem (strict direction): gap > 2ε preserves strict priority. -/
theorem wilkinson_tube_preserves_lt {li lj di dj eps : Int}
    (hgap : lj - li > 2 * eps)
    (hdi : -eps ≤ di ∧ di ≤ eps)
    (hdj : -eps ≤ dj ∧ dj ≤ eps) :
    li + di < lj + dj := by
  have h1 : li + di ≤ li + eps := Int.add_le_add_left hdi.2 li
  have h2a : li + 2 * eps < lj := by
    have ht : 2 * eps + li < lj := Int.add_lt_of_lt_sub_right hgap
    rw [Int.add_comm] at ht
    exact ht
  have h2b : li + 2 * eps + -eps < lj + -eps := Int.add_lt_add_right h2a (-eps)
  rw [add_two_mul_add_neg] at h2b
  have h3 : lj + -eps ≤ lj + dj := Int.add_le_add_left hdj.1 lj
  exact Int.lt_of_le_of_lt h1 (Int.lt_of_lt_of_le h2b h3)

/-- Forward Wilkinson-tube theorem (symmetric biconditional): |li - lj| > 2ε prevents inversion. -/
theorem wilkinson_tube_no_inversion {li lj di dj eps : Int}
    (hsep : lj - li > 2 * eps ∨ li - lj > 2 * eps)
    (hdi : -eps ≤ di ∧ di ≤ eps)
    (hdj : -eps ≤ dj ∧ dj ≤ eps) :
    (li < lj ↔ li + di < lj + dj) := by
  cases hsep with
  | inl h1 =>
      have hex : li < lj := lt_of_sub_gt_two_mul h1 hdi
      have hqt : li + di < lj + dj := wilkinson_tube_preserves_lt h1 hdi hdj
      exact ⟨fun _ => hqt, fun _ => hex⟩
  | inr h2 =>
      have hex : lj < li := lt_of_sub_gt_two_mul h2 hdi
      have hqt : lj + dj < li + di := wilkinson_tube_preserves_lt h2 hdj hdi
      exact ⟨fun h => False.elim (Int.lt_asymm hex h), fun h => False.elim (Int.lt_asymm hqt h)⟩

/-- Runtime guard soundness: observed quantized separation > 2ε certifies exact order li < lj. -/
theorem wilkinson_observed_gap_certifies_exact {li lj qi qj eps : Int}
    (hobs : qj - qi > 2 * eps)
    (hdi : -eps ≤ qi - li ∧ qi - li ≤ eps)
    (hdj : -eps ≤ qj - lj ∧ qj - lj ≤ eps) :
    li < lj := by
  have hni := neg_bounds_of_sub hdi
  have hnj := neg_bounds_of_sub hdj
  have hlt := wilkinson_tube_preserves_lt hobs hni hnj
  have hli : qi + (li - qi) = li := by
    rw [Int.add_comm, Int.sub_add_cancel]
  have hlj : qj + (lj - qj) = lj := by
    rw [Int.add_comm, Int.sub_add_cancel]
  rw [hli, hlj] at hlt
  exact hlt

/-- Sharpness at the exact boundary 2ε: bounded noise can collapse strict order into a tie. -/
theorem wilkinson_boundary_tie_witness {li lj eps : Int}
    (heps : 0 ≤ eps) (hbd : lj - li = 2 * eps) :
    ∃ di dj : Int, (-eps ≤ di ∧ di ≤ eps) ∧ (-eps ≤ dj ∧ dj ≤ eps) ∧ (li + di = lj + dj) := by
  have hne : -eps ≤ eps := Int.le_trans (Int.neg_nonpos_of_nonneg heps) heps
  have hlj : lj = li + 2 * eps := by
    have h1 := congrArg (fun x => x + li) hbd
    rw [Int.sub_add_cancel, Int.add_comm] at h1
    exact h1
  refine ⟨eps, -eps, ⟨hne, Int.le_refl eps⟩, ⟨Int.le_refl (-eps), hne⟩, ?_⟩
  rw [hlj, add_two_mul_add_neg]

/-- Sharpness below the boundary (2ε - 1): bounded noise strictly inverts column priority. -/
theorem wilkinson_subboundary_inversion_witness {li lj eps : Int}
    (heps : 1 ≤ eps) (hsub : lj - li = 2 * eps - 1) :
    ∃ di dj : Int, (-eps ≤ di ∧ di ≤ eps) ∧ (-eps ≤ dj ∧ dj ≤ eps) ∧ (li + di > lj + dj) := by
  have h0 : 0 ≤ eps := Int.le_trans (by decide : (0 : Int) ≤ 1) heps
  have hne : -eps ≤ eps := Int.le_trans (Int.neg_nonpos_of_nonneg h0) h0
  have hlj : lj = li + (2 * eps - 1) := by
    have h1 := congrArg (fun x => x + li) hsub
    rw [Int.sub_add_cancel, Int.add_comm] at h1
    exact h1
  refine ⟨eps, -eps, ⟨hne, Int.le_refl eps⟩, ⟨Int.le_refl (-eps), hne⟩, ?_⟩
  rw [hlj]
  have hrew : li + (2 * eps - 1) + -eps = (li + eps) + -1 := by
    rw [Int.sub_eq_add_neg, ← Int.add_assoc, Int.add_right_comm (li + 2 * eps) (-1) (-eps),
        add_two_mul_add_neg]
  rw [hrew]
  have hlt1 : (li + eps) + -1 < (li + eps) + 0 := Int.add_lt_add_left (by decide : (-1 : Int) < 0) (li + eps)
  rw [Int.add_zero] at hlt1
  exact hlt1

/-- Comparator soundness outside tube: if all distinct pairs are > 2ε apart, quantBefore = exactBefore. -/
theorem osd_comparator_invariant_when_tube_separated
    {L Ltilde : Nat → Int} {eps : Int}
    (hbp : BoundedPerturb L Ltilde eps)
    (hsep : ∀ i j, i ≠ j → L j - L i > 2 * eps ∨ L i - L j > 2 * eps) :
    ∀ i j, quantBefore Ltilde i j = exactBefore L i j := by
  intro i j
  unfold quantBefore exactBefore
  cases Nat.decEq i j with
  | isTrue hij =>
    subst hij
    have h1 : ¬ (L i < L i) := Int.lt_irrefl (L i)
    have h2 : ¬ (Ltilde i < Ltilde i) := Int.lt_irrefl (Ltilde i)
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl, ite_eq_left rfl]
  | isFalse hij =>
    have hs := hsep i j hij
    have hi := hbp i
    have hj := hbp j
    cases hs with
    | inl h1 =>
      have hex : L i < L j := lt_of_sub_gt_two_mul h1 hi
      have hqt_raw : L i + (Ltilde i - L i) < L j + (Ltilde j - L j) :=
        wilkinson_tube_preserves_lt h1 hi hj
      have hqi : L i + (Ltilde i - L i) = Ltilde i := by
        rw [Int.add_comm, Int.sub_add_cancel]
      have hqj : L j + (Ltilde j - L j) = Ltilde j := by
        rw [Int.add_comm, Int.sub_add_cancel]
      rw [hqi, hqj] at hqt_raw
      rw [ite_eq_left hqt_raw, ite_eq_left hex]
    | inr h2 =>
      have hex_gt : L j < L i := lt_of_sub_gt_two_mul h2 hi
      have hqt_raw : L j + (Ltilde j - L j) < L i + (Ltilde i - L i) :=
        wilkinson_tube_preserves_lt h2 hj hi
      have hqi : L i + (Ltilde i - L i) = Ltilde i := by
        rw [Int.add_comm, Int.sub_add_cancel]
      have hqj : L j + (Ltilde j - L j) = Ltilde j := by
        rw [Int.add_comm, Int.sub_add_cancel]
      rw [hqi, hqj] at hqt_raw
      have hex1 : ¬ (L i < L j) := Int.lt_asymm hex_gt
      have hex2 : ¬ (L i = L j) := Int.ne_of_gt hex_gt
      have hqt1 : ¬ (Ltilde i < Ltilde j) := Int.lt_asymm hqt_raw
      have hqt2 : ¬ (Ltilde i = Ltilde j) := Int.ne_of_gt hqt_raw
      rw [ite_eq_right hqt1, ite_eq_right hqt2, ite_eq_right hex1, ite_eq_right hex2]

/-- Main runtime-guard theorem: Wilkinson-tube guarded comparator is identically equal to exactBefore
    for EVERY LLR vector (even with ties or collisions!) whenever |Ltilde - L| ≤ eps. -/
theorem wilkinson_guarded_comparator_exact
    {L Ltilde : Nat → Int} {eps : Int}
    (hbp : BoundedPerturb L Ltilde eps) :
    ∀ i j, guardedBefore L Ltilde eps i j = exactBefore L i j := by
  intro i j
  unfold guardedBefore exactBefore
  have hi := hbp i
  have hj := hbp j
  cases Int.decLt (2 * eps) (Ltilde j - Ltilde i) with
  | isTrue hgt =>
    rw [ite_eq_left hgt]
    have hex : L i < L j := wilkinson_observed_gap_certifies_exact hgt hi hj
    rw [ite_eq_left hex]
  | isFalse hngt =>
    rw [ite_eq_right hngt]
    cases Int.decLt (2 * eps) (Ltilde i - Ltilde j) with
    | isTrue hlt =>
      rw [ite_eq_left hlt]
      have hex_gt : L j < L i := wilkinson_observed_gap_certifies_exact hlt hj hi
      have hex1 : ¬ (L i < L j) := Int.lt_asymm hex_gt
      have hex2 : ¬ (L i = L j) := Int.ne_of_gt hex_gt
      rw [ite_eq_right hex1, ite_eq_right hex2]
    | isFalse hnlt =>
      rw [ite_eq_right hnlt]

end QldpcBposdCert.OsdWilkinsonTube
