import AbelianWalsh.Small
import AbelianWalsh.DetRatio

/-
Theorem 1: safety, the five-rule family and the absence of excluded minors are the same condition, in
every dimension and with no hypotheses.
-/

namespace AbelianWalsh

/-! ## The excluded list is closed under complement -/

/-- The point with four given coordinates. -/
def point4 (a b c d : Bool) : V 4 := cons a (cons b (cons c (cons d ())))

/-- The linear part of an affine map from `eight` to its complement. -/
def turnTo (x : V 4) : V 4 :=
  point4 (head (tail x) ^^ head (tail (tail (tail x)))) (head x) (head (tail (tail x))) (head (tail (tail (tail x))))

def turnInv (x : V 4) : V 4 :=
  point4 (head (tail x)) (head x ^^ head (tail (tail (tail x)))) (head (tail (tail x))) (head (tail (tail (tail x))))

def turn : LinIso 4 where
  to := turnTo
  inv := turnInv
  map_add := by decide +kernel
  inv_to := by decide +kernel
  to_inv := by decide +kernel

theorem comp_eight : (fun x => eight (turn.to x + point4 false true true true)) = comp eight :=
  funext fun x => eq_of_beq ((allV_iff _).1
    (by decide +kernel : allV 4 (fun x => eight (turn.to x + point4 false true true true) == comp eight x) = true) x)

theorem comp_exchange (k : Nat) :
    (fun x => exchange k ((LinIso.refl (k + 1)).to x + cons true 0)) = comp (exchange k) := by
  funext x
  show (if (head x ^^ true) = true then decide (tail x + 0 = 0) else !decide (tail x + 0 = 0)) =
    !(if head x = true then decide (tail x = 0) else !decide (tail x = 0))
  rw [AbelianWalsh.add_zero]
  cases head x
  · show decide (tail x = 0) = !!decide (tail x = 0)
    rw [Bool.not_not]
  · rfl

/-- The complement of an excluded set is an excluded set. -/
theorem Forbidden.compl {k : Nat} {S : Subset k} (h : Forbidden k S) : Forbidden k (AbelianWalsh.comp S) := by
  induction h with
  | exchange k hk => rw [← comp_exchange]; exact (Forbidden.exchange k hk).affine _ _
  | six => exact .ten
  | ten => rw [comp_comp']; exact .six
  | eight => rw [← comp_eight]; exact Forbidden.eight.affine _ _
  | fifteen => exact .seventeen
  | seventeen => rw [comp_comp']; exact .fifteen
  | affine f b _ ih => exact ih.affine f b

theorem Forbidden.of_compl {k : Nat} {S : Subset k} (h : Forbidden k (AbelianWalsh.comp S)) : Forbidden k S :=
  comp_comp' S ▸ h.compl

/-! ## The excluded-minor theorem -/

/-- Members of the family have no excluded minor. -/
theorem U.noForbiddenMinor {k : Nat} {S : Subset k} (h : U k S) : NoForbiddenMinor k S :=
  fun _ _ hT hF => hF.not_safe (hT.safe_both (u_safe_both h)).1

theorem NoForbiddenMinor.minor {k m : Nat} {S : Subset k} {T : Subset m} (h : NoForbiddenMinor k S)
    (hT : Minor S m T) : NoForbiddenMinor m T := fun n R hR => h n R (hT.trans hR)

theorem Fine.member {k : Nat} {S : Subset k} (h : Fine k S) (hS : NoForbiddenMinor k S) : U k S :=
  h.elim id (fun ⟨m, T, h1, h2⟩ => absurd h2 (hS m T h1))

/-- Sets without excluded minors belong to the family. -/
theorem NoForbiddenMinor.member (k : Nat) : ∀ S : Subset k, NoForbiddenMinor k S → U k S := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k, ih with
    | 0, _ => exact fun S h => (fine0 S).member h
    | 1, _ => exact fun S h => (fine1 S).member h
    | 2, _ => exact fun S h => (fine2 S).member h
    | 3, _ => exact fun S h => (fine3 S).member h
    | 4, _ => exact fun S h => (fine4 S).member h
    | 5, _ => exact fun S h => (fine5 S).member h
    | n + 6, ih =>
      intro S h
      have low : ∀ {m : Nat} {T : Subset m}, m < n + 6 → Minor S m T → U m T :=
        fun hm hT => ih _ hm _ (h.minor hT)
      have c1 : Closed (k := n + 3) S :=
        ⟨fun c hc => low (Nat.lt_succ_self _) (.proj c hc .refl),
          fun a ha w hw => low (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (.proj w hw (.comp (.proj a ha (.comp .refl))))⟩
      have c2 : Closed (k := n + 3) (comp S) :=
        ⟨fun c hc => low (Nat.lt_succ_self _) (.proj c hc (.comp .refl)),
          fun a ha w hw => low (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
            (.proj w hw (.comp (.proj a ha (.comp (.comp .refl)))))⟩
      exact large_dim (k := n + 3) (Nat.le_add_left 6 n) c1 c2 (h _ _ .refl) (h _ _ (.comp .refl))

/-- **Excluded minors.** A subset is in the five-rule family exactly when none of its complements and
iterated projections is an excluded set. -/
theorem excluded_minor_iff_U (k : Nat) (S : Subset k) : NoForbiddenMinor k S ↔ U k S :=
  ⟨NoForbiddenMinor.member k S, U.noForbiddenMinor⟩

/-! ## Safety -/

/-- If all projections of `S` and of its complement are safe with their complements, every minor of a safe
`S` either is safe with its complement, or is `S` or its complement. -/
theorem Minor.dichotomy {k m : Nat} {S : Subset k} {T : Subset m} (hS : Safe k S)
    (ih : ∀ j, j < k → ∀ R : Subset j, Safe j R → U j R) (h : Minor S m T) :
    (Safe m T ∧ Safe m (AbelianWalsh.comp T)) ∨
      ∃ e : k = m, T = e ▸ S ∨ T = e ▸ AbelianWalsh.comp S := by
  induction h with
  | refl => exact Or.inr ⟨rfl, Or.inl rfl⟩
  | comp _ h =>
    rcases h with h | ⟨e, h⟩
    · exact Or.inl ⟨h.2, by rw [comp_comp']; exact h.1⟩
    · subst e
      rcases h with h | h
      · exact Or.inr ⟨rfl, Or.inr (congrArg AbelianWalsh.comp h)⟩
      · exact Or.inr ⟨rfl, Or.inl ((congrArg AbelianWalsh.comp h).trans (comp_comp' S))⟩
  | proj a ha _ h =>
    rcases h with h | ⟨e, h⟩
    · refine Or.inl ⟨Safe.proj ha h.1, ?_⟩
      have := Safe.full ha h.2
      rw [comp_comp'] at this; exact this
    · subst e
      rcases h with h | h
      · have h : _ = S := h
        subst h
        exact Or.inl (u_safe_both (ih _ (Nat.lt_succ_self _) _ (Safe.proj ha hS)))
      · have h : _ = AbelianWalsh.comp S := h
        subst h
        have := u_safe_both (ih _ (Nat.lt_succ_self _) _ (Safe.full ha hS))
        exact Or.inl ⟨by have h2 := this.2; rw [comp_comp'] at h2; exact h2, this.1⟩

/-- **Theorem 1.** Zero-drift rounding is always possible for `S` exactly when `S` is in the five-rule
family. -/
theorem safe_iff_U (k : Nat) (S : Subset k) : Safe k S ↔ U k S := by
  refine ⟨?_, u_implies_safe⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hS
    refine NoForbiddenMinor.member k S (fun m T hT hF => ?_)
    rcases hT.dichotomy hS (fun j hj R => ih j hj R) with h | ⟨e, h⟩
    · exact hF.not_safe h.1
    · subst e
      rcases h with h | h
      · have h : T = S := h
        exact hF.not_safe (h ▸ hS)
      · have h : T = comp S := h
        rw [h] at hF
        exact hF.of_compl.not_safe hS

/-- **Lemma A, projections.** -/
theorem lemmaA_projection_closure (k : Nat) :
    (∀ (S : Subset (k + 1)) (a : V (k + 1)), a ≠ 0 → Safe (k + 1) S → Safe k (proj a S)) ∧
      ∀ S : Subset k, Safe k S → Safe k (comp S) :=
  ⟨fun _ _ ha h => Safe.proj ha h, fun S h => (u_safe_both ((safe_iff_U k S).1 h)).2⟩

/-- Safety is the absence of excluded minors. -/
theorem safe_iff_noForbiddenMinor (k : Nat) (S : Subset k) : Safe k S ↔ NoForbiddenMinor k S :=
  (safe_iff_U k S).trans (excluded_minor_iff_U k S).symm

/-- The family `O_(k+1)`: unsafe for every `k ≥ 2`, with two nonzero maximal minors in the exact ratio
`2^k : 2^k - 2`. The rows run once through the channels of the set. -/
theorem not_safe_Ok_and_det_ratio (k : Nat) (hk : 2 ≤ k) :
    ¬ Safe (k + 1) (exchange k) ∧
    (∀ i, i < 2 ^ k → exchange k (exRow k i) = true) ∧
    (∀ s, exchange k s = true → ∃ i, i < 2 ^ k ∧ exRow k i = s) ∧
    det (2 ^ k) (walshMat (exRow k) (colA k)) ≠ 0 ∧
    det (2 ^ k) (walshMat (exRow k) (colB k)) ≠ 0 ∧
    2 ^ k * det (2 ^ k) (walshMat (exRow k) (colB k)) =
      (2 ^ k - 2) * det (2 ^ k) (walshMat (exRow k) (colA k)) :=
  have h := exchange_det_ratio k hk
  ⟨not_safe_exchange k hk, fun _ hi => exRow_mem hi, fun _ hs => exRow_surj hs, h.1, h.2.1,
    det_exchange_identity k⟩

/-- In dimension six the ratio is `16 : 15`. -/
theorem det_ratio_six :
    16 * det (2 ^ 5) (walshMat (exRow 5) (colB 5)) = 15 * det (2 ^ 5) (walshMat (exRow 5) (colA 5)) := by
  have h := det_exchange_identity 5
  generalize det (2 ^ 5) (walshMat (exRow 5) (colB 5)) = b at h ⊢
  generalize det (2 ^ 5) (walshMat (exRow 5) (colA 5)) = a at h ⊢
  have h : (32 : Int) * b = 30 * a := h
  omega

/-- The five sporadic excluded sets are unsafe. -/
theorem not_safe_sporadics :
    ¬ Safe 4 six ∧ ¬ Safe 4 (comp six) ∧ ¬ Safe 4 eight ∧ ¬ Safe 5 fifteen ∧ ¬ Safe 5 (comp fifteen) :=
  ⟨not_safe_six, not_safe_ten, not_safe_eight, not_safe_fifteen, not_safe_seventeen⟩

end AbelianWalsh
