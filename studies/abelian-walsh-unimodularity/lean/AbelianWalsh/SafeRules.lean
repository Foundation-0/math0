import AbelianWalsh.Wedge

/-
The five-rule family consists of safe sets with safe complements, and both properties pass to minors.
-/

namespace AbelianWalsh

/-! ## Splitting a rounded pair sum -/

/-- The part of `s` given to the first summand. -/
def splitLo (q a b s : Int) : Int := if q * (s - a / q) < b + q then a / q else a / q + 1

theorem splitLo_spec {q a b s : Int} (hq : 0 < q) (hs : BoxAt q (a + b) s) :
    BoxAt q a (splitLo q a b s) ∧ BoxAt q b (s - splitLo q a b s) := by
  have hf1 := Int.mul_ediv_add_emod a q
  have hf2 := Int.emod_nonneg a (Int.ne_of_gt hq)
  have hf3 := Int.emod_lt_of_pos a hq
  unfold BoxAt splitLo at *
  generalize a / q = f at *
  obtain ⟨h1, h2⟩ := hs
  by_cases h : q * (s - f) < b + q
  · rw [ite_eq_left h]
    rw [Int.mul_sub] at h
    exact ⟨⟨by omega, by omega⟩, by rw [Int.mul_sub]; exact ⟨by omega, by omega⟩⟩
  · rw [ite_eq_right h]
    rw [Int.mul_sub] at h
    exact ⟨by rw [Int.mul_add]; exact ⟨by omega, by omega⟩,
      by rw [Int.mul_sub, Int.mul_add]; exact ⟨by omega, by omega⟩⟩

/-! ## Base case and the two liftings -/

theorem safe_false (k : Nat) : Safe k (fun _ => false) := by
  rw [safe_iff_zero]
  intro q hq d _
  exact ⟨fun x => d x / q, fun x => boxAt_floor hq _, fun _ h => Bool.noConfusion h⟩

theorem safe_comp_point : Safe 0 (comp (fun _ => false)) := by
  rw [safe_iff_zero]
  intro q hq d hd
  have h0 : d () = 0 := by
    have h := hd () rfl
    change (1 : Int) * d () = 0 at h
    omega
  refine ⟨fun _ => 0, fun x => ?_, fun s _ => isum_eq_zero (fun _ => Int.mul_zero _)⟩
  have : d x = 0 := h0
  rw [this, Int.mul_zero]
  exact ⟨by omega, by omega⟩

theorem Safe.ghost {k : Nat} {S : Subset k} (h : Safe k S) : Safe (k + 1) (ghost S) := by
  rw [safe_iff_zero] at h ⊢
  intro q hq d hd
  have hsum : IsNull S (fun u => d (cons false u) + d (cons true u)) := by
    intro s hs
    rw [walsh_add, ← walsh_cons_false]
    exact hd _ hs
  obtain ⟨z, hz, hn⟩ := h q hq _ hsum
  have sp := fun u => splitLo_spec (a := d (cons false u)) (b := d (cons true u)) (s := z u) hq (hz u)
  let lo : V k → Int := fun u => splitLo q (d (cons false u)) (d (cons true u)) (z u)
  refine ⟨fun y => if head y = true then z (tail y) - lo (tail y) else lo (tail y),
    fun y => ?_, fun s hs => ?_⟩
  · rw [← cons_head_tail y]
    cases head y
    · exact (sp (tail y)).1
    · exact (sp (tail y)).2
  · rw [← cons_head_tail s] at hs ⊢
    change ((!head s) && S (tail s)) = true at hs
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hs
    rw [hs.1, walsh_cons_false]
    show walsh (tail s) lo + walsh (tail s) (fun u => z u - lo u) = 0
    rw [walsh_sub, hn _ hs.2]
    omega

theorem Safe.compGhost {k : Nat} {S : Subset k} (h : Safe k (comp S)) :
    Safe (k + 1) (comp (AbelianWalsh.ghost S)) := by
  rw [safe_iff_zero] at h ⊢
  intro q hq d hd
  have htrue : ∀ s : V k, walsh (cons true s) d = 0 := fun s => hd _ rfl
  have hdiff : ∀ u, d (cons false u) - d (cons true u) = 0 :=
    eq_zero_of_walsh (d := fun u => d (cons false u) - d (cons true u)) (fun s => by
      rw [walsh_sub, ← walsh_cons_true]; exact htrue s)
  have heq : ∀ u, d (cons true u) = d (cons false u) := fun u => by have := hdiff u; omega
  have d1 : (fun u => d (cons true u)) = fun u => d (cons false u) := funext heq
  have hnull : IsNull (comp S) (fun u => d (cons false u)) := by
    intro s hs
    have := hd (cons false s) hs
    rw [walsh_cons_false, d1] at this
    omega
  obtain ⟨z, hz, hn⟩ := h q hq _ hnull
  refine ⟨fun y => z (tail y), fun y => ?_, fun s hs => ?_⟩
  · have e : d y = d (cons false (tail y)) := by
      conv => lhs; rw [← cons_head_tail y]
      cases head y
      · rfl
      · exact heq _
    show d y - q < q * z (tail y) ∧ q * z (tail y) < d y + q
    rw [e]
    exact hz (tail y)
  · rw [← cons_head_tail s] at hs ⊢
    cases hh : head s
    · rw [hh] at hs
      rw [walsh_cons_false]
      show walsh (tail s) z + walsh (tail s) z = 0
      rw [hn (tail s) hs]; rfl
    · rw [walsh_cons_true]
      show walsh (tail s) z - walsh (tail s) z = 0
      omega

theorem Safe.cone {k : Nat} {S : Subset k} (h : Safe k S) : Safe (k + 1) (cone S) := by
  rw [safe_iff_zero] at h ⊢
  intro q hq d hd
  have hpair : ∀ s, S s = true →
      walsh s (fun u => d (cons false u)) = 0 ∧ walsh s (fun u => d (cons true u)) = 0 := by
    intro s hs
    have h0 := hd (cons false s) hs
    have h1 := hd (cons true s) hs
    rw [walsh_cons_false] at h0
    rw [walsh_cons_true] at h1
    exact ⟨by omega, by omega⟩
  obtain ⟨z0, hz0, hn0⟩ := h q hq _ (fun s hs => (hpair s hs).1)
  obtain ⟨z1, hz1, hn1⟩ := h q hq _ (fun s hs => (hpair s hs).2)
  refine ⟨fun y => if head y = true then z1 (tail y) else z0 (tail y), fun y => ?_, fun s hs => ?_⟩
  · rw [← cons_head_tail y]
    cases head y
    · exact hz0 (tail y)
    · exact hz1 (tail y)
  · rw [← cons_head_tail s]
    change S (tail s) = true at hs
    cases head s
    · rw [walsh_cons_false]
      show walsh (tail s) z0 + walsh (tail s) z1 = 0
      rw [hn0 _ hs, hn1 _ hs]; rfl
    · rw [walsh_cons_true]
      show walsh (tail s) z0 - walsh (tail s) z1 = 0
      rw [hn0 _ hs, hn1 _ hs]; rfl

theorem comp_comp {k : Nat} (S : Subset k) : comp (comp S) = S :=
  funext (fun x => Bool.not_not (S x))

/-! ## The five-rule family -/

/-- Every member of the family is safe and has a safe complement. -/
theorem u_safe_both {k} {S : Subset k} (h : U k S) : Safe k S ∧ Safe k (comp S) := by
  induction h with
  | empty => exact ⟨safe_false 0, safe_comp_point⟩
  | affine f b _ ih => exact ⟨Safe.affine f b ih.1, Safe.affine f b ih.2⟩
  | compl _ ih => exact ⟨ih.2, by rw [comp_comp]; exact ih.1⟩
  | ghost _ ih => exact ⟨Safe.ghost ih.1, Safe.compGhost ih.2⟩
  | cone _ ih => exact ⟨Safe.cone ih.1, Safe.cone ih.2⟩
  | wedge hc => exact ⟨(exists_split hc).safe_union, (exists_split hc).safe_compl⟩

/-- Every member of the family is safe. -/
theorem u_implies_safe {k} {S : Subset k} (h : U k S) : Safe k S := (u_safe_both h).1

/-! ## Minors -/

/-- Safety of a set together with its complement passes to minors. -/
theorem Minor.safe_both {k m} {S : Subset k} {T : Subset m} (h : Minor S m T)
    (hS : Safe k S ∧ Safe k (AbelianWalsh.comp S)) : Safe m T ∧ Safe m (AbelianWalsh.comp T) := by
  induction h with
  | refl => exact hS
  | comp _ ih => exact ⟨ih.2, by rw [comp_comp]; exact ih.1⟩
  | proj a ha _ ih =>
    refine ⟨Safe.proj ha ih.1, ?_⟩
    have := Safe.full ha ih.2
    rw [comp_comp] at this
    exact this

end AbelianWalsh
