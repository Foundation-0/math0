import Init

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 2000000

/-!
# Binary single-deletion covering: exact periods and counting bound

A cyclic binary word of period `p` covers by single deletion at window length `n`
when every target string of length `n-1` is obtained by deleting one position
from some cyclic length-`n` window of the word. `M(n)` is the smallest period
that does this.

All finite certificates are kernel-checked by `decide` on `Nat` bitmasks.
The general counting lower bound `p * n ≥ 2^(n-1)` is proved by a direct
combinatorial argument (pigeonhole principle on `List`).
-/

namespace DeletionCovering

def bitAt (w i : Nat) : Nat := (w >>> i) &&& 1

def cyclicWindow (w p a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bitAt w (a % p) ||| (cyclicWindow w p (a + 1) n <<< 1)

def deleteBit (x d : Nat) : Nat :=
  (x &&& ((1 <<< d) - 1)) ||| ((x >>> (d + 1)) <<< d)

def CoversByDeletion (w p n : Nat) : Prop :=
  ∀ y : Fin (2 ^ (n - 1)), ∃ a : Fin p, ∃ d : Fin n,
    deleteBit (cyclicWindow w p a.val n) d.val = y.val

theorem M2_upper : CoversByDeletion 2 2 2 := by
  unfold CoversByDeletion; decide

theorem M3_upper : CoversByDeletion 2 2 3 := by
  unfold CoversByDeletion; decide

theorem M4_upper : CoversByDeletion 52 6 4 := by
  unfold CoversByDeletion; decide

theorem M5_upper : CoversByDeletion 728 10 5 := by
  unfold CoversByDeletion; decide

theorem M6_upper : CoversByDeletion 39848 16 6 := by
  unfold CoversByDeletion; decide

theorem M7_upper : CoversByDeletion 14591624 24 7 := by
  unfold CoversByDeletion; decide

theorem M8_upper : CoversByDeletion 7003649990166 44 8 := by
  unfold CoversByDeletion; decide

def coversb (w p n : Nat) : Bool :=
  (List.range (2 ^ (n - 1))).all (fun y =>
    (List.range p).any (fun a =>
      (List.range n).any (fun d =>
        deleteBit (cyclicWindow w p a n) d == y)))

def noCoverBelow (n bound : Nat) : Bool :=
  (List.range bound).all (fun p =>
    if p == 0 then true
    else (List.range (2 ^ p)).all (fun w => coversb w p n == false))

theorem M2_lower : noCoverBelow 2 2 = true := by
  unfold noCoverBelow coversb; decide

theorem M3_lower : noCoverBelow 3 2 = true := by
  unfold noCoverBelow coversb; decide

theorem M4_lower : noCoverBelow 4 6 = true := by
  unfold noCoverBelow coversb; decide

theorem length_le_of_nodup_forall_mem {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hnd : l1.Nodup) (hmem : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_not_mem, hnd_xs⟩
    have hx_mem_l2 : x ∈ l2 := hmem x (by simp)
    let l2' := l2.erase x
    have hlen_erase : l2'.length = l2.length - 1 :=
      List.length_erase_of_mem hx_mem_l2
    have hmem_xs : ∀ y, y ∈ xs → y ∈ l2' := by
      intro y hy
      have hy_mem_l2 : y ∈ l2 := hmem y (by simp [hy])
      have hy_ne_x : y ≠ x := by
        intro h_eq; subst h_eq; exact hx_not_mem hy
      rw [List.mem_erase_of_ne hy_ne_x]
      exact hy_mem_l2
    have h_ih := ih l2' hnd_xs hmem_xs
    rw [hlen_erase] at h_ih
    have hpos : 0 < l2.length :=
      List.length_pos_of_mem hx_mem_l2
    have hlen_cons : (x :: xs).length = xs.length + 1 := rfl
    rw [hlen_cons]
    omega

theorem nodup_map_of_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hinj : Function.Injective f) (l : List α) (hnd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons]
    rw [List.nodup_cons] at hnd ⊢
    rcases hnd with ⟨hx_not_mem, hnd_xs⟩
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy_mem, hy_eq⟩
      apply hx_not_mem
      have hy_eq_x : y = x := hinj (by rw [hy_eq])
      subst hy_eq_x
      exact hy_mem
    · exact ih hnd_xs

theorem fin_le_of_injective {A B : Nat} (f : Fin A → Fin B)
    (hinj : Function.Injective f) : A ≤ B := by
  let l1 := List.map f (List.finRange A)
  let l2 := List.finRange B
  have hlen1 : l1.length = A := by
    simp [l1, List.length_finRange]
  have hlen2 : l2.length = B := List.length_finRange (n := B)
  have hnd1 : l1.Nodup :=
    nodup_map_of_injective f hinj (List.finRange A) (List.nodup_finRange A)
  have hmem : ∀ x, x ∈ l1 → x ∈ l2 := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact List.mem_finRange (f y)
  have hle := length_le_of_nodup_forall_mem l1 l2 hnd1 hmem
  rw [hlen1, hlen2] at hle
  exact hle

def encodePair {p n : Nat} (x : Fin p × Fin n) : Fin (p * n) :=
  ⟨x.1.val * n + x.2.val, by
    have hd : x.2.val < n := x.2.isLt
    have h1 : x.1.val * n + x.2.val < x.1.val * n + n :=
      Nat.add_lt_add_left hd (x.1.val * n)
    have h2 : x.1.val * n + n = (x.1.val + 1) * n := by
      rw [Nat.add_one_mul]
    have h3 : (x.1.val + 1) * n ≤ p * n :=
      Nat.mul_le_mul_right n (by
        have ha : x.1.val < p := x.1.isLt
        omega)
    rw [h2] at h1
    exact Nat.lt_of_lt_of_le h1 h3⟩

theorem encodePair_injective {p n : Nat} :
    Function.Injective (@encodePair p n) := by
  intro x y h
  have hval : x.1.val * n + x.2.val = y.1.val * n + y.2.val := by
    simpa [encodePair] using congrArg Fin.val h
  have hx2 : x.2.val < n := x.2.isLt
  have hy2 : y.2.val < n := y.2.isLt
  have ha_eq : x.1.val = y.1.val := by
    by_cases hlt : x.1.val < y.1.val
    · have hleft : x.1.val * n + x.2.val < x.1.val * n + n :=
        Nat.add_lt_add_left hx2 (x.1.val * n)
      have hmid : x.1.val * n + n ≤ y.1.val * n := by
        have hle' : x.1.val + 1 ≤ y.1.val := by omega
        have hmul := Nat.mul_le_mul_right n hle'
        rw [Nat.add_one_mul] at hmul
        exact hmul
      have hlt_total : x.1.val * n + x.2.val < y.1.val * n :=
        Nat.lt_of_lt_of_le hleft hmid
      have hle_total : y.1.val * n ≤ y.1.val * n + y.2.val := Nat.le_add_right _ _
      have hcontra : x.1.val * n + x.2.val < y.1.val * n + y.2.val :=
        Nat.lt_of_lt_of_le hlt_total hle_total
      rw [hval] at hcontra
      exact absurd hcontra (Nat.lt_irrefl _)
    · by_cases hlt2 : y.1.val < x.1.val
      · have hleft : y.1.val * n + y.2.val < y.1.val * n + n :=
          Nat.add_lt_add_left hy2 (y.1.val * n)
        have hmid : y.1.val * n + n ≤ x.1.val * n := by
          have hle' : y.1.val + 1 ≤ x.1.val := by omega
          have hmul := Nat.mul_le_mul_right n hle'
          rw [Nat.add_one_mul] at hmul
          exact hmul
        have hlt_total : y.1.val * n + y.2.val < x.1.val * n :=
          Nat.lt_of_lt_of_le hleft hmid
        have hle_total : x.1.val * n ≤ x.1.val * n + x.2.val := Nat.le_add_right _ _
        have hcontra : y.1.val * n + y.2.val < x.1.val * n + x.2.val :=
          Nat.lt_of_lt_of_le hlt_total hle_total
        rw [← hval] at hcontra
        exact absurd hcontra (Nat.lt_irrefl _)
      · have hle1 : y.1.val ≤ x.1.val := Nat.le_of_not_lt hlt
        have hle2 : x.1.val ≤ y.1.val := Nat.le_of_not_lt hlt2
        exact Nat.le_antisymm hle2 hle1
  have hd_eq : x.2.val = y.2.val := by
    rw [ha_eq] at hval
    exact Nat.add_left_cancel hval
  exact Prod.ext (Fin.ext ha_eq) (Fin.ext hd_eq)

theorem counting_bound (w p n : Nat) (_hp : 0 < p) (_hn : 1 < n)
    (hcov : CoversByDeletion w p n) : 2 ^ (n - 1) ≤ p * n := by
  have h_skolem1 := (Classical.skolem.mp hcov)
  rcases h_skolem1 with ⟨f, hf⟩
  have h_skolem2 := (Classical.skolem.mp hf)
  rcases h_skolem2 with ⟨g, hg⟩
  let h : Fin (2 ^ (n - 1)) → Fin p × Fin n := fun y => (f y, g y)
  have hh_inj : Function.Injective h := by
    intro y1 y2 h_eq
    have h_fst : f y1 = f y2 := by
      have := congrArg Prod.fst h_eq; simpa [h] using this
    have h_snd : g y1 = g y2 := by
      have := congrArg Prod.snd h_eq; simpa [h] using this
    have hy1 := hg y1
    have hy2 := hg y2
    rw [h_fst, h_snd] at hy1
    rw [hy1] at hy2
    exact Fin.ext (by rw [← hy2, ← hy1])
  let k : Fin (2 ^ (n - 1)) → Fin (p * n) := encodePair ∘ h
  have hk_inj : Function.Injective k :=
    Function.Injective.comp encodePair_injective hh_inj
  have hcard := fin_le_of_injective k hk_inj
  simpa using hcard

end DeletionCovering
