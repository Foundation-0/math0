import Erz26BigDescent.BinomialClosedForm
import Erz26BigDescent.LogConcavity
namespace Erz26

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def fails (p q : Poly) (k : Nat) := p k * q (k+1) < p (k+1) * q k

theorem lr_four : fails (D 4) (E 4) 0 := by unfold fails; decide

theorem lr_next : fails (D (3+1)) (E (3+1)) 0 ∧ fails (E (3+1)) (D (3+1)) 1 := by
  unfold fails; decide

theorem lr_ten : fails (B 10) (D 11) 1 ∧ fails (B (11-1)) (D 11) 1 := by
  unfold fails; decide

theorem lr_products : B 10 1 * D 11 2 = 1771 ∧ B 10 2 * D 11 1 = 1802 := by decide

theorem ulc_deficit :
    B 11 1 * B 11 1 * choose 6 0 * choose 6 2 + 12 =
    B 11 0 * B 11 2 * choose 6 1 * choose 6 1 := by decide

theorem strong_q : B 1 0 * B 1 0 < B 0 0 * B 2 0 := by decide

theorem mixed_q :
    B 1 0 * B 3 0 < B 2 0 * B 2 0 ∧
    B 2 0 * B 2 1 + B 2 1 * B 2 0 < B 1 0 * B 3 1 + B 1 1 * B 3 0 := by decide

-- [x^n t^k] of the reciprocal denominator.
def kernel (n k : Nat) := series 0 (n+2) k (k+1)

theorem denominator_failure :
    kernel 8 0 = 9 ∧ kernel 8 1 = 28 ∧ kernel 8 2 = 91 ∧
    kernel 8 1 * kernel 8 1 < kernel 8 0 * kernel 8 2 := by decide

def term (n k m : Nat) :=
  if m ≤ k+1 then choose (m+1) (k+1-m) * slot (n-m) k else 0

theorem cross_iv : term 4 1 0 * term 4 1 1 < term 4 0 0 * term 4 2 1 := by decide
theorem TP2_super : term 4 1 1 * term 4 2 2 < term 4 1 2 * term 4 2 1 := by decide
theorem TP2_sub : term 3 0 1 * term 3 1 0 < term 3 0 0 * term 3 1 1 := by decide

theorem A1_sym :
    2 * term 8 2 1 * term 8 2 3 = 180 ∧
    term 8 1 1 * term 8 3 3 + term 8 1 3 * term 8 3 1 = 192 ∧ 180 < 192 := by decide

def shifted (n k i j d : Nat) :=
  term n k i * term n k j < term n (k-1) (i+d) * term n (k+1) (j-d)

theorem A1_shift : shifted 7 2 1 3 0 ∧ shifted 6 2 1 3 1 ∧ shifted 10 4 2 5 2 := by
  unfold shifted; decide

def slice (n k l s : Nat) := diagonal (fun i j => term n k i * term n l j) s

theorem C_slice_b : slice 4 1 1 1 = 0 ∧ slice 4 0 2 1 = 1 := by decide

theorem support_row (i j : Nat) :
    (row i).A (j+i+1) = 0 ∧ (row i).C (j+i) = 0 ∧ (row i).F (j+i) = 0 := by
  induction i generalizing j with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ i ih =>
    have h := ih (j+1)
    rw [Nat.succ_add] at h
    dsimp only [row, advance, t, unit]
    exact ⟨show (row i).A ((j+i).succ+1) + (row i).C (j+i).succ + (row i).F (j+i) + 0 = 0 by
      rw [h.1, h.2.1, (ih j).2.2], (ih j).1,
      show (row i).C (j+i).succ + (row i).F (j+i).succ = 0 by rw [h.2.1, h.2.2]⟩

theorem support_B (i j : Nat) : B (i+2) (j+i+1) = 0 := by
  dsimp only [B, readout, t, unit]
  rw [(support_row i j).1, (support_row i j).2.1, (support_row i j).2.2]

def testLC (p : Poly) : Nat → Bool
  | 0 => true
  | k+1 => decide (p k * p (k+2) ≤ p (k+1) * p (k+1)) && testLC p k

theorem checked_small (p : Poly) (i k : Nat) (h : testLC p i = true) (l : k+1 ≤ i) :
    p k * p (k+2) ≤ p (k+1) * p (k+1) := by
  induction i with
  | zero => cases l
  | succ i ih =>
    have both : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true := by
      intro a b; cases a <;> cases b <;> intro e <;> first | exact ⟨rfl,rfl⟩ | cases e
    rw [testLC] at h
    have hh := both _ _ h
    cases Nat.le_of_succ_le_succ l with
    | refl => exact of_decide_eq_true hh.1
    | step ll => exact ih hh.2 (Nat.succ_le_succ ll)

theorem checked (p : Poly) (i : Nat) (h : testLC p i = true)
    (z : ∀ j, p (j+i+1) = 0) : LC p := by
  intro k
  cases k with
  | zero => change 0 * _ ≤ _; rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ k =>
    change p k * p (k+2) ≤ p (k+1) * p (k+1)
    cases Nat.le_total (k+1) i with
    | inl l => exact checked_small p i k h l
    | inr l =>
      have repr (a : Nat) (ha : i ≤ a) : ∃ j, a = j+i := by
        induction ha with
        | refl => exact ⟨0, (Nat.zero_add _).symm⟩
        | step _ ih =>
          obtain ⟨j,e⟩ := ih
          exact ⟨j+1, by rw [Nat.succ_add, e]⟩
      obtain ⟨j,e⟩ := repr _ l
      have zero : p (k+2) = 0 := (congrArg (fun a => p (a+1)) e).trans (z j)
      rw [zero, Nat.mul_zero]; exact Nat.zero_le _

theorem base_range (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 12) : LC (B n) := by
  cases n with
  | zero => cases lo
  | succ n =>
    cases n with
    | zero => exact checked _ 0 rfl (fun _ => rfl)
    | succ n =>
      apply checked _ n _ (support_B n)
      have l := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi)
      clear hi lo
      iterate 11 (cases n; · rfl
                  rename_i n)
      iterate 10 (replace l := Nat.le_of_succ_le_succ l)
      cases l

theorem kernel_diff (n k : Nat) : kernel (n+1) k = kernel n k + E (n+2) k := by
  rw [(closed_ED (n+1) k).1]
  exact pascal_slot 0 (n+2) k k

theorem kernel_D (n k : Nat) : D (n+3) k = E (n+2) k + t (kernel n) k := by
  rw [(closed_ED (n+1) k).2.2, (closed_ED (n+1) k).1]
  cases k with
  | zero => cases n <;> rfl
  | succ k => exact pascal_top 0 (n+2) k (k+1)

theorem inverse_denominator (n k : Nat) :
    kernel (n+3) k + kernel (n+1) k + t (kernel n) k =
    kernel (n+2) k + kernel (n+2) k + t (kernel (n+1)) k + t (t (kernel n)) k := by
  have d : t (kernel n) k + t (D (n+3)) k =
      t (kernel (n+1)) k + t (t (kernel n)) k := by
    cases k with
    | zero => rfl
    | succ k =>
      change kernel n k + D (n+3) k = kernel (n+1) k + t (kernel n) k
      rw [kernel_D, kernel_diff, Nat.add_assoc]
  have rearrange (a b c x y z : Nat) (eq : x+c = y+z) :
      a+b+(b+c)+a+x = a+b+(a+b)+y+z := by
    rw [Nat.add_assoc (a+b+(a+b)), ← eq]
    conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [kernel_diff (n+2), step_E (n+2), kernel_diff (n+1)]
  exact rearrange _ _ _ _ _ _ d

theorem kernel_initial (k : Nat) : kernel 0 k = unit k ∧
    kernel 1 k = unit k + unit k ∧ kernel 2 k = unit k + unit k + unit k + t unit k := by
  have h : kernel 0 k = unit k := by
    cases k with
    | zero => rfl
    | succ k =>
      unfold kernel
      rw [first_shift]
      exact small_series 1 k (k+1)
  rw [kernel_diff 1, kernel_diff 0, h]
  cases k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k => cases k <;> exact ⟨rfl,rfl,rfl⟩
