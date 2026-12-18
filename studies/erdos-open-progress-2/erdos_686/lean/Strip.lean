import Init

/-! Arithmetic reductions for Erdős 686.  All variables are natural numbers.
    The public variable t is the starting offset, so the first factor is t+1. -/
namespace Strip

def block (t : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (t+1) * block (t+1) k

def center (t k : Nat) : Nat := 2*t+k+1

theorem positive (t k : Nat) : 0 < block t k := by
  induction k generalizing t with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) (ih (t+1))

theorem last (t k : Nat) : block t (k+1) = block t k * (t+k+1) := by
  induction k generalizing t with
  | zero => simp [block]
  | succ k ih =>
    rw [block, ih, block.eq_2 t]
    grind

def pair (t k : Nat) : Nat := (t+1)*(t+k+2)

theorem peel (t k : Nat) : block t (k+2) = pair t k * block (t+1) k := by
  rw [last, block]
  unfold pair
  grind

theorem diff (t k : Nat) :
    center t (k+2)^2 = 4*pair t k + (k+1)^2 := by
  unfold center pair
  grind

theorem outer (n m k : Nat) (h : n < m) :
    pair n k * center m (k+2)^2 < pair m k * center n (k+2)^2 := by
  have h1 : pair n k < pair m k :=
    Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (n:=2) (Nat.succ_pos k))
  rw [diff, diff]
  grind


theorem strict (n m k : Nat) (h : n < m) (hk : 2 ≤ k) :
    block n k * center m k ^ k < block m k * center n k ^ k := by
  induction k using Nat.strongRecOn generalizing n m with
  | ind k ih =>
    match k with
    | 0 | 1 => omega
    | k+2 =>
      have inner : block (n+1) k * center m (k+2) ^ k ≤
                   block (m+1) k * center n (k+2) ^ k := by
        by_cases h2 : 2 ≤ k
        · have q := ih k (by omega) (n+1) (m+1) (by omega) h2
          have adj (t : Nat) : center (t+1) k = center t (k+2) := by unfold center; omega
          rw [adj, adj] at q
          exact Nat.le_of_lt q
        · have h01 : k=0 ∨ k=1 := by omega
          rcases h01 with rfl | rfl <;> simp [block,center] <;> grind
      have g := Nat.mul_lt_mul_of_lt_of_le (outer n m k h) inner
        (Nat.mul_pos (positive _ _) (Nat.pow_pos (by unfold center; omega)))
      rw [peel, peel, Nat.pow_add, Nat.pow_add]
      grind

theorem slope (N n m k : Nat) (h : n < m) (hk : 2 ≤ k)
    (he : block m k = N * block n k) :
    center m k ^ k < N * center n k ^ k := by
  have a := strict n m k h hk
  rw [he, Nat.mul_comm N, Nat.mul_assoc] at a
  exact Nat.lt_of_mul_lt_mul_left a

theorem truncBinomial (x r : Nat) :
    (x^2 + 2*(r+1)*x + 2*(r+1)*r) * x^(r+1) ≤ (x+2)^(r+1) * x^2 := by
  induction r with
  | zero => simp; grind
  | succ r ih =>
    have h := Nat.mul_le_mul_right (x+2) ih
    rw [Nat.pow_succ x (r+1), Nat.pow_succ (x+2) (r+1)]
    grind

theorem scale (k : Nat) (hk : 2 ≤ k) : 4*k^k ≤ (k+2)^k := by
  cases k with
  | zero => omega
  | succ r =>
    have e : 4*(r+1)^2 ≤ (r+1)^2 + 2*(r+1)*(r+1) + 2*(r+1)*r := by
      cases r with
      | zero => omega
      | succ t => grind
    have f := Nat.le_trans (Nat.mul_le_mul_right ((r+1)^(r+1)) e) (truncBinomial (r+1) r)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) (Nat.succ_pos r))
    grind

theorem high (n m k : Nat) (hk : 2 ≤ k) (hd : n+k ≤ m)
    (he : block m k = 4 * block n k) :
    k*k < center n k := by
  have b := slope 4 n m k (by omega) hk he
  have hp := Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos (n:=k) (by omega : 0<k))
  have hq := Nat.mul_le_mul_left ((center n k)^k) (scale k hk)
  have f : (center m k*k)^k < (center n k*(k+2))^k := by
    rw [Nat.mul_pow, Nat.mul_pow]
    grind
  have g := (Nat.pow_lt_pow_iff_left (by omega : k ≠ 0)).mp f
  have j := Nat.mul_le_mul_right k hd
  unfold center at *
  grind

theorem sandwich (A B w : Nat) (hAB : B ≤ A) (n m k : Nat) (hw : k ≤ w+1)
    (hx : center m k ^ 2 = A + w^2) (hy : center n k ^ 2 = B + w^2) :
    (block m k)^2 * B^k ≤ (block n k)^2 * A^k := by
  induction k using Nat.strongRecOn generalizing n m with
  | ind k ih =>
    match k with
    | 0 => simp [block]
    | 1 =>
      have g := Nat.mul_le_mul_right (w^2) hAB
      simp only [block, Nat.mul_one, Nat.pow_one]
      unfold center at *
      have ax := congrArg (fun a => a*B) hx
      have ay := congrArg (fun a => a*A) hy
      grind
    | k+2 =>
      have adj (t : Nat) : center (t+1) k = center t (k+2) := by unfold center; omega
      have step := ih k (by omega) (n+1) (m+1) (by omega)
        (by rw [adj]; exact hx) (by rw [adj]; exact hy)
      have h : B*pair m k ≤ A*pair n k := by
        rw [diff] at hx hy
        have hw2 := Nat.pow_le_pow_left (by omega : k+1 ≤ w) 2
        have d : ∃ t, w^2 = (k+1)^2+t := Nat.exists_eq_add_of_le hw2
        obtain ⟨t, ht⟩ := d
        have g := Nat.mul_le_mul_right t hAB
        have ax := congrArg (fun a => a*B) hx
        have ay := congrArg (fun a => a*A) hy
        rw [ht] at ax ay
        grind
      have s := Nat.mul_le_mul (Nat.pow_le_pow_left h 2) step
      rw [peel, peel, Nat.pow_add, Nat.pow_add]
      grind

theorem lowerSlope (N n m k : Nat) (hk : 2 ≤ k) (hd : n+k ≤ m)
    (he : block m k = N * block n k) :
    N^2 * (center n k ^2 - (k-1)^2)^k ≤ (center m k ^2 - (k-1)^2)^k := by
  have e (t : Nat) : (k-1)^2 ≤ center t k ^2 :=
    Nat.pow_le_pow_left (by unfold center; omega) 2
  have h := Nat.pow_le_pow_left (by unfold center; omega : center n k ≤ center m k) 2
  have s := sandwich (center m k ^2 - (k-1)^2) (center n k ^2 - (k-1)^2) (k-1)
    (Nat.sub_le_sub_right h _) n m k (by omega)
    (Nat.sub_add_cancel (e m)).symm (Nat.sub_add_cancel (e n)).symm
  rw [he, Nat.mul_pow, Nat.mul_comm (N^2), Nat.mul_assoc] at s
  exact Nat.le_of_mul_le_mul_left s (Nat.pow_pos (positive _ _))

#print axioms slope
#print axioms high
#print axioms lowerSlope
end Strip
