import BookCore

namespace SmallBook
set_option maxHeartbeats 1000000

def stack (n : Nat) (A B : Mat) : Mat := fun i => if i < n then A i else B (i-n)

theorem stack_rows {n m r : Nat} {A B : Mat} {D : Int}
    (ha : Rows n r D A) (hb : Rows m r D B) : Rows (n+m) r D (stack n A B) := by
  intro i hi
  unfold stack
  split
  · exact ha i (by omega)
  · exact hb _ (by omega)

theorem stack_energy (n m r : Nat) (A B : Mat) (x : Vec) (t : Int) :
    energy (n+m) r (stack n A B) x t = energy n r A x t + energy m r B x t := by
  unfold energy
  induction m with
  | zero =>
    rw [Nat.add_zero, total, Int.add_zero]
    apply total_congr
    intro i hi
    simp only [stack, ite_eq_left hi]
  | succ m ih =>
    rw [Nat.add_succ, total, ih, total]
    have h : stack n A B (n+m) = B m := by simp [stack, Nat.not_lt_of_ge (Nat.le_add_right n m)]
    rw [h, Int.add_assoc]

def bump (i : Nat) : Vec := fun j =>
  2*((i:Int)-j)^2 - 2 + (if i = j then 1 else 0)

def tilted (D : Int) : Mat := fun i j => axis i D j + bump i j

def line (C d : Int) : Vec := fun j => C+d*j

/-- Two square blocks, opposite linear rows, h flat rows and z zero rows.
The last block is truncated at the desired total number of rows. -/
def matrix (r h : Nat) (D C d : Int) : Mat :=
  stack r (fun i => axis i D) (stack r (tilted D)
    (stack 1 (fun _ => line C d) (stack 1 (fun _ => line C (-d))
      (stack h (fun _ => line C 0) (fun _ => line 0 0)))))

theorem bump_bound {r i j : Nat} (hi : i < r) (hj : j < r) :
    (bump i j)^2 ≤ 4*(r:Int)^4 := by
  have h : ((i:Int)-j)^2 ≤ (r:Int)^2 := by
    have := Int.mul_nonneg (show 0 ≤ (r:Int)-i+j by omega) (show 0 ≤ (r:Int)+i-j by omega)
    grind
  have p := Int.sq_nonneg ((i:Int)-j)
  have q := up (show (0:Int) ≤ 1 by decide) (show 1 ≤ (r:Int) by omega)
  have b : -2*(r:Int)^2 ≤ bump i j ∧ bump i j ≤ 2*(r:Int)^2 := by
    unfold bump
    split <;> constructor <;> grind
  have := Int.mul_nonneg (show 0 ≤ 2*(r:Int)^2-bump i j by omega)
    (show 0 ≤ 2*(r:Int)^2+bump i j by omega)
  grind

theorem tilted_rows {r : Nat} {D : Int} (hd : 0 < D) (hs : 4*(r:Int)^5 ≤ 2*D) :
    Rows r r D (tilted D) := by
  intro i hi
  constructor
  · intro j _
    by_cases h : i = j
    · simp [tilted, axis, bump, h]; omega
    · have hh : 1 ≤ ((i:Int)-j)^2 := by
        rcases Nat.lt_or_gt_of_ne h with p|p
        · have := up (show (0:Int) ≤ 1 by decide) (show 1 ≤ (j:Int)-i by omega)
          grind
        · have := up (show (0:Int) ≤ 1 by decide) (show 1 ≤ (i:Int)-j by omega)
          grind
      simp [tilted, axis, bump, h, Ne.symm h]
      omega
  · have h : norm r (tilted D i) ≤ total r (fun j => axis i (D^2-2*D) j + 4*(r:Int)^4) := by
      apply total_mono
      intro j hj
      have := bump_bound hi hj
      by_cases eq : i = j
      · subst j
        simp [tilted, axis, bump] at *
        grind
      · simpa [tilted, axis, Ne.symm eq] using this
    have he : total r (axis i (D^2-2*D)) = D^2-2*D := by
      rw [pick r i _ (D^2-2*D) (by intro j _; rfl), ite_eq_left hi]
    rw [total_add, he, total_const] at h
    grind

private theorem line_rows {r n : Nat} {D C d b : Int}
    (hb : -b ≤ d) (hb' : d ≤ b) (hc : b*r ≤ C)
    (hs : r*(C+b*r)^2 ≤ D^2) : Rows n r D (fun _ => line C d) := by
  intro _ _
  have aux (i : Nat) (hi : i < r) : 0 ≤ line C d i ∧ line C d i ≤ C+b*r := by
    have := scale hb (Int.natCast_nonneg i)
    have := scale hb' (Int.natCast_nonneg i)
    have := Int.mul_le_mul_of_nonneg_left (show (i:Int) ≤ r by omega) (show 0 ≤ b by omega)
    unfold line
    constructor <;> grind
  refine ⟨fun i hi => (aux i hi).1, ?_⟩
  rw [← total_const] at hs
  exact Int.le_trans (total_mono fun i hi => up (aux i hi).1 (aux i hi).2) hs

theorem matrix_rows (r h z : Nat) (D C d : Int)
    (hd : 0 < D) (hs : 4*(r:Int)^5 ≤ 2*D) (hp : 0 ≤ d) (hc : d*r ≤ C)
    (hb : r*(C+d*r)^2 ≤ D^2) :
    Rows (r+(r+(1+(1+(h+z))))) r D (matrix r h D C d) := by
  apply stack_rows
  · intro i hi
    refine ⟨?_, by rw [norm_axis _ _ _ hi]; exact Int.le_refl _⟩
    intro j _
    dsimp only [axis]
    split <;> omega
  refine stack_rows (tilted_rows hd hs) (stack_rows ?_ (stack_rows ?_ (stack_rows ?_ ?_)))
  · exact line_rows (by omega) (by omega) hc hb
  · exact line_rows (by omega) (by omega) hc hb
  · exact line_rows (by omega) (by omega) hc hb
  · exact line_rows (b := 0) (by decide) (by decide) (by simp) (by simpa using Int.sq_nonneg D)

theorem bump_norm (r i : Nat) (hi : i < r) (x : Vec) :
    (dot r (bump i) x)^2 ≤ 4*(r:Int)^5*norm r x := by
  have h : norm r (fun j => bump i j*x j) ≤ total r (fun j => 4*(r:Int)^4*x j^2) := by
    apply total_mono
    intro j hj
    have := scale (bump_bound hi hj) (Int.sq_nonneg (x j))
    grind
  rw [total_mul] at h
  have p := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg r)
  have q := cauchy r (fun j => bump i j*x j)
  unfold dot norm at *
  grind

end SmallBook
