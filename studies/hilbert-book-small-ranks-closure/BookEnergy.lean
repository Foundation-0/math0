import BookRows

namespace SmallBook
set_option maxHeartbeats 1500000

def first (r : Nat) (x : Vec) := total r fun j => (j:Int)*x j
def second (r : Nat) (x : Vec) := total r fun j => (j:Int)^2*x j

private theorem affine (r : Nat) (x : Vec) (a b c : Int) :
    total r (fun j => (a + b*j + c*(j:Int)^2)*x j) =
    a*total r x + b*first r x + c*second r x := by
  unfold first second
  induction r with
  | zero => simp [total]
  | succ r ih => simp only [total]; grind

private theorem axis_dot (r i : Nat) (x : Vec) (D : Int) (hi : i < r) :
    dot r (axis i D) x = D*x i := by
  unfold dot
  rw [pick r i _ (D*x i), ite_eq_left hi]
  intro j _
  by_cases h : j = i <;> simp [axis, h]

theorem bump_dot (r i : Nat) (x : Vec) (hi : i < r) :
    dot r (bump i) x =
      x i + (2*(i:Int)^2-2)*total r x - 4*i*first r x + 2*second r x := by
  have eq : dot r (bump i) x = dot r (axis i 1) x +
      total r (fun j => (2*(i:Int)^2-2 + (-4*(i:Int))*j + 2*(j:Int)^2)*x j) := by
    unfold dot
    rw [← total_add]
    apply total_congr
    intro j _
    by_cases h : i = j
    · subst j; simp [bump, axis]; grind
    · simp [bump, axis, h, Ne.symm h]; grind
  rw [eq, axis_dot r i x 1 hi, affine]
  grind

private theorem tilted_dot (r i : Nat) (x : Vec) (D : Int) (hi : i < r) :
    dot r (tilted D i) x = D*x i + dot r (bump i) x := by
  rw [← axis_dot r i x D hi]
  unfold dot
  rw [← total_add]
  apply total_congr
  intro j _
  dsimp only [tilted]
  grind

private theorem line_dot (r : Nat) (x : Vec) (C d : Int) :
    dot r (line C d) x = C*total r x + d*first r x := by
  simpa [dot, line] using affine r x C d 0

/-- Complete a square before summing. The two terms involving the second
moment cancel in the sum, so only the first moment needs correction rows. -/
private theorem step (D L R i y t S T U Q b : Int)
    (hd : 0 < D) (hl : 0 < L) (hi : i^4 ≤ R^4)
    (hb : b = y + (2*i^2-2)*S - 4*i*T + 2*U) (hn : b^2 ≤ 4*R^5*Q) :
    (2*L*D^2 + L*D)*y^2 - 4*L*D*y*t + (2*L-1)*t^2
      + L*D*(-4*i^2*y*S-4*y*S-8*i*y*T+4*y*U-16*R^4*S^2) - 4*L^2*R^5*Q
    ≤ L*((D*y-t)^2 + (D*y+b-t)^2) := by
  have p := Int.mul_pos hl hd
  have a := Int.mul_nonneg (Int.le_of_lt p) (Int.sq_nonneg (y+4*i^2*S))
  have c := Int.sq_nonneg (L*b-t)
  have f := scale (scale hi (Int.sq_nonneg S)) (Int.le_of_lt p)
  have g := scale hn (Int.sq_nonneg L)
  have h := Int.mul_nonneg (Int.le_of_lt hl) (Int.sq_nonneg b)
  have j := congrArg (fun w => 2*L*D*y*w) hb
  grind

private theorem prefix_bound (m r : Nat) (D L t : Int) (x : Vec)
    (hd : 0 < D) (hl : 0 < L) (hm : m ≤ r) :
    let S := total r x
    let T := first r x
    let U := second r x
    (2*L*D^2+L*D)*norm m x - 4*L*D*total m x*t + (2*L-1)*m*t^2
      + L*D*(-4*second m x*S-4*total m x*S-8*first m x*T+4*total m x*U-16*m*(r:Int)^4*S^2)
      - 4*L^2*m*(r:Int)^5*norm r x
    ≤ L*(energy m r (fun i => axis i D) x t + energy m r (tilted D) x t) := by
  intro S T U
  induction m with
  | zero => simp [energy, norm, first, second, total]
  | succ m ih =>
    have ih' := ih (by omega)
    have hi : m < r := by omega
    have h4 : (m:Int)^4 ≤ (r:Int)^4 := by
      have := up (Int.sq_nonneg (m:Int)) (up (Int.natCast_nonneg m) (show (m:Int) ≤ r by omega))
      grind
    have hs := step D L r m (x m) t S T U (norm r x) (dot r (bump m) x) hd hl h4
      (bump_dot r m x hi) (bump_norm r m hi x)
    unfold energy norm first second at ih' ⊢
    unfold norm at hs
    simp only [total, Int.natCast_succ, axis_dot r m x D hi, tilted_dot r m x D hi]
    grind

def surplus (r m D C : Int) := m*C^2 - D*(16*r^5+4)

theorem energy_bound (r h z : Nat) (D C d L t : Int) (x : Vec)
    (hd : 0 < D) (hl : 0 < L) (hc : 4*D ≤ d^2) :
    let S := total r x
    let m : Int := h+2
    let n : Int := 2*(r:Int)+m+z
    (2*L*D^2+L*D-4*L^2*(r:Int)^6)*norm r x
      + L*surplus r m D C*S^2 - 2*L*(2*D+m*C)*S*t + (L*n-r)*t^2
    ≤ L*energy (r+(r+(1+(1+(h+z))))) r (matrix r h D C d) x t := by
  have a := prefix_bound r r D L t x hd hl (Nat.le_refl _)
  have b := scale (scale hc (Int.sq_nonneg (first r x))) (Int.le_of_lt hl)
  have aux (k : Nat) (p q : Int) :
      energy k r (fun _ => line p q) x t = k*(p*total r x+q*first r x-t)^2 := by
    unfold energy
    simp only [line_dot, total_const]
  dsimp only [matrix, surplus]
  simp only [stack_energy, aux, Int.natCast_one]
  grind

end SmallBook
