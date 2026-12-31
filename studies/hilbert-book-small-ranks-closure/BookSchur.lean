import BookThreshold

namespace SmallBook

def image (r : Nat) (A : Mat) (x : Vec) : Vec := fun i => dot r (A i) x

def schur (e : Int) (n r : Nat) (D : Int) (A : Mat) (x : Vec) :=
  let y := image r A x
  ((n:Int)-e)*(norm n y - 2*D^2*norm r x) - (total n y)^2

def SchurCertificate (e : Int) (n r : Nat) (D : Int) (A : Mat) : Prop :=
  e < n ∧ ∃ L : Int, 0 < L ∧ ∀ x : Vec,
    norm r x ≤ L*schur e n r D A x

private theorem dilate (r : Nat) (x : Vec) (k : Int) :
    norm r (fun i => k*x i) = k^2*norm r x ∧
    ∀ a, dot r a (fun i => k*x i) = k*dot r a x := by
  unfold norm dot
  induction r with
  | zero => simp [total]
  | succ r ih =>
    obtain ⟨p,q⟩ := ih
    simp only [total, p, q]
    constructor
    · grind
    · intro a; grind

private theorem expand_energy (n r : Nat) (A : Mat) (x : Vec) (k t : Int) :
    energy n r A (fun i => k*x i) t =
      k^2*norm n (image r A x) - 2*k*t*total n (image r A x) + n*t^2 := by
  unfold energy norm image
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, Int.natCast_succ, (dilate r x k).2]
    simp only [(dilate r x k).2] at ih
    grind

/-- Test at the minimising shift after multiplying x by n-e. -/
theorem schur_of_uniform {e D : Int} {n r : Nat} {A : Mat}
    (h : Uniform e n r D A) : SchurCertificate e n r D A := by
  obtain ⟨L,hL,p⟩ := h
  have hn : e < n := by
    have z := p (fun _ => 0) 1
    simp [energy, dot, norm, total_const] at z
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hL)
    grind
  let k := (n:Int)-e
  have hk : 1 ≤ k := by omega
  refine ⟨hn, L*k, Int.mul_pos hL (by omega), ?_⟩
  intro x
  have b := p (fun i => k*x i) (total n (image r A x))
  rw [(dilate r x k).1, expand_energy] at b
  have := scale (up (by decide) hk) (norm_nn r x)
  have := Int.sq_nonneg (total n (image r A x))
  unfold schur
  unfold k at *
  grind

theorem schur_positive {e D : Int} {n r : Nat} {A : Mat}
    (h : SchurCertificate e n r D A) (x : Vec) (hx : 0 < norm r x) :
    0 < schur e n r D A x := by
  obtain ⟨_,L,hL,hb⟩ := h
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hL)
  rw [Int.mul_zero]
  exact Int.lt_of_lt_of_le hx (hb x)

theorem optimal_schur {e : Int} {r n : Nat} (h : Sharp e r n) :
    (∃ (D : Int) (A : Mat), 0 < D ∧ Rows n r D A ∧ SchurCertificate e n r D A) ∧
    ∀ j, Possible e r j → n ≤ j := by
  obtain ⟨⟨D,A,hd,rows,p⟩,low⟩ := h
  exact ⟨⟨D,A,hd,rows,schur_of_uniform p⟩,low⟩

/-- Integer consequences of the two signed geometric barriers. The floor
in the second test weakens the necessary condition. -/
def signedTests (r n : Nat) : Prop :=
  64*r < (n-2)^2 ∧ (12 ≤ r →
    20000*r < (n-2*r)*(10000*(r-1)-2*(100000000*r).sqrt))

instance (r n : Nat) : Decidable (signedTests r n) := by
  unfold signedTests
  infer_instance

private theorem monotone_tests {r n b : Nat} (h : signedTests r n) (hb : n ≤ b) :
    signedTests r b := by
  exact ⟨Nat.lt_of_lt_of_le h.1 (Nat.pow_le_pow_left (by omega) 2),
    fun hr => Nat.lt_of_lt_of_le (h.2 hr) (Nat.mul_le_mul_right _ (by omega))⟩

private def blocked (r : Nat) := decide (¬ signedTests r (bookCount r - 1))

private theorem signed_checks : through blocked 41 = true := by decide +kernel

theorem signed_minimum (r n : Nat) (hr : 1 ≤ r) (h : signedTests r n) :
    bookCount r ≤ n := by
  by_cases lo : r ≤ 41
  · have bad : ¬ signedTests r (bookCount r - 1) :=
      of_decide_eq_true (@each blocked r 41 signed_checks hr lo)
    exact Nat.le_of_not_gt fun hn => bad (monotone_tests h (by omega))
  · have b := h.2 (by omega)
    have he : bookCount r = 2*r+3 := by
      simp [bookCount, show ¬r ≤ 10 by omega, show r ≠ 11 by omega,
        show ¬r ≤ 14 by omega, show ¬r ≤ 19 by omega, lo]
    apply Nat.le_of_not_gt
    intro below
    have c := Nat.mul_le_mul (show n-2*r ≤ 2 by omega)
      (show 10000*(r-1)-2*(100000000*r).sqrt ≤ 10000*r by omega)
    omega

#print axioms optimal_schur
#print axioms signed_minimum

end SmallBook
