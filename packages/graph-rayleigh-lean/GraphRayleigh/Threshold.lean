import GraphRayleigh.Classification

/-! Minimality. With two fixed terminals and at most one other vertex, the
upper determinant vanishes. An explicit attainable quadruple violates this
identity at every positive scale. Isolated labels do not count as vertices. -/
open ContinuumWaveAlgebra
namespace GraphRayleigh

/-- All free endpoints of conducting edges are confined to one label. -/
def OneInterior (k : Graph) (s : List Nat) (i : Nat) : Prop :=
  ∀ e, e ∈ k → 0 < e.w → (e.u ∈ s → e.u = i) ∧ (e.v ∈ s → e.v = i)

variable {k : Graph} {s : List Nat} {i : Nat} {v w : Voltage}

private theorem at_endpoint (hv : Free s v) {j : Nat} (hj : j ∈ s → j = i) :
    v j = mul (v i) (spike i) j := by
  unfold mul spike
  cases Decidable.em (j = i) with
  | inl he => rw [ite_eq_left he, he, imul_one]
  | inr hn =>
    rw [ite_eq_right hn, imul_zero]
    exact hv j (fun h => hn (hj h))

private theorem on_line (hk : OneInterior k s i) (hv : Free s v) (w : Voltage) :
    form k v w = v i * form k (spike i) w := by
  have hz : energy k (diff v (mul (v i) (spike i))) = 0 := by
    apply (energy_zero_iff _ _).mpr
    intro e he hw
    obtain ⟨hu, ht⟩ := hk e he hw
    exact (isub_eq_zero_of_eq (at_endpoint hv hu)).trans
      (isub_eq_zero_of_eq (at_endpoint hv ht)).symm
  have eq := null_orthogonal hz w
  rw [form_diff, form_mul] at eq
  exact ieq_of_sub_eq_zero eq

private theorem rank_one (hk : OneInterior k s i) (hv : Free s v) (hw : Free s w) :
    energy k v * energy k w - form k v w * form k v w = 0 := by
  unfold energy
  rw [on_line hk hv, on_line hk hw, on_line hk hv, form_comm k (spike i) v,
    form_comm k (spike i) w, on_line hk hv, on_line hk hw]
  iring [v i, w i, form k (spike i) (spike i)]

/-- Any graph with at most one active interior vertex saturates the upper bound. -/
theorem one_interior_exact {g h : Graph} {m n : Nat} {p q r : Voltage}
    (hp : Harmonic g s p) (hq : Harmonic (g ++ h) s q) (ha : Agrees s q p)
    (hr : Harmonic (mix m n g h) s r) (hb : Agrees s r p) (hk : OneInterior (mix m n g h) s i) :
    defect m n (energy h p) (energy (g ++ h) q - energy g p)
      (energy h q) (gain m n g h p r) = 0 := by
  rw [defect_identity hp hq ha hr hb]
  exact rank_one hk hb.symm.free ha.free

private theorem defect_scale (m n : Nat) (A B D F S : Int) :
    defect m n (S*A) (S*B) (S*D) (S*F) = S*S * defect m n A B D F := by
  have hy : m*(S*B-S*D) + n*(S*A-2*(S*B)+S*D) = S*(m*(B-D)+n*(A-2*B+D)) := by
    iring [↑m,↑n,S,A,B,D]
  unfold defect
  dsimp only
  rw [hy]
  iring [↑n,S,A,B,F,m*(B-D)+n*(A-2*B+D)]

/-- Four vertices suffice and three cannot suffice in general. At contrast 2,
the attainable data (10,6,4,9) have upper defect 2, surviving all rescalings. -/
theorem four_vertex_threshold :
    Realized 1 2 10 6 4 9 ∧
    ∀ (g h : Graph) (s : List Nat) (p q r : Voltage) (S : Int), 0 < S →
      Harmonic g s p → Harmonic (g ++ h) s q → Agrees s q p →
      Harmonic (mix 1 2 g h) s r → Agrees s r p →
      energy h p = S*10 → energy (g ++ h) q - energy g p = S*6 →
      energy h q = S*4 → gain 1 2 g h p r = S*9 →
      ∀ i, ¬ OneInterior (mix 1 2 g h) s i := by
  constructor
  · apply (classification (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1)).mp
    exact ⟨Int.NonNeg.mk 4, Int.NonNeg.mk 2, Int.NonNeg.mk 4, Int.NonNeg.mk 4,
      fun h => False.elim (ine_of_gt (show (4 : Int) < 6 from Int.NonNeg.mk 1) h),
      Int.NonNeg.mk 0, Int.NonNeg.mk 2⟩
  · intro g h s p q r S pos hp hq ha hr hb eA eB eD eF i hk
    have bad := one_interior_exact hp hq ha hr hb hk
    rw [eA, eB, eD, eF, defect_scale] at bad
    have two : 0 < defect 1 2 10 6 4 9 := Int.NonNeg.mk 1
    exact ine_of_gt (imul_pos (imul_pos pos pos) two) bad

end GraphRayleigh
