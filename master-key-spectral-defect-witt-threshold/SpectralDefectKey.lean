/-
  The square-completion key, the sharp spectral defect and the flag sandwich.

  Everything is over `Rat`, with only the `Init` prelude. A "quadratic space" is
  a type with addition, rational scaling and a symmetric bilinear form that is
  positive semidefinite. No completeness and no definiteness are used.
-/
namespace SpectralDefectKey

/-! ## Sign toolkit for `Rat` -/

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem nonneg_of_pos_mul {s D : Rat} (hs : 0 < s) (h : 0 ≤ s * D) : 0 ≤ D := by
  rcases Rat.le_total (a := 0) (b := D) with h' | h'
  · exact h'
  · rcases (Rat.le_iff_lt_or_eq.mp h') with h'' | h''
    · have := (Rat.mul_neg_iff_of_pos_left hs).mpr h''
      grind
    · grind

theorem le_of_pos_mul_le {s a b : Rat} (hs : 0 < s) (h : s * a ≤ s * b) : a ≤ b := by
  have : 0 ≤ s * (b - a) := by grind
  have := nonneg_of_pos_mul hs this
  grind

theorem div_nonneg_of_pos {a u : Rat} (ha : 0 ≤ a) (hu : 0 < u) : 0 ≤ a / u := by
  have hu' : u ≠ 0 := by grind
  have : 0 ≤ u * (a / u) := by grind
  exact nonneg_of_pos_mul hu this

/-- Dividing a cleared inequality by a positive number. -/
theorem div_le_of_le_mul {x y c : Rat} (hc : 0 < c) (h : x ≤ y * c) : x / c ≤ y := by
  have hc' : c ≠ 0 := by grind
  apply le_of_pos_mul_le hc
  grind

theorem le_div_of_mul_le {x y c : Rat} (hc : 0 < c) (h : x * c ≤ y) : x ≤ y / c := by
  have hc' : c ≠ 0 := by grind
  apply le_of_pos_mul_le hc
  grind

/-! ## Quadratic spaces -/

structure QuadSpace (V : Type) where
  add : V → V → V
  smul : Rat → V → V
  ip : V → V → Rat
  ip_add_left : ∀ x y w, ip (add x y) w = ip x w + ip y w
  ip_smul_left : ∀ (a : Rat) x w, ip (smul a x) w = a * ip x w
  ip_symm : ∀ x y, ip x y = ip y x
  ip_self_nonneg : ∀ x, 0 ≤ ip x x

namespace QuadSpace
variable {V : Type} (Q : QuadSpace V)

/-- Squared norm. -/
def nsq (x : V) : Rat := Q.ip x x

theorem nsq_nonneg (x : V) : 0 ≤ Q.nsq x := Q.ip_self_nonneg x

theorem ip_add_right (x y w : V) : Q.ip w (Q.add x y) = Q.ip w x + Q.ip w y := by
  rw [Q.ip_symm, Q.ip_add_left, Q.ip_symm x, Q.ip_symm y]

theorem ip_smul_right (a : Rat) (x w : V) : Q.ip w (Q.smul a x) = a * Q.ip w x := by
  rw [Q.ip_symm, Q.ip_smul_left, Q.ip_symm]

theorem nsq_lin (a b : Rat) (z t : V) :
    Q.nsq (Q.add (Q.smul a z) (Q.smul b t)) =
      a * a * Q.nsq z + 2 * a * b * Q.ip z t + b * b * Q.nsq t := by
  simp only [nsq, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, Q.ip_symm t z]
  grind

theorem nsq_add (z t : V) :
    Q.nsq (Q.add z t) = Q.nsq z + 2 * Q.ip z t + Q.nsq t := by
  simp only [nsq, ip_add_left, ip_add_right, Q.ip_symm t z]
  grind

theorem nsq_smul (a : Rat) (t : V) : Q.nsq (Q.smul a t) = a * a * Q.nsq t := by
  simp only [nsq, ip_smul_left, ip_smul_right]
  grind

theorem ip_smul_self (a : Rat) (t : V) : Q.ip (Q.smul a t) t = a * Q.nsq t := by
  simp only [nsq, ip_smul_left]

theorem nsq_add_smul_self (a : Rat) (t : V) :
    Q.nsq (Q.add (Q.smul a t) t) = (a + 1) * (a + 1) * Q.nsq t := by
  rw [nsq_add, nsq_smul, ip_smul_self]
  grind

/-! ### The square completion -/

/-- Exact identity behind the key, for `u ≠ 0`. -/
theorem complete_square (z t : V) (h u : Rat) (hu : u ≠ 0) :
    (Q.nsq z / u + h * Q.nsq (Q.add z t)) * (1 + h * u) =
      h * Q.nsq t + Q.nsq (Q.add (Q.smul (1 + h * u) z) (Q.smul (h * u) t)) / u := by
  rw [nsq_lin, nsq_add]
  grind

/-- Cleared lower bound: `h‖t‖² ≤ (‖z‖²/u + h‖z+t‖²)(1+hu)`. -/
theorem lower_cleared (z t : V) {h u : Rat} (hu : 0 < u) :
    h * Q.nsq t ≤ (Q.nsq z / u + h * Q.nsq (Q.add z t)) * (1 + h * u) := by
  have hu' : u ≠ 0 := by grind
  rw [complete_square Q z t h u hu']
  have := div_nonneg_of_pos (Q.nsq_nonneg (Q.add (Q.smul (1 + h * u) z) (Q.smul (h * u) t))) hu
  grind

/-- **Square-completion lower bound.** For `u > 0`, `h ≥ 0`:
`h‖t‖²/(1+hu) ≤ ‖z‖²/u + h‖z+t‖²` for every `z`. -/
theorem square_completion_lower (z t : V) {h u : Rat} (hu : 0 < u) (hh : 0 ≤ h) :
    h * Q.nsq t / (1 + h * u) ≤ Q.nsq z / u + h * Q.nsq (Q.add z t) := by
  have hpos : 0 < 1 + h * u := by
    have := Rat.mul_nonneg hh (Rat.le_of_lt hu)
    grind
  exact div_le_of_le_mul hpos (lower_cleared Q z t hu)

/-- The bound is attained at `z = -(hu/(1+hu)) t`, so it is the exact infimum. -/
theorem square_completion_attained (t : V) {h u : Rat} (hu : 0 < u) (hh : 0 ≤ h) :
    Q.nsq (Q.smul (-(h * u) / (1 + h * u)) t) / u
        + h * Q.nsq (Q.add (Q.smul (-(h * u) / (1 + h * u)) t) t)
      = h * Q.nsq t / (1 + h * u) := by
  have hpos : 0 < 1 + h * u := by
    have := Rat.mul_nonneg hh (Rat.le_of_lt hu)
    grind
  have h1 : 1 + h * u ≠ 0 := by grind
  have hu' : u ≠ 0 := by grind
  rw [nsq_smul, nsq_add_smul_self]
  grind

/-! ### The master key: quadratic budget with linear error forces `‖Uv‖² ≤ D(v)` -/

/-- Archimedean step for `Rat`: a fixed `C` cannot dominate `k·δ` for all large `k`. -/
theorem exists_nat_gt_div (C δ : Rat) (hδ : 0 < δ) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → C < (k : Rat) * δ := by
  refine ⟨(Rat.ceil (C / δ)).toNat + 1, fun k hk => ?_⟩
  have h1 : C / δ ≤ ((Rat.ceil (C / δ) : Int) : Rat) := Rat.le_ceil
  have h2 : (Rat.ceil (C / δ) : Int) ≤ ((Rat.ceil (C / δ)).toNat : Int) := Int.self_le_toNat _
  have h3 : (((Rat.ceil (C / δ)).toNat : Int) : Rat) + 1 ≤ ((k : Int) : Rat) := by
    have : ((Rat.ceil (C / δ)).toNat : Int) + 1 ≤ (k : Int) := by omega
    have := (Rat.intCast_le_intCast).mpr this
    rw [Rat.intCast_add] at this
    exact this
  have h2' := (Rat.intCast_le_intCast (a := (Rat.ceil (C / δ) : Int))).mpr h2
  simp only [Rat.intCast_natCast] at h3 h2'
  have hδ' : δ ≠ 0 := by grind
  have hlt : C / δ < (k : Rat) := by grind
  have := Rat.mul_lt_mul_of_pos_right hlt hδ
  grind

/-- **Master key (unbounded multiples).** If for arbitrarily large `k` there are
`h,u > 0` and `z` with `‖z‖²/u + h‖z + k t‖² ≤ h(k² D + C k)/(1+hu)`, then `‖t‖² ≤ D`. -/
theorem key_obstruction (t : V) (D C : Rat)
    (cost : ∀ K : Nat, ∃ k : Nat, K ≤ k ∧ 0 < k ∧ ∃ h u : Rat, ∃ z : V, 0 < h ∧ 0 < u ∧
      Q.nsq z / u + h * Q.nsq (Q.add z (Q.smul (k : Rat) t))
        ≤ h * ((k : Rat) * (k : Rat) * D + C * k) / (1 + h * u)) :
    Q.nsq t ≤ D := by
  rcases Rat.le_total (a := Q.nsq t) (b := D) with hle | hgt
  · exact hle
  rcases (Rat.le_iff_lt_or_eq.mp hgt) with hlt | heq
  · obtain ⟨K, hK⟩ := exists_nat_gt_div C (Q.nsq t - D) (by grind)
    obtain ⟨k, hkK, hk, h, u, z, hh, hu, hcost⟩ := cost K
    have lb := square_completion_lower Q z (Q.smul (k : Rat) t) hu (Rat.le_of_lt hh)
    rw [nsq_smul] at lb
    have hpos : 0 < 1 + h * u := by
      have := Rat.mul_nonneg (Rat.le_of_lt hh) (Rat.le_of_lt hu)
      grind
    have h1 : 1 + h * u ≠ 0 := by grind
    have hk' : (0 : Rat) < k := Rat.natCast_pos.mpr hk
    -- divide both sides by `h / (1 + hu)` and then by `k`
    have step : h * ((k : Rat) * (k : Rat) * Q.nsq t) ≤ h * ((k : Rat) * (k : Rat) * D + C * k) := by
      have e := Rat.le_trans lb hcost
      have := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt hpos)
      grind
    have step2 := le_of_pos_mul_le hh step
    have step3 : (k : Rat) * ((k : Rat) * Q.nsq t) ≤ (k : Rat) * ((k : Rat) * D + C) := by grind
    have step4 := le_of_pos_mul_le hk' step3
    have := hK k hkK
    grind
  · exact (Rat.le_iff_lt_or_eq.mpr (Or.inr heq.symm))

/-- ε-form of the key (the witness may depend on ε; no rates are needed). -/
theorem key_obstruction_eps (t : V) (D : Rat)
    (cost : ∀ ε : Rat, 0 < ε → ∃ k : Nat, 0 < k ∧ ∃ h u : Rat, ∃ z : V, 0 < h ∧ 0 < u ∧
      (Q.nsq z / u + h * Q.nsq (Q.add z (Q.smul (k : Rat) t))) * (1 + h * u)
        ≤ h * ((k : Rat) * (k : Rat)) * (D + ε)) :
    Q.nsq t ≤ D := by
  rcases Rat.le_total (a := Q.nsq t) (b := D) with hle | hgt
  · exact hle
  rcases (Rat.le_iff_lt_or_eq.mp hgt) with hlt | heq
  · obtain ⟨k, hk, h, u, z, hh, hu, hcost⟩ := cost ((Q.nsq t - D) / 2) (by grind)
    have lb := lower_cleared Q z (Q.smul (k : Rat) t) hu (h := h)
    rw [nsq_smul] at lb
    have hk' : (0 : Rat) < k := Rat.natCast_pos.mpr hk
    have hkk : 0 < h * ((k : Rat) * (k : Rat)) := Rat.mul_pos hh (Rat.mul_pos hk' hk')
    have e := Rat.le_trans lb hcost
    have e' : h * ((k : Rat) * (k : Rat)) * Q.nsq t ≤ h * ((k : Rat) * (k : Rat)) * (D + (Q.nsq t - D) / 2) := by
      grind
    have := le_of_pos_mul_le hkk e'
    grind
  · exact (Rat.le_iff_lt_or_eq.mpr (Or.inr heq.symm))

end QuadSpace

/-! ### Torsion-free injectivity -/

/-- A torsion-free additive source: only the scalings by naturals are used. -/
structure TorsionFree (L : Type) where
  zero : L
  nsmul : Nat → L → L
  torsion_free : ∀ (n : Nat) (v : L), 0 < n → nsmul n v = zero → v = zero

/-- **Strict separation `‖Uv‖² > D(v)` plus the relation cost forces injectivity modulo
torsion.** `P` is compatible with multiples; `U` needs no linearity at all. If `n • P v = 0`
for some `n > 0`, then `v = 0`. -/
theorem noTorsionRelation {V L A : Type} (Q : QuadSpace V) (Lt : TorsionFree L)
    (zA : A) (nsmulA : Nat → A → A) (P : L → A)
    (hP : ∀ n v, P (Lt.nsmul n v) = nsmulA n (P v))
    (U : L → V) (D C : L → Rat)
    (gap : ∀ v, v ≠ Lt.zero → D v < Q.nsq (U v))
    (cost : ∀ v, v ≠ Lt.zero → P v = zA → ∀ K : Nat, ∃ k : Nat, K ≤ k ∧ 0 < k ∧
      ∃ h u : Rat, ∃ z : V, 0 < h ∧ 0 < u ∧
        Q.nsq z / u + h * Q.nsq (Q.add z (Q.smul (k : Rat) (U v)))
          ≤ h * ((k : Rat) * (k : Rat) * D v + C v * k) / (1 + h * u))
    (v : L) (n : Nat) (hn : 0 < n) (rel : nsmulA n (P v) = zA) : v = Lt.zero := by
  apply Lt.torsion_free n v hn
  false_or_by_contra
  rename_i hw
  have hrel : P (Lt.nsmul n v) = zA := by rw [hP]; exact rel
  have := Q.key_obstruction (U (Lt.nsmul n v)) (D (Lt.nsmul n v)) (C (Lt.nsmul n v))
    (cost _ hw hrel)
  have := gap _ hw
  grind

/-- The rational line as a quadratic space. -/
def ratLine : QuadSpace Rat where
  add := (· + ·)
  smul := (· * ·)
  ip := (· * ·)
  ip_add_left := by intros; grind
  ip_smul_left := by intros; grind
  ip_symm := by intros; grind
  ip_self_nonneg := sq_nonneg

/-- `ℤ` with its scalings is torsion-free. -/
def intTF : TorsionFree Int where
  zero := 0
  nsmul n v := (n : Int) * v
  torsion_free n v hn h := by
    rcases Int.mul_eq_zero.mp h with h' | h'
    · omega
    · exact h'

/-- **Sharpness of the strict gap.** On `L = ℤ`, `P = 0`, `Uv = v`, `D(v) = v²`, the
budget holds for every `v` with zero linear error, yet `1 ≠ 0` is a relation. -/
theorem gap_is_necessary :
    (∀ v : Int, ∀ K : Nat, ∃ k : Nat, K ≤ k ∧ 0 < k ∧ ∃ h u : Rat, ∃ z : Rat, 0 < h ∧ 0 < u ∧
      ratLine.nsq z / u + h * ratLine.nsq (ratLine.add z (ratLine.smul (k : Rat) (v : Rat)))
        ≤ h * ((k : Rat) * (k : Rat) * ((v : Rat) * (v : Rat)) + 0 * k) / (1 + h * u)) ∧
    (fun _ : Int => (0 : Int)) 1 = 0 ∧ (1 : Int) ≠ 0 := by
  refine ⟨fun v K => ⟨K + 1, by omega, by omega, 1, 1, -((K + 1 : Nat) : Rat) * v / 2,
    by decide, by decide, ?_⟩, rfl, by decide⟩
  simp only [QuadSpace.nsq, ratLine]
  grind

/-! ## Sharp spectral defect -/

/-- Plain recursive sum, so that every identity is a short induction. -/
def lsum : List Rat → Rat
  | [] => 0
  | x :: xs => x + lsum xs

/-- Sum of squared deviations from `c`. -/
def dev2 (c : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (x - c) * (x - c) + dev2 c xs

/-- The trace-retained second moment
`F(λ) = (Σλᵢ − d c)² + 2 Σ (λᵢ − c)²`, with `d` the padded length. -/
def F (c : Rat) (lam : List Rat) : Rat :=
  (lsum lam - (lam.length : Rat) * c) * (lsum lam - (lam.length : Rat) * c) + 2 * dev2 c lam

/-- Number of zero entries (missing modes) of a padded spectrum. -/
def zeroCount : List Rat → Nat
  | [] => 0
  | x :: xs => if x = 0 then zeroCount xs + 1 else zeroCount xs

/-- Nonzero entries, in order. -/
def nonzeros : List Rat → List Rat
  | [] => []
  | x :: xs => if x = 0 then nonzeros xs else x :: nonzeros xs

theorem lsum_append (a b : List Rat) : lsum (a ++ b) = lsum a + lsum b := by
  induction a with
  | nil => simp only [List.nil_append, lsum]; grind
  | cons x xs ih => simp [lsum, ih]; grind

theorem dev2_append (c : Rat) (a b : List Rat) : dev2 c (a ++ b) = dev2 c a + dev2 c b := by
  induction a with
  | nil => simp only [List.nil_append, dev2]; grind
  | cons x xs ih => simp [dev2, ih]; grind

theorem lsum_replicate (a : Rat) (n : Nat) : lsum (List.replicate n a) = (n : Rat) * a := by
  induction n with
  | zero => simp only [List.replicate, lsum]; grind
  | succ n ih => simp only [List.replicate, lsum, ih, Rat.natCast_add]; grind

theorem dev2_replicate (c a : Rat) (n : Nat) :
    dev2 c (List.replicate n a) = (n : Rat) * ((a - c) * (a - c)) := by
  induction n with
  | zero => simp only [List.replicate, dev2]; grind
  | succ n ih => simp only [List.replicate, dev2, ih, Rat.natCast_add]; grind

theorem lsum_nonzeros (lam : List Rat) : lsum (nonzeros lam) = lsum lam := by
  induction lam with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · simp [nonzeros, lsum, hx, ih]; grind
    · simp [nonzeros, lsum, hx, ih]

theorem dev2_nonzeros (c : Rat) (lam : List Rat) :
    dev2 c lam = dev2 c (nonzeros lam) + (zeroCount lam : Rat) * (c * c) := by
  induction lam with
  | nil => simp only [dev2, nonzeros, zeroCount]; grind
  | cons x xs ih =>
    by_cases hx : x = 0
    · simp only [dev2, nonzeros, zeroCount, hx, ite_true, Rat.natCast_add, ih]
      grind
    · simp only [dev2, nonzeros, zeroCount, hx, ite_false, ih]
      grind

theorem length_nonzeros (lam : List Rat) :
    (nonzeros lam).length + zeroCount lam = lam.length := by
  induction lam with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · simp [nonzeros, zeroCount, hx]; omega
    · simp [nonzeros, zeroCount, hx]; omega

theorem dev2_nonneg (c : Rat) (lam : List Rat) : 0 ≤ dev2 c lam := by
  induction lam with
  | nil => simp [dev2]
  | cons x xs ih =>
    have := sq_nonneg (x - c)
    simp only [dev2]
    grind

theorem F_nonneg (c : Rat) (lam : List Rat) : 0 ≤ F c lam := by
  have := sq_nonneg (lsum lam - (lam.length : Rat) * c)
  have := dev2_nonneg c lam
  simp only [F]
  grind

/-- `Σ(x−a)² = Σx² − 2aΣx + n a²`, phrased through `dev2`. -/
theorem dev2_shift (a c : Rat) (xs : List Rat) :
    dev2 a xs = dev2 c xs - 2 * (a - c) * (lsum xs - (xs.length : Rat) * c)
      + (xs.length : Rat) * ((a - c) * (a - c)) := by
  induction xs with
  | nil => simp only [dev2, lsum, List.length_nil]; grind
  | cons x xs ih =>
    simp only [dev2, lsum, List.length_cons, Rat.natCast_add, ih]
    grind

/-- **Cauchy–Schwarz with centre `c`:** `(Σ(xᵢ−c))² ≤ n Σ(xᵢ−c)²`. -/
theorem cauchy_dev (c : Rat) (xs : List Rat) :
    (lsum xs - (xs.length : Rat) * c) * (lsum xs - (xs.length : Rat) * c)
      ≤ (xs.length : Rat) * dev2 c xs := by
  induction xs with
  | nil => simp only [dev2, lsum, List.length_nil]; grind
  | cons x xs ih =>
    -- the new term pairs with every old one through Σ(xᵢ − x)² ≥ 0
    have key := dev2_shift x c xs
    have hn := dev2_nonneg x xs
    simp only [dev2, lsum, List.length_cons, Rat.natCast_add]
    grind

/-- Pure algebra of the defect: with `s` retained deviations of sum `S` and square sum
`Q2` (`s Q2 ≥ S²`) and `k` missing modes,
`2kc²(s+k+2) ≤ (s+2)((S−kc)² + 2(Q2 + kc²))`. -/
theorem defect_algebra (s k c S Q2 : Rat) (hs : 0 ≤ s) (hQ : 0 ≤ Q2)
    (hcs : S * S ≤ s * Q2) (hzero : s = 0 → S = 0 ∧ Q2 = 0) :
    2 * k * (c * c) * (s + k + 2)
      ≤ (s + 2) * ((S - k * c) * (S - k * c) + 2 * (Q2 + k * (c * c))) := by
  rcases (Rat.le_iff_lt_or_eq.mp hs) with hpos | h0
  · -- s · Δ = ((s+2)S − s k c)² + 2(s+2)(s Q2 − S²)
    have sq := sq_nonneg ((s + 2) * S - s * k * c)
    have pr := Rat.mul_nonneg (show 0 ≤ 2 * (s + 2) by grind) (show 0 ≤ s * Q2 - S * S by grind)
    apply le_of_pos_mul_le hpos
    grind
  · obtain ⟨hS, hQ2⟩ := hzero h0.symm
    subst hS hQ2
    rw [← h0]
    grind

/-- Missing modes placed at the end: `lam = xs ++ 0^k`. Cleared form
`2kc²(d+2) ≤ (d−k+2) F(lam)`. -/
theorem defect_padded (c : Rat) (xs : List Rat) (k : Nat) :
    2 * (k : Rat) * (c * c) * (((xs ++ List.replicate k 0).length : Rat) + 2)
      ≤ ((xs.length : Rat) + 2) * F c (xs ++ List.replicate k 0) := by
  have hrep_sum : lsum (List.replicate k 0) = 0 := by rw [lsum_replicate]; grind
  have hrep_dev : dev2 c (List.replicate k 0) = (k : Rat) * (c * c) := by
    rw [dev2_replicate]; grind
  have hcs := cauchy_dev c xs
  have hQ := dev2_nonneg c xs
  have hlen : ((xs ++ List.replicate k 0).length : Rat) = (xs.length : Rat) + k := by
    simp [Rat.natCast_add]
  have hz : (xs.length : Rat) = 0 → lsum xs - (xs.length : Rat) * c = 0 ∧ dev2 c xs = 0 := by
    intro h
    have : xs.length = 0 := by
      have := (Rat.natCast_eq_zero_iff (a := xs.length)).mp h
      exact this
    have : xs = [] := List.eq_nil_of_length_eq_zero this
    subst this
    simp only [lsum, dev2, List.length_nil]; grind
  have alg := defect_algebra (xs.length : Rat) (k : Rat) c (lsum xs - (xs.length : Rat) * c)
    (dev2 c xs) (Rat.natCast_nonneg) hQ hcs hz
  simp only [F, lsum_append, dev2_append, hrep_sum, hrep_dev, hlen]
  grind

/-- The sharp constant `B_k = 2 k c² (d+2)/(d−k+2)`. -/
def Bk (d k : Nat) (c : Rat) : Rat := 2 * (k : Rat) * (c * c) * ((d : Rat) + 2) / ((d : Rat) - k + 2)

/-- **Sharp spectral defect.** If a padded spectrum of length `d` has at least `k`
zero entries (anywhere), then `B_k ≤ F`, in cleared form and with no sign condition on the
retained entries. -/
theorem spectral_defect_cleared (c : Rat) (lam : List Rat) (k : Nat)
    (hk : k ≤ zeroCount lam) :
    2 * (k : Rat) * (c * c) * ((lam.length : Rat) + 2)
      ≤ ((lam.length : Rat) - k + 2) * F c lam := by
  -- reduce to the padded form with `z = zeroCount lam ≥ k` zeros
  have hlen := length_nonzeros lam
  have base := defect_padded c (nonzeros lam) (zeroCount lam)
  have hF : F c (nonzeros lam ++ List.replicate (zeroCount lam) 0) = F c lam := by
    have hs : lsum (nonzeros lam ++ List.replicate (zeroCount lam) 0) = lsum lam := by
      rw [lsum_append, lsum_nonzeros]
      have : lsum (List.replicate (zeroCount lam) 0) = 0 := by rw [lsum_replicate]; grind
      grind
    have hd : dev2 c (nonzeros lam ++ List.replicate (zeroCount lam) 0) = dev2 c lam := by
      rw [dev2_append, dev2_nonzeros c lam]
      have : dev2 c (List.replicate (zeroCount lam) 0) = (zeroCount lam : Rat) * (c * c) := by
        rw [dev2_replicate]; grind
      grind
    have hl : (nonzeros lam ++ List.replicate (zeroCount lam) 0).length = lam.length := by
      simp; omega
    simp only [F, hs, hd, hl]
  rw [hF] at base
  have hl1 : ((nonzeros lam ++ List.replicate (zeroCount lam) 0).length : Rat) = lam.length := by
    congr 1; simp; omega
  rw [hl1] at base
  have hl2 : ((nonzeros lam).length : Rat) = (lam.length : Rat) - zeroCount lam := by
    have : ((nonzeros lam).length : Rat) + zeroCount lam = lam.length := by
      rw [← Rat.natCast_add, hlen]
    grind
  rw [hl2] at base
  -- monotonicity in the number of missing modes
  have hkz : (k : Rat) ≤ zeroCount lam := Rat.natCast_le_natCast.mpr hk
  have hFn := F_nonneg c lam
  have p1 := Rat.mul_nonneg (show 0 ≤ (zeroCount lam : Rat) - k by grind) hFn
  have p2 := Rat.mul_nonneg (show 0 ≤ (zeroCount lam : Rat) - k by grind)
    (Rat.mul_nonneg (sq_nonneg c) (show 0 ≤ (lam.length : Rat) + 2 by
      have := (Rat.natCast_nonneg (a := lam.length)); grind))
  grind

theorem spectral_defect (c : Rat) (lam : List Rat) (k : Nat) (hk : k ≤ zeroCount lam) :
    Bk lam.length k c ≤ F c lam := by
  have hkd : k ≤ lam.length := by have := length_nonzeros lam; omega
  have hpos : 0 < (lam.length : Rat) - k + 2 := by
    have := Rat.natCast_le_natCast.mpr hkd; grind
  apply div_le_of_le_mul hpos
  have := spectral_defect_cleared c lam k hk
  grind

/-- **Tightness.** Retaining `s` equal eigenvalues `c + kc/(s+2)` and `k` zeros attains
`(s+2) F = 2kc²(d+2)` exactly, so `B_k` cannot be improved. -/
theorem spectral_defect_tight (c : Rat) (s k : Nat) :
    ((s : Rat) + 2) * F c (List.replicate s (c + (k : Rat) * c / ((s : Rat) + 2)) ++ List.replicate k 0)
      = 2 * (k : Rat) * (c * c) * ((s : Rat) + k + 2) := by
  have hs2 : (s : Rat) + 2 ≠ 0 := by
    have := (Rat.natCast_nonneg (a := s)); grind
  simp only [F, lsum_append, dev2_append, lsum_replicate, dev2_replicate, List.length_append, List.length_replicate,
    Rat.natCast_add]
  grind

/-- Worked instance: `d = 4`, `k = 1`, `c = 1/4` gives `B = 3/20`, attained by
`(3/10, 3/10, 3/10, 0)`. -/
theorem d4_missing_one :
    Bk 4 1 (1/4) = 3/20 ∧ F (1/4) [3/10, 3/10, 3/10, 0] = 3/20 ∧
      zeroCount [3/10, 3/10, 3/10, (0 : Rat)] = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Bk]; grind
  · simp only [F, lsum, dev2, List.length_cons, List.length_nil]; grind
  · simp [zeroCount]; grind

/-! ### Full-rank detection by the second moment -/

/-- Each missing mode costs `c²` in the unweighted second moment. -/
theorem missing_cost (c : Rat) (lam : List Rat) :
    (zeroCount lam : Rat) * (c * c) ≤ dev2 c lam := by
  rw [dev2_nonzeros c lam]
  have := dev2_nonneg c (nonzeros lam)
  grind

/-- **Detection criterion.** `Σ(λᵢ − c)² < c²` forces full rank (no zero entry). -/
theorem full_rank_of_second_moment (c : Rat) (lam : List Rat) (h : dev2 c lam < c * c) :
    zeroCount lam = 0 := by
  false_or_by_contra
  rename_i hz
  have h1 : (1 : Rat) ≤ zeroCount lam := by
    have : 1 ≤ zeroCount lam := by omega
    exact Rat.natCast_le_natCast.mpr this
  have := missing_cost c lam
  have := Rat.mul_le_mul_of_nonneg_right h1 (sq_nonneg c)
  grind

/-- The unweighted threshold `c²` is attained by `diag(c,…,c,0)`. -/
theorem second_moment_tight (c : Rat) (n : Nat) :
    dev2 c (List.replicate n c ++ [0]) = c * c ∧ zeroCount (List.replicate n c ++ [0]) = 1 ∨ c = 0 := by
  by_cases hc : c = 0
  · exact Or.inr hc
  · left
    constructor
    · rw [dev2_append]
      have : dev2 c (List.replicate n c) = 0 := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [List.replicate, dev2, ih]; grind
      simp only [this, dev2]; grind
    · induction n with
      | zero => simp [zeroCount]
      | succ n ih => simp [List.replicate, zeroCount, hc] at ih ⊢; exact ih

/-- **Trace-retained detection.** `F < B₁` forces full rank. -/
theorem full_rank_of_F (c : Rat) (lam : List Rat) (h : F c lam < Bk lam.length 1 c) :
    zeroCount lam = 0 := by
  false_or_by_contra
  rename_i hz
  have := spectral_defect c lam 1 (by omega)
  grind

/-- **Finite Markov step over samples.** For spectra `S₁,…,S_N`, the number of samples with at
least `k` missing modes, times `B_k`, is at most `Σ F(Sⱼ)` when all have the same length `d`. -/
def badCount (k : Nat) : List (List Rat) → Nat
  | [] => 0
  | s :: ss => if k ≤ zeroCount s then badCount k ss + 1 else badCount k ss

def Fsum (c : Rat) : List (List Rat) → Rat
  | [] => 0
  | s :: ss => F c s + Fsum c ss

theorem markov_count (c : Rat) (d k : Nat) (samples : List (List Rat))
    (hlen : ∀ s ∈ samples, s.length = d) :
    (badCount k samples : Rat) * Bk d k c ≤ Fsum c samples := by
  induction samples with
  | nil => simp [badCount, Fsum]
  | cons s ss ih =>
    have ih' := ih (fun t ht => hlen t (List.mem_cons_of_mem s ht))
    have hs := hlen s (List.mem_cons_self)
    have hF := F_nonneg c s
    by_cases hk : k ≤ zeroCount s
    · have := spectral_defect c s k hk
      rw [hs] at this
      simp only [badCount, hk, ite_true, Fsum, Rat.natCast_add]
      grind
    · simp only [badCount, hk, ite_false, Fsum]
      grind

/-- If the average of `F` is below `B₁`, some sample has full rank. -/
theorem exists_full_rank (c : Rat) (d : Nat) (samples : List (List Rat))
    (hlen : ∀ s ∈ samples, s.length = d)
    (hmean : Fsum c samples < (samples.length : Rat) * Bk d 1 c) :
    ∃ s ∈ samples, zeroCount s = 0 := by
  false_or_by_contra
  rename_i hno
  have hall : badCount 1 samples = samples.length := by
    clear hmean hlen
    induction samples with
    | nil => rfl
    | cons s ss ih =>
      have h1 : 1 ≤ zeroCount s := by
        have : ¬ zeroCount s = 0 := fun h => hno ⟨s, List.mem_cons_self, h⟩
        omega
      have ih' := ih (fun ⟨t, ht, h⟩ => hno ⟨t, List.mem_cons_of_mem s ht, h⟩)
      simp [badCount, h1, ih']
  have := markov_count c d 1 samples hlen
  rw [hall] at this
  grind

/-! ## The flag double-count sandwich -/

/-- Finite sum `Σ_{i<n} f i`. -/
def rsum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => rsum f n + f n

theorem rsum_add (f g : Nat → Rat) (n : Nat) :
    rsum (fun i => f i + g i) n = rsum f n + rsum g n := by
  induction n with
  | zero => simp only [rsum]; grind
  | succ n ih => simp only [rsum, ih]; grind

/-- Double counting: row totals equal column totals. -/
theorem double_count (f : Nat → Nat → Rat) (a b : Nat) :
    rsum (fun i => rsum (fun j => f i j) b) a = rsum (fun j => rsum (fun i => f i j) a) b := by
  induction a with
  | zero =>
    simp only [rsum]
    induction b with
    | zero => rfl
    | succ b ih => simp only [rsum, ← ih]; grind
  | succ a ih =>
    simp only [rsum, ih]
    rw [← rsum_add (fun j => rsum (fun i => f i j) a) (fun j => f a j) b]

/-- **Sandwich.** `2m ≤ W ≤ m + 𝒬` gives `m ≤ 𝒬`. -/
theorem sandwich (m W Qs : Rat) (row : 2 * m ≤ W) (col : W ≤ m + Qs) : m ≤ Qs := by grind

/-- The sandwich with `W` counted by rows on one side and by columns on the other. -/
theorem sandwich_double_count (f : Nat → Nat → Rat) (a b : Nat) (m Qs : Rat)
    (row : 2 * m ≤ rsum (fun i => rsum (fun j => f i j) b) a)
    (col : rsum (fun j => rsum (fun i => f i j) a) b ≤ m + Qs) : m ≤ Qs := by
  rw [double_count] at row
  exact sandwich m _ Qs row col

/-- The sandwich is tight: `W = 2m`, `𝒬 = m`. -/
theorem sandwich_tight (m : Rat) : 2 * m ≤ 2 * m ∧ 2 * m ≤ m + m := by
  constructor <;> grind

end SpectralDefectKey
