import HodgeParseval.Parseval

/-!
# Clockwise and counterclockwise

The clockwise cycle on `n` sites sends `i` to `i + 1` and the counterclockwise cycle sends
`i` to `i - 1`. A symmetric rule that ignores the names of the sites gives both cycles the
same matrix. A skew rule separates them. Index arithmetic is modulo `n`.
-/

namespace HodgeParseval

variable {n : Nat} [NeZero n]

/-- A site together with the site it points to. -/
abbrev Arrow (n : Nat) := Fin n × Fin n

def clockwise (i : Fin n) : Arrow n := (i, i + 1)
def counterclockwise (i : Fin n) : Arrow n := (i, i - 1)

/-- The reflection of the cycle that exchanges `0` and `s`. -/
def reflect (s i : Fin n) : Fin n := s - i

def reflectArrow (s : Fin n) (z : Arrow n) : Arrow n := (reflect s z.1, reflect s z.2)

/-- The matrix of a pair rule on a list of arrows. -/
def pairMatrix (B : Arrow n → Arrow n → Rat) (z : Fin n → Arrow n) : Mat n :=
  fun i j => B (z i) (z j)

/-- Divide each row by its sum. -/
def normalizeRows (A : Mat n) : Mat n := fun i j => A i j / rowSum A i

/-- **Blindness.** A symmetric rule that is unchanged by reflections gives the two
orientations the same matrix. -/
theorem symmetric_rule_blind (B : Arrow n → Arrow n → Rat) (hs : ∀ z w, B z w = B w z)
    (hr : ∀ s z w, B (reflectArrow s z) (reflectArrow s w) = B z w) :
    pairMatrix B clockwise = pairMatrix B counterclockwise := by
  funext i j
  have h1 : reflectArrow (i + j) (clockwise i) = counterclockwise j := by
    unfold reflectArrow reflect clockwise counterclockwise
    refine Prod.ext ?_ ?_ <;> simp only <;> grind
  have h2 : reflectArrow (i + j) (clockwise j) = counterclockwise i := by
    unfold reflectArrow reflect clockwise counterclockwise
    refine Prod.ext ?_ ?_ <;> simp only <;> grind
  show B (clockwise i) (clockwise j) = B (counterclockwise i) (counterclockwise j)
  rw [← hr (i + j), h1, h2, hs]

/-- The same after dividing rows by their sums. -/
theorem symmetric_rule_blind_normalized (B : Arrow n → Arrow n → Rat)
    (hs : ∀ z w, B z w = B w z)
    (hr : ∀ s z w, B (reflectArrow s z) (reflectArrow s w) = B z w) :
    normalizeRows (pairMatrix B clockwise) = normalizeRows (pairMatrix B counterclockwise) := by
  rw [symmetric_rule_blind B hs hr]

/-- Rules that depend only on the pattern of coincidences among the four sites, with the
two arrows treated alike. Any rule built from inner products of orthonormal site vectors
has this form. -/
theorem coincidence_rule_blind (f : Bool → Bool → Bool → Bool → Rat)
    (hf : ∀ a b c e, f a b c e = f a b e c) :
    pairMatrix (n := n) (fun z w => f (z.1 == w.1) (z.2 == w.2) (z.1 == w.2) (z.2 == w.1))
        clockwise =
      pairMatrix (fun z w => f (z.1 == w.1) (z.2 == w.2) (z.1 == w.2) (z.2 == w.1))
        counterclockwise := by
  have inj : ∀ s a b : Fin n, (reflect s a == reflect s b) = (a == b) := fun s a b => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; unfold reflect
    constructor
    · intro h; grind
    · intro h; rw [h]
  have sw : ∀ a b : Fin n, (a == b) = (b == a) := fun a b => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
  refine symmetric_rule_blind _ (fun z w => ?_) (fun s z w => ?_)
  · rw [sw w.1 z.1, sw w.2 z.2, sw w.1 z.2, sw w.2 z.1, hf]
  · unfold reflectArrow; simp only [inj]

omit [NeZero n] in
/-- **Polygon form.** Points `p i` with a symmetry of the plane that sends `p i` to `p (-i)`.
Any kernel unchanged by that symmetry gives the two traversals the same matrix. Distances
and inner products on a regular polygon are kernels of this kind. -/
theorem polygon_blind {X : Type} (p : Fin n → X) (mirror : X → X)
    (hp : ∀ i, mirror (p i) = p (-i)) (B : X → X → Rat)
    (hB : ∀ x y, B (mirror x) (mirror y) = B x y) :
    normalizeRows (fun i j => B (p i) (p j)) = normalizeRows fun i j => B (p (-i)) (p (-j)) := by
  have : (fun i j => B (p i) (p j)) = fun i j => B (p (-i)) (p (-j)) := by
    funext i j; rw [← hp, ← hp, hB]
  rw [this]

theorem shift_all {B : Mat n} (h : ∀ i j, B (i + 1) (j + 1) = B i j) (i j : Fin n) :
    ∀ k : Nat, B (i + Fin.ofNat n k) (j + Fin.ofNat n k) = B i j
  | 0 => by
      have e : Fin.ofNat n 0 = 0 := rfl
      have e1 : i + Fin.ofNat n 0 = i := by rw [e]; grind
      have e2 : j + Fin.ofNat n 0 = j := by rw [e]; grind
      rw [e1, e2]
  | k + 1 => by
      have e : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
        have h1 : ((1 : Fin n) : Nat) = 1 % n := rfl
        apply Fin.ext; rw [Fin.val_add, h1]; simp [Fin.ofNat]
      have e1 : i + Fin.ofNat n (k + 1) = (i + Fin.ofNat n k) + 1 := by rw [e]; grind
      have e2 : j + Fin.ofNat n (k + 1) = (j + Fin.ofNat n k) + 1 := by rw [e]; grind
      rw [e1, e2, h, shift_all h i j k]

/-- For a kernel unchanged by rotating the cycle, symmetry and reflection invariance are
the same condition. -/
theorem symmetric_iff_reflection {B : Mat n} (h : ∀ i j, B (i + 1) (j + 1) = B i j) :
    IsSymm B ↔ ∀ i j, B (-i) (-j) = B i j := by
  have key : ∀ i j, B (-i) (-j) = B j i := fun i j => by
    have e := shift_all h (-i) (-j) (i + j).val
    have e0 : Fin.ofNat n (i + j).val = i + j := by
      apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (i + j).isLt]
    have e1 : -i + (i + j) = j := by grind
    have e2 : -j + (i + j) = i := by grind
    rw [e0, e1, e2] at e; exact e.symm
  constructor
  · intro hs i j; rw [key, hs]
  · intro hr i j; rw [← key j i, hr]

/-! ## A skew rule tells them apart -/

/-- One for a step along the arrow, minus one for a step against it. -/
def skewRule (z w : Arrow n) : Rat :=
  (if z.2 = w.1 then 1 else 0) - (if w.2 = z.1 then 1 else 0)

omit [NeZero n] in
theorem skewRule_skew (z w : Arrow n) : skewRule z w = -skewRule w z := by
  unfold skewRule; grind

/-- The skew rule ignores the names of the sites as well, so only symmetry is missing. -/
theorem skewRule_reflect (s : Fin n) (z w : Arrow n) :
    skewRule (reflectArrow s z) (reflectArrow s w) = skewRule z w := by
  have inj : ∀ a b : Fin n, reflect s a = reflect s b ↔ a = b := fun a b => by
    unfold reflect; constructor
    · intro h; grind
    · intro h; rw [h]
  unfold skewRule reflectArrow; simp only [inj]

/-- The total along the clockwise cycle. -/
def circulation (A : Mat n) : Rat := sum fun i => A i (i + 1)

theorem two_step_ne (h : 3 ≤ n) (i : Fin n) : i + 1 + 1 ≠ i := by
  intro e
  have e2 : (1 : Fin n) + 1 = 0 := by grind
  have e3 := congrArg Fin.val e2
  rw [Fin.val_add] at e3
  have h1 : ((1 : Fin n) : Nat) = 1 := by
    show 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  have h0 : ((0 : Fin n) : Nat) = 0 := rfl
  rw [h1, h0, Nat.mod_eq_of_lt (by omega)] at e3
  omega

/-- **Separation for every `n ≥ 3`.** The circulation is `n` for one orientation and `-n`
for the other. -/
theorem skewRule_separates (h : 3 ≤ n) :
    circulation (pairMatrix skewRule (clockwise (n := n))) = n ∧
    circulation (pairMatrix skewRule (counterclockwise (n := n))) = -n := by
  have h1 : ∀ i : Fin n, pairMatrix skewRule clockwise i (i + 1) = 1 := fun i => by
    have := two_step_ne h i
    unfold pairMatrix skewRule clockwise; simp only [ite_true, this, ite_false]; grind
  have h2 : ∀ i : Fin n, pairMatrix skewRule counterclockwise i (i + 1) = -1 := fun i => by
    have h3 : i - 1 ≠ i + 1 := fun e => two_step_ne h (i - 1) (by grind)
    have h4 : i + 1 - 1 = i := by grind
    unfold pairMatrix skewRule counterclockwise
    simp only [h3, h4, ite_true, ite_false]; grind
  unfold circulation
  rw [sum_congr h1, sum_congr h2, sum_const, sum_const]
  constructor <;> grind

theorem skewRule_distinguishes (h : 3 ≤ n) :
    pairMatrix skewRule (clockwise (n := n)) ≠ pairMatrix skewRule counterclockwise := by
  intro e
  obtain ⟨h1, h2⟩ := skewRule_separates h
  rw [e, h2] at h1
  have : (0 : Rat) < n := natCast_pos (by omega)
  grind

/-- Reversing the orientation flips the sign of the skew matrix and nothing else. -/
theorem skewRule_reversed (i j : Fin n) :
    pairMatrix skewRule counterclockwise i j = -pairMatrix skewRule clockwise i j := by
  have h1 : (i - 1 = j) ↔ (j + 1 = i) := by constructor <;> intro h <;> grind
  have h2 : (j - 1 = i) ↔ (i + 1 = j) := by constructor <;> intro h <;> grind
  unfold pairMatrix skewRule clockwise counterclockwise
  simp only [h1, h2]; grind

/-- The squared curl energy cannot see orientation. The sign carries the information. -/
theorem energy_blind : tripleEnergy (cycleSum (pairMatrix skewRule (clockwise (n := n)))) =
    tripleEnergy (cycleSum (pairMatrix skewRule (counterclockwise (n := n)))) := by
  unfold tripleEnergy
  exact sum_congr fun i => sum_congr fun j => sum_congr fun k => by
    unfold cycleSum; rw [skewRule_reversed i j, skewRule_reversed j k, skewRule_reversed k i]
    grind

/-- Three sites: the triangle sum is `3` against `-3`. -/
theorem three_sites_separated :
    cycleSum (pairMatrix skewRule (clockwise (n := 3))) 0 1 2 = 3 ∧
    cycleSum (pairMatrix skewRule (counterclockwise (n := 3))) 0 1 2 = -3 := by
  decide +kernel

/-- Four sites: the triangle sum is `2` against `-2`, and the circulation is `4` against `-4`. -/
theorem four_sites_separated :
    cycleSum (pairMatrix skewRule (clockwise (n := 4))) 0 1 2 = 2 ∧
    cycleSum (pairMatrix skewRule (counterclockwise (n := 4))) 0 1 2 = -2 ∧
    circulation (pairMatrix skewRule (clockwise (n := 4))) = 4 ∧
    circulation (pairMatrix skewRule (counterclockwise (n := 4))) = -4 := by
  decide +kernel

/-- **Symmetry alone is not enough.** A symmetric rule that uses the names of the sites can
separate the two orientations. -/
theorem symmetry_alone_is_not_enough :
    ∃ B : Arrow 3 → Arrow 3 → Rat, (∀ z w, B z w = B w z) ∧
      pairMatrix B clockwise ≠ pairMatrix B counterclockwise := by
  refine ⟨fun z w => (if z = (0, 1) then 1 else 0) * (if w = (0, 1) then 1 else 0),
    fun z w => by grind, fun h => ?_⟩
  have := congrFun (congrFun h 0) 0
  revert this; decide +kernel

end HodgeParseval
