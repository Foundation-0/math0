import AbelianWalsh.Vec

/-
Cyclic groups of order a power of two: the rows `{0, 1}` of `C_4` give `U_{2,4}`, every transversal of
the order-two subgroup is excluded, and the lifting description of the excluded sets.
-/

namespace AbelianWalsh

/-! ## Part a: the rows `{0, 1}` of `C_4` -/

/-- Gaussian integers `a + b i`. -/
abbrev GI := Int × Int

/-- Product. -/
def gmul (z w : GI) : GI := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
/-- Difference. -/
def gsub (z w : GI) : GI := (z.1 - w.1, z.2 - w.2)
/-- Squared modulus. -/
def gnorm (z : GI) : Int := z.1 * z.1 + z.2 * z.2
/-- `i^x`. -/
def ipow : Nat → GI
  | 0 => (1, 0)
  | x + 1 => gmul (0, 1) (ipow x)

/-- The column of label `x` in the rows `0` and `1` of the character table of `C_4`. -/
def col (x : Fin 4) : GI × GI := (ipow 0, ipow x.val)

/-- The `2 x 2` determinant of two columns. -/
def det2 (p q : GI × GI) : GI := gsub (gmul p.1 q.2) (gmul p.2 q.1)

/-- The four columns are `(1, 1)`, `(1, i)`, `(1, -1)`, `(1, -i)`. -/
theorem col_values : col 0 = ((1, 0), (1, 0)) ∧ col 1 = ((1, 0), (0, 1)) ∧
    col 2 = ((1, 0), (-1, 0)) ∧ col 3 = ((1, 0), (0, -1)) := by decide

/-- The columns are pairwise independent, so over `Q(i)` they represent `U_{2,4}`. -/
theorem col_independent : ∀ x y : Fin 4, x ≠ y → det2 (col x) (col y) ≠ (0, 0) := by decide

/-- Two of the determinants have squared moduli `2` and `4`, so their moduli differ. -/
theorem det_norms : gnorm (det2 (col 0) (col 1)) = 2 ∧ gnorm (det2 (col 0) (col 2)) = 4 := by decide

/-- **No binary representation of `U_{2,4}`**, in any dimension: if `c` and `d` lie in the span of two
columns `a` and `b`, the four columns cannot all be nonzero and pairwise distinct. -/
theorem no_binary_U24 {n : Nat} (a b c d : V n) (c0 : c ≠ 0) (d0 : d ≠ 0) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (sc : c = 0 ∨ c = a ∨ c = b ∨ c = a + b)
    (sd : d = 0 ∨ d = a ∨ d = b ∨ d = a + b) : False := by
  have c' : c = a + b := by
    rcases sc with h | h | h | h
    · exact absurd h c0
    · exact absurd h.symm ac
    · exact absurd h.symm bc
    · exact h
  have d' : d = a + b := by
    rcases sd with h | h | h | h
    · exact absurd h d0
    · exact absurd h.symm ad
    · exact absurd h.symm bd
    · exact h
  exact cd (c'.trans d'.symm)

/-- Four nonzero pairwise distinct vectors do not fit in `F_2^2`. -/
theorem no_four_in_plane (a b c d : V 2) (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : False := by
  have span : ∀ a b x : V 2, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b → x = 0 ∨ x = a ∨ x = b ∨ x = a + b := by decide
  exact no_binary_U24 a b c d c0 d0 ac ad bc bd cd (span a b c ⟨a0, b0, ab⟩)
    (span a b d ⟨a0, b0, ab⟩)

/-! ## Part b: the parity-recursive family -/

/-- `T` is empty or full on the residues modulo `2^j`. -/
def isConst (j : Nat) (T : Nat → Bool) : Bool :=
  (List.range (2 ^ j)).all T || (List.range (2 ^ j)).all (fun y => !T y)

/-- The family on residues modulo `2^j`: one parity class is empty or full, and the other class, read
modulo `2^(j-1)`, is in the family. -/
def fam : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | j + 1, S =>
    (isConst j (fun y => S (2 * y)) && fam j (fun y => S (2 * y + 1))) ||
    (isConst j (fun y => S (2 * y + 1)) && fam j (fun y => S (2 * y)))

/-- Complement. -/
def cmp (S : Nat → Bool) : Nat → Bool := fun x => !S x

/-- Projection of a set of residues modulo `2^j` by the subgroup `{0, 2^(j-1)}`. -/
def cproj (j : Nat) (S : Nat → Bool) : Nat → Bool := fun y => S y || S (y + 2 ^ (j - 1))

/-- The points over which both lifts lie in `S`. -/
def cboth (j : Nat) (S : Nat → Bool) : Nat → Bool := fun y => S y && S (y + 2 ^ (j - 1))

/-- Not in the family, although both projections (of the set and of its complement) are. -/
def Excluded (j : Nat) (S : Nat → Bool) : Prop :=
  fam j S = false ∧ fam (j - 1) (cproj j S) = true ∧ fam (j - 1) (cproj j (cmp S)) = true

/-- Exactly one of `x` and `x + 2^(j-1)` for every `x` below `2^(j-1)`. -/
def Transversal (j : Nat) (S : Nat → Bool) : Prop := ∀ x, x < 2 ^ (j - 1) → S (x + 2 ^ (j - 1)) = !S x

theorem isConst_iff (j : Nat) (T : Nat → Bool) :
    isConst j T = true ↔ (∀ y, y < 2 ^ j → T y = true) ∨ ∀ y, y < 2 ^ j → T y = false := by
  simp only [isConst, Bool.or_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']

theorem isConst_congr {j : Nat} {S T : Nat → Bool} (h : ∀ y, y < 2 ^ j → S y = T y) :
    isConst j S = isConst j T := by
  refine Bool.eq_iff_iff.2 ?_
  rw [isConst_iff, isConst_iff]
  constructor
  · rintro (k | k)
    · exact .inl (fun y hy => by rw [← h y hy]; exact k y hy)
    · exact .inr (fun y hy => by rw [← h y hy]; exact k y hy)
  · rintro (k | k)
    · exact .inl (fun y hy => by rw [h y hy]; exact k y hy)
    · exact .inr (fun y hy => by rw [h y hy]; exact k y hy)

/-- Membership depends only on the residues below `2^j`. -/
theorem fam_congr : ∀ (j : Nat) {S T : Nat → Bool}, (∀ x, x < 2 ^ j → S x = T x) → fam j S = fam j T
  | 0, _, _, _ => rfl
  | j + 1, S, T, h => by
    have p : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
    have ev : ∀ y, y < 2 ^ j → S (2 * y) = T (2 * y) := fun y hy => h _ (by omega)
    have od : ∀ y, y < 2 ^ j → S (2 * y + 1) = T (2 * y + 1) := fun y hy => h _ (by omega)
    unfold fam
    rw [isConst_congr ev, isConst_congr od, fam_congr j ev, fam_congr j od]

theorem isConst_cmp (j : Nat) (T : Nat → Bool) : isConst j (cmp T) = isConst j T := by
  have e : (fun y => !cmp T y) = T := funext fun y => Bool.not_not _
  unfold isConst
  rw [e, Bool.or_comm]
  rfl

/-- The family is closed under complement. -/
theorem fam_cmp : ∀ (j : Nat) (S : Nat → Bool), fam j (cmp S) = fam j S
  | 0, _ => rfl
  | j + 1, S => by
    unfold fam
    rw [show (fun y => cmp S (2 * y)) = cmp (fun y => S (2 * y)) from rfl,
      show (fun y => cmp S (2 * y + 1)) = cmp (fun y => S (2 * y + 1)) from rfl,
      isConst_cmp, isConst_cmp, fam_cmp, fam_cmp]

theorem fam_full (j : Nat) : fam j (fun _ => true) = true := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have c : isConst j (fun _ => true) = true := (isConst_iff _ _).2 (.inl fun _ _ => rfl)
    unfold fam
    rw [c, ih]; rfl

/-- **Every transversal of `{0, n/2}` is excluded**, for `n = 2^j` with `j ≥ 2`. -/
theorem transversal_excluded (j : Nat) (hj : 2 ≤ j) (S : Nat → Bool) (t : Transversal j S) :
    Excluded j S := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  have e : m + 2 - 1 = m + 1 := rfl
  unfold Transversal at t
  rw [e] at t
  have p : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
  have q : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have notConst : ∀ (T : Nat → Bool), T (2 ^ m) = !T 0 → isConst (m + 1) T = false := by
    intro T h
    cases c : isConst (m + 1) T
    · rfl
    · rcases (isConst_iff _ _).1 c with k | k <;>
      · rw [k _ (by omega), k 0 (by omega)] at h
        exact Bool.noConfusion h
  have ev : isConst (m + 1) (fun y => S (2 * y)) = false := by
    refine notConst _ ?_
    have h := t 0 (by omega)
    rw [Nat.zero_add, p, Nat.mul_comm] at h
    exact h
  have od : isConst (m + 1) (fun y => S (2 * y + 1)) = false := by
    refine notConst _ ?_
    have h := t 1 (by omega)
    rw [Nat.add_comm, p, Nat.mul_comm] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · show fam (m + 1 + 1) S = false
    unfold fam
    rw [ev, od]; rfl
  · rw [e]
    refine (fam_congr _ (fun y hy => ?_)).trans (fam_full _)
    show (S y || S (y + 2 ^ (m + 1))) = true
    rw [t y hy]; cases S y <;> rfl
  · rw [e]
    refine (fam_congr _ (fun y hy => ?_)).trans (fam_full _)
    show (!S y || !S (y + 2 ^ (m + 1))) = true
    rw [t y hy]; cases S y <;> rfl

/-! ## The lifting law -/

/-- The set modulo `2^(m+1)` with both lifts over `B`, none outside `P`, and over a point of `P` outside
`B` the upper lift if `c` holds and the lower one otherwise. -/
def lift (m : Nat) (B P c : Nat → Bool) : Nat → Bool := fun x =>
  if x < 2 ^ m then B x || (P x && !c x) else B (x - 2 ^ m) || (P (x - 2 ^ m) && c (x - 2 ^ m))

theorem lift_low {m : Nat} (B P c : Nat → Bool) {y : Nat} (hy : y < 2 ^ m) :
    lift m B P c y = (B y || (P y && !c y)) := ite_eq_left hy

theorem lift_high (m : Nat) (B P c : Nat → Bool) (y : Nat) :
    lift m B P c (y + 2 ^ m) = (B y || (P y && c y)) := by
  unfold lift
  rw [ite_eq_right (by omega), Nat.add_sub_cancel]

/-- Every set is the lift of its nested pair of projections. -/
theorem lift_decomp (m : Nat) (S : Nat → Bool) :
    (∀ y, cboth (m + 1) S y = true → cproj (m + 1) S y = true) ∧
    ∀ x, x < 2 ^ (m + 1) →
      S x = lift m (cboth (m + 1) S) (cproj (m + 1) S) (fun y => S (y + 2 ^ m)) x := by
  have e : m + 1 - 1 = m := rfl
  refine ⟨fun y h => ?_, fun x hx => ?_⟩
  · unfold cboth at h
    unfold cproj
    rw [Bool.and_eq_true] at h
    rw [h.1]; rfl
  · have p : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    by_cases h : x < 2 ^ m
    · rw [lift_low _ _ _ h]
      unfold cboth cproj
      rw [e]
      cases S x <;> cases S (x + 2 ^ m) <;> rfl
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 2 ^ m := ⟨x - 2 ^ m, by omega⟩
      rw [lift_high]
      unfold cboth cproj
      rw [e]
      cases S y <;> cases S (y + 2 ^ m) <;> rfl

/-- A lift of a nested pair `B ⊆ P` has projection `P` and doubly covered set `B`. -/
theorem proj_lift (m : Nat) (B P c : Nat → Bool) (nest : ∀ y, y < 2 ^ m → B y = true → P y = true)
    (y : Nat) (hy : y < 2 ^ m) :
    cproj (m + 1) (lift m B P c) y = P y ∧ cboth (m + 1) (lift m B P c) y = B y := by
  have e : m + 1 - 1 = m := rfl
  unfold cproj cboth
  rw [e, lift_low _ _ _ hy, lift_high]
  have h := nest y hy
  revert h
  cases B y <;> cases P y <;> cases c y <;> decide

/-- The choice of lift is determined over `P` outside `B`. -/
theorem lift_choice_unique (m : Nat) (B P c c' : Nat → Bool)
    (h : ∀ x, x < 2 ^ (m + 1) → lift m B P c x = lift m B P c' x) (y : Nat) (hy : y < 2 ^ m)
    (hP : P y = true) (hB : B y = false) : c y = c' y := by
  have p : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
  have k := h (y + 2 ^ m) (by omega)
  rw [lift_high, lift_high, hP, hB] at k
  exact k

/-- `S` is excluded iff it is not in the family and its projection and doubly covered set are. -/
theorem excluded_iff (m : Nat) (S : Nat → Bool) : Excluded (m + 1) S ↔
    fam (m + 1) S = false ∧ fam m (cproj (m + 1) S) = true ∧ fam m (cboth (m + 1) S) = true := by
  have e : m + 1 - 1 = m := rfl
  have c : fam m (cproj (m + 1) (cmp S)) = fam m (cboth (m + 1) S) := by
    rw [← fam_cmp m (cboth (m + 1) S)]
    refine congrArg (fam m) (funext fun y => ?_)
    show (!S y || !S (y + 2 ^ (m + 1 - 1))) = !(S y && S (y + 2 ^ (m + 1 - 1)))
    rw [Bool.not_and]
  unfold Excluded
  rw [e, c]

/-- **Lifting law.** For a nested pair `B ⊆ P` modulo `2^m` and any choice of lifts, the lifted set is
excluded iff it is not in the family and `P` and `B` are. With `lift_decomp` this describes all excluded
sets modulo `2^(m+1)`. -/
theorem excluded_lift (m : Nat) (B P c : Nat → Bool)
    (nest : ∀ y, y < 2 ^ m → B y = true → P y = true) :
    Excluded (m + 1) (lift m B P c) ↔
      fam (m + 1) (lift m B P c) = false ∧ fam m P = true ∧ fam m B = true := by
  rw [excluded_iff, fam_congr m (fun y hy => (proj_lift m B P c nest y hy).1),
    fam_congr m (fun y hy => (proj_lift m B P c nest y hy).2)]

/-! ## Checks against direct enumeration -/

instance (j : Nat) (S : Nat → Bool) : Decidable (Excluded j S) := by unfold Excluded; infer_instance

/-- Sizes of the family and of the excluded list modulo `4` and `8`, over all subsets as bit masks. -/
theorem counts :
    (List.range 16).countP (fun s => fam 2 s.testBit) = 12 ∧
    (List.range 16).countP (fun s => decide (Excluded 2 s.testBit)) = 4 ∧
    (List.range 256).countP (fun s => fam 3 s.testBit) = 44 ∧
    (List.range 256).countP (fun s => decide (Excluded 3 s.testBit)) = 144 := by decide +kernel

end AbelianWalsh
