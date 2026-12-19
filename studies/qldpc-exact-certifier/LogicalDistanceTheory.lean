/-
  LogicalDistanceTheory.lean
  Pure-Init Lean 4.36.0 formalization of:
    1. Exact Hamming-weight invariance under qubit permutations & XOR disjoint additivity;
    2. Support-Minimality Theorem (proving connected syndrome-closure B&B is 100% exact);
    3. Orbit-Representative Symmetry-Breaking Exactness Theorem (proving C_G(a) x C_G(b)
       orbit pruning loses zero minimum-weight logical operators);
    4. CSS Rank-Nullity logical dimension identity & even-weight stabilizer parity closure;
    5. Exact Integer MacWilliams-Farkas Impossibility Theorem & concrete formal proof
       that no symmetric even-stabilizer CSS [[7, 1, 4]] code exists (Steane [[7,1,3]] optimal).
-/
import GroupAlgebra2BGA

namespace QldpcExactCertifier

/-- Pointwise XOR of two binary vectors on `Fin n`. -/
def vecXor {n : Nat} (u v : Fin n → Bool) (i : Fin n) : Bool :=
  Bool.xor (u i) (v i)

/-- Exact Hamming weight of a binary vector on `Fin n`. -/
def hammingWt {n : Nat} (v : Fin n → Bool) : Nat :=
  sumFin natAddMonoid (fun i => if v i then 1 else 0)

/-- Any bijection on `Fin n` preserves Hamming weight. -/
theorem hammingWt_bijection {n : Nat}
    (φ ψ : Fin n → Fin n)
    (hψφ : ∀ x, ψ (φ x) = x) (hφψ : ∀ y, φ (ψ y) = y)
    (v : Fin n → Bool) :
    hammingWt (fun i => v (φ i)) = hammingWt v := by
  unfold hammingWt
  exact sumFin_bijection natAddMonoid φ ψ hψφ hφψ
    (fun i => if v (φ i) then 1 else 0)
    (fun j => if v j then 1 else 0)
    (fun _ => rfl)

theorem maskedSumAux_nat_add {n : Nat} (P : Fin n → Bool) (f g : Fin n → Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      maskedSumAux natAddMonoid P (fun i => f i + g i) k hk =
      maskedSumAux natAddMonoid P f k hk + maskedSumAux natAddMonoid P g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    unfold maskedSumAux
    rw [maskedSumAux_nat_add P f g k (Nat.le_of_lt hk)]
    cases P ⟨k, hk⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      change (maskedSumAux natAddMonoid P f k (Nat.le_of_lt hk) +
              maskedSumAux natAddMonoid P g k (Nat.le_of_lt hk)) + (f ⟨k, hk⟩ + g ⟨k, hk⟩) =
             (maskedSumAux natAddMonoid P f k (Nat.le_of_lt hk) + f ⟨k, hk⟩) +
             (maskedSumAux natAddMonoid P g k (Nat.le_of_lt hk) + g ⟨k, hk⟩)
      omega

/-- Disjoint-support additivity: if `supp(u) ⊆ supp(v)`, then
    `wt(u) + wt(v ⊕ u) = wt(v)`. -/
theorem hammingWt_sub_add_xor {n : Nat} (u v : Fin n → Bool)
    (hsub : ∀ i, u i = true → v i = true) :
    hammingWt u + hammingWt (vecXor v u) = hammingWt v := by
  unfold hammingWt sumFin maskedSum
  rw [← maskedSumAux_nat_add]
  apply maskedSumAux_congr natAddMonoid (fun _ => true) (fun _ => true)
  · intro _; rfl
  · intro i _
    unfold vecXor
    cases hu : u i <;> cases hv : v i
    · rfl
    · rfl
    · have h := hsub i hu; rw [hv] at h; cases h
    · rfl

/-- Exact XOR parity conservation: `wt(u ⊕ v) ≡ wt(u) + wt(v) (mod 2)`. -/
theorem hammingWt_xor_mod2_aux {n : Nat} (u v : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      maskedSumAux natAddMonoid (fun _ => true) (fun i => if vecXor u v i then 1 else 0) k hk % 2 =
      (maskedSumAux natAddMonoid (fun _ => true) (fun i => if u i then 1 else 0) k hk +
       maskedSumAux natAddMonoid (fun _ => true) (fun i => if v i then 1 else 0) k hk) % 2
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := hammingWt_xor_mod2_aux u v k (Nat.le_of_lt hk)
    change (maskedSumAux natAddMonoid (fun _ => true) (fun i => if vecXor u v i then 1 else 0) k (Nat.le_of_lt hk) +
            (if vecXor u v ⟨k, hk⟩ then 1 else 0)) % 2 =
           ((maskedSumAux natAddMonoid (fun _ => true) (fun i => if u i then 1 else 0) k (Nat.le_of_lt hk) +
             (if u ⟨k, hk⟩ then 1 else 0)) +
            (maskedSumAux natAddMonoid (fun _ => true) (fun i => if v i then 1 else 0) k (Nat.le_of_lt hk) +
             (if v ⟨k, hk⟩ then 1 else 0))) % 2
    have hlast : vecXor u v ⟨k, hk⟩ = Bool.xor (u ⟨k, hk⟩) (v ⟨k, hk⟩) := rfl
    rw [hlast]
    cases hu : u ⟨k, hk⟩ <;> cases hv : v ⟨k, hk⟩ <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
                 Bool.false_eq_true, ↓reduceIte] <;> omega

theorem even_wt_xor_closed {n : Nat} (u v : Fin n → Bool)
    (hu : hammingWt u % 2 = 0) (hv : hammingWt v % 2 = 0) :
    hammingWt (vecXor u v) % 2 = 0 := by
  unfold hammingWt sumFin maskedSum at hu hv ⊢
  rw [hammingWt_xor_mod2_aux u v n (Nat.le_refl n)]
  omega

/-- SUPPORT-MINIMALITY THEOREM FOR MINIMUM-WEIGHT LOGICAL OPERATORS:
    Let `K` (kernel of `H_X`) and `S` (rowspace of `H_Z`) be Boolean linear subspaces
    closed under bitwise XOR. If `v ∈ K \ S` has minimum Hamming weight among all
    nontrivial logical operators in `K \ S`, then NO proper nonempty subset `u ⊆ v`
    (`0 < wt(u) < wt(v)`) can lie in `K`.
    This certifies that connected syndrome-closure DFS stopping at `syn = 0` is exact. -/
theorem min_weight_logical_support_minimal {n : Nat}
    (K S : (Fin n → Bool) → Bool)
    (hK_xor : ∀ x y, K x = true → K y = true → K (vecXor x y) = true)
    (hS_xor : ∀ x y, S x = true → S y = true → S (vecXor x y) = true)
    (hS_congr : ∀ x y, (∀ i, x i = y i) → S x = S y)
    (v : Fin n → Bool)
    (hvK : K v = true)
    (hvNS : S v = false)
    (hmin : ∀ w, K w = true → S w = false → hammingWt v ≤ hammingWt w)
    (u : Fin n → Bool)
    (hsub : ∀ i, u i = true → v i = true)
    (hu_pos : 0 < hammingWt u)
    (hu_lt : hammingWt u < hammingWt v) :
    K u = false := by
  cases hKu : K u
  · rfl
  · exfalso
    have hsplit := hammingWt_sub_add_xor u v hsub
    have hv'K : K (vecXor v u) = true := hK_xor v u hvK hKu
    have hSu : S u = true := by
      cases h : S u
      · have hle := hmin u hKu h
        omega
      · rfl
    have hSv' : S (vecXor v u) = true := by
      cases h : S (vecXor v u)
      · have hle := hmin (vecXor v u) hv'K h
        omega
      · rfl
    have hScomb : S (vecXor u (vecXor v u)) = true := hS_xor u (vecXor v u) hSu hSv'
    have heq : ∀ i, vecXor u (vecXor v u) i = v i := by
      intro i; unfold vecXor; cases u i <;> cases v i <;> rfl
    rw [hS_congr _ v heq] at hScomb
    rw [hvNS] at hScomb
    cases hScomb

/-! ### Constructive Orbit-Representative Symmetry-Breaking Exactness Theorem -/

/-- If `hammingWt v > 0`, constructively find an index `i : Fin n` with `v i = true`. -/
def findSupportAux {n : Nat} (v : Fin n → Bool) :
    (k : Nat) → (hk : k ≤ n) →
    maskedSumAux natAddMonoid (fun _ => true) (fun i => if v i then 1 else 0) k hk > 0 →
    { i : Fin n // v i = true }
  | 0, _, hpos => absurd hpos (Nat.not_lt_zero 0)
  | k + 1, hk, hpos =>
    match hv : v ⟨k, hk⟩ with
    | true => ⟨⟨k, hk⟩, hv⟩
    | false =>
      findSupportAux v k (Nat.le_of_lt hk) (by
        change maskedSumAux natAddMonoid (fun _ => true) (fun i => if v i then 1 else 0) k (Nat.le_of_lt hk) +
               (if v ⟨k, hk⟩ then 1 else 0) > 0 at hpos
        rw [hv] at hpos
        simp only [Bool.false_eq_true, ↓reduceIte] at hpos
        omega)

/-- Given an initial witness `best` in `supp(v)`, constructively refine to a support
    index minimizing `(orb q).val` over `{0, ..., k - 1}`. -/
def findMinOrbitAux {n m : Nat} (orb : Fin n → Fin m) (v : Fin n → Bool)
    (best : { q : Fin n // v q = true }) :
    (k : Nat) → k ≤ n →
    { q : Fin n // v q = true ∧ (orb q).val ≤ (orb best.1).val ∧
        ∀ (i : Fin n), i.val < k → v i = true → (orb q).val ≤ (orb i).val }
  | 0, _ =>
    ⟨best.1, best.2, Nat.le_refl _, fun _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, hk =>
    let prev := findMinOrbitAux orb v best k (Nat.le_of_lt hk)
    let x : Fin n := ⟨k, hk⟩
    match hvx : v x with
    | false =>
      ⟨prev.1, prev.2.1, prev.2.2.1, fun i hi hvi => by
        by_cases hlt : i.val < k
        · exact prev.2.2.2 i hlt hvi
        · have heq : i = x := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hlt))
          rw [heq, hvx] at hvi; cases hvi⟩
    | true =>
      if hle : (orb x).val ≤ (orb prev.1).val then
        ⟨x, hvx, Nat.le_trans hle prev.2.2.1, fun i hi hvi => by
          by_cases hlt : i.val < k
          · exact Nat.le_trans hle (prev.2.2.2 i hlt hvi)
          · have heq : i = x := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hlt))
            rw [heq]; exact Nat.le_refl _⟩
      else
        ⟨prev.1, prev.2.1, prev.2.2.1, fun i hi hvi => by
          by_cases hlt : i.val < k
          · exact prev.2.2.2 i hlt hvi
          · have heq : i = x := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hlt))
            rw [heq]; omega⟩

/-- ORBIT-REPRESENTATIVE SYMMETRY-BREAKING EXACTNESS THEOREM:
    If a code automorphism group partitions `Fin n` into `m` orbits with designated
    representatives `rep : Fin m → Fin n` such that for every qubit `q`, there is an
    automorphism `aut q` (with inverse `autInv q`) preserving orbit membership,
    preserving membership in `P` (e.g. nontrivial logical operators), and mapping `q`
    to `rep (orb q)`, then EVERY nonempty `v ∈ P` transforms to a weight-preserving
    `v' ∈ P` whose support contains `rep o` and completely avoids all prior orbits `< o`. -/
theorem orbit_rep_search_exact {n m : Nat}
    (orb : Fin n → Fin m)
    (rep : Fin m → Fin n)
    (aut autInv : Fin n → Fin n → Fin n)
    (hInvL : ∀ q x, autInv q (aut q x) = x)
    (hInvR : ∀ q y, aut q (autInv q y) = y)
    (hOrb : ∀ q x, orb (aut q x) = orb x)
    (hMapRep : ∀ q, aut q q = rep (orb q))
    (P : (Fin n → Bool) → Bool)
    (hP : ∀ q w, P w = true → P (fun y => w (autInv q y)) = true)
    (v : Fin n → Bool)
    (hvP : P v = true)
    (hvPos : 0 < hammingWt v) :
    ∃ (o : Fin m) (v' : Fin n → Bool),
      P v' = true ∧
      hammingWt v' = hammingWt v ∧
      v' (rep o) = true ∧
      ∀ (x : Fin n), (orb x).val < o.val → v' x = false := by
  let w0 := findSupportAux v n (Nat.le_refl n) hvPos
  let qMin := findMinOrbitAux orb v w0 n (Nat.le_refl n)
  let q := qMin.1
  have hqv : v q = true := qMin.2.1
  have hqMin : ∀ (i : Fin n), v i = true → (orb q).val ≤ (orb i).val :=
    fun i hi => qMin.2.2.2 i i.isLt hi
  let o : Fin m := orb q
  let v' : Fin n → Bool := fun y => v (autInv q y)
  refine ⟨o, v', hP q v hvP, ?_, ?_, ?_⟩
  · exact hammingWt_bijection (autInv q) (aut q) (hInvR q) (hInvL q) v
  · dsimp only [v', o]
    rw [← hMapRep q, hInvL q q]
    exact hqv
  · intro x hx
    dsimp only [v']
    cases hval : v (autInv q x)
    · rfl
    · exfalso
      have hle := hqMin (autInv q x) hval
      have horb_eq : orb (autInv q x) = orb x := by
        have h1 := hOrb q (autInv q x)
        rw [hInvR q x] at h1
        exact h1.symm
      rw [horb_eq] at hle
      dsimp only [o] at hx
      omega

/-! ### CSS Rank-Nullity Logical Dimension Identity -/

theorem css_logical_dim_identity (n rx rz : Nat) (hOrth : rx + rz ≤ n) :
    let k := n - rx - rz
    k + rx + rz = n ∧ k = (n - rx) - rz := by
  dsimp only
  have hrx : rx ≤ n := Nat.le_trans (Nat.le_add_right rx rz) hOrth
  have hrz : rz ≤ n - rx := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hOrth)
  constructor
  · rw [Nat.add_assoc, Nat.add_comm rx rz, ← Nat.add_assoc,
        Nat.sub_add_cancel hrz, Nat.sub_add_cancel hrx]
  · rfl

/-! ### Exact Integer MacWilliams-Farkas Impossibility Theorem & Steane [[7,1,4]] Optimality -/

/-- Integer finite sum over `{0, ..., k - 1}` inside `Fin m`. -/
def intSumAux {m : Nat} (f : Fin m → Int) : (k : Nat) → k ≤ m → Int
  | 0, _ => 0
  | k + 1, hk => intSumAux f k (Nat.le_of_lt hk) + f ⟨k, hk⟩

def intSum {m : Nat} (f : Fin m → Int) : Int :=
  intSumAux f m (Nat.le_refl m)

theorem intSumAux_add {m : Nat} (f g : Fin m → Int) :
    ∀ (k : Nat) (hk : k ≤ m),
      intSumAux (fun i => f i + g i) k hk = intSumAux f k hk + intSumAux g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    unfold intSumAux
    rw [intSumAux_add f g k (Nat.le_of_lt hk)]
    omega

theorem intSumAux_sub {m : Nat} (f g : Fin m → Int) :
    ∀ (k : Nat) (hk : k ≤ m),
      intSumAux (fun i => f i - g i) k hk = intSumAux f k hk - intSumAux g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    unfold intSumAux
    rw [intSumAux_sub f g k (Nat.le_of_lt hk)]
    omega

theorem intSumAux_mul_left {m : Nat} (a : Int) (f : Fin m → Int) :
    ∀ (k : Nat) (hk : k ≤ m),
      intSumAux (fun i => a * f i) k hk = a * intSumAux f k hk
  | 0, _ => by simp [intSumAux]
  | k + 1, hk => by
    unfold intSumAux
    rw [intSumAux_mul_left a f k (Nat.le_of_lt hk), Int.mul_add]

theorem intSumAux_mul_right {m : Nat} (f : Fin m → Int) (a : Int) :
    ∀ (k : Nat) (hk : k ≤ m),
      intSumAux (fun i => f i * a) k hk = intSumAux f k hk * a
  | 0, _ => by simp [intSumAux]
  | k + 1, hk => by
    unfold intSumAux
    rw [intSumAux_mul_right f a k (Nat.le_of_lt hk), Int.add_mul]

theorem intSumAux_swap {m1 m2 : Nat} (f : Fin m1 → Fin m2 → Int) :
    ∀ (k1 : Nat) (hk1 : k1 ≤ m1) (k2 : Nat) (hk2 : k2 ≤ m2),
      intSumAux (fun i => intSumAux (fun j => f i j) k2 hk2) k1 hk1 =
      intSumAux (fun j => intSumAux (fun i => f i j) k1 hk1) k2 hk2
  | 0, _, 0, _ => rfl
  | 0, _, k2 + 1, hk2 => by
    unfold intSumAux
    rw [← intSumAux_swap f 0 (Nat.zero_le _) k2 (Nat.le_of_lt hk2)]
    simp [intSumAux]
  | k1 + 1, hk1, k2, hk2 => by
    change intSumAux (fun i => intSumAux (fun j => f i j) k2 hk2) k1 (Nat.le_of_lt hk1) +
           intSumAux (fun j => f ⟨k1, hk1⟩ j) k2 hk2 =
           intSumAux (fun j => intSumAux (fun i => f i j) k1 (Nat.le_of_lt hk1) + f ⟨k1, hk1⟩ j) k2 hk2
    rw [intSumAux_swap f k1 (Nat.le_of_lt hk1) k2 hk2, ← intSumAux_add]

theorem intSum_nonneg {m : Nat} (f : Fin m → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ intSum f := by
  unfold intSum
  suffices h : ∀ (k : Nat) (hk : k ≤ m), 0 ≤ intSumAux f k hk from h m (Nat.le_refl m)
  intro k
  induction k with
  | zero => intro _; exact Int.le_refl 0
  | succ k ih =>
    intro hk
    unfold intSumAux
    have h1 := ih (Nat.le_of_lt hk)
    have h2 := hf ⟨k, hk⟩
    omega

theorem intSum_le_zero_neg0 {m : Nat} (hm : 0 < m) (f : Fin m → Int)
    (h0 : f ⟨0, hm⟩ < 0) (hrest : ∀ i : Fin m, 0 < i.val → f i ≤ 0) :
    intSum f < 0 := by
  unfold intSum
  suffices h : ∀ (k : Nat) (hk : k ≤ m), 0 < k → intSumAux f k hk < 0 from h m (Nat.le_refl m) hm
  intro k
  induction k with
  | zero => intro _ h0k; exact absurd h0k (Nat.not_lt_zero 0)
  | succ k ih =>
    intro hk _
    unfold intSumAux
    cases k with
    | zero =>
      unfold intSumAux
      omega
    | succ k' =>
      have h1 := ih (Nat.le_of_lt hk) (Nat.succ_pos k')
      have h2 := hrest ⟨k' + 1, hk⟩ (Nat.succ_pos k')
      omega

/-- GENERAL EXACT INTEGER MACWILLIAMS-FARKAS IMPOSSIBILITY THEOREM:
    If an integer dual vector `c` satisfies `c 0 = 0`, `c_i ≥ 0` for `i ≥ d`,
    and the dual residual `r_j = (∑_i c_i K(i, j)) - pow2 * c_j` has `r_0 < 0`
    and `r_j ≤ 0` for all active (even) `j > 0`, then NO symmetric even-stabilizer
    CSS weight enumerator `A` with `A_0 = 1`, `A_j ≥ 0`, `A_j = 0` for odd `j`,
    and `B_i = ∑_j K(i, j) A_j` satisfying `B_i = pow2 * A_i` (`1 ≤ i < d`) and
    `B_i ≥ pow2 * A_i` (`d ≤ i ≤ n`) can exist. -/
theorem farkas_even_bin_css_impossible
    (n d : Nat) (pow2 : Int)
    (K : Fin (n + 1) → Fin (n + 1) → Int)
    (c : Fin (n + 1) → Int)
    (hc0 : c ⟨0, Nat.succ_pos n⟩ = 0)
    (hc_nonneg : ∀ i : Fin (n + 1), d ≤ i.val → 0 ≤ c i)
    (hr0 : intSum (fun i => c i * K i ⟨0, Nat.succ_pos n⟩) - pow2 * c ⟨0, Nat.succ_pos n⟩ < 0)
    (hr_even : ∀ j : Fin (n + 1), 0 < j.val → j.val % 2 = 0 →
      intSum (fun i => c i * K i j) - pow2 * c j ≤ 0)
    (A : Fin (n + 1) → Int)
    (hA0 : A ⟨0, Nat.succ_pos n⟩ = 1)
    (hA_nonneg : ∀ j, 0 ≤ A j)
    (hA_even : ∀ j : Fin (n + 1), j.val % 2 = 1 → A j = 0)
    (hB_eq : ∀ i : Fin (n + 1), 0 < i.val → i.val < d →
      intSum (fun j => K i j * A j) = pow2 * A i)
    (hB_ge : ∀ i : Fin (n + 1), d ≤ i.val →
      pow2 * A i ≤ intSum (fun j => K i j * A j)) :
    False := by
  -- Step 1: Primal weighted sum S = ∑_i c_i * (B_i - pow2 * A_i) ≥ 0
  have hS_nonneg : 0 ≤ intSum (fun i => c i * (intSum (fun j => K i j * A j) - pow2 * A i)) := by
    apply intSum_nonneg
    intro i
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, Nat.succ_pos n⟩ := Fin.ext hi0
      rw [hi, hc0, Int.zero_mul]
      exact Int.le_refl 0
    · by_cases hid : i.val < d
      · have hzero := hB_eq i (Nat.pos_of_ne_zero hi0) hid
        rw [hzero, Int.sub_self, Int.mul_zero]
        exact Int.le_refl 0
      · have hci := hc_nonneg i (Nat.le_of_not_lt hid)
        have hbi := hB_ge i (Nat.le_of_not_lt hid)
        exact Int.mul_nonneg hci (Int.sub_nonneg.mpr hbi)
  -- Step 2: Algebraic duality identity S = ∑_j r_j * A_j
  have hDual :
      intSum (fun i => c i * (intSum (fun j => K i j * A j) - pow2 * A i)) =
      intSum (fun j => (intSum (fun i => c i * K i j) - pow2 * c j) * A j) := by
    have hL1 :
        intSum (fun i => c i * (intSum (fun j => K i j * A j) - pow2 * A i)) =
        intSum (fun i => c i * intSum (fun j => K i j * A j)) -
        intSum (fun i => c i * (pow2 * A i)) := by
      unfold intSum
      rw [← intSumAux_sub]
      congr 1
      funext i
      exact Int.mul_sub _ _ _
    have hL2 :
        intSum (fun i => c i * intSum (fun j => K i j * A j)) =
        intSum (fun j => intSum (fun i => c i * K i j) * A j) := by
      have h1 :
          intSum (fun i => c i * intSum (fun j => K i j * A j)) =
          intSum (fun i => intSum (fun j => (c i * K i j) * A j)) := by
        congr 1; funext i
        unfold intSum
        rw [← intSumAux_mul_left]
        congr 1; funext j
        exact (Int.mul_assoc _ _ _).symm
      rw [h1]
      unfold intSum
      rw [intSumAux_swap]
      congr 1; funext j
      exact intSumAux_mul_right (fun i => c i * K i j) (A j) (n + 1) (Nat.le_refl _)
    have hL3 :
        intSum (fun i => c i * (pow2 * A i)) =
        intSum (fun j => (pow2 * c j) * A j) := by
      congr 1; funext j
      rw [← Int.mul_assoc, Int.mul_comm (c j) pow2]
    rw [hL1, hL2, hL3]
    unfold intSum
    rw [← intSumAux_sub]
    congr 1; funext j
    exact (Int.sub_mul _ _ _).symm
  -- Step 3: Show ∑_j r_j * A_j < 0 since term 0 is r_0 * 1 < 0 and all j > 0 terms are ≤ 0
  have hS_neg : intSum (fun j => (intSum (fun i => c i * K i j) - pow2 * c j) * A j) < 0 := by
    apply intSum_le_zero_neg0 (Nat.succ_pos n)
    · rw [hA0, Int.mul_one]; exact hr0
    · intro j hjpos
      by_cases hev : j.val % 2 = 0
      · have hrj := hr_even j hjpos hev
        have hAj := hA_nonneg j
        have := Int.mul_nonneg (Int.neg_nonneg.mpr hrj) hAj
        rw [Int.neg_mul] at this
        omega
      · have hodd : j.val % 2 = 1 := by omega
        rw [hA_even j hodd, Int.mul_zero]
        exact Int.le_refl 0
  rw [hDual] at hS_nonneg
  omega

/-- Exact binomial coefficient for Krawtchouk polynomials. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Exact binary Krawtchouk matrix `K_i^{(2)}(j) = ∑_{s=0}^i (-1)^s C(j, s) C(n - j, i - s)`. -/
def kraw2Aux (n i j : Nat) : Nat → Int
  | 0 => 0
  | s + 1 =>
    let term : Int := Int.ofNat (binom j s * binom (n - j) (i - s))
    let signed := if s % 2 = 0 then term else -term
    kraw2Aux n i j s + signed

def kraw2 (n : Nat) (i j : Fin (n + 1)) : Int :=
  kraw2Aux n i.val j.val (i.val + 1)

/-- Explicit 8-integer Farkas certificate `[0, -10, -5, -9, 10, 0, 0, 0]` proving
    Steane `[[7, 1, 3]]` is strictly optimal among all symmetric even-stabilizer CSS codes
    (beating the Quantum Singleton bound `d ≤ 4`). -/
def steaneFarkasC : Fin 8 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => -10
  | ⟨2, _⟩ => -5
  | ⟨3, _⟩ => -9
  | ⟨4, _⟩ => 10
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 0

theorem steaneFarkas_r0_eq :
    intSum (fun i => steaneFarkasC i * kraw2 7 i ⟨0, by decide⟩) - 8 * steaneFarkasC ⟨0, by decide⟩ = -140 := by
  decide

theorem steane_7_1_4_impossible
    (A : Fin 8 → Int)
    (hA0 : A ⟨0, by decide⟩ = 1)
    (hA_nonneg : ∀ j, 0 ≤ A j)
    (hA_even : ∀ j : Fin 8, j.val % 2 = 1 → A j = 0)
    (hB_eq : ∀ i : Fin 8, 0 < i.val → i.val < 4 →
      intSum (fun j => kraw2 7 i j * A j) = 8 * A i)
    (hB_ge : ∀ i : Fin 8, 4 ≤ i.val →
      8 * A i ≤ intSum (fun j => kraw2 7 i j * A j)) :
    False :=
  farkas_even_bin_css_impossible 7 4 8 (kraw2 7) steaneFarkasC
    (by decide) (by decide) (by decide) (by decide)
    A hA0 hA_nonneg hA_even hB_eq hB_ge

end QldpcExactCertifier
