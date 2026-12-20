import VPVNP.HamiltonianProjection

/-!
# Ring-homomorphism preservation and characteristic-2 identities

Ring homomorphisms preserve `weightedPoly`, `edgePoly`, `cycleWeight`, and
`hcPolyOn`. In any `CRing` with `1 + 1 = 0`, negation is the identity, so the
explicit `2 × 2` and `3 × 3` permanent and determinant polynomials coincide
(`perm2_eq_det2_of_char2`, `perm3_eq_det3_of_char2`, specialized to `F2`).
Over `Int` they differ on the all-ones matrices (`exists_perm2_ne_det2_Int`,
`exists_perm3_ne_det3_Int`).

Signed-permutation sums and cycle covers:
- `detList_eq_permList_of_char2`: over any `Char2` ring, the signed sum
  `detList` equals the unsigned sum `permList` for every list of signed
  permutations of any size `n`.
- `S3_full` and `S4_full` (checked by `decide`): `S3` and `S4` list every
  permutation of `{0,1,2}` and `{0,1,2,3}` once, each with its parity. They
  give `perm3M` / `det3M` (`perm3M_eq_permList`, `det3M_eq_detList`) and
  `perm4` / `det4`.
- `n = 3`: `perm3_cycle_cover` and `det3_cycle_cover` split the sum into the
  identity cover, the three covers by a fixed point and a 2-cycle, and
  `hcPolyOn` on `K3`. For zero-diagonal `A`, `perm3M A` and `det3M A` both
  equal `hcPolyOn K3`; the determinant identity holds in every ring
  (`det3_eq_hcPolyOn_K3`) and so also in characteristic 2
  (`det3_eq_hcPolyOn_K3_of_char2`).
- `n = 4`, zero-diagonal `A`: `perm4 A = hcPolyOn K4 + doubleTwoCycles A`
  and `det4 A = -hcPolyOn K4 + doubleTwoCycles A`, where `doubleTwoCycles A`
  is `a₀₁a₁₀a₂₃a₃₂ + a₀₂a₂₀a₁₃a₃₁ + a₀₃a₃₀a₁₂a₂₁`. In characteristic 2,
  `det4 A = perm4 A` for every `A` (`det4_eq_perm4_of_char2`).
-/

namespace VPVNP

structure RingHom (R S : Type) [CRing R] [CRing S] where
  map : R → S
  map_zero : map 0 = 0
  map_one : map 1 = 1
  map_add : ∀ a b : R, map (a + b) = map a + map b
  map_mul : ∀ a b : R, map (a * b) = map a * map b

theorem prodList_map {R S : Type} [CRing R] [CRing S] (φ : RingHom R S) :
    ∀ xs : List R, φ.map (prodList R xs) = prodList S (xs.map φ.map) := by
  intro xs
  induction xs with
  | nil => exact φ.map_one
  | cons x xs ih =>
      show φ.map (x * prodList R xs) = φ.map x * prodList S (xs.map φ.map)
      rw [φ.map_mul, ih]

theorem sumRList_map {R S : Type} [CRing R] [CRing S] (φ : RingHom R S) :
    ∀ xs : List R, φ.map (sumRList R xs) = sumRList S (xs.map φ.map) := by
  intro xs
  induction xs with
  | nil => exact φ.map_zero
  | cons x xs ih =>
      show φ.map (x + sumRList R xs) = φ.map x + sumRList S (xs.map φ.map)
      rw [φ.map_add, ih]

theorem monomialWeight_map {V : Type} [DecidableEq V] {R S : Type} [CRing R] [CRing S]
    (φ : RingHom R S) (z : V → R) (a : V → Bool) :
    ∀ vars : List V,
      φ.map (monomialWeight V R z a vars) =
        monomialWeight V S (fun v => φ.map (z v)) a vars := by
  intro vars
  induction vars with
  | nil => exact φ.map_one
  | cons v vs ih =>
      show φ.map ((if a v then z v else (1 : R)) * monomialWeight V R z a vs) =
        (if a v then φ.map (z v) else (1 : S)) *
          monomialWeight V S (fun v => φ.map (z v)) a vs
      rw [φ.map_mul, ih]
      by_cases h : a v = true
      · have hifR : (if a v = true then z v else (1 : R)) = z v := ite_eq_left h
        have hifS : (if a v = true then φ.map (z v) else (1 : S)) = φ.map (z v) :=
          ite_eq_left h
        rw [hifR, hifS]
      · have hnot : ¬ (a v = true) := h
        have hifR : (if a v = true then z v else (1 : R)) = 1 := ite_eq_right hnot
        have hifS : (if a v = true then φ.map (z v) else (1 : S)) = 1 :=
          ite_eq_right hnot
        rw [hifR, hifS, φ.map_one]

theorem sumOver_map {V : Type} [DecidableEq V] {R S : Type} [CRing R] [CRing S]
    (φ : RingHom R S) (vars : List V) (f : (V → Bool) → R) :
    φ.map (sumOver V R vars f) =
      sumOver V S vars (fun a => φ.map (f a)) := by
  induction vars generalizing f with
  | nil => rfl
  | cons v vs ih =>
      show φ.map (sumOver V R vs (fun a => f (update a v false)) +
          sumOver V R vs (fun a => f (update a v true))) =
        sumOver V S vs (fun a => φ.map (f (update a v false))) +
          sumOver V S vs (fun a => φ.map (f (update a v true)))
      rw [φ.map_add, ih (f := fun a => f (update a v false)),
          ih (f := fun a => f (update a v true))]

theorem weightedPoly_map {V : Type} [DecidableEq V] {R S : Type} [CRing R] [CRing S]
    (φ : RingHom R S) (z : V → R) (Φ : CNF V) :
    φ.map (weightedPoly R z Φ) =
      weightedPoly S (fun v => φ.map (z v)) Φ := by
  unfold weightedPoly
  rw [sumOver_map φ (formulaVars Φ)
    (fun a => if cnfEval a Φ = true then
      monomialWeight V R z a (formulaVars Φ) else 0)]
  apply sumOver_congr V S (formulaVars Φ)
  intro a
  by_cases h : cnfEval a Φ = true
  · have hifR : (if cnfEval a Φ = true then
        monomialWeight V R z a (formulaVars Φ) else 0) =
        monomialWeight V R z a (formulaVars Φ) := ite_eq_left h
    have hifS : (if cnfEval a Φ = true then
        monomialWeight V S (fun v => φ.map (z v)) a (formulaVars Φ) else 0) =
        monomialWeight V S (fun v => φ.map (z v)) a (formulaVars Φ) := ite_eq_left h
    rw [hifR, hifS, monomialWeight_map]
  · have hnot : ¬ (cnfEval a Φ = true) := h
    have hifR : (if cnfEval a Φ = true then
        monomialWeight V R z a (formulaVars Φ) else 0) = 0 := ite_eq_right hnot
    have hifS : (if cnfEval a Φ = true then
        monomialWeight V S (fun v => φ.map (z v)) a (formulaVars Φ) else 0) = 0 :=
        ite_eq_right hnot
    rw [hifR, hifS, φ.map_zero]

theorem edgePoly_map {R S : Type} [CRing R] [CRing S] {W : Type}
    (φ : RingHom R S) (G : DGraph W) (w : W → W → R) (e : W × W) :
    φ.map (edgePoly R G w e) =
      edgePoly S G (fun a b => φ.map (w a b)) e := by
  unfold edgePoly
  by_cases h : G.edge e.1 e.2 = true
  · rw [ite_eq_left h, ite_eq_left h]
  · have hnot : ¬ (G.edge e.1 e.2 = true) := h
    rw [ite_eq_right hnot, ite_eq_right hnot, φ.map_zero]

theorem map_edgePoly_list {R S : Type} [CRing R] [CRing S] {W : Type}
    (φ : RingHom R S) (G : DGraph W) (w : W → W → R) (es : List (W × W)) :
    (es.map (edgePoly R G w)).map φ.map =
      es.map (edgePoly S G (fun a b => φ.map (w a b))) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.map_cons]
      rw [edgePoly_map, ih]

theorem cycleWeight_map {R S : Type} [CRing R] [CRing S] {W : Type}
    (φ : RingHom R S) (G : DGraph W) (w : W → W → R) (cyc : List W) :
    φ.map (cycleWeight R G w cyc) =
      cycleWeight S G (fun a b => φ.map (w a b)) cyc := by
  unfold cycleWeight
  rw [prodList_map, map_edgePoly_list]

theorem hcPolyOn_map {R S : Type} [CRing R] [CRing S] {W : Type} [DecidableEq W]
    (φ : RingHom R S) (G : DGraph W) (w : W → W → R) :
    ∀ cycles : List (List W),
      φ.map (hcPolyOn R G w cycles) =
        hcPolyOn S G (fun a b => φ.map (w a b)) cycles := by
  intro cycles
  unfold hcPolyOn
  induction cycles with
  | nil => exact φ.map_zero
  | cons cyc cycles ih =>
      show φ.map ((if isHamCycle G cyc then cycleWeight R G w cyc else 0) +
          sumRList R (cycles.map (fun cyc =>
            if isHamCycle G cyc then cycleWeight R G w cyc else 0))) =
        (if isHamCycle G cyc then cycleWeight S G (fun a b => φ.map (w a b)) cyc else 0) +
          sumRList S (cycles.map (fun cyc =>
            if isHamCycle G cyc then
              cycleWeight S G (fun a b => φ.map (w a b)) cyc else 0))
      rw [φ.map_add]
      have hhead : φ.map (if isHamCycle G cyc then cycleWeight R G w cyc else 0) =
          if isHamCycle G cyc then
            cycleWeight S G (fun a b => φ.map (w a b)) cyc else 0 := by
        by_cases h : isHamCycle G cyc = true
        · rw [ite_eq_left h, ite_eq_left h, cycleWeight_map]
        · have hnot : ¬ (isHamCycle G cyc = true) := h
          rw [ite_eq_right hnot, ite_eq_right hnot, φ.map_zero]
      rw [hhead, ih]

theorem F2_char2_add_self (x : F2) : F2.add x x = F2.zero := by
  cases x <;> rfl

theorem F2_one_ne_zero : F2.one ≠ F2.zero := by
  intro h
  cases h

theorem F2_no_half :
    ¬ ∃ y : F2, F2.mul (F2.add F2.one F2.one) y = F2.one := by
  intro h
  rcases h with ⟨y, hy⟩
  have hzero : F2.mul (F2.add F2.one F2.one) y = F2.zero := by
    have hh : F2.add F2.one F2.one = F2.zero := rfl
    rw [hh]
    rfl
  rw [hzero] at hy
  exact F2_one_ne_zero hy.symm

theorem char2_split_eval_lift {V : Type} [DecidableEq V] (Φ : CNF V) (a : V → Bool) :
    cnfEval (liftAssign a) (splitCNF Φ) = cnfEval a Φ :=
  splitCNF_eval_lift Φ a

theorem char2_cycleClauses_eval_lift {V : Type} [DecidableEq V] (Φ : CNF V)
    (v : V) (a : V → Bool) :
    cnfEval (liftAssign a) (cycleClausesFor Φ v) = true :=
  cycleClausesFor_eval_lift Φ v a

theorem char2_andClauses_sat {V : Type} [DecidableEq V] (a : V → Bool) (z x y : V) :
    cnfEval a (andClauses z x y) = true ↔ a z = (a x && a y) :=
  andClauses_sat a z x y

theorem char2_orClauses_sat {V : Type} [DecidableEq V] (a : V → Bool) (z x y : V) :
    cnfEval a (orClauses z x y) = true ↔ a z = (a x || a y) :=
  orClauses_sat a z x y

/-! ## Exact permanent and determinant in dimension 2 and 3 -/

def perm2 {R : Type} [CRing R] (a b c d : R) : R :=
  a * d + b * c

def det2 {R : Type} [CRing R] (a b c d : R) : R :=
  a * d + (-(b * c))

def perm3 {R : Type} [CRing R] (a b c d e f g h i : R) : R :=
  a * e * i + a * f * h + b * d * i + b * f * g + c * d * h + c * e * g

def det3 {R : Type} [CRing R] (a b c d e f g h i : R) : R :=
  a * e * i + (-(a * f * h)) + (-(b * d * i)) + b * f * g + c * d * h +
    (-(c * e * g))

/-- In any commutative ring with `1 + 1 = 0`, `x + x = 0` for every `x`. -/
theorem add_self_of_char2 {R : Type} [CRing R] (h2 : (1 : R) + 1 = 0) (x : R) :
    x + x = 0 := by
  have hx : x + x = x * ((1 : R) + 1) := by
    rw [CRing.left_distrib, CRing.mul_one]
  rw [hx, h2, CRing.mul_zero]

/-- In any commutative ring with `1 + 1 = 0`, negation is the identity. -/
theorem neg_eq_self_of_char2 {R : Type} [CRing R] (h2 : (1 : R) + 1 = 0) (x : R) :
    -x = x := by
  calc -x = -x + 0 := (CRing.add_zero (-x)).symm
    _ = -x + (x + x) := by rw [add_self_of_char2 h2 x]
    _ = (-x + x) + x := (CRing.add_assoc (-x) x x).symm
    _ = 0 + x := by rw [CRing.neg_add_cancel]
    _ = x := CRing.zero_add x

theorem perm2_eq_det2_of_char2 {R : Type} [CRing R] (h2 : (1 : R) + 1 = 0)
    (a b c d : R) : perm2 a b c d = det2 a b c d := by
  unfold perm2 det2
  rw [neg_eq_self_of_char2 h2 (b * c)]

theorem perm3_eq_det3_of_char2 {R : Type} [CRing R] (h2 : (1 : R) + 1 = 0)
    (a b c d e f g h i : R) : perm3 a b c d e f g h i = det3 a b c d e f g h i := by
  unfold perm3 det3
  rw [neg_eq_self_of_char2 h2 (a * f * h), neg_eq_self_of_char2 h2 (b * d * i),
    neg_eq_self_of_char2 h2 (c * e * g)]

theorem F2_one_add_one : (1 : F2) + 1 = 0 := rfl

theorem F2_neg_self (x : F2) : (-x : F2) = x :=
  neg_eq_self_of_char2 F2_one_add_one x

theorem perm2_eq_det2_F2 (a b c d : F2) :
    perm2 (R := F2) a b c d = det2 (R := F2) a b c d :=
  perm2_eq_det2_of_char2 F2_one_add_one a b c d

theorem perm3_eq_det3_F2 (a b c d e f g h i : F2) :
    perm3 (R := F2) a b c d e f g h i =
      det3 (R := F2) a b c d e f g h i :=
  perm3_eq_det3_of_char2 F2_one_add_one a b c d e f g h i

theorem perm2_Int_witness :
    perm2 (R := Int) 1 1 1 1 = 2 ∧ det2 (R := Int) 1 1 1 1 = 0 := by
  unfold perm2 det2
  decide

theorem exists_perm2_ne_det2_Int :
    ∃ a b c d : Int, perm2 (R := Int) a b c d ≠ det2 (R := Int) a b c d :=
  ⟨1, 1, 1, 1, by
    unfold perm2 det2
    decide⟩

theorem perm3_Int_witness :
    perm3 (R := Int) 1 1 1 1 1 1 1 1 1 = 6 ∧
      det3 (R := Int) 1 1 1 1 1 1 1 1 1 = 0 := by
  unfold perm3 det3
  decide

theorem exists_perm3_ne_det3_Int :
    ∃ a b c d e f g h i : Int,
      perm3 (R := Int) a b c d e f g h i ≠ det3 (R := Int) a b c d e f g h i :=
  ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, by
    unfold perm3 det3
    decide⟩

/-! ## Signed-permutation sums and the general characteristic-2 theorem

A `SignedPerm` is a permutation of `{0, …, n-1}`, given as its image list
`[σ 0, …, σ (n-1)]`, together with a parity flag. `permList` and `detList` sum
`∏ᵢ A i (σ i)` over a list of signed permutations: `permList` adds every term
with sign `+`, and `detList` negates the terms flagged odd. -/

/-- A commutative ring of characteristic two: `1 + 1 = 0`. -/
class Char2 (R : Type) [CRing R] : Prop where
  one_add_one : (1 : R) + 1 = 0

instance : Char2 F2 := ⟨rfl⟩

structure SignedPerm where
  img : List Nat
  odd : Bool

/-- `indexPairs i [j₀, j₁, …] = [(i, j₀), (i+1, j₁), …]`. -/
def indexPairs : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | i, j :: js => (i, j) :: indexPairs (i + 1) js

/-- The monomial `∏ᵢ A i (σ i)` of the permutation with image list `img`. -/
def permTerm (R : Type) [CRing R] (A : Nat → Nat → R) (img : List Nat) : R :=
  prodList R ((indexPairs 0 img).map (fun e => A e.1 e.2))

/-- Unsigned sum of the permutation monomials. -/
def permList (R : Type) [CRing R] (A : Nat → Nat → R) (ps : List SignedPerm) : R :=
  sumRList R (ps.map (fun p => permTerm R A p.img))

/-- Signed sum of the permutation monomials (odd permutations negated). -/
def detList (R : Type) [CRing R] (A : Nat → Nat → R) (ps : List SignedPerm) : R :=
  sumRList R (ps.map (fun p => if p.odd then -(permTerm R A p.img) else permTerm R A p.img))

/-- General characteristic-2 theorem: over any `CRing` with `1 + 1 = 0`, the
signed and unsigned sums agree, for every size `n` and every list of signed
permutations (in particular for the full determinant and permanent). -/
theorem detList_eq_permList_of_char2 {R : Type} [CRing R] [Char2 R]
    (A : Nat → Nat → R) (ps : List SignedPerm) : detList R A ps = permList R A ps := by
  unfold detList permList
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, sumRList]
      rw [ih]
      cases p.odd
      · rfl
      · show -(permTerm R A p.img) + _ = permTerm R A p.img + _
        rw [neg_eq_self_of_char2 Char2.one_add_one]

theorem detList_eq_permList_F2 (A : Nat → Nat → F2) (ps : List SignedPerm) :
    detList F2 A ps = permList F2 A ps :=
  detList_eq_permList_of_char2 A ps

/-- Number of inversions of an image list. -/
def inversions : List Nat → Nat
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (y < x)) + inversions xs

/-- Parity of a permutation, computed from its inversion count. -/
def isOddPerm (img : List Nat) : Bool := inversions img % 2 == 1

/-- `ps` lists every permutation of `{0, …, n-1}` exactly once (`n!` entries),
each with its correct parity. -/
def IsFullSignedPermList (n : Nat) (ps : List SignedPerm) : Prop :=
  (ps.map SignedPerm.img).Nodup ∧
  (∀ p ∈ ps, p.img.Perm (List.range n) ∧ p.odd = isOddPerm p.img) ∧
  ps.length = (List.range n).foldl (fun acc i => acc * (i + 1)) 1

/-! ## Algebra helpers -/

theorem neg_eq_of_add_eq_zero {R : Type} [CRing R] {a b : R} (h : a + b = 0) : -a = b := by
  calc -a = -a + 0 := (CRing.add_zero _).symm
    _ = -a + (a + b) := by rw [h]
    _ = (-a + a) + b := (CRing.add_assoc _ _ _).symm
    _ = 0 + b := by rw [CRing.neg_add_cancel]
    _ = b := CRing.zero_add b

theorem neg_zero' {R : Type} [CRing R] : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (CRing.add_zero 0)

theorem neg_add' {R : Type} [CRing R] (a b : R) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [add_swap_mid, CRing.add_comm a (-a), CRing.add_comm b (-b),
    CRing.neg_add_cancel, CRing.neg_add_cancel, CRing.add_zero]

/-! ## The `n = 3` cycle-cover decomposition -/

abbrev K3 : DGraph Nat := completeGraph Nat [0, 1, 2]

/-- The two directed Hamiltonian cycles of `K3`, starting at `0`. -/
abbrev K3cycles : List (List Nat) := [[0, 1, 2], [0, 2, 1]]

/-- All six permutations of `{0, 1, 2}` with their parities. -/
def S3 : List SignedPerm :=
  [⟨[1, 2, 0], false⟩, ⟨[2, 0, 1], false⟩,                    -- 3-cycles
   ⟨[0, 1, 2], false⟩,                                         -- identity
   ⟨[0, 2, 1], true⟩, ⟨[1, 0, 2], true⟩, ⟨[2, 1, 0], true⟩]   -- transpositions

theorem S3_full : IsFullSignedPermList 3 S3 := by
  unfold IsFullSignedPermList S3
  decide

/-- Matrix form of `perm3`, rows `A 0 ·`, `A 1 ·`, `A 2 ·`. -/
def perm3M {R : Type} [CRing R] (A : Nat → Nat → R) : R :=
  perm3 (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)

/-- Matrix form of `det3`. -/
def det3M {R : Type} [CRing R] (A : Nat → Nat → R) : R :=
  det3 (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)

theorem perm3M_eq_permList {R : Type} [CRing R] (A : Nat → Nat → R) :
    perm3M A = permList R A S3 := by
  unfold perm3M perm3 permList S3 permTerm
  simp only [List.map, indexPairs, prodList, sumRList, Nat.reduceAdd, CRing.mul_one, CRing.add_zero]
  simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm, CRing.add_assoc,
    CRing.add_comm, CRing.add_left_comm]

theorem det3M_eq_detList {R : Type} [CRing R] (A : Nat → Nat → R) :
    det3M A = detList R A S3 := by
  unfold det3M det3 detList S3 permTerm
  simp only [List.map, indexPairs, prodList, sumRList, Nat.reduceAdd, CRing.mul_one, CRing.add_zero,
    ↓reduceIte, Bool.false_eq_true]
  simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm, CRing.add_assoc,
    CRing.add_comm, CRing.add_left_comm]

/-- Exact `n = 3` cycle-cover decomposition of the permanent: identity cover,
the three covers made of a fixed point and a 2-cycle, and the two Hamiltonian
3-cycles (`hcPolyOn` on `K3`). -/
theorem perm3_cycle_cover {R : Type} [CRing R] (A : Nat → Nat → R) :
    perm3M A =
      A 0 0 * A 1 1 * A 2 2 +
      (A 0 0 * A 1 2 * A 2 1 + A 0 1 * A 1 0 * A 2 2 + A 0 2 * A 1 1 * A 2 0) +
      hcPolyOn R K3 A K3cycles := by
  rw [hcPolyOn_K3]
  unfold perm3M perm3
  simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm, CRing.add_assoc,
    CRing.add_comm, CRing.add_left_comm]

/-- Exact `n = 3` cycle-cover decomposition of the determinant: the 2-cycle
covers are odd and the Hamiltonian 3-cycles are even. -/
theorem det3_cycle_cover {R : Type} [CRing R] (A : Nat → Nat → R) :
    det3M A =
      A 0 0 * A 1 1 * A 2 2 +
      -(A 0 0 * A 1 2 * A 2 1 + A 0 1 * A 1 0 * A 2 2 + A 0 2 * A 1 1 * A 2 0) +
      hcPolyOn R K3 A K3cycles := by
  rw [hcPolyOn_K3]
  unfold det3M det3
  simp only [neg_add']
  simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm, CRing.add_assoc,
    CRing.add_comm, CRing.add_left_comm]

theorem perm3_eq_hcPolyOn_K3 {R : Type} [CRing R] (A : Nat → Nat → R)
    (hA : ∀ i, A i i = 0) : perm3M A = hcPolyOn R K3 A K3cycles := by
  rw [perm3_cycle_cover]
  simp only [hA, CRing.mul_zero, CRing.zero_mul, CRing.add_zero, CRing.zero_add]

/-- For zero-diagonal matrices `det3M A = hcPolyOn K3` holds in every `CRing`:
every non-Hamiltonian cover of `{0, 1, 2}` uses a diagonal entry. -/
theorem det3_eq_hcPolyOn_K3 {R : Type} [CRing R] (A : Nat → Nat → R)
    (hA : ∀ i, A i i = 0) : det3M A = hcPolyOn R K3 A K3cycles := by
  rw [det3_cycle_cover]
  simp only [hA, CRing.mul_zero, CRing.zero_mul, CRing.add_zero, CRing.zero_add, neg_zero']

theorem det3_eq_hcPolyOn_K3_of_char2 {R : Type} [CRing R] [Char2 R] (A : Nat → Nat → R)
    (hA : ∀ i, A i i = 0) : det3M A = hcPolyOn R K3 A K3cycles :=
  det3_eq_hcPolyOn_K3 A hA

/-! ## The `n = 4` zero-diagonal decomposition -/

abbrev K4 : DGraph Nat := completeGraph Nat [0, 1, 2, 3]

/-- The six directed Hamiltonian cycles of `K4`, starting at `0`. -/
abbrev K4cycles : List (List Nat) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1]]

/-- All 24 permutations of `{0, 1, 2, 3}` with their parities: the six
Hamiltonian 4-cycles (in `K4cycles` order), the three products of two disjoint
2-cycles, and the 15 permutations with a fixed point. -/
def S4 : List SignedPerm :=
  [⟨[1, 2, 3, 0], true⟩, ⟨[1, 3, 0, 2], true⟩, ⟨[2, 3, 1, 0], true⟩,
   ⟨[2, 0, 3, 1], true⟩, ⟨[3, 2, 0, 1], true⟩, ⟨[3, 0, 1, 2], true⟩,
   ⟨[1, 0, 3, 2], false⟩, ⟨[2, 3, 0, 1], false⟩, ⟨[3, 2, 1, 0], false⟩,
   ⟨[0, 1, 2, 3], false⟩,
   ⟨[1, 0, 2, 3], true⟩, ⟨[2, 1, 0, 3], true⟩, ⟨[3, 1, 2, 0], true⟩,
   ⟨[0, 2, 1, 3], true⟩, ⟨[0, 3, 2, 1], true⟩, ⟨[0, 1, 3, 2], true⟩,
   ⟨[1, 2, 0, 3], false⟩, ⟨[2, 0, 1, 3], false⟩, ⟨[1, 3, 2, 0], false⟩,
   ⟨[3, 0, 2, 1], false⟩, ⟨[2, 1, 3, 0], false⟩, ⟨[3, 1, 0, 2], false⟩,
   ⟨[0, 2, 3, 1], false⟩, ⟨[0, 3, 1, 2], false⟩]

theorem S4_full : IsFullSignedPermList 4 S4 := by
  unfold IsFullSignedPermList S4
  decide

/-- The `4 × 4` permanent. -/
def perm4 {R : Type} [CRing R] (A : Nat → Nat → R) : R := permList R A S4

/-- The `4 × 4` determinant. -/
def det4 {R : Type} [CRing R] (A : Nat → Nat → R) : R := detList R A S4

/-- The three covers of `{0, 1, 2, 3}` by two disjoint 2-cycles. -/
def doubleTwoCycles {R : Type} [CRing R] (A : Nat → Nat → R) : R :=
  A 0 1 * A 1 0 * A 2 3 * A 3 2 + A 0 2 * A 2 0 * A 1 3 * A 3 1 +
    A 0 3 * A 3 0 * A 1 2 * A 2 1

/-- Zero-diagonal `n = 4` decomposition of the permanent: the six Hamiltonian
4-cycles of `K4` plus the three disjoint-2-cycle covers. -/
theorem perm4_eq_hcPolyOn_K4_add {R : Type} [CRing R] (A : Nat → Nat → R)
    (hA : ∀ i, A i i = 0) :
    perm4 A = hcPolyOn R K4 A K4cycles + doubleTwoCycles A := by
  rw [hcPolyOn_K4]
  unfold perm4 permList S4 permTerm doubleTwoCycles
  simp only [List.map, indexPairs, prodList, sumRList, Nat.reduceAdd, hA, CRing.mul_one, CRing.mul_zero,
    CRing.zero_mul, CRing.add_zero]
  simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm, CRing.add_assoc]

/-- Zero-diagonal `n = 4` decomposition of the determinant: the Hamiltonian
4-cycles are odd, the disjoint-2-cycle covers are even. -/
theorem det4_eq_neg_hcPolyOn_K4_add {R : Type} [CRing R] (A : Nat → Nat → R)
    (hA : ∀ i, A i i = 0) :
    det4 A = -(hcPolyOn R K4 A K4cycles) + doubleTwoCycles A := by
  rw [hcPolyOn_K4]
  unfold det4 detList S4 permTerm doubleTwoCycles
  simp only [List.map, indexPairs, prodList, sumRList, Nat.reduceAdd, hA, CRing.mul_one, CRing.mul_zero,
    CRing.zero_mul, CRing.add_zero, ↓reduceIte, Bool.false_eq_true, neg_zero', neg_add']
  simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm, CRing.add_assoc]

theorem det4_eq_perm4_of_char2 {R : Type} [CRing R] [Char2 R] (A : Nat → Nat → R) :
    det4 A = perm4 A :=
  detList_eq_permList_of_char2 A S4

/-- In characteristic two, for zero-diagonal `A`, the determinant equals the
Hamiltonian-cycle polynomial of `K4` plus the three disjoint-2-cycle covers. -/
theorem det4_eq_hcPolyOn_K4_add_of_char2 {R : Type} [CRing R] [Char2 R]
    (A : Nat → Nat → R) (hA : ∀ i, A i i = 0) :
    det4 A = hcPolyOn R K4 A K4cycles + doubleTwoCycles A := by
  rw [det4_eq_perm4_of_char2, perm4_eq_hcPolyOn_K4_add A hA]

theorem det4_eq_perm4_F2 (A : Nat → Nat → F2) : det4 A = perm4 A :=
  det4_eq_perm4_of_char2 A

end VPVNP
