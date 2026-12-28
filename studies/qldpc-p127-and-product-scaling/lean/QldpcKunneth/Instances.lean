import QldpcKunneth.Smith
import QldpcKunneth.Hypergraph

/-!
# Concrete codes

Every number here is evaluated by the kernel. The first group uses polynomials at `L = 127` and
smaller lengths, and shows where the law `k = 2K` stops. The second group is the study's square
hypergraph products and the lifted products that share their factor. The third group is the study's
rectangular code at `L = 127`.
-/

namespace QldpcKunneth
open Poly Cyc

/-- The sum of `t ^ e` over a list of exponents. -/
def poly : List Nat → Poly
  | [] => 0
  | e :: l => X e + poly l

/-! ## Two-block cyclic codes -/

/-- At `L = 127` a two-block code of 254 qubits with ten ones in each row has 28 logical qubits. -/
theorem bicycle_127 :
    2 * 127 - rank (bicycleX 127 (poly [0, 15, 20, 28, 66]) (poly [0, 58, 59, 100, 121])) -
      rank (bicycleZ 127 (poly [0, 15, 20, 28, 66]) (poly [0, 58, 59, 100, 121])) = 28 := by
  rw [bicycle_dimension (by decide)]; decide +kernel

theorem bicycle_127_ranks :
    rank (bicycleX 127 (poly [0, 15, 20, 28, 66]) (poly [0, 58, 59, 100, 121])) = 113 ∧
      rank (bicycleZ 127 (poly [0, 15, 20, 28, 66]) (poly [0, 58, 59, 100, 121])) = 113 := by
  rw [rank_bicycleX (by decide), rank_bicycleZ (by decide)]; decide +kernel

/-- At `L = 63` a two-block code of 126 qubits has 28 logical qubits. -/
theorem bicycle_63 :
    2 * 63 - rank (bicycleX 63 (poly [0, 1, 14, 16, 22]) (poly [0, 3, 13, 20, 42])) -
      rank (bicycleZ 63 (poly [0, 1, 14, 16, 22]) (poly [0, 3, 13, 20, 42])) = 28 := by
  rw [bicycle_dimension (by decide)]; decide +kernel

theorem bicycle_63_ranks :
    rank (bicycleX 63 (poly [0, 1, 14, 16, 22]) (poly [0, 3, 13, 20, 42])) = 49 ∧
      rank (bicycleZ 63 (poly [0, 1, 14, 16, 22]) (poly [0, 3, 13, 20, 42])) = 49 := by
  rw [rank_bicycleX (by decide), rank_bicycleZ (by decide)]; decide +kernel

theorem bicycle_12_ranks : rank (bicycleX 12 (poly [0, 1, 2, 3]) (poly [0, 2])) = 10 ∧
    rank (bicycleZ 12 (poly [0, 1, 2, 3]) (poly [0, 2])) = 10 := by
  rw [rank_bicycleX (by decide), rank_bicycleZ (by decide)]; decide +kernel

/-- An even length, where `t ^ 12 - 1` has repeated factors and the common divisor is the square
`(t + 1) ^ 2`. -/
theorem bicycle_even :
    gcd (gcd (poly [0, 1, 2, 3]) (poly [0, 2])) (modulus 12) = poly [0, 1] * poly [0, 1] ∧
      2 * 12 - rank (bicycleX 12 (poly [0, 1, 2, 3]) (poly [0, 2])) -
        rank (bicycleZ 12 (poly [0, 1, 2, 3]) (poly [0, 2])) = 4 := by
  rw [bicycle_dimension (by decide)]; decide +kernel

/-! ## Where the law `k = 2K` stops -/

/-- Equal kernel dimensions are not enough. At `L = 7` the circulant matrices of `1 + t + t³` and
`1 + t² + t³` both have kernels of dimension three, and their two-block code has no logical
qubits. -/
theorem equal_kernels_zero_logical :
    HasDim (Ker (circ 7 (poly [0, 1, 3]))) 3 ∧ HasDim (Ker (circ 7 (poly [0, 2, 3]))) 3 ∧
      2 * 7 - rank (bicycleX 7 (poly [0, 1, 3]) (poly [0, 2, 3])) -
        rank (bicycleZ 7 (poly [0, 1, 3]) (poly [0, 2, 3])) = 0 := by
  have h1 := hasDim_ker_circ (L := 7) (by decide) (poly [0, 1, 3])
  have h2 := hasDim_ker_circ (L := 7) (by decide) (poly [0, 2, 3])
  rw [show deg (gcd (poly [0, 1, 3]) (modulus 7)) = 3 by decide +kernel] at h1
  rw [show deg (gcd (poly [0, 2, 3]) (modulus 7)) = 3 by decide +kernel] at h2
  refine ⟨h1, h2, ?_⟩
  rw [bicycle_dimension (by decide)]; decide +kernel

/-- One matrix used twice is not enough either. The two by two diagonal matrix with both entries
`1 + t` at `L = 3` has a kernel of dimension two, and its lifted product with itself has eight
logical qubits. -/
theorem diagonal_eight_logical :
    HasDim (Ker (expand (reduce 3 (diag 2 fun _ => poly [0, 1])))) 2 ∧
      logicalQubits
        (expand (lpX (reduce 3 (diag 2 fun _ => poly [0, 1])) (reduce 3 (diag 2 fun _ => poly [0, 1]))))
        (expand (lpZ (reduce 3 (diag 2 fun _ => poly [0, 1])) (reduce 3 (diag 2 fun _ => poly [0, 1]))))
        = 8 := by
  refine ⟨?_, (lifted_product_dimension_diagonal (by decide) (.refl _) (.refl _)).trans
    (by decide +kernel)⟩
  have h := kernel_dimension_diagonal (L := 3) (by decide) (n := 2) (.refl (diag 2 fun _ => poly [0, 1]))
  rwa [show sumTo (fun _ => deg (gcd (poly [0, 1]) (modulus 3))) 2 = 2 by decide +kernel] at h

/-! ## The products of the study

The factor has 20 layers of 41 bits. Layer `i` carries `t ^ a + t ^ (-a)` with `a = 13 ^ i` modulo
41, plus one in the weight-eight case. -/

/-- The diagonal entries, without and with the added identity. -/
def factorEntry (e : Bool) (i : Nat) : Poly :=
  poly [13 ^ i % 41, 41 - 13 ^ i % 41] + cons e 0

/-- The factor over the cyclic ring. -/
def factorRing (e : Bool) : Matrix (Fin 20) (Fin 20) (Cyc 41) := layer 41 19 (factorEntry e)

/-- The binary factor with 820 rows and 820 columns. -/
def factor (e : Bool) : Matrix (Fin 20 × Fin 41) (Fin 20 × Fin 41) Bool := expand (factorRing e)

theorem factor_degree : ∀ e : Bool,
    deg (gcd (layeredDet 19 (factorEntry e)) (modulus 41)) = if e then 41 else 40 := by
  decide +kernel

theorem factor_kernel (e : Bool) : HasDim (Ker (factor e)) (if e then 41 else 40) := by
  rw [← factor_degree]
  exact hasDim_ker_factor (by decide) (cyclicPair_layer (by decide) 19 (factorEntry e))

theorem product_qubits (e : Bool) :
    card ((Fin 20 × Fin 41) × (Fin 20 × Fin 41) ⊕ (Fin 20 × Fin 41) × (Fin 20 × Fin 41)) =
      1344800 ∧
    mulMat (lpX (factor e) (transpose (factor e)))
      (transpose (lpZ (factor e) (transpose (factor e)))) = 0 := by
  refine ⟨?_, hypergraph_product_orthogonal _ _⟩
  rw [card_sum, card_prod, card_prod, card_fin, card_fin]

/-- The weight-six product has 3200 logical qubits. -/
theorem product_six : logicalQubits (lpX (factor false) (transpose (factor false)))
    (lpZ (factor false) (transpose (factor false))) = 3200 :=
  hypergraph_product_square (factor_kernel false)

/-- The weight-eight product has 3362 logical qubits. -/
theorem product_eight : logicalQubits (lpX (factor true) (transpose (factor true)))
    (lpZ (factor true) (transpose (factor true))) = 3362 :=
  hypergraph_product_square (factor_kernel true)

/-- The ranks of the check matrices of both products. -/
theorem product_ranks : ∀ e : Bool,
    rank (lpX (factor e) (transpose (factor e))) = (if e then 670719 else 670800) ∧
      rank (lpZ (factor e) (transpose (factor e))) = if e then 670719 else 670800 := by
  intro e
  have h := hypergraph_product_square_ranks (factor_kernel e)
  rw [card_prod, card_fin, card_fin] at h
  cases e
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    have key : 20 * 41 * (20 * 41) = 40 * 40 + 670800 := by decide
    exact ⟨Nat.add_left_cancel (h.1.trans key), Nat.add_left_cancel (h.2.trans key)⟩
  · simp only [↓reduceIte] at h ⊢
    have key : 20 * 41 * (20 * 41) = 41 * 41 + 670719 := by decide
    exact ⟨Nat.add_left_cancel (h.1.trans key), Nat.add_left_cancel (h.2.trans key)⟩

/-- The lifted products of the same factor, with 32800 qubits, have `2 * 40` and `2 * 41` logical
qubits. -/
theorem lifted_factor (e : Bool) :
    logicalQubits (expand (lpX (factorRing e) (transpose (factorRing e))))
      (expand (lpZ (factorRing e) (transpose (factorRing e)))) = if e then 82 else 80 := by
  have h := cyclicPair_layer (L := 41) (by decide) 19 (factorEntry e)
  have h' := cyclicPair_transpose_layer (L := 41) (by decide) 19 (factorEntry e)
  refine (lifted_product_dimension_cyclic (by decide) h h').trans ?_
  rw [common_self, factor_degree]
  cases e <;> rfl

theorem eq_of_add_eq {a r n k : Nat} (h : a + r = n) (key : n = a + k) : r = k :=
  Nat.add_left_cancel (h.trans key)

/-- The ranks of the check matrices of both lifted products. -/
theorem lifted_factor_ranks : ∀ e : Bool,
    rank (expand (lpX (factorRing e) (transpose (factorRing e)))) = (if e then 16359 else 16360) ∧
      rank (expand (lpZ (factorRing e) (transpose (factorRing e)))) =
        if e then 16359 else 16360 := by
  intro e
  have h := lifted_product_ranks_cyclic (A := factorRing e) (B := transpose (factorRing e))
    (by decide)
    (cyclicPair_layer (L := 41) (by decide) 19 (factorEntry e))
    (cyclicPair_transpose_layer (L := 41) (by decide) 19 (factorEntry e))
  rw [common_self, factor_degree, card_fin] at h
  cases e
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact ⟨eq_of_add_eq h.1 (by decide +kernel), eq_of_add_eq h.2 (by decide +kernel)⟩
  · simp only [↓reduceIte] at h ⊢
    exact ⟨eq_of_add_eq h.1 (by decide +kernel), eq_of_add_eq h.2 (by decide +kernel)⟩

/-! ## The rectangular code at `L = 127` -/

section Rectangle
variable {L : Nat} {ι κ : Type} [FinType ι] [FinType κ]

/-- A matrix over the ring with a right inverse has full row rank after expansion. -/
theorem rank_of_right_inverse {M : Matrix ι κ (Cyc L)} {N : Matrix κ ι (Cyc L)}
    (h : mulMat M N = delta) : rank (expand M) = card ι * L := by
  refine (rank_eq_of_im (HasDim.congr hasDim_univ fun y => ⟨fun _ => ?_, fun _ => trivial⟩)).trans
    (by rw [card_prod, card_fin])
  refine ⟨join (mulVec N (blocks y)), ?_⟩
  rw [mulVec_expand, show blocks (join (mulVec N (blocks y))) = mulVec N (blocks y) from rfl,
    mulVec_mulVec, h]
  exact funext fun p => congrFun (sum_delta_mul p.1 (blocks y)) p.2

end Rectangle

/-- The entry of a list at a position, or `d` past its end. -/
def lget {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, i + 1 => lget d l i

/-- Look up an entry of a table of shifts. -/
def entry (t : List (List (Option Nat))) (i j : Nat) : Option Nat := lget none (lget [] t i) j

/-- The polynomial of a shift `s`: its circulant matrix has a one in column `r + s` of row `r`. -/
def shiftPoly (L : Nat) : Option Nat → Poly
  | none => 0
  | some s => X (L - s)

/-- The four by ten matrix of a table. -/
def shiftMatrix (t : List (List (Option Nat))) : Matrix (Fin 4) (Fin 10) (Cyc 127) :=
  fun i j => ofPoly 127 (shiftPoly 127 (entry t i.val j.val))

/-- The shifts of the X checks. -/
def shiftsX : List (List (Option Nat)) :=
  [[none, none, some 87, some 80, some 116, some 121, some 46, some 109, some 115, some 3],
   [some 106, some 43, none, none, some 51, some 57, some 5, some 69, some 92, some 107],
   [some 15, some 84, some 115, some 11, none, none, some 102, some 56, some 101, some 104],
   [some 121, some 104, some 49, some 40, some 70, some 115, none, none, some 21, some 78]]

/-- The shifts of the Z checks. -/
def shiftsZ : List (List (Option Nat)) :=
  [[none, none, some 110, some 103, some 4, some 9, some 85, some 21, some 84, some 99],
   [some 38, some 102, none, none, some 68, some 74, some 125, some 62, some 107, some 122],
   [some 124, some 66, some 52, some 75, none, none, some 11, some 92, some 110, some 113],
   [some 104, some 87, some 23, some 14, some 10, some 55, none, none, some 9, some 66]]

/-- The polynomial whose coefficients are the lowest `n` binary digits of `x`. -/
def ofBits : Nat → Nat → Poly
  | 0, _ => 0
  | n + 1, x => cons (x % 2 == 1) (ofBits n (x / 2))

/-- Right inverse of the X checks, one binary number per entry. -/
def inverseX : List (List Nat) :=
  [[0x5e16e6d2f08ef5419c2dddcc2f1551e,
    0x67304dc805400667bb8ede91d563764c,
    0x2b2c99182a37616408f93c6cb753e09f,
    0x670c15dad076075fb034f15ee8092780],
   [0x1942dddcc2f1551e0bc2dc9a5e11dea8,
    0x3b0ede91d563764cce6093d00a800ccf,
    0x8f93c6cb753e09f56593270546ec2c8,
    0x30b4f15ee8092780ce182bb5a0ec0ebf],
   [0x483ab30a99266fd2a88cba9d832ba432,
    0x6f1605b13d61e63c58c75261a9c86d2d,
    0x370e03c21287b53526c599318cc8fd3c,
    0xe6588c2bf188d9a22d4dac13d79b187],
   [0x329075661d334cdfa55119713b065748,
    0x2dde2c0b6a7ac3cc78b18ea0c35390da,
    0x3c6e1c0784250f6a6a4d8b36631991fa,
    0x71ccb118d7e311b3445a9b5827af363],
   [0x1,
    0x1,
    0x0,
    0x1],
   [0x0,
    0x0,
    0x0,
    0x0],
   [0x1,
    0x1,
    0x1,
    0x0],
   [0x0,
    0x0,
    0x0,
    0x0],
   [0x0,
    0x0,
    0x0,
    0x0],
   [0x0,
    0x0,
    0x0,
    0x0]]

/-- Right inverse of the Z checks. -/
def inverseZ : List (List Nat) :=
  [[0x28cfa846be9b382f9152614ff0177f8b,
    0x3b1ecdc6da10a101b5fb2a86e69a549a,
    0x72a2ba6b4168d2a08c73d518c4daf856,
    0x711ffc3c1ef807ac38765ed833eb86fa],
   [0x1152604ff0177f8b519f50897d36705f,
    0x35fb2bc6e69a549a763d9b89b4214203,
    0xc73d418c4daf856e54574d682d1a541,
    0x38765ed833eb86fae23ff87c3df00f58],
   [0x4b6bb9500b683ea21625715d5c0eaa94,
    0x2f137027502507de5fc6db42d7e7ad2f,
    0x3e022d1b2409ca7b5a1e1c42d063129f,
    0x303160a0d7bca8ee386834bb3c4edd2b],
   [0x1496d7faa016d07d442c4ae2babc1d55,
    0x2f5e26e84ea04a0fbcbf8db685abcf5a,
    0x1f7c045a36481394f6b43c3885a4c625,
    0x2b6062c941af7951dc70d06976789dba],
   [0x1,
    0x1,
    0x0,
    0x1],
   [0x0,
    0x0,
    0x0,
    0x0],
   [0x1,
    0x1,
    0x1,
    0x0],
   [0x0,
    0x0,
    0x0,
    0x0],
   [0x0,
    0x0,
    0x0,
    0x0],
   [0x0,
    0x0,
    0x0,
    0x0]]

/-- The ten by four matrix of a table of binary numbers. -/
def bitsMatrix (t : List (List Nat)) : Matrix (Fin 10) (Fin 4) (Cyc 127) :=
  fun j i => ofPoly 127 (ofBits 127 (lget 0 (lget [] t j.val) i.val))

/-- The product of two matrices of classes is the matrix of classes of the polynomial product. -/
theorem mulMat_ofPoly {L : Nat} (hL : 0 < L) {ι κ μ : Type} [FinType κ] (M : Matrix ι κ Poly)
    (N : Matrix κ μ Poly) : mulMat (fun i j => ofPoly L (M i j)) (fun j k => ofPoly L (N j k)) =
      fun i k => ofPoly L (mulMat M N i k) := funext fun i => funext fun k => by
  refine Eq.trans ?_ (map_sum (ofPoly_isAdd hL) _).symm
  exact sum_congr fun j => (ofPoly_mul hL _ _).symm

/-- The kernel check for a right inverse. -/
def checkInverse (t : List (List (Option Nat))) (u : List (List Nat)) : Bool :=
  (finList 4).all fun i => (finList 4).all fun k =>
    decide (rem (sum fun j : Fin 10 => shiftPoly 127 (entry t i.val j.val) *
      ofBits 127 (lget 0 (lget [] u j.val) k.val)) (modulus 127) = delta i k)

theorem ofPoly_of_rem {L : Nat} {p q : Poly} (h : rem p (modulus L) = q) (r : Fin L) :
    ofPoly L p r = coeff q r.val := by rw [← h]; rfl

theorem coeff_delta {L : Nat} {ι : Type} [FinType ι] (i k : ι) (r : Fin L) :
    coeff (delta i k : Poly) r.val = (delta i k : Cyc L) r := by
  by_cases hik : i = k
  · rw [hik, delta_self, delta_self]
    show coeff (X 0) r.val = decide (r.val = 0)
    rw [coeff_X]; exact decide_eq_decide.mpr eq_comm
  · rw [delta_ne hik, delta_ne hik]; rfl

theorem right_inverse_of_check {t : List (List (Option Nat))} {u : List (List Nat)}
    (h : checkInverse t u = true) : mulMat (shiftMatrix t) (bitsMatrix u) = delta := by
  have e1 : shiftMatrix t = fun i j => ofPoly 127 (shiftPoly 127 (entry t i.val j.val)) := rfl
  have e2 : bitsMatrix u =
      fun j i => ofPoly 127 (ofBits 127 (lget 0 (lget [] u j.val) i.val)) := rfl
  rw [e1, e2, mulMat_ofPoly (by decide)]
  refine funext fun i => funext fun k => funext fun r => ?_
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h i (mem_finList i)) k (mem_finList k)
  exact (ofPoly_of_rem (of_decide_eq_true h1) r).trans (coeff_delta i k r)

/-- The X checks of the rectangular code. -/
def rectX : Matrix (Fin 4 × Fin 127) (Fin 10 × Fin 127) Bool := expand (shiftMatrix shiftsX)

/-- The Z checks of the rectangular code. -/
def rectZ : Matrix (Fin 4 × Fin 127) (Fin 10 × Fin 127) Bool := expand (shiftMatrix shiftsZ)

theorem checkInverseX : checkInverse shiftsX inverseX = true := by decide +kernel
theorem checkInverseZ : checkInverse shiftsZ inverseZ = true := by decide +kernel

theorem rank_rectX : rank rectX = 508 :=
  (rank_of_right_inverse (right_inverse_of_check checkInverseX)).trans (by rw [card_fin])

theorem rank_rectZ : rank rectZ = 508 :=
  (rank_of_right_inverse (right_inverse_of_check checkInverseZ)).trans (by rw [card_fin])

/-- The conjugate of the class of a monomial is the class of the opposite monomial. -/
theorem star_shift {L : Nat} (hL : 0 < L) {s : Nat} (hs : s ≤ L) :
    star (ofPoly L (X (L - s))) = ofPoly L (X s) := by
  have h1 := star_X_mul_X hL (L - s)
  have h2 : ofPoly L (X (L - s)) * ofPoly L (X s) = 1 := by
    rw [← ofPoly_mul hL, ← X_add, Nat.sub_add_cancel hs, ← ofPoly_one hL, ofPoly_eq_iff hL]
    exact dvd_refl _
  have h3 := congrArg (star (ofPoly L (X (L - s))) * ·) h2
  have h4 : star (ofPoly L (X (L - s))) * (ofPoly L (X (L - s)) * ofPoly L (X s)) =
      star (ofPoly L (X (L - s))) * 1 := h3
  rw [← mul_assoc, h1, one_mul, mul_one] at h4
  exact h4.symm

/-- The polynomial of the conjugate of a shift. -/
def shiftPolyStar : Option Nat → Poly
  | none => 0
  | some s => X s

theorem star_entry : ∀ o : Option Nat, (∀ s, o = some s → s ≤ 127) →
    star (ofPoly 127 (shiftPoly 127 o)) = ofPoly 127 (shiftPolyStar o)
  | none, _ => by
    show star (ofPoly 127 0) = ofPoly 127 0
    rw [(ofPoly_isAdd (by decide)).map_zero, star_zero]
  | some s, h => star_shift (by decide) (h s rfl)

theorem shift_bound (i : Fin 4) (j : Fin 10) :
    (entry shiftsZ i.val j.val).all (fun s => decide (s ≤ 127)) = true := by
  revert i j; decide

/-- The product of the X checks with the conjugate transpose of the Z checks, over polynomials. -/
def rectProduct (i k : Fin 4) : Poly :=
  mulMat (fun (i : Fin 4) (j : Fin 10) => shiftPoly 127 (entry shiftsX i.val j.val))
    (fun (j : Fin 10) (k : Fin 4) => shiftPolyStar (entry shiftsZ k.val j.val)) i k

theorem rectProduct_zero : ∀ i k : Fin 4, rem (rectProduct i k) (modulus 127) = 0 := by
  decide +kernel

theorem rect_orthogonal : mulMat rectX (transpose rectZ) = 0 := by
  rw [rectX, rectZ, transpose_expand, mulMat_expand]
  have e : adjoint (shiftMatrix shiftsZ) =
      fun j k => ofPoly 127 (shiftPolyStar (entry shiftsZ k.val j.val)) :=
    funext fun j => funext fun k => star_entry _ fun s hs => by
      have := shift_bound k j
      rw [hs] at this
      exact of_decide_eq_true this
  rw [e, show shiftMatrix shiftsX = fun i j => ofPoly 127 (shiftPoly 127 (entry shiftsX i.val j.val))
    from rfl, mulMat_ofPoly (by decide)]
  refine funext fun p => funext fun q => ?_
  show coeff (rem (rectProduct p.1 q.1) (modulus 127)) _ = false
  rw [rectProduct_zero]; rfl

/-- **The rectangular code** with 1270 qubits has 254 logical qubits. -/
theorem rect_dimension : card (Fin 10 × Fin 127) = 1270 ∧ logicalQubits rectX rectZ = 254 ∧
    HasQuotDim (Ker rectX) (Im (transpose rectZ)) 254 := by
  have hn : card (Fin 10 × Fin 127) = 1270 := by rw [card_prod, card_fin, card_fin]
  have h : logicalQubits rectX rectZ = 254 := by
    rw [logicalQubits, hn, rank_rectX, rank_rectZ]
  exact ⟨hn, h, h ▸ (css_dimension rect_orthogonal).2⟩

end QldpcKunneth
