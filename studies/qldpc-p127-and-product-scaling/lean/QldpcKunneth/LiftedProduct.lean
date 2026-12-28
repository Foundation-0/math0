import QldpcKunneth.Cyclic

/-!
# Lifted products

The lifted product of two matrices over a commutative ring with involution, its orthogonality, the
number of logical qubits of a binary CSS code, and the reduction of the lifted-product dimension to
two spaces of matrices killed on both sides.
-/

namespace QldpcKunneth

/-! ## The construction and its orthogonality -/

section Construction
variable {R ι κ ι' κ' : Type} [StarCommRing R] [FinType ι] [FinType κ] [FinType ι'] [FinType κ']

/-- The X checks `[A ⊗ I | I ⊗ B]`. -/
def lpX (A : Matrix ι κ R) (B : Matrix ι' κ' R) : Matrix (ι × ι') (κ × ι' ⊕ ι × κ') R
  | p, .inl q => A p.1 q.1 * delta p.2 q.2
  | p, .inr q => delta p.1 q.1 * B p.2 q.2

/-- The Z checks `[I ⊗ B* | -A* ⊗ I]`, where the star is the conjugate transpose. -/
def lpZ (A : Matrix ι κ R) (B : Matrix ι' κ' R) : Matrix (κ × κ') (κ × ι' ⊕ ι × κ') R
  | p, .inl q => delta p.1 q.1 * adjoint B p.2 q.2
  | p, .inr q => -(adjoint A p.1 q.1 * delta p.2 q.2)

omit [FinType ι] [FinType κ'] in
theorem sum_left (f : κ × ι' → R) (g : κ → R) (k : ι')
    (h : ∀ j k', f (j, k') = delta k k' * g j) : sum f = sum g := by
  rw [sum_prod]
  refine sum_congr fun j => ?_
  rw [sum_congr (h j)]
  exact sum_delta_mul k fun _ => g j

omit [FinType κ] [FinType ι'] in
theorem sum_right (f : ι × κ' → R) (g : κ' → R) (i : ι)
    (h : ∀ i' l, f (i', l) = delta i i' * g l) : sum f = sum g := by
  rw [sum_prod]
  have e : ∀ i', sum (fun l => f (i', l)) = delta i i' * sum g := fun i' => by
    rw [sum_congr (h i'), mul_sum]
  rw [sum_congr e]
  exact sum_delta_mul i fun _ => sum g

/-- **Orthogonality of lifted products.** For every pair of matrices over a commutative ring with
involution, the X checks are orthogonal to the Z checks. -/
theorem lifted_product_orthogonal (A : Matrix ι κ R) (B : Matrix ι' κ' R) :
    mulMat (lpX A B) (adjoint (lpZ A B)) = 0 := funext fun p => funext fun q => by
  have h1 : sum (fun x : κ × ι' => lpX A B p (.inl x) * star (lpZ A B q (.inl x))) =
      A p.1 q.1 * B p.2 q.2 := by
    refine (sum_left _ (fun j => delta q.1 j * (A p.1 j * B p.2 q.2)) p.2 fun j k => ?_).trans
      (sum_delta_mul _ _)
    show A p.1 j * delta p.2 k * star (delta q.1 j * star (B k q.2)) = _
    rw [star_mul, star_star, star_delta]
    by_cases h : p.2 = k
    · rw [h, delta_self]; simp only [mul_one, one_mul, mul_assoc, mul_left_comm, mul_comm]
    · rw [delta_ne h]; simp only [mul_zero, zero_mul]
  have h2 : sum (fun x : ι × κ' => lpX A B p (.inr x) * star (lpZ A B q (.inr x))) =
      -(A p.1 q.1 * B p.2 q.2) := by
    refine (sum_right _ (fun l => delta q.2 l * -(A p.1 q.1 * B p.2 l)) p.1 fun i l => ?_).trans
      (sum_delta_mul _ _)
    show delta p.1 i * B p.2 l * star (-(star (A i q.1) * delta q.2 l)) = _
    rw [star_neg, star_mul, star_star, star_delta, mul_neg, mul_neg, mul_neg]
    by_cases h : p.1 = i
    · rw [h, delta_self]; simp only [mul_one, one_mul, mul_assoc, mul_left_comm, mul_comm]
    · rw [delta_ne h]; simp only [zero_mul]
  show sum (fun x => lpX A B p x * star (lpZ A B q x)) = 0
  rw [sum_sumType, h1, h2, add_neg]

/-! ## Matrices killed on both sides -/

/-- `Z` is killed by `A` acting on its first index and by `B` acting on its second index. -/
def JointKer (A : Matrix ι κ R) (B : Matrix ι' κ' R) (Z : κ × κ' → R) : Prop :=
  (∀ j k, sum (fun l => B k l * Z (j, l)) = 0) ∧ ∀ i l, sum (fun j => A i j * Z (j, l)) = 0

theorem sumType_vec_eq_zero {α β V : Type} [AddMon V] {f : α ⊕ β → V} :
    f = 0 ↔ (∀ a, f (.inl a) = 0) ∧ ∀ b, f (.inr b) = 0 :=
  ⟨fun h => by rw [h]; exact ⟨fun _ => rfl, fun _ => rfl⟩,
    fun h => funext fun x => match x with
      | .inl a => h.1 a
      | .inr b => h.2 b⟩

omit [FinType ι] [FinType ι'] in
theorem ker_adjoint_lpZ [Char2 R] (A : Matrix ι κ R) (B : Matrix ι' κ' R) (Z : κ × κ' → R) :
    mulVec (adjoint (lpZ A B)) Z = 0 ↔ JointKer A B Z := by
  rw [sumType_vec_eq_zero]
  refine and_congr ⟨fun h j k => ?_, fun h x => ?_⟩ ⟨fun h i l => ?_, fun h x => ?_⟩
  all_goals
    first
    | (have e := h (j, k); refine Eq.trans ?_ e; symm)
    | (have e := h (i, l); refine Eq.trans ?_ e; symm)
    | (refine Eq.trans ?_ (h x.1 x.2))
  · refine sum_right _ _ j fun j' l => ?_
    show star (delta j' j * star (B k l)) * Z (j', l) = _
    rw [star_mul, star_star, star_delta, mul_assoc]
    by_cases hj : j = j'
    · rw [hj]
    · rw [delta_ne hj, delta_ne (Ne.symm hj), zero_mul, zero_mul]
  · refine sum_right _ _ x.1 fun j' l => ?_
    show star (delta j' x.1 * star (B x.2 l)) * Z (j', l) = _
    rw [star_mul, star_star, star_delta, mul_assoc]
    by_cases hj : x.1 = j'
    · rw [hj]
    · rw [delta_ne hj, delta_ne (Ne.symm hj), zero_mul, zero_mul]
  · refine sum_left _ _ l fun j l' => ?_
    show star (-(star (A i j) * delta l' l)) * Z (j, l') = _
    rw [star_neg, star_mul, star_star, star_delta, neg_eq]
    by_cases hl : l = l'
    · rw [hl, delta_self, one_mul, mul_one]
    · rw [delta_ne hl, delta_ne (Ne.symm hl), mul_zero, zero_mul, zero_mul]
  · refine sum_left _ _ x.2 fun j l' => ?_
    show star (-(star (A x.1 j) * delta l' x.2)) * Z (j, l') = _
    rw [star_neg, star_mul, star_star, star_delta, neg_eq]
    by_cases hl : x.2 = l'
    · rw [hl, delta_self, one_mul, mul_one]
    · rw [delta_ne hl, delta_ne (Ne.symm hl), mul_zero, zero_mul, zero_mul]

omit [FinType κ] [FinType κ'] in
theorem ker_adjoint_lpX (A : Matrix ι κ R) (B : Matrix ι' κ' R) (Y : ι × ι' → R) :
    mulVec (adjoint (lpX A B)) Y = 0 ↔ JointKer (adjoint A) (adjoint B) Y := by
  rw [sumType_vec_eq_zero]
  have h1 : ∀ (j : κ) (k : ι'), sum (fun p => adjoint (lpX A B) (.inl (j, k)) p * Y p) =
      sum fun i => adjoint A j i * Y (i, k) := fun j k => sum_left _ _ k fun i k' => by
    show star (A i j * delta k' k) * Y (i, k') = _ * (star (A i j) * Y (i, k))
    rw [star_mul, star_delta]
    by_cases hk : k = k'
    · rw [hk, delta_self, one_mul, mul_one]
    · rw [delta_ne hk, delta_ne (Ne.symm hk), mul_zero, zero_mul, zero_mul]
  have h2 : ∀ (i : ι) (l : κ'), sum (fun p => adjoint (lpX A B) (.inr (i, l)) p * Y p) =
      sum fun k => adjoint B l k * Y (i, k) := fun i l => sum_right _ _ i fun i' k => by
    show star (delta i' i * B k l) * Y (i', k) = _ * (star (B k l) * Y (i, k))
    rw [star_mul, star_delta, mul_assoc]
    by_cases hi : i = i'
    · rw [hi]
    · rw [delta_ne hi, delta_ne (Ne.symm hi), zero_mul, zero_mul]
  exact ⟨fun h => ⟨fun i l => (h2 i l).symm.trans (h.2 (i, l)),
      fun j k => (h1 j k).symm.trans (h.1 (j, k))⟩,
    fun h => ⟨fun x => (h1 x.1 x.2).trans (h.2 x.1 x.2), fun x => (h2 x.1 x.2).trans (h.1 x.1 x.2)⟩⟩

end Construction

/-! ## Binary CSS codes -/

section CSS
variable {ρ σ ν : Type} [FinType ρ] [FinType σ] [FinType ν]

/-- The number of logical qubits: qubits minus the ranks of the two check matrices. -/
def logicalQubits (HX : Matrix ρ ν Bool) (HZ : Matrix σ ν Bool) : Nat :=
  card ν - rank HX - rank HZ

/-- For orthogonal checks the subtraction in `logicalQubits` never truncates, and the result is the
dimension of the logical space: cycles of `HX` modulo the row space of `HZ`. -/
theorem css_dimension {HX : Matrix ρ ν Bool} {HZ : Matrix σ ν Bool}
    (h : mulMat HX (transpose HZ) = 0) :
    logicalQubits HX HZ + rank HX + rank HZ = card ν ∧
      HasQuotDim (Ker HX) (Im (transpose HZ)) (logicalQubits HX HZ) := by
  obtain ⟨c, hc, hcr⟩ := rank_nullity HX
  have hz := rank_spec (transpose HZ)
  rw [rank_transpose] at hz
  obtain ⟨k, hk, hq⟩ := quotDim_of_dims hc hz fun x ⟨y, hy⟩ => by
    show mulVec HX x = 0
    rw [← hy, mulVec_mulVec, h]
    exact funext fun _ => (sum_congr fun _ => zero_mul _).trans sum_zero
  have e : k + rank HX + rank HZ = card ν := by rw [Nat.add_right_comm, hk, hcr]
  have hk' : logicalQubits HX HZ = k := by
    rw [logicalQubits, ← e, Nat.add_right_comm, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [hk']
  exact ⟨e, hq⟩

/-- The logical dimension from the dimensions of the relations among the checks. -/
theorem logicalQubits_of_relations {HX : Matrix ρ ν Bool} {HZ : Matrix σ ν Bool}
    (h : mulMat HX (transpose HZ) = 0) {x z : Nat} (hx : HasDim (Ker (transpose HX)) x)
    (hz : HasDim (Ker (transpose HZ)) z) :
    logicalQubits HX HZ + (card ρ + card σ) = card ν + (x + z) := by
  have h1 := rank_add_of_ker hx
  have h2 := rank_add_of_ker hz
  rw [rank_transpose] at h1 h2
  rw [← (css_dimension h).1, ← h1, ← h2]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- With as many checks as qubits, the logical dimension counts the relations among checks. -/
theorem logicalQubits_of_square {HX : Matrix ρ ν Bool} {HZ : Matrix σ ν Bool}
    (h : mulMat HX (transpose HZ) = 0) (hn : card ρ + card σ = card ν) {x z : Nat}
    (hx : HasDim (Ker (transpose HX)) x) (hz : HasDim (Ker (transpose HZ)) z) :
    logicalQubits HX HZ = x + z := by
  have := logicalQubits_of_relations h hx hz
  rw [hn, Nat.add_comm] at this
  exact Nat.add_left_cancel this

end CSS

/-! ## Binary expansion of a matrix over the cyclic ring -/

section Expand
variable {L : Nat} {ι κ μ : Type} [FinType κ]

/-- Replace every entry by its circulant matrix. -/
def expand (M : Matrix ι κ (Cyc L)) : Matrix (ι × Fin L) (κ × Fin L) Bool :=
  fun p q => (M p.1 q.1).circulant p.2 q.2

/-- Group a binary vector into blocks of length `L`. -/
def blocks (v : κ × Fin L → Bool) : κ → Cyc L := fun j r => v (j, r)

/-- Join blocks of length `L` into one binary vector. -/
def join (v : κ → Cyc L) : κ × Fin L → Bool := fun q => v q.1 q.2

omit [FinType κ] in
theorem blocks_isAdd : IsAdd (blocks (L := L) (κ := κ)) := ⟨fun _ _ => rfl, rfl⟩
omit [FinType κ] in
theorem join_isAdd : IsAdd (join (L := L) (κ := κ)) := ⟨fun _ _ => rfl, rfl⟩

theorem mulVec_expand (M : Matrix ι κ (Cyc L)) (v : κ × Fin L → Bool) :
    mulVec (expand M) v = join (mulVec M (blocks v)) := funext fun p => by
  show sum (fun q => expand M p q * v q) = sum (fun j => M p.1 j * blocks v j) p.2
  rw [sum_prod]
  exact (map_sum (h := fun x : Cyc L => x p.2) ⟨fun _ _ => rfl, rfl⟩ fun j => M p.1 j * blocks v j).symm

omit [FinType κ] in
theorem transpose_expand (M : Matrix ι κ (Cyc L)) : transpose (expand M) = expand (adjoint M) :=
  funext fun p => funext fun q =>
    congrFun (congrFun (Cyc.circulant_transpose (M q.1 p.1)) p.2) q.2

theorem mulMat_expand (M : Matrix ι κ (Cyc L)) (N : Matrix κ μ (Cyc L)) :
    mulMat (expand M) (expand N) = expand (mulMat M N) := funext fun p => funext fun q => by
  show sum (fun x => expand M p x * expand N x q) = _
  rw [sum_prod]
  refine Eq.trans (sum_congr fun j => ?_)
    (map_sum (h := fun x : Cyc L => x.circulant p.2 q.2) ⟨fun _ _ => rfl, rfl⟩ _).symm
  exact congrFun (congrFun (Cyc.circulant_mul (M p.1 j) (N j q.1)) p.2) q.2

theorem ker_expand (M : Matrix ι κ (Cyc L)) (v : κ × Fin L → Bool) :
    Ker (expand M) v ↔ mulVec M (blocks v) = 0 := by
  show mulVec (expand M) v = 0 ↔ _
  rw [mulVec_expand]
  exact ⟨fun h => funext fun i => funext fun r => congrFun h (i, r), fun h => by rw [h]; rfl⟩

/-- The kernel of an expansion has the dimension of the kernel over the ring. -/
theorem hasDim_ker_expand {M : Matrix ι κ (Cyc L)} {S : (κ → Cyc L) → Prop} {d : Nat}
    (h : HasDim S d) (hS : ∀ v, mulVec M v = 0 ↔ S v) : HasDim (Ker (expand M)) d :=
  h.equiv join_isAdd blocks_isAdd
    (fun x hx => ⟨(ker_expand M _).mpr ((hS x).mpr hx), rfl⟩)
    fun y hy => ⟨(hS _).mp ((ker_expand M y).mp hy), rfl⟩

/-- **Orthogonality of the binary code** of any lifted product over the cyclic ring. -/
theorem lifted_product_binary_orthogonal {ι κ ι' κ' : Type} [FinType ι] [FinType κ] [FinType ι']
    [FinType κ'] (A : Matrix ι κ (Cyc L)) (B : Matrix ι' κ' (Cyc L)) :
    mulMat (expand (lpX A B)) (transpose (expand (lpZ A B))) = 0 := by
  rw [transpose_expand, mulMat_expand, lifted_product_orthogonal]; rfl

/-- **Lifted-product dimension, general form.** The relations among the X checks and among the Z
checks are matrices killed on both sides, and their dimensions determine the logical dimension. -/
theorem lifted_product_dimension {ι κ ι' κ' : Type} [FinType ι] [FinType κ] [FinType ι']
    [FinType κ'] (A : Matrix ι κ (Cyc L)) (B : Matrix ι' κ' (Cyc L)) {x z : Nat}
    (hx : HasDim (JointKer (adjoint A) (adjoint B)) x) (hz : HasDim (JointKer A B) z) :
    logicalQubits (expand (lpX A B)) (expand (lpZ A B)) +
        (card ι * card ι' + card κ * card κ') * L =
      (card κ * card ι' + card ι * card κ') * L + (x + z) := by
  have h := logicalQubits_of_relations (lifted_product_binary_orthogonal A B) (x := x) (z := z)
    (by rw [transpose_expand]; exact hasDim_ker_expand hx (ker_adjoint_lpX A B))
    (by rw [transpose_expand]; exact hasDim_ker_expand hz (ker_adjoint_lpZ A B))
  simp only [card_prod, card_sum, card_fin, ← Nat.add_mul] at h
  exact h

end Expand

end QldpcKunneth
