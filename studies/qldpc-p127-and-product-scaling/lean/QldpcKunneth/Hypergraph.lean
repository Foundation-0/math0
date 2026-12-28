import QldpcKunneth.LiftedProduct

/-!
# Hypergraph products

Over the field with two elements the lifted product is the hypergraph product. The matrices killed
on both sides form the tensor product of the two kernels, which gives the Künneth formula for the
logical dimension.
-/

namespace QldpcKunneth

variable {ι κ ι' κ' : Type} [FinType ι] [FinType κ] [FinType ι'] [FinType κ']

omit [FinType ι] [FinType κ] in
omit [FinType ι'] in
/-- Matrices with columns in the span of `l` and rows in the kernel of `B`. -/
theorem hasDim_tensor (B : Matrix ι' κ' Bool) {b : Nat} (hB : HasDim (Ker B) b)
    [DecidableEq (κ → Bool)] : ∀ l : List (κ → Bool), Indep l →
    HasDim (fun Z : κ × κ' → Bool => (∀ k, Span l fun j => Z (j, k)) ∧
      ∀ j, Ker B fun k => Z (j, k)) (l.length * b)
  | [], _ => by
    rw [List.length_nil, Nat.zero_mul]
    refine hasDim_zero.congr fun Z => ⟨fun h => ?_, fun h => ?_⟩
    · rw [show Z = 0 from h]
      exact ⟨fun _ => rfl, fun _ => (mulVec_isAdd B).map_zero⟩
    · exact funext fun p => congrFun (h.1 p.2) p.1
  | c :: l, hi => by
    have ih := (hasDim_tensor B hB l hi.2).prod hB
    rw [List.length_cons, Nat.succ_mul]
    let f : (κ × κ' → Bool) × (κ' → Bool) → (κ × κ' → Bool) :=
      fun p q => p.1 q + c q.1 * p.2 q.2
    have hf : IsAdd f := IsAdd.of_add fun x y => funext fun q => by
      show x.1 q + y.1 q + c q.1 * (x.2 q.2 + y.2 q.2) = _
      rw [mul_add, add_swap]; rfl
    have hsm : ∀ (t : Bool) (z : κ → Bool), (fun j => z j + c j * t) = if t then z + c else z := by
      intro t z
      cases t
      · exact funext fun j => (congrArg _ (mul_zero _)).trans (add_zero _)
      · exact funext fun j => congrArg _ (mul_one _)
    refine (ih.map hf fun x hx h0 => ?_).congr fun Z => ⟨?_, fun hZ => ?_⟩
    · have h2 : x.2 = 0 := funext fun k => by
        have e : (fun j => x.1 (j, k) + c j * x.2 k) = 0 := funext fun j => congrFun h0 (j, k)
        rw [hsm] at e
        cases ht : x.2 k with
        | false => rfl
        | true =>
          rw [ht] at e
          have e' : (fun j => x.1 (j, k)) = c := eq_of_add_eq_zero e
          exact absurd (e' ▸ hx.1.1 k) hi.1
      refine Prod.ext (funext fun q => ?_) h2
      have := congrFun h0 q
      rw [show f x q = x.1 q + c q.1 * x.2 q.2 from rfl, h2] at this
      rwa [show c q.1 * (0 : κ' → Bool) q.2 = 0 from mul_zero _, add_zero] at this
    · rintro ⟨x, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨fun k => ?_, fun j => ?_⟩
      · show Span (c :: l) fun j => x.1 (j, k) + c j * x.2 k
        rw [hsm]
        cases x.2 k with
        | false => exact Or.inl (h1 k)
        | true => exact span_add (Or.inl (h1 k)) (span_head c l)
      · show mulVec B ((fun k => x.1 (j, k)) + fun k => c j * x.2 k) = 0
        rw [(mulVec_isAdd B).map_add, show mulVec B (fun k => x.1 (j, k)) = 0 from h2 j, zero_add]
        cases c j with
        | false =>
          rw [show (fun k => false * x.2 k) = 0 from funext fun k => zero_mul _]
          exact (mulVec_isAdd B).map_zero
        | true =>
          rw [show (fun k => true * x.2 k) = x.2 from funext fun k => one_mul _]
          exact h3
    · let t : κ' → Bool := fun k => !inSpan l fun j => Z (j, k)
      let W : κ × κ' → Bool := fun q => Z q + c q.1 * t q.2
      have hW : ∀ k, Span l fun j => W (j, k) := fun k => by
        show Span l fun j => Z (j, k) + c j * t k
        rw [hsm]
        show Span l (if (!inSpan l fun j => Z (j, k)) then _ else _)
        cases hs : inSpan l fun j => Z (j, k) with
        | true => exact inSpan_iff.mp hs
        | false =>
          refine (hZ.1 k).resolve_left fun h => ?_
          rw [inSpan_iff.mpr h] at hs; exact nomatch hs
      have ht : Ker B t := funext fun i => by
        cases hv : mulVec B t i with
        | false => rfl
        | true =>
          refine absurd ?_ hi.1
          have e : (sum fun k => fun j => B i k * W (j, k)) = c := funext fun j => by
            rw [sum_apply]
            show sum (fun k => B i k * (Z (j, k) + c j * t k)) = _
            have h0 : sum (fun k => B i k * Z (j, k)) = 0 := congrFun (hZ.2 j) i
            have h1 : sum (fun k => B i k * t k) = true := hv
            simp only [mul_add, sum_add, mul_left_comm (B i _) (c j), ← mul_sum]
            rw [h0, h1, zero_add]; exact mul_one _
          rw [← e]
          have hl : ∀ m : List κ', Span l (listSum (fun k => fun j => B i k * W (j, k)) m) := by
            intro m
            induction m with
            | nil => exact span_zero l
            | cons k m ihm =>
              refine span_add ?_ ihm
              show Span l fun j => B i k * W (j, k)
              cases B i k with
              | false =>
                rw [show (fun j => false * W (j, k)) = 0 from funext fun j => zero_mul _]
                exact span_zero l
              | true =>
                rw [show (fun j => true * W (j, k)) = fun j => W (j, k) from
                  funext fun j => one_mul _]
                exact hW k
          exact hl _
      refine ⟨(W, t), ⟨⟨hW, fun j => ?_⟩, ht⟩, funext fun q => ?_⟩
      · show mulVec B ((fun k => Z (j, k)) + fun k => c j * t k) = 0
        rw [(mulVec_isAdd B).map_add, show mulVec B (fun k => Z (j, k)) = 0 from hZ.2 j, zero_add]
        cases c j with
        | false =>
          rw [show (fun k => false * t k) = 0 from funext fun k => zero_mul _]
          exact (mulVec_isAdd B).map_zero
        | true =>
          rw [show (fun k => true * t k) = t from funext fun k => one_mul _]
          exact ht
      · show Z q + c q.1 * t q.2 + c q.1 * t q.2 = Z q
        exact add_self_right _ _

omit [FinType ι] in
omit [FinType ι'] in
/-- Over a field, the matrices killed on both sides have the product dimension. -/
theorem hasDim_jointKer {A : Matrix ι κ Bool} {B : Matrix ι' κ' Bool} {a b : Nat}
    (hA : HasDim (Ker A) a) (hB : HasDim (Ker B) b) : HasDim (JointKer A B) (a * b) := by
  obtain ⟨l, rfl, hi, hs⟩ := hA
  refine (hasDim_tensor B hB l hi).congr fun Z => ?_
  constructor
  · exact fun h => ⟨fun j k => congrFun (h.2 j) k, fun i k => congrFun ((hs _).mpr (h.1 k)) i⟩
  · exact fun h => ⟨fun k => (hs _).mp (funext fun i => h.2 i k), fun j => funext fun k => h.1 j k⟩

/-- Orthogonality of the hypergraph product. -/
theorem hypergraph_product_orthogonal (A : Matrix ι κ Bool) (B : Matrix ι' κ' Bool) :
    mulMat (lpX A B) (transpose (lpZ A B)) = 0 := lifted_product_orthogonal A B

/-- **Künneth formula.** The logical dimension of the hypergraph product of any two binary matrices
is `dim ker A * dim ker Bᵀ + dim ker Aᵀ * dim ker B`. -/
theorem hypergraph_product_dimension {A : Matrix ι κ Bool} {B : Matrix ι' κ' Bool}
    {a b a' b' : Nat} (hA : HasDim (Ker A) a) (hB : HasDim (Ker B) b)
    (hA' : HasDim (Ker (transpose A)) a') (hB' : HasDim (Ker (transpose B)) b') :
    logicalQubits (lpX A B) (lpZ A B) = a * b' + a' * b := by
  have h := logicalQubits_of_relations (hypergraph_product_orthogonal A B)
    ((hasDim_jointKer hA' hB').congr fun Y => (ker_adjoint_lpX A B Y).symm)
    ((hasDim_jointKer hA hB).congr fun Z => (ker_adjoint_lpZ A B Z).symm)
  have r1 := rank_add_of_ker hA
  have r2 := rank_add_of_ker hB
  have r3 := rank_add_of_ker hA'
  have r4 := rank_add_of_ker hB'
  rw [rank_transpose] at r3 r4
  rw [card_prod, card_prod, card_sum, card_prod, card_prod, ← r1, ← r2, ← r3, ← r4] at h
  generalize logicalQubits (lpX A B) (lpZ A B) = k at h ⊢
  generalize rank A = r at h
  generalize rank B = s at h
  refine Nat.add_right_cancel (h.trans ?_)
  simp only [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The square case: a square matrix with kernel dimension `K` and its transpose give `2 K²`. -/
theorem hypergraph_product_square {A : Matrix ι ι Bool} {K : Nat} (hA : HasDim (Ker A) K) :
    logicalQubits (lpX A (transpose A)) (lpZ A (transpose A)) = 2 * K ^ 2 := by
  have h1 := rank_add_of_ker hA
  have hA' : HasDim (Ker (transpose A)) K := ker_of_rank _ (by rw [rank_transpose]; exact h1)
  rw [hypergraph_product_dimension hA hA' hA' hA, ← Nat.two_mul, Nat.pow_succ, Nat.pow_one]

/-- The ranks in the square case: each check matrix has `K²` relations. -/
theorem hypergraph_product_square_ranks {A : Matrix ι ι Bool} {K : Nat} (hA : HasDim (Ker A) K) :
    K * K + rank (lpX A (transpose A)) = card ι * card ι ∧
      K * K + rank (lpZ A (transpose A)) = card ι * card ι := by
  have h1 := rank_add_of_ker hA
  have hA' : HasDim (Ker (transpose A)) K := ker_of_rank _ (by rw [rank_transpose]; exact h1)
  have hx := rank_add_of_ker (M := transpose (lpX A (transpose A)))
    ((hasDim_jointKer hA' hA).congr fun Y => (ker_adjoint_lpX A (transpose A) Y).symm)
  have hz := rank_add_of_ker (M := transpose (lpZ A (transpose A)))
    ((hasDim_jointKer hA hA').congr fun Z => (ker_adjoint_lpZ A (transpose A) Z).symm)
  rw [rank_transpose, card_prod] at hx hz
  exact ⟨hx, hz⟩

end QldpcKunneth
