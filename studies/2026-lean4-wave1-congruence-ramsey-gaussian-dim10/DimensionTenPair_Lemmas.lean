import Mathlib

namespace OAI

noncomputable section
open scoped Matrix ComplexOrder
open Matrix Complex
namespace DimensionTen

def blocksZ : Fin 4 → Matrix (Fin 6) (Fin 4) ℤ :=
  ![ ![ ![6,0,0,0], ![0,6,0,0], ![0,0,6,0], ![0,0,0,6], ![0,0,0,0], ![0,0,0,0] ],
     ![ ![-12,0,0,0], ![0,-6,0,0], ![0,0,6,0], ![0,0,0,12], ![-6,0,6,6], ![-6,-6,6,0] ],
     ![ ![0,6,-2,0], ![6,6,0,2], ![-2,0,10,0], ![0,2,0,24], ![0,0,0,6], ![0,-6,6,-6] ],
     ![ ![0,0,-4,-3], ![0,-2,-3,-4], ![-4,-3,11,6], ![-3,-4,6,25], ![6,6,0,0], ![0,-6,6,6] ] ]

def blocks (i : Fin 4) : Matrix (Fin 6) (Fin 4) ℂ :=
  (blocksZ i).map (Int.castRingHom ℂ)

def pencilMap (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, A i j • ((blocks i)ᵀ * blocks j)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def IsComplexLinear {a b : ℕ} (F : Mat a → Mat b) : Prop :=
  (∀ A B, F (A + B) = F A + F B) ∧
  (∀ (c : ℂ) A, F (c • A) = c • F A)

def amplify {a b : ℕ} (F : Mat a → Mat b) (k : ℕ)
    (X : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ) :
    Matrix (Fin k × Fin b) (Fin k × Fin b) ℂ :=
  fun u v => F (fun i j => X (u.1, i) (v.1, j)) u.2 v.2

def CompletelyPositive {a b : ℕ} (F : Mat a → Mat b) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ X : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ,
    X.PosSemidef → (amplify F k X).PosSemidef

def PPT {a b : ℕ} (F : Mat a → Mat b) : Prop :=
  IsComplexLinear F ∧ CompletelyPositive F ∧
    CompletelyPositive (fun X => (F X)ᵀ)

def separable {a b : ℕ} (X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) : Prop :=
  ∃ r : ℕ, ∃ A : Fin r → Mat a, ∃ B : Fin r → Mat b,
    (∀ i, (A i).PosSemidef ∧ (B i).PosSemidef) ∧
    X = ∑ i, Matrix.kronecker (A i) (B i)

def EntanglementBreaking {a b : ℕ} (F : Mat a → Mat b) : Prop :=
  CompletelyPositive F ∧
  ∀ k : ℕ, 0 < k → ∀ X : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ,
    X.PosSemidef → separable (amplify F k X)

def choi {a b : ℕ} (F : Mat a → Mat b) :
    Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ :=
  fun u v => F (Matrix.single u.1 v.1 1) u.2 v.2

def tensorMap {a b c d : ℕ} (F : Mat a → Mat b) (G : Mat c → Mat d)
    (X : Matrix (Fin a × Fin c) (Fin a × Fin c) ℂ) :
    Matrix (Fin b × Fin d) (Fin b × Fin d) ℂ :=
  ∑ i : Fin c, ∑ j : Fin c,
    Matrix.kronecker (F (fun a b => X (a, i) (b, j))) (G (Matrix.single i j 1))

def hsAdjoint {a b : ℕ} (F : Mat a → Mat b) (Y : Mat b) : Mat a :=
  fun i j => ∑ u : Fin b, ∑ v : Fin b, star (F (Matrix.single i j 1) u v) * Y u v

def symmetricPairs : Fin 10 → Fin 4 × Fin 4 :=
  ![(0,0), (0,1), (0,2), (0,3), (1,1), (1,2), (1,3), (2,2), (2,3), (3,3)]

def exteriorPairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def symmetricIsometry : Matrix (Fin 4 × Fin 4) (Fin 10) ℂ :=
  fun ij a =>
    let p := (symmetricPairs a).1
    let q := (symmetricPairs a).2
    if p = q then (if ij = (p,p) then 1 else 0)
    else ((if ij = (p,q) then 1 else 0) + (if ij = (q,p) then 1 else 0)) /
      (Real.sqrt 2 : ℂ)

def exteriorIsometry : Matrix (Fin 4 × Fin 4) (Fin 6) ℂ :=
  fun ij a =>
    let p := (exteriorPairs a).1
    let q := (exteriorPairs a).2
    ((if ij = (p,q) then 1 else 0) - (if ij = (q,p) then 1 else 0)) /
      (Real.sqrt 2 : ℂ)

def hodgeComplement : Mat 6 :=
  ![ ![0,0,0,0,0,1], ![0,0,0,0,-1,0], ![0,0,0,1,0,0],
     ![0,0,1,0,0,0], ![0,-1,0,0,0,0], ![1,0,0,0,0,0] ]

def firstSix : Matrix (Fin 10) (Fin 6) ℂ :=
  fun i j => if i.val = j.val then 1 else 0

def exteriorMap (A : Mat 10) : Mat 6 :=
  exteriorIsometryᴴ *
    tensorMap pencilMap pencilMap (symmetricIsometry * A * symmetricIsometryᴴ) *
      exteriorIsometry

def complementaryMap (A : Mat 10) : Mat 6 :=
  hodgeComplement * (exteriorMap A)ᵀ * hodgeComplementᴴ

def phiOne (A : Mat 10) : Mat 10 :=
  firstSix * exteriorMap Aᵀ * firstSixᴴ

def phiTwo (B : Mat 10) : Mat 10 :=
  hsAdjoint complementaryMap (firstSixᴴ * B * firstSix)

def compositeChoi : Matrix (Fin 10 × Fin 10) (Fin 10 × Fin 10) ℂ :=
  choi (phiTwo ∘ phiOne)

def productVector {a b : ℕ} (u : Fin a → ℂ) (v : Fin b → ℂ) : Fin a × Fin b → ℂ :=
  fun ij => u ij.1 * v ij.2

/- uncompiled_source. General reductions for the specified pair. -/
namespace PairLemmas

variable {a b : ℕ} {ι : Type} [Fintype ι]

def krausMap (K : ι → Matrix (Fin b) (Fin a) ℂ) (X : Mat a) : Mat b :=
  ∑ r, K r * X * (K r)ᴴ

theorem linear_kraus (K : ι → Matrix (Fin b) (Fin a) ℂ) :
    IsComplexLinear (krausMap K) := by
  constructor
  · intro X Y
    simp only [krausMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  · intro c X
    simp only [krausMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem amplify_conjugation (L : Matrix (Fin b) (Fin a) ℂ) (k : ℕ)
    (X : Matrix (Fin k × Fin a) (Fin k × Fin a) ℂ) :
    amplify (fun Y : Mat a => L * Y * Lᴴ) k X =
      Matrix.kronecker (1 : Mat k) L * X * (Matrix.kronecker (1 : Mat k) L)ᴴ := by
  apply Matrix.ext
  rintro ⟨i, u⟩ ⟨j, v⟩
  simp only [amplify, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.sum_eq_single i]
    · simp
    · intro t _ h
      simp [Ne.symm h]
    · simp
  · intro t _ h
    simp [Ne.symm h]
  · simp

theorem cp_kraus (K : ι → Matrix (Fin b) (Fin a) ℂ) :
    CompletelyPositive (krausMap K) := by
  intro k _ X hX
  have hs : amplify (krausMap K) k X =
      ∑ r, amplify (fun Y : Mat a => K r * Y * (K r)ᴴ) k X := by
    apply Matrix.ext
    intro i j
    simp only [amplify, krausMap, Matrix.sum_apply]
  rw [hs]
  apply Matrix.posSemidef_sum
  intro r _
  rw [amplify_conjugation]
  exact hX.mul_mul_conjTranspose_same _

theorem ppt_of_symmetric_kraus (K : ι → Matrix (Fin b) (Fin a) ℂ)
    (hs : ∀ X, (krausMap K X)ᵀ = krausMap K X) :
    PPT (krausMap K) := by
  refine ⟨linear_kraus K, cp_kraus K, ?_⟩
  have h : (fun X => (krausMap K X)ᵀ) = krausMap K := funext hs
  rw [h]
  exact cp_kraus K

/-- The product test uses the bilinear dot product. -/
theorem exclude_products {m : ℕ} (hm : 19 ≤ m) (q : Fin m → Fin 10 → ℂ)
    (Z : Matrix (Fin 10 × Fin 10) (Fin 10 × Fin 10) ℂ)
    (hs : ∀ u : Fin 10 → ℂ, u ≠ 0 → ∀ s : Finset (Fin m),
      (∀ r ∈ s, q r ⬝ᵥ u = 0) → s.card ≤ 9)
    (hann : ∀ r w, productVector (q r) (q r) ⬝ᵥ (Z *ᵥ w) = 0) :
    ∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,
      Z *ᵥ w = productVector u v → u = 0 ∨ v = 0 := by
  classical
  intro u v w hw
  by_cases hu : u = 0
  · exact Or.inl hu
  right
  by_contra hv
  have hp (r : Fin m) : q r ⬝ᵥ u = 0 ∨ q r ⬝ᵥ v = 0 := by
    have h := hann r w
    rw [hw] at h
    apply mul_eq_zero.mp
    rw [← h]
    simp only [dotProduct, productVector, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  let U := Finset.univ.filter (fun r => q r ⬝ᵥ u = 0)
  let V := Finset.univ.filter (fun r => q r ⬝ᵥ v = 0)
  have hU := hs u hu U (fun r hr => (Finset.mem_filter.mp hr).2)
  have hV := hs v hv V (fun r hr => (Finset.mem_filter.mp hr).2)
  have hcov : Finset.univ ⊆ U ∪ V := by
    intro r _
    simpa only [U, V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] using hp r
  have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le U V)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem gram_range {α β : Type} [Fintype α] [Fintype β] (T : Matrix α β ℂ) :
    LinearMap.range (T * Tᴴ).mulVecLin = LinearMap.range T.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · exact Matrix.rank_self_mul_conjTranspose T

/-- A separable matrix has a Gram factor with product columns. -/
theorem not_separable_of_exclusion
    (Z : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) (hne : Z ≠ 0)
    (hexcl : ∀ u : Fin a → ℂ, ∀ v : Fin b → ℂ, ∀ w : Fin a × Fin b → ℂ,
      Z *ᵥ w = productVector u v → u = 0 ∨ v = 0) : ¬ separable Z := by
  classical
  rintro ⟨r, A, B, h, hZ⟩
  choose m x hx using fun i : Fin r => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (h i).1
  choose n y hy using fun i : Fin r => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (h i).2
  let T : Matrix (Fin a × Fin b) (Σ i : Fin r, Fin (m i) × Fin (n i)) ℂ :=
    fun p t => productVector (x t.1 t.2.1) (y t.1 t.2.2) p
  have hT : Z = T * Tᴴ := by
    rw [hZ]
    apply Matrix.ext
    rintro ⟨i, u⟩ ⟨j, v⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, hx, hy, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma,
      Fintype.sum_prod_type, T, productVector, star_mul]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _
    refine Finset.sum_congr rfl ?_
    intro l _
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  have hr : LinearMap.range Z.mulVecLin = LinearMap.range T.mulVecLin := by
    rw [hT, gram_range]
  have hzero : T = 0 := by
    apply Matrix.ext
    intro p t
    have hmem : T.col t ∈ LinearMap.range Z.mulVecLin := by
      rw [hr, Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨t, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    change Z *ᵥ w = productVector (x t.1 t.2.1) (y t.1 t.2.2) at hw
    change x t.1 t.2.1 p.1 * y t.1 t.2.2 p.2 = 0
    rcases hexcl _ _ w hw with hx0 | hy0
    · simp [hx0]
    · simp [hy0]
  apply hne
  rw [hT, hzero, Matrix.zero_mul]

theorem separable_choi_of_eb (F : Mat a → Mat b) (ha : 0 < a)
    (h : EntanglementBreaking F) : separable (choi F) := by
  let d : Fin a × Fin a → ℂ := fun ij => if ij.1 = ij.2 then 1 else 0
  have hblock (i j : Fin a) :
      ((fun p q => Matrix.vecMulVec d (star d) (i, p) (j, q)) : Mat a) =
        Matrix.single i j 1 := by
    apply Matrix.ext
    intro p q
    by_cases hi : i = p <;> by_cases hj : j = q <;>
      simp [Matrix.vecMulVec_apply, d, Matrix.single_apply, hi, hj]
  have heq : amplify F a (Matrix.vecMulVec d (star d)) = choi F := by
    apply Matrix.ext
    rintro ⟨i, u⟩ ⟨j, v⟩
    change F (fun p q => Matrix.vecMulVec d (star d) (i, p) (j, q)) u v =
      F (Matrix.single i j 1) u v
    rw [hblock]
  rw [← heq]
  exact h.2 a ha _ (Matrix.posSemidef_vecMulVec_self_star d)

theorem not_eb_of_exclusion (F : Mat a → Mat b) (ha : 0 < a) (hne : choi F ≠ 0)
    (hexcl : ∀ u : Fin a → ℂ, ∀ v : Fin b → ℂ, ∀ w : Fin a × Fin b → ℂ,
      choi F *ᵥ w = productVector u v → u = 0 ∨ v = 0) : ¬ EntanglementBreaking F :=
  fun h => not_separable_of_exclusion (choi F) hne hexcl (separable_choi_of_eb F ha h)

/-- Any ten vanishing tests would give a nonsingular matrix with a nonzero kernel. -/
theorem nine_zeros_of_det {m : ℕ} (q : Fin m → Fin 10 → ℂ)
    (hdet : ∀ e : Fin 10 → Fin m, Function.Injective e →
      (Matrix.of (fun i => q (e i))).det ≠ 0) :
    ∀ u : Fin 10 → ℂ, u ≠ 0 → ∀ s : Finset (Fin m),
      (∀ r ∈ s, q r ⬝ᵥ u = 0) → s.card ≤ 9 := by
  intro u hu s hs
  by_contra h
  have hc : Fintype.card (Fin 10) ≤ s.card := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hc
  apply hu
  apply Matrix.eq_zero_of_mulVec_eq_zero (hdet e e.injective)
  funext i
  change q (e i) ⬝ᵥ u = 0
  exact hs (e i) (he ⟨i, rfl⟩)

/-- Bilinear tests on the columns propagate to the entire Gram range. -/
theorem annihilate_gram {α : Type} [Fintype α] (T : Matrix α ι ℂ)
    (z : α → ℂ) (h : ∀ t, z ⬝ᵥ T.col t = 0) (w : α → ℂ) :
    z ⬝ᵥ ((T * Tᴴ) *ᵥ w) = 0 := by
  have hz : z ᵥ* T = 0 := by
    funext t
    rw [Matrix.vecMul_apply]
    exact h t
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hz, zero_dotProduct]

/-- The first coordinate of a Choi index is the input coordinate. -/
def choiFactor (K : ι → Matrix (Fin b) (Fin a) ℂ) : Matrix (Fin a × Fin b) ι ℂ :=
  Matrix.of fun (p : Fin a × Fin b) t => K t p.2 p.1

theorem choi_kraus (K : ι → Matrix (Fin b) (Fin a) ℂ) :
    choi (krausMap K) = choiFactor K * (choiFactor K)ᴴ := by
  apply Matrix.ext
  rintro ⟨i, u⟩ ⟨j, v⟩
  change (∑ t, K t * (Matrix.single i j 1 : Mat a) * (K t)ᴴ) u v =
    (choiFactor K * (choiFactor K)ᴴ) (i, u) (j, v)
  rw [Matrix.sum_apply, Matrix.mul_apply (M := choiFactor K)]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply,
      choiFactor, Matrix.of_apply]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne (1 : ℂ) i j u k hk (K t), zero_mul]
  · simp

theorem choi_kraus_ne_zero (K : ι → Matrix (Fin b) (Fin a) ℂ) (hK : K ≠ 0) :
    choi (krausMap K) ≠ 0 := by
  rw [choi_kraus, ne_eq, Matrix.self_mul_conjTranspose_eq_zero]
  intro h
  apply hK
  funext t
  apply Matrix.ext
  intro u i
  exact congrArg (fun T : Matrix (Fin a × Fin b) ι ℂ => T (i, u) t) h

theorem quadratic_column (K : ι → Mat a) (x : Fin a → ℂ) (t : ι) :
    productVector x x ⬝ᵥ (choiFactor K).col t = x ⬝ᵥ (K t *ᵥ x) := by
  simp only [dotProduct, Fintype.sum_prod_type, productVector, Matrix.col_apply,
    choiFactor, Matrix.of_apply, Matrix.mulVec_apply_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- The remaining inputs are a nonzero Kraus family, the minors and the quadratic tests. -/
theorem kraus_product_obstruction {m : ℕ} (hm : 19 ≤ m) (q : Fin m → Fin 10 → ℂ)
    (K : ι → Mat 10) (hK : K ≠ 0)
    (hdet : ∀ e : Fin 10 → Fin m, Function.Injective e →
      (Matrix.of (fun i => q (e i))).det ≠ 0)
    (htest : ∀ r t, q r ⬝ᵥ (K t *ᵥ q r) = 0) :
    choi (krausMap K) ≠ 0 ∧
    (∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,
      choi (krausMap K) *ᵥ w = productVector u v → u = 0 ∨ v = 0) ∧
    ¬ EntanglementBreaking (krausMap K) := by
  have hn := choi_kraus_ne_zero K hK
  have he := exclude_products hm q (choi (krausMap K)) (nine_zeros_of_det q hdet)
    (by
      intro r w
      rw [choi_kraus]
      exact annihilate_gram (choiFactor K) (productVector (q r) (q r))
        (fun t => (quadratic_column K (q r) t).trans (htest r t)) w)
  exact ⟨hn, he, not_eb_of_exclusion (krausMap K) (by norm_num) hn he⟩


variable {c : ℕ} {κ : Type} [Fintype κ]

theorem comp_kraus (L : κ → Matrix (Fin c) (Fin b) ℂ) (K : ι → Matrix (Fin b) (Fin a) ℂ) :
    krausMap L ∘ krausMap K = krausMap (fun rs : κ × ι => L rs.1 * K rs.2) := by
  funext X
  simp only [Function.comp_apply, krausMap, Fintype.sum_prod_type, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem choi_comp_kraus (L : κ → Matrix (Fin c) (Fin b) ℂ)
    (K : ι → Matrix (Fin b) (Fin a) ℂ) :
    choi (krausMap L ∘ krausMap K) =
      choiFactor (fun rs : κ × ι => L rs.1 * K rs.2) *
        (choiFactor (fun rs : κ × ι => L rs.1 * K rs.2))ᴴ := by
  rw [comp_kraus, choi_kraus]

/-- A certificate interface for the prescribed maps. The matrix identities,
    the nonzero entry and the tests are required inputs. -/
theorem pair_from_certificates {m : ℕ} (hm : 19 ≤ m) (q : Fin m → Fin 10 → ℂ)
    (K : ι → Mat 10) (L : κ → Mat 10)
    (hK : phiOne = krausMap K) (hL : phiTwo = krausMap L)
    (sK : ∀ X, (krausMap K X)ᵀ = krausMap K X)
    (sL : ∀ X, (krausMap L X)ᵀ = krausMap L X)
    (hn : ∃ r s i j, (L r * K s) i j ≠ 0)
    (hdet : ∀ e : Fin 10 → Fin m, Function.Injective e →
      (Matrix.of (fun i => q (e i))).det ≠ 0)
    (htest : ∀ t r s, q t ⬝ᵥ ((L r * K s) *ᵥ q t) = 0) :
    PPT phiOne ∧ PPT phiTwo ∧
      compositeChoi ≠ 0 ∧
      (∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,
        compositeChoi *ᵥ w = productVector u v → u = 0 ∨ v = 0) ∧
      ¬ EntanglementBreaking (phiTwo ∘ phiOne) := by
  unfold compositeChoi
  rw [hK, hL, comp_kraus]
  refine ⟨ppt_of_symmetric_kraus K sK, ppt_of_symmetric_kraus L sL,
    kraus_product_obstruction hm q (fun rs : κ × ι => L rs.1 * K rs.2) ?_
      hdet (fun t rs => htest t rs.1 rs.2)⟩
  obtain ⟨r, s, i, j, h⟩ := hn
  intro he
  exact h (congrArg (fun F : κ × ι → Mat 10 => F (r, s) i j) he)

/- Keep both orders of the two pencil indices. This avoids any choice of
   representatives or square-root cancellation in the positivity proof. -/
set_option maxHeartbeats 1200000

def pencilK (r : Fin 6) : Mat 4 := Matrix.of fun u i => blocks i r u

theorem blocks_real (i : Fin 4) (r : Fin 6) (u : Fin 4) :
    star (blocks i r u) = blocks i r u := by
  change star ((blocksZ i r u : ℤ) : ℂ) = ((blocksZ i r u : ℤ) : ℂ)
  exact star_intCast _

theorem pencil_kraus : pencilMap = krausMap pencilK := by
  funext X
  apply Matrix.ext
  intro u v
  simp only [pencilMap, krausMap, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, pencilK,
    Matrix.of_apply, blocks_real, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Ordinary finite decision checks the 256 integer entries after expanding
    the six summands. All lifting to the complex numbers is separate. -/
theorem pencil_integer :
    ∀ i j u v : Fin 4,
      (∑ r : Fin 6, blocksZ i r v * blocksZ j r u) =
      (∑ r : Fin 6, blocksZ i r u * blocksZ j r v) := by
  simp only [Fin.sum_univ_six]
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem blocks_symmetric (i j : Fin 4) :
    ((blocks i)ᵀ * blocks j)ᵀ = (blocks i)ᵀ * blocks j := by
  apply Matrix.ext
  intro u v
  simp only [Matrix.transpose_apply, Matrix.mul_apply]
  change (∑ r, (blocksZ i r v : ℂ) * (blocksZ j r u : ℂ)) =
    (∑ r, (blocksZ i r u : ℂ) * (blocksZ j r v : ℂ))
  simpa only [Int.cast_sum, Int.cast_mul] using
    congrArg (fun z : ℤ => (z : ℂ)) (pencil_integer i j u v)

theorem pencil_output (X : Mat 4) : (pencilMap X)ᵀ = pencilMap X := by
  simp only [pencilMap, Matrix.transpose_sum, Matrix.transpose_smul, blocks_symmetric]

theorem pencil_input (X : Mat 4) : pencilMap Xᵀ = pencilMap X := by
  calc
    _ = (pencilMap X)ᵀ := by
      simp only [pencilMap, Matrix.transpose_apply, Matrix.transpose_sum, Matrix.transpose_smul,
        Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [Finset.sum_comm]
    _ = _ := pencil_output X

abbrev FourSquare := Fin 4 × Fin 4
abbrev OrderedRows := Fin 6 × Fin 6

def tensorK (r : OrderedRows) : Matrix FourSquare FourSquare ℂ :=
  Matrix.kronecker (pencilK r.1) (pencilK r.2)

def slice (X : Matrix FourSquare FourSquare ℂ) (i j : Fin 4) : Mat 4 :=
  Matrix.of fun a b => X (a, i) (b, j)

theorem slice_sum (X : Matrix FourSquare FourSquare ℂ) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      Matrix.kronecker (slice X i j) (Matrix.single i j 1 : Mat 4)) = X := by
  apply Matrix.ext
  rintro ⟨a, u⟩ ⟨b, v⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp [slice]
    · intro j _ hj
      rw [Matrix.single_apply_of_col_ne u u hj 1, mul_zero]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.single_apply_of_row_ne hi j v 1, mul_zero]
  · simp

theorem tensor_piece (A B : Mat 4) :
    Matrix.kronecker (pencilMap A) (pencilMap B) =
      ∑ r : OrderedRows, tensorK r * Matrix.kronecker A B * (tensorK r)ᴴ := by
  rw [pencil_kraus]
  apply Matrix.ext
  rintro ⟨a, u⟩ ⟨b, v⟩
  simp only [krausMap, tensorK, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.sum_apply, Matrix.kronecker_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem tensor_kraus (X : Matrix FourSquare FourSquare ℂ) :
    tensorMap pencilMap pencilMap X = ∑ r : OrderedRows, tensorK r * X * (tensorK r)ᴴ := by
  change (∑ i : Fin 4, ∑ j : Fin 4, Matrix.kronecker (pencilMap (slice X i j))
    (pencilMap (Matrix.single i j 1))) = _
  simp only [tensor_piece]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl ?_
  intro r _
  simp only [← Matrix.sum_mul, ← Matrix.mul_sum, slice_sum]

theorem tensor_output (X : Matrix FourSquare FourSquare ℂ) :
    (tensorMap pencilMap pencilMap X)ᵀ = tensorMap pencilMap pencilMap X := by
  have h (A B : Mat 4) :
      (Matrix.kronecker (pencilMap A) (pencilMap B))ᵀ =
        Matrix.kronecker (pencilMap A) (pencilMap B) := by
    change Matrix.kronecker (pencilMap A)ᵀ (pencilMap B)ᵀ = _
    rw [pencil_output, pencil_output]
  simp only [tensorMap, Matrix.transpose_sum, h]

theorem tensor_input (X : Matrix FourSquare FourSquare ℂ) :
    tensorMap pencilMap pencilMap Xᵀ = tensorMap pencilMap pencilMap X := by
  have h (i j : Fin 4) : slice Xᵀ i j = (slice X j i)ᵀ := rfl
  have h' (i j : Fin 4) : pencilMap (Matrix.single i j 1) =
      pencilMap (Matrix.single j i 1) := by
    simpa only [Matrix.transpose_single] using pencil_input (Matrix.single j i 1)
  change (∑ i : Fin 4, ∑ j : Fin 4, Matrix.kronecker (pencilMap (slice Xᵀ i j))
    (pencilMap (Matrix.single i j 1))) =
      ∑ i : Fin 4, ∑ j : Fin 4, Matrix.kronecker (pencilMap (slice X i j))
        (pencilMap (Matrix.single i j 1))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [h, pencil_input, h' i j]

theorem symmetric_real : symmetricIsometryᴴ = symmetricIsometryᵀ := by
  apply Matrix.ext
  intro a ij
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, symmetricIsometry]
  split_ifs <;> simp [Complex.star_def]

theorem exterior_real : exteriorIsometryᴴ = exteriorIsometryᵀ := by
  apply Matrix.ext
  intro a ij
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, exteriorIsometry]
  split_ifs <;> simp [Complex.star_def]

theorem first_real : firstSixᴴ = firstSixᵀ := by
  apply Matrix.ext
  intro a i
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, firstSix]
  split_ifs <;> simp

theorem exterior_output (X : Mat 10) : (exteriorMap X)ᵀ = exteriorMap X := by
  simp only [exteriorMap, exterior_real, Matrix.transpose_mul, Matrix.transpose_transpose,
    tensor_output, Matrix.mul_assoc]

theorem exterior_input (X : Mat 10) : exteriorMap Xᵀ = exteriorMap X := by
  have h : symmetricIsometry * Xᵀ * symmetricIsometryᴴ =
      (symmetricIsometry * X * symmetricIsometryᴴ)ᵀ := by
    simp only [symmetric_real, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  unfold exteriorMap
  rw [h, tensor_input]

def exteriorK (r : OrderedRows) : Matrix (Fin 6) (Fin 10) ℂ :=
  exteriorIsometryᴴ * tensorK r * symmetricIsometry

theorem exterior_kraus : exteriorMap = krausMap exteriorK := by
  funext X
  simp only [exteriorMap, tensor_kraus, krausMap, exteriorK, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

def complementK (r : OrderedRows) : Matrix (Fin 6) (Fin 10) ℂ :=
  hodgeComplement * exteriorK r

theorem complement_kraus : complementaryMap = krausMap complementK := by
  funext X
  unfold complementaryMap
  rw [exterior_output, exterior_kraus]
  simp only [krausMap, complementK, Matrix.conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

theorem adjoint_kraus (K : ι → Matrix (Fin b) (Fin a) ℂ) (Y : Mat b) :
    hsAdjoint (krausMap K) Y = krausMap (fun t => (K t)ᴴ) Y := by
  have h (i j : Fin a) (u v : Fin b) :
      krausMap K (Matrix.single i j 1) u v = ∑ t, K t u i * star (K t v j) := by
    change choi (krausMap K) (i, u) (j, v) = _
    rw [choi_kraus, Matrix.mul_apply] <;> rfl
  apply Matrix.ext
  intro i j
  change (∑ u, ∑ v, star (krausMap K (Matrix.single i j 1) u v) * Y u v) =
    (∑ t, (K t)ᴴ * Y * ((K t)ᴴ)ᴴ) i j
  simp only [h, star_sum, star_mul, star_star, Finset.sum_mul, Matrix.sum_apply,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro v _
  refine Finset.sum_congr rfl ?_
  intro u _
  ring

def firstK (r : OrderedRows) : Mat 10 := firstSix * exteriorK r

def secondK (r : OrderedRows) : Mat 10 := (complementK r)ᴴ * firstSixᴴ

theorem first_kraus : phiOne = krausMap firstK := by
  funext X
  simp only [phiOne, exterior_input, exterior_output]
  rw [exterior_kraus]
  simp only [krausMap, firstK, Matrix.conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

theorem second_kraus : phiTwo = krausMap secondK := by
  funext X
  unfold phiTwo
  rw [complement_kraus, adjoint_kraus]
  simp only [krausMap, secondK, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem first_output (X : Mat 10) : (phiOne X)ᵀ = phiOne X := by
  simp only [phiOne, first_real, Matrix.transpose_mul, Matrix.transpose_transpose,
    exterior_output, Matrix.mul_assoc]

theorem second_output (X : Mat 10) : (phiTwo X)ᵀ = phiTwo X := by
  have h (i j : Fin 10) : complementaryMap (Matrix.single j i 1) =
      complementaryMap (Matrix.single i j 1) := by
    have he := exterior_input (Matrix.single i j 1)
    rw [Matrix.transpose_single] at he
    unfold complementaryMap
    rw [he]
  apply Matrix.ext
  intro i j
  simp only [Matrix.transpose_apply, phiTwo, hsAdjoint, h i j]

theorem fixed_ppt : PPT phiOne ∧ PPT phiTwo := by
  constructor
  · rw [first_kraus]
    exact ppt_of_symmetric_kraus firstK (fun X => by rw [← first_kraus, first_output])
  · rw [second_kraus]
    exact ppt_of_symmetric_kraus secondK (fun X => by rw [← second_kraus, second_output])

/- Integer coordinates for the two projections. The common factor in
   weight keeps both orders of a pair in the same family. -/
def alternatingZ (r : OrderedRows) (ij uv : FourSquare) : ℤ :=
  blocksZ ij.1 r.1 uv.1 * blocksZ ij.2 r.2 uv.2 -
    blocksZ ij.1 r.1 uv.2 * blocksZ ij.2 r.2 uv.1

def wedgeZ (r : OrderedRows) : Matrix (Fin 6) (Fin 10) ℤ :=
  Matrix.of fun k i =>
    let p := symmetricPairs i
    let u := exteriorPairs k
    if p.1 = p.2 then alternatingZ r p u
    else alternatingZ r p u + alternatingZ r (p.2, p.1) u

def wedgeC (r : OrderedRows) : Matrix (Fin 6) (Fin 10) ℂ :=
  Matrix.of fun k i => (wedgeZ r k i : ℂ)

def weight (i : Fin 10) : ℂ :=
  (Real.sqrt 2 : ℂ) * (if (symmetricPairs i).1 = (symmetricPairs i).2 then 1
    else (Real.sqrt 2 : ℂ))

def unscale : Mat 10 := Matrix.diagonal fun i => (weight i)⁻¹

theorem weight_ne (i : Fin 10) : weight i ≠ 0 := by
  have h : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  unfold weight
  split_ifs <;> simp [h]

theorem unscale_real : unscaleᴴ = unscale := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp only [unscale, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, weight]
    split_ifs <;> simp [Complex.star_def]
  · simp [unscale, Matrix.diagonal_apply, h, Ne.symm h]

theorem exterior_row (r : OrderedRows) (k : Fin 6) (ij : FourSquare) :
    (exteriorIsometryᴴ * tensorK r) k ij =
      (alternatingZ r ij (exteriorPairs k) : ℂ) / (Real.sqrt 2 : ℂ) := by
  rw [exterior_real, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, exteriorIsometry, div_mul_eq_mul_div, ← Finset.sum_div,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [alternatingZ, Int.cast_sub, Int.cast_mul]
  <;> rfl

theorem exterior_integer (r : OrderedRows) : exteriorK r = wedgeC r * unscale := by
  apply Matrix.ext
  intro k i
  unfold exteriorK unscale
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  obtain ⟨a, b, hab⟩ : ∃ a b, symmetricPairs i = (a, b) :=
    ⟨(symmetricPairs i).1, (symmetricPairs i).2, rfl⟩
  by_cases h : a = b
  · subst b
    simp only [symmetricIsometry, hab, if_pos rfl, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, exterior_row, wedgeC, Matrix.of_apply,
      wedgeZ, weight, div_eq_mul_inv]
  · simp only [symmetricIsometry, hab, if_neg h, ← mul_div_assoc, ← Finset.sum_div, mul_add,
      mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, exterior_row, wedgeC, Matrix.of_apply, wedgeZ, weight,
      Int.cast_add]
    simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem firstSix_isometry : firstSixᴴ * firstSix = 1 := by
  apply Matrix.ext
  intro i j
  let t : Fin 10 := ⟨i.val, by omega⟩
  rw [first_real, Matrix.mul_apply, Finset.sum_eq_single t]
  · simp [Matrix.one_apply, firstSix, t, Fin.ext_iff]
  · intro k _ hk
    have h : k.val ≠ i.val := fun e => hk (Fin.ext e)
    simp [firstSix, h]
  · simp

def testForm (r s : OrderedRows) : Mat 10 :=
  (wedgeC r)ᴴ * hodgeComplementᴴ * wedgeC s

theorem product_formula (r s : OrderedRows) :
    secondK r * firstK s = unscale * testForm r s * unscale := by
  unfold firstK secondK
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc firstSixᴴ firstSix, firstSix_isometry,
    Matrix.one_mul]
  simp only [complementK, exterior_integer, Matrix.conjTranspose_mul, unscale_real,
    testForm, Matrix.mul_assoc]

/-- The two column checks inspect only six integer coordinates each. -/
theorem test_entry : testForm (0, 1) (2, 3) 0 0 = 1296 := by
  have hx : ∀ k : Fin 6, wedgeZ (0, 1) k 0 = if k = 0 then 36 else 0 := by decide
  have hy : ∀ k : Fin 6, wedgeZ (2, 3) k 0 = if k = 5 then 36 else 0 := by decide
  unfold testForm
  rw [Matrix.mul_apply, Finset.sum_eq_single (5 : Fin 6)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 6)]
    · have he : hodgeComplement 5 0 = 1 := rfl
      norm_num [Matrix.conjTranspose_apply, he, wedgeC, hx, hy, Complex.star_def]
    · intro k _ hk
      simp [wedgeC, hx, hk]
    · simp
  · intro k _ hk
    simp [wedgeC, hy, hk]
  · simp

theorem product_entry : (secondK (0, 1) * firstK (2, 3)) 0 0 ≠ 0 := by
  rw [product_formula, unscale, Matrix.mul_diagonal, Matrix.diagonal_mul, test_entry]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (weight_ne _)) (by norm_num))
    (inv_ne_zero (weight_ne _))

theorem fixed_nonzero : compositeChoi ≠ 0 := by
  unfold compositeChoi
  rw [first_kraus, second_kraus, comp_kraus]
  apply choi_kraus_ne_zero
  intro h
  exact product_entry (congrArg (fun F : OrderedRows × OrderedRows → Mat 10 =>
    F ((0, 1), (2, 3)) 0 0) h)

def scaledTest (v : Fin 10 → ℂ) : Fin 10 → ℂ := fun i => weight i * v i

theorem scaled_quadratic (v : Fin 10 → ℂ) (r s : OrderedRows) :
    scaledTest v ⬝ᵥ ((secondK r * firstK s) *ᵥ scaledTest v) =
      v ⬝ᵥ (testForm r s *ᵥ v) := by
  have hl : scaledTest v ᵥ* unscale = v := by
    funext i
    rw [unscale, Matrix.vecMul_diagonal]
    change weight i * v i * (weight i)⁻¹ = v i
    rw [mul_comm (weight i), mul_assoc, mul_inv_cancel₀ (weight_ne i), mul_one]
  have hr : unscale *ᵥ scaledTest v = v := by
    funext i
    rw [unscale, Matrix.mulVec_diagonal]
    exact inv_mul_cancel_left₀ (weight_ne i) _
  rw [product_formula, ← Matrix.mulVec_mulVec, hr, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hl]

theorem scaled_det (v : Fin 10 → Fin 10 → ℂ) (h : (Matrix.of v).det ≠ 0) :
    (Matrix.of (fun i => scaledTest (v i))).det ≠ 0 := by
  have hp : (∏ i : Fin 10, weight i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => weight_ne i
  change (Matrix.of (fun i j => weight j * (Matrix.of v) i j)).det ≠ 0
  rw [Matrix.det_mul_row]
  exact mul_ne_zero hp h

/-- It suffices to give the tests in the unnormalized coordinates. -/
theorem pair_from_tests {m : ℕ} (hm : 19 ≤ m) (v : Fin m → Fin 10 → ℂ)
    (hdet : ∀ e : Fin 10 → Fin m, Function.Injective e →
      (Matrix.of (fun i => v (e i))).det ≠ 0)
    (hzero : ∀ t r s, v t ⬝ᵥ (testForm r s *ᵥ v t) = 0) :
    PPT phiOne ∧ PPT phiTwo ∧ compositeChoi ≠ 0 ∧
      (∀ u w : Fin 10 → ℂ, ∀ z : Fin 10 × Fin 10 → ℂ,
        compositeChoi *ᵥ z = productVector u w → u = 0 ∨ w = 0) ∧
      ¬ EntanglementBreaking (phiTwo ∘ phiOne) := by
  refine pair_from_certificates hm (fun t => scaledTest (v t)) firstK secondK
    first_kraus second_kraus (fun X => by rw [← first_kraus, first_output])
    (fun X => by rw [← second_kraus, second_output])
    ⟨(0, 1), (2, 3), 0, 0, product_entry⟩ ?_ ?_
  · exact fun e he => scaled_det (fun i => v (e i)) (hdet e he)
  · exact fun t r s => (scaled_quadratic (v t) r s).trans (hzero t r s)

variable {E : Type} [Field E]

/-- A full column rank matrix has an invertible ten-row restriction. -/
theorem one_minor (M : Matrix (Fin 20) (Fin 10) E)
    (h : Function.Injective M.mulVecLin) :
    ∃ d : Fin 10 → Fin 20, Function.Injective d ∧
      (Matrix.of (fun i => M (d i))).det ≠ 0 := by
  classical
  obtain ⟨J, a, ha, hs, hi⟩ := exists_linearIndependent' E M.row
  letI : Fintype J := Fintype.ofInjective a ha
  have hc : Fintype.card J = 10 := by
    rw [← finrank_span_eq_card hi, hs, ← M.rank_eq_finrank_span_row,
      Matrix.rank, LinearMap.finrank_range_of_inj h, Module.finrank_pi, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let B := Matrix.of (fun i : Fin 10 => M (a (e i)))
  have hb : LinearIndependent E B.row := hi.comp e e.injective
  have hu : IsUnit B := Matrix.linearIndependent_rows_iff_isUnit.mp hb
  exact ⟨a ∘ e, ha.comp e.injective, ((Matrix.isUnit_iff_isUnit_det B).mp hu).ne_zero⟩

def coeffBlock (P : Fin 10 → Polynomial E) : Matrix (Fin 10) (Fin 10) E :=
  Matrix.of fun j i => (P i).coeff j.val

def evaluations (P : Fin 10 → Polynomial E) (ρ : Fin 20 → E) :
    Matrix (Fin 20) (Fin 10) E := Matrix.of fun t i => (P i).eval (ρ t)

theorem evaluations_injective (P : Fin 10 → Polynomial E) (ρ : Fin 20 → E)
    (hρ : Function.Injective ρ) (hd : ∀ i, (P i).natDegree ≤ 19)
    (hc : (coeffBlock P).det ≠ 0) :
    Function.Injective (evaluations P ρ).mulVecLin := by
  have hker (u : Fin 10 → E) (hu : (evaluations P ρ).mulVecLin u = 0) : u = 0 := by
    let p : Polynomial E := ∑ i, P i * Polynomial.C (u i)
    have hp : p.natDegree ≤ 19 :=
      Polynomial.natDegree_sum_le_of_forall_le Finset.univ
        (fun i => P i * Polynomial.C (u i))
        (fun i _ => (Polynomial.natDegree_mul_C_le _ _).trans (hd i))
    have he (t : Fin 20) : p.eval (ρ t) = 0 := by
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      exact congrFun hu t
    have hz : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hρ he
      (by rw [Fintype.card_fin]; omega)
    apply Matrix.eq_zero_of_mulVec_eq_zero hc
    funext j
    have h := congrArg (fun q : Polynomial E => q.coeff j.val) hz
    simpa only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_zero,
      Matrix.mulVec_apply_eq_sum, coeffBlock, Matrix.of_apply, Pi.zero_apply] using h
  intro u v huv
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, huv, sub_self]

/-- Transport an evaluation determinant before extending scalars to the complex numbers. -/
theorem all_minors (P : Fin 10 → Polynomial E) (ρ : Fin 20 → E) (ιE : E →+* ℂ)
    (hρ : Function.Injective ρ) (hd : ∀ i, (P i).natDegree ≤ 19)
    (hc : (coeffBlock P).det ≠ 0)
    (horb : ∀ d e : Fin 10 → Fin 20, Function.Injective d → Function.Injective e →
      ∃ σ : E ≃+* E, ∀ i j, σ ((P j).eval (ρ (d i))) = (P j).eval (ρ (e i))) :
    ∀ e : Fin 10 → Fin 20, Function.Injective e →
      (Matrix.of (fun i j => ιE ((P j).eval (ρ (e i))))).det ≠ 0 := by
  obtain ⟨d, hdi, hdm⟩ := one_minor _ (evaluations_injective P ρ hρ hd hc)
  intro e he
  obtain ⟨σ, hσ⟩ := horb d e hdi he
  let B := Matrix.of (fun i j => (P j).eval (ρ (d i)))
  let C := Matrix.of (fun i j => (P j).eval (ρ (e i)))
  have hm : σ.mapMatrix B = C := Matrix.ext fun i j => hσ i j
  have hn : σ B.det ≠ 0 := (map_ne_zero σ).mpr hdm
  rw [σ.map_det, hm] at hn
  have hn' := (map_ne_zero ιE).mpr hn
  rw [ιE.map_det] at hn'
  exact hn'

def hodgeZ : Matrix (Fin 6) (Fin 6) ℤ :=
  ![ ![0,0,0,0,0,1], ![0,0,0,0,-1,0], ![0,0,0,1,0,0],
     ![0,0,1,0,0,0], ![0,-1,0,0,0,0], ![1,0,0,0,0,0] ]

theorem hodge_cast (i j : Fin 6) : hodgeComplement i j = (hodgeZ i j : ℂ) := by
  have hz : (0 : ℂ) = ((0 : ℤ) : ℂ) := by norm_num
  have hp : (1 : ℂ) = ((1 : ℤ) : ℂ) := by norm_num
  have hn : (-1 : ℂ) = ((-1 : ℤ) : ℂ) := by norm_num
  fin_cases i <;> fin_cases j <;> first | exact hz | exact hp | exact hn

def testZ (r s : OrderedRows) : Matrix (Fin 10) (Fin 10) ℤ :=
  (wedgeZ r)ᵀ * hodgeZᵀ * wedgeZ s

theorem testForm_integer (r s : OrderedRows) (i j : Fin 10) :
    testForm r s i j = (testZ r s i j : ℂ) := by
  simp only [testForm, testZ, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, wedgeC, Matrix.of_apply, hodge_cast, star_intCast,
    Int.cast_sum, Int.cast_mul]

def formPoly (R : Fin 10 → Polynomial ℤ) (r s : OrderedRows) : Polynomial ℤ :=
  ∑ i, R i * ∑ j, Polynomial.C (testZ r s i j) * R j

theorem form_vanish (R : Fin 10 → Polynomial ℤ) (f : Polynomial ℤ) (x : ℂ)
    (hx : f.eval₂ (Int.castRingHom ℂ) x = 0) (r s : OrderedRows)
    (hd : f ∣ formPoly R r s) :
    let v := fun j => (R j).eval₂ (Int.castRingHom ℂ) x
    v ⬝ᵥ (testForm r s *ᵥ v) = 0 := by
  have h := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (Int.castRingHom ℂ) x hd hx
  simp only [formPoly, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
  dsimp only
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, testForm_integer]
  exact h

theorem transport_eval {L : Type} [Field L] (σ : E →+* L) (p : Polynomial ℤ) (x : E) :
    σ ((p.map (Int.castRingHom E)).eval x) = p.eval₂ (Int.castRingHom L) (σ x) := by
  rw [← Polynomial.eval₂_at_apply σ x, Polynomial.eval₂_eq_eval_map,
    Polynomial.map_map, RingHom.ext_int (σ.comp (Int.castRingHom E)) (Int.castRingHom L),
    Polynomial.eval_map]

def minorZ (R : Fin 10 → Polynomial ℤ) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun j i => (R i).coeff j.val

theorem minor_cast [CharZero E] (R : Fin 10 → Polynomial ℤ) (hc : (minorZ R).det ≠ 0) :
    (coeffBlock (fun j => (R j).map (Int.castRingHom E))).det ≠ 0 := by
  have h : (Int.castRingHom E) (minorZ R).det ≠ 0 := by
    change ((minorZ R).det : E) ≠ 0
    exact_mod_cast hc
  have he : (Int.castRingHom E).mapMatrix (minorZ R) =
      coeffBlock (fun j => (R j).map (Int.castRingHom E)) := by
    apply Matrix.ext
    intro j i
    change (Int.castRingHom E) ((R i).coeff j.val) =
      ((R i).map (Int.castRingHom E)).coeff j.val
    rw [Polynomial.coeff_map]
  rw [RingHom.map_det, he] at h
  exact h

/-- Arithmetic and root-action interface. The polynomials here are the
    degree-at-most-19 pseudo-remainders, with a common nonzero scaling. -/
theorem pair_from_polynomials [CharZero E] (ιE : E →+* ℂ)
    (R : Fin 10 → Polynomial ℤ) (f : Polynomial ℤ) (ρ : Fin 20 → E)
    (hρ : Function.Injective ρ) (hf : ∀ t, (f.map (Int.castRingHom E)).eval (ρ t) = 0)
    (hd : ∀ j, (R j).natDegree ≤ 19) (hc : (minorZ R).det ≠ 0)
    (hdiv : ∀ r s, f ∣ formPoly R r s)
    (horb : ∀ d e : Fin 10 → Fin 20, Function.Injective d → Function.Injective e →
      ∃ σ : E ≃+* E, ∀ i, σ (ρ (d i)) = ρ (e i)) :
    ∃ Φ₁ Φ₂ : Mat 10 → Mat 10,
      Φ₁ = phiOne ∧ Φ₂ = phiTwo ∧ PPT Φ₁ ∧ PPT Φ₂ ∧
      (let Z := choi (Φ₂ ∘ Φ₁)
       Z ≠ 0 ∧
       (∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,
         Z *ᵥ w = productVector u v → u = 0 ∨ v = 0) ∧
       ¬ EntanglementBreaking (Φ₂ ∘ Φ₁)) := by
  let P := fun j => (R j).map (Int.castRingHom E)
  let v := fun t j => ιE ((P j).eval (ρ t))
  refine ⟨phiOne, phiTwo, rfl, rfl, pair_from_tests (by norm_num : 19 ≤ 20) v ?_ ?_⟩
  · refine all_minors P ρ ιE hρ ?_ (minor_cast R hc) ?_
    · intro j
      exact le_trans Polynomial.natDegree_map_le (hd j)
    · intro d e hdi hei
      obtain ⟨σ, hσ⟩ := horb d e hdi hei
      refine ⟨σ, fun i j => ?_⟩
      change σ.toRingHom (((R j).map (Int.castRingHom E)).eval (ρ (d i))) =
        ((R j).map (Int.castRingHom E)).eval (ρ (e i))
      rw [transport_eval, Polynomial.eval_map]
      exact congrArg (fun z => (R j).eval₂ (Int.castRingHom E) z) (hσ i)
  · intro t r s
    have hx : f.eval₂ (Int.castRingHom ℂ) (ιE (ρ t)) = 0 := by
      rw [← transport_eval, hf, map_zero]
    have hv : v t = fun j => (R j).eval₂ (Int.castRingHom ℂ) (ιE (ρ t)) :=
      funext fun j => transport_eval ιE (R j) (ρ t)
    rw [hv]
    exact form_vanish R f _ hx r s (hdiv r s)

/-- Permutations of the labels induced by field automorphisms. -/
def rootGroup (ρ : Fin 20 → E) : Subgroup (Equiv.Perm (Fin 20)) where
  carrier := {p | ∃ σ : E ≃+* E, ∀ i, σ (ρ i) = ρ (p i)}
  one_mem' := ⟨RingEquiv.refl E, fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨τ.trans σ, fun i => ?_⟩
    change σ (τ (ρ i)) = ρ (a (b i))
    rw [hτ, hσ]
  inv_mem' := by
    rintro a ⟨σ, hσ⟩
    refine ⟨σ.symm, fun i => ?_⟩
    apply σ.injective
    rw [σ.apply_symm_apply, hσ]
    exact congrArg ρ (a.apply_symm_apply i).symm

/-- A cycle on the complement of a point, an element moving that point,
    and a transposition suffice to generate the full symmetric action. -/
theorem all_perms (G : Subgroup (Equiv.Perm (Fin 20))) (p q : Equiv.Perm (Fin 20))
    (hp : p ∈ G) (hq : q ∈ G)
    (hfix : (Finset.univ.filter (fun i => p i = i)).card = 1)
    (hpow : p ^ 19 = 1) (hmove : ∀ i, q i ≠ i)
    (htwo : (q ^ 15).support.card = 2) (π : Equiv.Perm (Fin 20)) : π ∈ G := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hfix
  have fixed (i : Fin 20) : p i = i ↔ i = a := by
    have hi := Finset.ext_iff.mp ha i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using hi
  have hf := (fixed a).mpr rfl
  have hn : p ≠ 1 := by
    intro he
    have h : q a = a := (fixed (q a)).mp (by simp only [he, Equiv.Perm.one_apply])
    exact hmove a h
  have hprime : Nat.Prime 19 := by norm_num
  letI : Fact (Nat.Prime 19) := ⟨hprime⟩
  have ho : orderOf p = 19 := orderOf_eq_prime hpow hn
  have hc : p.IsCycle := Equiv.Perm.isCycle_of_prime_order' (σ := p)
    (by rw [ho]; exact hprime) (by rw [ho, Fintype.card_fin]; norm_num)
  have orbit (i j : Fin 20) (hi : i ≠ a) (hj : j ≠ a) :
      ∃ g ∈ G, g a = a ∧ g i = j := by
    obtain ⟨n, hn'⟩ := hc.sameCycle (mt (fixed i).mp hi) (mt (fixed j).mp hj)
    exact ⟨p ^ n, G.zpow_mem hp n, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hf n, hn'⟩
  have move (i : Fin 20) : ∃ g ∈ G, g a = i := by
    by_cases hi : i = a
    · exact ⟨1, G.one_mem, hi.symm⟩
    obtain ⟨g, hg, _, hgi⟩ := orbit (q a) i (hmove a) hi
    exact ⟨g * q, G.mul_mem hg hq, hgi⟩
  have pair (i j : Fin 20) (hij : i ≠ j) :
      ∃ g ∈ G, g a = i ∧ g (q a) = j := by
    obtain ⟨g, hg, hgi⟩ := move i
    have hj : g.symm j ≠ a := by
      intro h
      exact hij (hgi.symm.trans ((congrArg g h.symm).trans (g.apply_symm_apply j)))
    obtain ⟨k, hk, hka, hkj⟩ := orbit (q a) (g.symm j) (hmove a) hj
    refine ⟨g * k, G.mul_mem hg hk, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, hka, hgi]
    · rw [Equiv.Perm.mul_apply, hkj, g.apply_symm_apply]
  have conjugate (g : Equiv.Perm (Fin 20)) (hg : g ∈ G) (i j : Fin 20)
      (hs : Equiv.swap i j ∈ G) : Equiv.swap (g i) (g j) ∈ G := by
    rw [Equiv.swap_apply_apply]
    exact G.mul_mem (G.mul_mem hg hs) (G.inv_mem hg)
  obtain ⟨x, y, hxy, hswap⟩ := Equiv.Perm.card_support_eq_two.mp htwo
  obtain ⟨u, hu, hux, huy⟩ := pair x y hxy
  have hs : Equiv.swap x y ∈ G := hswap ▸ G.pow_mem hq 15
  have base : Equiv.swap a (q a) ∈ G := by
    have hm := conjugate u⁻¹ (G.inv_mem hu) x y hs
    rw [← hux, ← huy, Equiv.Perm.inv_def, u.symm_apply_apply, u.symm_apply_apply] at hm
    exact hm
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact G.one_mem
  | swap_mul f i j hij ih =>
    obtain ⟨v, hv, hvi, hvj⟩ := pair i j hij
    have hm := conjugate v hv a (q a) base
    rw [hvi, hvj] at hm
    exact G.mul_mem hm ih

theorem root_transport (ρ : Fin 20 → E) (p q : Equiv.Perm (Fin 20))
    (hp : p ∈ rootGroup ρ) (hq : q ∈ rootGroup ρ)
    (hfix : (Finset.univ.filter (fun i => p i = i)).card = 1)
    (hpow : p ^ 19 = 1) (hmove : ∀ i, q i ≠ i)
    (htwo : (q ^ 15).support.card = 2)
    (d e : Fin 10 → Fin 20) (hd : Function.Injective d) (he : Function.Injective e) :
    ∃ σ : E ≃+* E, ∀ i, σ (ρ (d i)) = ρ (e i) := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair d e hd he
  have hm : ∃ σ : E ≃+* E, ∀ i, σ (ρ i) = ρ (π i) :=
    all_perms (rootGroup ρ) p q hp hq hfix hpow hmove htwo π
  obtain ⟨σ, hσ⟩ := hm
  exact ⟨σ, fun i => (hσ (d i)).trans (congrArg ρ (hπ i))⟩

/-- The eliminant and the ten coordinates use ascending powers. -/
def elimCoeffs : Fin 21 → ℤ :=
  ![-10009077389414273200419072, 29155038524576397316257408, 10880715441768968305599818112, -179380465448412031755021660672, 148426501123749568642853241312, 17745024052430431583669590647456, -181347364929786481498569603686388, 867843657964040812853660939116134, -2275088909974508143980962170640325, 2841660952432805516533182830952822, 923739007376715287512325196179717, -9434785263622344073138797653307862, 15868151149459249589248086551477034, -13485211839580125323880549850412472, 5448599140670879725160262828008967, 136874205983726762860476077737170, -1062939102499822903314048623709277, 358824439625910496986589847853842, -14322839847174468733336462117779, -11090948930521594093553904614516, 1368744124433736235929751611421]

def rowCoeffs : Fin 10 → Fin 20 → ℤ :=
  ![![170787727203992002436505984, 1706665834525129227751125600, -165977467413904809760829845824, 1209669089790789390657490321968, 8279042517479287886206192333848, -150698684515322615615536099795830, 852312192768744157003600677405150, -2437374428994179931833812279055931, 3329412388768618447323839158839342, 287985386210672700962904507847973, -9029508031284088826881091936289064, 15785530183787706267336156218282520, -13520300939533526593007770756798308, 5464653055099298164520292560422611, 137314791805586140230034323685368, -1063429936841949174140013227968045, 358824439625910496986589847853842, -14322839847174468733336462117779, -11090948930521594093553904614516, 1368744124433736235929751611421],
    ![10009077389414273200419072, 141632688679415605120248576, -9174049607243839077848692512, 13402998034507221994191814848, 1061242588667039822014637080656, -9465981534951143697463398313608, 30648680414463865883033503890558, -15531465195296655850060261710984, -162285519019671787852850108415606, 487751436335812930790656327886520, -635753621166042586549420688331744, 405277232338255246257705717018798, -82620965671543321911930333194514, -35089099953401269127220906385836, 16053914428418439360029732413644, 440585821859377369558245948198, -490834342126270825964604258768, 0, 0, 0],
    ![-29799582481880529006797568, -312989395615892862903568512, 14324803462887071364763339968, 36075919158738306189237680064, -2143943506426994115584500456488, 17639736194430596392764013085508, -71143597305009145253252923922106, 160193878397658726064710050059236, -193978770405715066474327710939876, 83926341796103374371183392467698, 72844757616074404013265124612170, -107282211111181703132341372967328, 41515480369412484170934980901114, 1616210818510138412523612927084, -3131557511406872389948436645970, -241592718277609746913147832982, 135221151061914235643916124146, 0, 0, 0],
    ![-21154796956307339442347904, -229002398223149597389305408, 25164302816896379426446006752, -294356771202248140501596933360, 1155115898154169243982206013736, -735307166179016609872231314756, -2637157113087565723835202677376, -19904810000078525562803057207112, 135747951280942698402068266039440, -318676514418013731798054778148700, 372558411754668040489608374409564, -207030974048428416633668940956568, 16388424905944543628964702911244, 35837730971670189452762889102348, -12501399198789597489986399233752, -287064923265115148770856456364, 355033063485823003499921073588, 0, 0, 0],
    ![0, 10009077389414273200419072, 141632688679415605120248576, -9174049607243839077848692512, 13402998034507221994191814848, 1061242588667039822014637080656, -9465981534951143697463398313608, 30648680414463865883033503890558, -15531465195296655850060261710984, -162285519019671787852850108415606, 487751436335812930790656327886520, -635753621166042586549420688331744, 405277232338255246257705717018798, -82620965671543321911930333194514, -35089099953401269127220906385836, 16053914428418439360029732413644, 440585821859377369558245948198, -490834342126270825964604258768, 0, 0],
    ![0, -29799582481880529006797568, -312989395615892862903568512, 14324803462887071364763339968, 36075919158738306189237680064, -2143943506426994115584500456488, 17639736194430596392764013085508, -71143597305009145253252923922106, 160193878397658726064710050059236, -193978770405715066474327710939876, 83926341796103374371183392467698, 72844757616074404013265124612170, -107282211111181703132341372967328, 41515480369412484170934980901114, 1616210818510138412523612927084, -3131557511406872389948436645970, -241592718277609746913147832982, 135221151061914235643916124146, 0, 0],
    ![0, -21154796956307339442347904, -229002398223149597389305408, 25164302816896379426446006752, -294356771202248140501596933360, 1155115898154169243982206013736, -735307166179016609872231314756, -2637157113087565723835202677376, -19904810000078525562803057207112, 135747951280942698402068266039440, -318676514418013731798054778148700, 372558411754668040489608374409564, -207030974048428416633668940956568, 16388424905944543628964702911244, 35837730971670189452762889102348, -12501399198789597489986399233752, -287064923265115148770856456364, 355033063485823003499921073588, 0, 0],
    ![-476865225989814213681408, 649312999139887527885369984, -9238446236210538410163398592, -7911665673122381112930435840, 632608903611174259568613949056, -4439352328061765699431991870568, 17858620505405251880802429711840, -52251705044684767420286289849108, 118260658135913071731253744065210, -200188991880300138725678351246046, 232929258463541565090982338932016, -161128313169369014933864795205576, 39065370032766145995925831135188, 25040896635211443132806969886888, -17977984018976704653344274173658, 728100412439130522619243491096, 1777636857611341922575141943964, -290310331280387895675673755084, 0, 0],
    ![5890536054972424260999936, -176840267098347227188786176, 3995547545486235906292761792, -83899810819755096713455396320, 831221810111417198224433622480, -3445787014554631037235348008664, 1822667895743673299833918228428, 35098002025629731298426052594944, -137979872266508432498930688049824, 242079875450248459590464733844344, -210191173059396920124540981379212, 51049886199191677516483596009672, 59669241017597304604011619474032, -49611096701830975021511036010192, 8109342051320371175519537154168, 4117887259213272441084752762772, -1615577791710936679417634428728, 145458037588183816241005291656, 0, 0],
    ![8104415652418791148676352, 73233692321393318877674496, -13745243755597188734937466560, 274643841700691481618611121312, -2464986532208414485895606785968, 11948650504155679490376945599664, -31279668060134180518057357880832, 29740558851989297675907876796032, 69528736455331140813690631486440, -285102268073813436590836709253000, 449458823163241138904940108558672, -366549711127191049073646906832968, 118771269326835412759703512183008, 38324732737761650162124120902328, -40875668467450446106767302897328, 6562260344802453210255925207944, 2184634027852761970560524687352, -508341812032558454293144893672, 0, 0]]

def inverse13 : Matrix (Fin 10) (Fin 10) ℤ :=
  ![![0, 1, 10, 9, 5, 1, 12, 4, 4, 0],
    ![5, 10, 11, 4, 9, 3, 8, 10, 5, 6],
    ![11, 4, 2, 3, 4, 11, 0, 11, 5, 7],
    ![8, 3, 12, 7, 9, 3, 10, 5, 2, 0],
    ![9, 5, 10, 9, 5, 6, 5, 2, 9, 2],
    ![7, 5, 6, 1, 0, 3, 0, 5, 11, 8],
    ![8, 11, 10, 11, 4, 7, 4, 12, 0, 4],
    ![7, 8, 3, 0, 9, 8, 4, 11, 8, 8],
    ![7, 3, 10, 3, 3, 4, 7, 7, 6, 8],
    ![7, 2, 4, 8, 6, 0, 4, 11, 12, 8]]

def fromCoeffs {n : ℕ} (v : Fin n → ℤ) : Polynomial ℤ :=
  ∑ k, Polynomial.C (v k) * Polynomial.X ^ k.val

def eliminant : Polynomial ℤ := fromCoeffs elimCoeffs

def coordinates (i : Fin 10) : Polynomial ℤ := fromCoeffs (rowCoeffs i)

theorem coordinate_degree (i : Fin 10) : (coordinates i).natDegree ≤ 19 := by
  apply Polynomial.natDegree_sum_le_of_forall_le Finset.univ
    (fun k : Fin 20 => Polynomial.C (rowCoeffs i k) * Polynomial.X ^ k.val)
  intro k _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)

theorem fromCoeffs_coeff {n : ℕ} (v : Fin n → ℤ) (j : Fin n) :
    (fromCoeffs v).coeff j.val = v j := by
  simp only [fromCoeffs, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Fin.val_eq_val, Finset.sum_ite_eq, Finset.mem_univ, if_true]

def integerBlock : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun j i => rowCoeffs i (Fin.castLE (by norm_num : 10 ≤ 20) j)

theorem minor_block : minorZ coordinates = integerBlock := by
  apply Matrix.ext
  intro j i
  exact fromCoeffs_coeff (rowCoeffs i) (Fin.castLE (by norm_num : 10 ≤ 20) j)

/-- One hundred closed dot products with integer remainder modulo thirteen. -/
theorem block_inverse (i j : Fin 10) :
    (integerBlock * inverse13) i j % 13 = (1 : Matrix (Fin 10) (Fin 10) ℤ) i j % 13 := by
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_def]
  fin_cases i <;> fin_cases j <;> decide

theorem coordinate_minor : (minorZ coordinates).det ≠ 0 := by
  let φ := Int.castRingHom (ZMod 13)
  have h : φ.mapMatrix (integerBlock * inverse13) =
      φ.mapMatrix (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
    apply Matrix.ext
    intro i j
    exact (ZMod.intCast_eq_intCast_iff' _ _ 13).mpr (block_inverse i j)
  rw [map_mul, map_one] at h
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one, ← RingHom.map_det] at hd
  rw [minor_block]
  intro hc
  rw [hc, map_zero, zero_mul] at hd
  exact zero_ne_one hd

/-- An integer polynomial with small coefficients is determined to be zero
    by one evaluation. Strip one digit at a time, starting at degree zero. -/
theorem zero_from_eval (b : ℤ) (hb : 0 < b) (p : Polynomial ℤ)
    (hs : ∀ i, |p.coeff i| < b) (he : p.eval b = 0) : p = 0 := by
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  induction i generalizing p with
  | zero =>
    have hd : b ∣ p.coeff 0 := Polynomial.IsRoot.dvd_coeff_zero (p := p) (x := b) he
    exact abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) (hs 0)
      ((dvd_abs _ _).mpr hd))
  | succ i ih =>
    have hd : b ∣ p.coeff 0 := Polynomial.IsRoot.dvd_coeff_zero (p := p) (x := b) he
    have hz := abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) (hs 0)
      ((dvd_abs _ _).mpr hd))
    have ht : p.divX.eval b * b = 0 := by
      have h := congrArg (fun u : Polynomial ℤ => u.eval b) (Polynomial.divX_mul_X_add p)
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, hz, add_zero, he] using h
    rw [← Polynomial.coeff_divX]
    refine ih p.divX ?_ ((mul_eq_zero.mp ht).resolve_right hb.ne')
    intro j
    rw [Polynomial.coeff_divX]
    exact hs _

theorem sum_bound {n : ℕ} (w : Fin n → ℤ) (c : ℤ) (h : ∀ i, |w i| ≤ c) :
    |∑ i, w i| ≤ (n : ℤ) * c := by
  refine (Finset.abs_sum_le_sum_abs w Finset.univ).trans ?_
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs

theorem prod_bound {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem wedge_bound (r : OrderedRows) (k : Fin 6) (i : Fin 10) :
    |wedgeZ r k i| ≤ 2500 := by
  have hb : ∀ i a u, |blocksZ i a u| ≤ 25 := by decide
  have ha (x y : FourSquare) : |alternatingZ r x y| ≤ 1250 := by
    unfold alternatingZ
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (prod_bound (hb _ _ _) (hb _ _ _)) (prod_bound (hb _ _ _) (hb _ _ _))
  simp only [wedgeZ, Matrix.of_apply]
  split
  · exact le_trans (ha _ _) (by norm_num)
  · exact (abs_add_le _ _).trans (add_le_add (ha _ _) (ha _ _))

theorem matrix_bound {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℤ)
    (N : Matrix (Fin b) (Fin c) ℤ) {u v : ℤ}
    (hM : ∀ i j, |M i j| ≤ u) (hN : ∀ i j, |N i j| ≤ v) (i : Fin a) (j : Fin c) :
    |(M * N) i j| ≤ (b : ℤ) * (u * v) := by
  rw [Matrix.mul_apply]
  exact sum_bound _ _ fun k => prod_bound (hM i k) (hN k j)

theorem test_bound (r s : OrderedRows) (i j : Fin 10) :
    |testZ r s i j| ≤ 225000000 := by
  have hh : ∀ u v, |hodgeZ u v| ≤ 1 := by decide
  exact matrix_bound ((wedgeZ r)ᵀ * hodgeZᵀ) (wedgeZ s)
    (matrix_bound (wedgeZ r)ᵀ hodgeZᵀ (fun k l => wedge_bound r l k) (fun k l => hh l k))
    (wedge_bound s) i j

theorem coeff_bound {n : ℕ} (v : Fin n → ℤ) {c : ℤ} (hc : 0 ≤ c)
    (hv : ∀ i, |v i| ≤ c) (k : ℕ) : |(fromCoeffs v).coeff k| ≤ c := by
  by_cases hk : k < n
  · change |(fromCoeffs v).coeff (⟨k, hk⟩ : Fin n).val| ≤ c
    rw [fromCoeffs_coeff]
    exact hv _
  · have he (i : Fin n) : k ≠ i.val := fun h => hk (h.symm ▸ i.isLt)
    have hz : (fromCoeffs v).coeff k = 0 := by
      rw [fromCoeffs, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (he i)]
    rwa [hz, abs_zero]

theorem coeff_product_bound {n : ℕ} (v : Fin n → ℤ) (p : Polynomial ℤ)
    {a b : ℤ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : ∀ i, |v i| ≤ a) (hp : ∀ k, |p.coeff k| ≤ b) (k : ℕ) :
    |(fromCoeffs v * p).coeff k| ≤ (n : ℤ) * (a * b) := by
  rw [fromCoeffs, Finset.sum_mul, Polynomial.finsetSum_coeff]
  apply sum_bound
  intro i
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  apply prod_bound (hv i)
  split
  · exact hp _
  · rwa [abs_zero]

theorem row_bound (i : Fin 10) (j : Fin 20) : |rowCoeffs i j| ≤ 10 ^ 35 := by
  fin_cases i <;> fin_cases j <;> decide

theorem form_bound (r s : OrderedRows) (k : ℕ) :
    |(formPoly coordinates r s).coeff k| ≤ 10 ^ 83 := by
  have hc (j : Fin 10) (l : ℕ) : |(coordinates j).coeff l| ≤ 10 ^ 35 :=
    coeff_bound (rowCoeffs j) (by norm_num) (row_bound j) l
  have hinner (i : Fin 10) (l : ℕ) :
      |(∑ j, Polynomial.C (testZ r s i j) * coordinates j).coeff l| ≤ 10 ^ 45 := by
    rw [Polynomial.finsetSum_coeff]
    refine (sum_bound _ (225000000 * 10 ^ 35) ?_).trans (by norm_num)
    intro j
    rw [Polynomial.coeff_C_mul]
    exact prod_bound (test_bound r s i j) (hc j l)
  rw [formPoly, Polynomial.finsetSum_coeff]
  refine (sum_bound _ (20 * (10 ^ 35 * 10 ^ 45)) ?_).trans (by norm_num)
  intro i
  exact coeff_product_bound (rowCoeffs i) _ (by norm_num : (0 : ℤ) ≤ 10 ^ 35)
    (by norm_num : (0 : ℤ) ≤ 10 ^ 45) (row_bound i) (hinner i) k

def radixZ : ℤ := 10 ^ 100

def windowZ : ℤ := 10 ^ 55

/-- The rounding operation is used only to propose a quotient.
    Its correctness on these inputs follows from the exact product checks. -/
def digit (z : ℤ) (i : Fin 19) : ℤ :=
  let t := radixZ ^ i.val
  ((z + t / 2) / t + windowZ) % (2 * windowZ) - windowZ

theorem digit_bound (z : ℤ) (i : Fin 19) : |digit z i| ≤ windowZ := by
  have h (a : ℤ) : |a % (2 * windowZ) - windowZ| ≤ windowZ := by
    have hp : 0 < 2 * windowZ := by norm_num [windowZ]
    have h1 := Int.emod_nonneg a hp.ne'
    have h2 := Int.emod_lt_of_pos a hp
    rw [abs_le]
    omega
  exact h _

theorem quotient_bound (z : ℤ) (k : ℕ) :
    |(eliminant * fromCoeffs (digit z)).coeff k| ≤ 10 ^ 92 := by
  have hf : ∀ i, |elimCoeffs i| ≤ 10 ^ 35 := by decide
  have hw : 0 ≤ windowZ := by norm_num [windowZ]
  refine (coeff_product_bound elimCoeffs _ (by norm_num : (0 : ℤ) ≤ 10 ^ 35) hw hf
    (coeff_bound (digit z) hw (digit_bound z)) k).trans ?_
  norm_num [windowZ]

def integerSum {n : ℕ} (v : Fin n → ℤ) : ℤ := ((List.finRange n).map v).sum

theorem integerSum_eq {n : ℕ} (v : Fin n → ℤ) : integerSum v = ∑ i, v i :=
  (Fin.sum_univ_def v).symm

def packZ {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  integerSum fun i => v i * radixZ ^ i.val

theorem packZ_eq {n : ℕ} (v : Fin n → ℤ) : (fromCoeffs v).eval radixZ = packZ v := by
  simp only [fromCoeffs, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, packZ, integerSum_eq]

def packedWedge (r : OrderedRows) (k : Fin 6) : ℤ :=
  integerSum fun i => wedgeZ r k i * packZ (rowCoeffs i)

def packedForm (r s : OrderedRows) : ℤ :=
  integerSum fun k => packedWedge r k * integerSum fun l => hodgeZ l k * packedWedge s l

theorem packedForm_eq (r s : OrderedRows) :
    (formPoly coordinates r s).eval radixZ = packedForm r s := by
  let v := fun i => packZ (rowCoeffs i)
  simp only [formPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    coordinates, packZ_eq]
  change v ⬝ᵥ (testZ r s *ᵥ v) = packedForm r s
  rw [testZ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, v, packedForm,
    packedWedge, integerSum_eq]

def quotientCode (r s : OrderedRows) : ℤ := packedForm r s / packZ elimCoeffs

def packedCheck (r s : OrderedRows) : Prop :=
  packedForm r s = packZ elimCoeffs * packZ (digit (quotientCode r s))

/- Keep each finite reduction separate. Each checks all 36 right factors
   for one left factor and involves only closed integer operations. -/
private theorem check00 : ∀ a b : Fin 6, packedCheck (0, 0) (a, b) := by
  unfold packedCheck
  decide

private theorem check01 : ∀ a b : Fin 6, packedCheck (0, 1) (a, b) := by
  unfold packedCheck
  decide

private theorem check02 : ∀ a b : Fin 6, packedCheck (0, 2) (a, b) := by
  unfold packedCheck
  decide

private theorem check03 : ∀ a b : Fin 6, packedCheck (0, 3) (a, b) := by
  unfold packedCheck
  decide

private theorem check04 : ∀ a b : Fin 6, packedCheck (0, 4) (a, b) := by
  unfold packedCheck
  decide

private theorem check05 : ∀ a b : Fin 6, packedCheck (0, 5) (a, b) := by
  unfold packedCheck
  decide

private theorem check10 : ∀ a b : Fin 6, packedCheck (1, 0) (a, b) := by
  unfold packedCheck
  decide

private theorem check11 : ∀ a b : Fin 6, packedCheck (1, 1) (a, b) := by
  unfold packedCheck
  decide

private theorem check12 : ∀ a b : Fin 6, packedCheck (1, 2) (a, b) := by
  unfold packedCheck
  decide

private theorem check13 : ∀ a b : Fin 6, packedCheck (1, 3) (a, b) := by
  unfold packedCheck
  decide

private theorem check14 : ∀ a b : Fin 6, packedCheck (1, 4) (a, b) := by
  unfold packedCheck
  decide

private theorem check15 : ∀ a b : Fin 6, packedCheck (1, 5) (a, b) := by
  unfold packedCheck
  decide

private theorem check20 : ∀ a b : Fin 6, packedCheck (2, 0) (a, b) := by
  unfold packedCheck
  decide

private theorem check21 : ∀ a b : Fin 6, packedCheck (2, 1) (a, b) := by
  unfold packedCheck
  decide

private theorem check22 : ∀ a b : Fin 6, packedCheck (2, 2) (a, b) := by
  unfold packedCheck
  decide

private theorem check23 : ∀ a b : Fin 6, packedCheck (2, 3) (a, b) := by
  unfold packedCheck
  decide

private theorem check24 : ∀ a b : Fin 6, packedCheck (2, 4) (a, b) := by
  unfold packedCheck
  decide

private theorem check25 : ∀ a b : Fin 6, packedCheck (2, 5) (a, b) := by
  unfold packedCheck
  decide

private theorem check30 : ∀ a b : Fin 6, packedCheck (3, 0) (a, b) := by
  unfold packedCheck
  decide

private theorem check31 : ∀ a b : Fin 6, packedCheck (3, 1) (a, b) := by
  unfold packedCheck
  decide

private theorem check32 : ∀ a b : Fin 6, packedCheck (3, 2) (a, b) := by
  unfold packedCheck
  decide

private theorem check33 : ∀ a b : Fin 6, packedCheck (3, 3) (a, b) := by
  unfold packedCheck
  decide

private theorem check34 : ∀ a b : Fin 6, packedCheck (3, 4) (a, b) := by
  unfold packedCheck
  decide

private theorem check35 : ∀ a b : Fin 6, packedCheck (3, 5) (a, b) := by
  unfold packedCheck
  decide

private theorem check40 : ∀ a b : Fin 6, packedCheck (4, 0) (a, b) := by
  unfold packedCheck
  decide

private theorem check41 : ∀ a b : Fin 6, packedCheck (4, 1) (a, b) := by
  unfold packedCheck
  decide

private theorem check42 : ∀ a b : Fin 6, packedCheck (4, 2) (a, b) := by
  unfold packedCheck
  decide

private theorem check43 : ∀ a b : Fin 6, packedCheck (4, 3) (a, b) := by
  unfold packedCheck
  decide

private theorem check44 : ∀ a b : Fin 6, packedCheck (4, 4) (a, b) := by
  unfold packedCheck
  decide

private theorem check45 : ∀ a b : Fin 6, packedCheck (4, 5) (a, b) := by
  unfold packedCheck
  decide

private theorem check50 : ∀ a b : Fin 6, packedCheck (5, 0) (a, b) := by
  unfold packedCheck
  decide

private theorem check51 : ∀ a b : Fin 6, packedCheck (5, 1) (a, b) := by
  unfold packedCheck
  decide

private theorem check52 : ∀ a b : Fin 6, packedCheck (5, 2) (a, b) := by
  unfold packedCheck
  decide

private theorem check53 : ∀ a b : Fin 6, packedCheck (5, 3) (a, b) := by
  unfold packedCheck
  decide

private theorem check54 : ∀ a b : Fin 6, packedCheck (5, 4) (a, b) := by
  unfold packedCheck
  decide

private theorem check55 : ∀ a b : Fin 6, packedCheck (5, 5) (a, b) := by
  unfold packedCheck
  decide

theorem packed_checks (r s : OrderedRows) : packedCheck r s := by
  obtain ⟨i, j⟩ := r
  obtain ⟨a, b⟩ := s
  fin_cases i
  · fin_cases j
    · exact check00 a b
    · exact check01 a b
    · exact check02 a b
    · exact check03 a b
    · exact check04 a b
    · exact check05 a b
  · fin_cases j
    · exact check10 a b
    · exact check11 a b
    · exact check12 a b
    · exact check13 a b
    · exact check14 a b
    · exact check15 a b
  · fin_cases j
    · exact check20 a b
    · exact check21 a b
    · exact check22 a b
    · exact check23 a b
    · exact check24 a b
    · exact check25 a b
  · fin_cases j
    · exact check30 a b
    · exact check31 a b
    · exact check32 a b
    · exact check33 a b
    · exact check34 a b
    · exact check35 a b
  · fin_cases j
    · exact check40 a b
    · exact check41 a b
    · exact check42 a b
    · exact check43 a b
    · exact check44 a b
    · exact check45 a b
  · fin_cases j
    · exact check50 a b
    · exact check51 a b
    · exact check52 a b
    · exact check53 a b
    · exact check54 a b
    · exact check55 a b

theorem form_divisible (r s : OrderedRows) : eliminant ∣ formPoly coordinates r s := by
  let z := quotientCode r s
  refine ⟨fromCoeffs (digit z), sub_eq_zero.mp ?_⟩
  apply zero_from_eval radixZ (by norm_num [radixZ])
  · intro i
    rw [Polynomial.coeff_sub, sub_eq_add_neg]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_neg]
    exact (add_le_add (form_bound r s i) (quotient_bound z i)).trans_lt
      (by norm_num [radixZ])
  · rw [Polynomial.eval_sub, Polynomial.eval_mul, packedForm_eq, eliminant, packZ_eq, packZ_eq]
    exact sub_eq_zero.mpr (packed_checks r s)

/-- It remains to lift the two Frobenius permutations on the distinct roots. -/
theorem pair_from_two_primes [CharZero E] (ιE : E →+* ℂ) (ρ : Fin 20 → E)
    (hρ : Function.Injective ρ)
    (hf : ∀ t, (eliminant.map (Int.castRingHom E)).eval (ρ t) = 0)
    (p q : Equiv.Perm (Fin 20)) (hp : p ∈ rootGroup ρ) (hq : q ∈ rootGroup ρ)
    (hfix : (Finset.univ.filter (fun i => p i = i)).card = 1)
    (hpow : p ^ 19 = 1) (hmove : ∀ i, q i ≠ i)
    (htwo : (q ^ 15).support.card = 2) :
    ∃ Φ₁ Φ₂ : Mat 10 → Mat 10,
      Φ₁ = phiOne ∧ Φ₂ = phiTwo ∧ PPT Φ₁ ∧ PPT Φ₂ ∧
      (let Z := choi (Φ₂ ∘ Φ₁)
       Z ≠ 0 ∧
       (∀ u v : Fin 10 → ℂ, ∀ w : Fin 10 × Fin 10 → ℂ,
         Z *ᵥ w = productVector u v → u = 0 ∨ v = 0) ∧
       ¬ EntanglementBreaking (Φ₂ ∘ Φ₁)) := by
  exact pair_from_polynomials ιE coordinates eliminant ρ hρ hf coordinate_degree
    coordinate_minor form_divisible (root_transport ρ p q hp hq hfix hpow hmove htwo)

end PairLemmas
end DimensionTen
end

end OAI
