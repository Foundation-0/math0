import FmmRigidity.Matrix

/-!
# Bilinear schemes, the gauge action and six-factor trace invariants

A scheme of shape `(n, m, p)` and rank `r` is a family of triples `(U t, V t, W t)` with
`U t : n × m`, `V t : m × p`, `W t : p × n`. The gauge group `GL_n × GL_m × GL_p` together with
per-term scalars `α t * β t * γ t = 1` acts by

`U t ↦ α t • P U t Q⁻¹`, `V t ↦ β t • Q V t R⁻¹`, `W t ↦ γ t • R W t P⁻¹`.

For two terms `i, j` the six-factor word `U i V a W b U j V a' W b'` with `{a, a'} = {b, b'} = {i, j}`
has a trace that is invariant under this action (Theorem 1), and that lies in any subring
containing all entries of the two outer products `U i ⊗ V i ⊗ W i` and `U j ⊗ V j ⊗ W j`
(Theorem 2).
-/

set_option linter.unusedSimpArgs false

namespace FmmRigidity

open CRing

/-- A rank-`r` scheme of shape `(n, m, p)`. -/
structure Scheme (n m p r : Nat) (R : Type) where
  U : Fin r → Mat n m R
  V : Fin r → Mat m p R
  W : Fin r → Mat p n R

/-- Gauge data: three invertible matrices and per-term scalars with product one. -/
structure Gauge (n m p r : Nat) (R : Type) [CRing R] where
  P : GL n R
  Q : GL m R
  R' : GL p R
  α : Fin r → R
  β : Fin r → R
  γ : Fin r → R
  scal : ∀ t, α t * β t * γ t = 1

variable {R : Type} [CRing R] {n m p r : Nat}

/-- The gauge action on a scheme. -/
def Gauge.act (g : Gauge n m p r R) (S : Scheme n m p r R) : Scheme n m p r R where
  U t := g.α t • (g.P.M * (S.U t * g.Q.inv))
  V t := g.β t • (g.Q.M * (S.V t * g.R'.inv))
  W t := g.γ t • (g.R'.M * (S.W t * g.P.inv))

/-- The six-factor word `U i V a W b U j V a' W b'`, where `a = i` if `ai` and `a = j`
otherwise (similarly `b`), and `a', b'` are the other index. Every word in which each of
`U i, V i, W i, U j, V j, W j` occurs once in the cyclic order `U, V, W, U, V, W` is of this form. -/
def word (S : Scheme n m p r R) (i j : Fin r) (ai bi : Bool) : Mat n n R :=
  S.U i * S.V (bif ai then i else j) * S.W (bif bi then i else j) *
    S.U j * S.V (bif ai then j else i) * S.W (bif bi then j else i)

/-- Product of the scalars of the six factors of a word. -/
theorem word_scalar (g : Gauge n m p r R) (i j : Fin r) (ai bi : Bool) :
    g.α i * (g.β (bif ai then i else j) * (g.γ (bif bi then i else j) * (g.α j *
      (g.β (bif ai then j else i) * g.γ (bif bi then j else i))))) = 1 := by
  have hi := g.scal i
  have hj := g.scal j
  have key : g.α i * g.β i * g.γ i * (g.α j * g.β j * g.γ j) = 1 := by
    rw [hi, hj, CRing.one_mul']
  cases ai <;> cases bi <;> simp only [Bool.cond_true, Bool.cond_false] <;> rw [← key] <;>
    simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm]

/-- The transformed word is a scalar multiple of the conjugate of the original word. -/
theorem word_act (g : Gauge n m p r R) (S : Scheme n m p r R) (i j : Fin r) (ai bi : Bool) :
    word (g.act S) i j ai bi =
      (g.α i * (g.β (bif ai then i else j) * (g.γ (bif bi then i else j) * (g.α j *
        (g.β (bif ai then j else i) * g.γ (bif bi then j else i)))))) •
      (g.P.M * (word S i j ai bi * g.P.inv)) := by
  simp only [word, Gauge.act, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul, Mat.mul_assoc,
    GL.inv_mul_cancel_left, CRing.mul_assoc]
  congr 1
  simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm]

/-- **Theorem 1.** The trace of every six-factor word is invariant under the gauge action. -/
theorem six_word_trace_gauge_invariant (g : Gauge n m p r R) (S : Scheme n m p r R)
    (i j : Fin r) (ai bi : Bool) :
    Mat.trace (word (g.act S) i j ai bi) = Mat.trace (word S i j ai bi) := by
  rw [word_act, Mat.trace_smul, word_scalar, CRing.one_mul', GL.trace_conj]

/-- The word of a single term, `U t V t W t`. Its trace is also gauge invariant. -/
def single (S : Scheme n m p r R) (t : Fin r) : Mat n n R := S.U t * S.V t * S.W t

theorem single_act (g : Gauge n m p r R) (S : Scheme n m p r R) (t : Fin r) :
    single (g.act S) t = (g.α t * (g.β t * g.γ t)) • (g.P.M * (single S t * g.P.inv)) := by
  simp only [single, Gauge.act, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul, Mat.mul_assoc,
    GL.inv_mul_cancel_left, CRing.mul_assoc]
  congr 1
  simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm]

theorem single_trace_gauge_invariant (g : Gauge n m p r R) (S : Scheme n m p r R) (t : Fin r) :
    Mat.trace (single (g.act S) t) = Mat.trace (single S t) := by
  rw [single_act, Mat.trace_smul, ← CRing.mul_assoc, g.scal, CRing.one_mul', GL.trace_conj]

/-! ## Integrality -/

/-- Term `t` has every entry of its outer product `U t ⊗ V t ⊗ W t` in `S`. -/
def OuterIn (Z : SubSemiring R) (S : Scheme n m p r R) (t : Fin r) : Prop :=
  ∀ a b c d e f, Z.mem (S.U t a b * S.V t c d * S.W t e f)

/-- Term `t` has every entry of each factor in `S`. -/
def FactorsIn (Z : SubSemiring R) (S : Scheme n m p r R) (t : Fin r) : Prop :=
  (∀ a b, Z.mem (S.U t a b)) ∧ (∀ a b, Z.mem (S.V t a b)) ∧ (∀ a b, Z.mem (S.W t a b))

theorem outerIn_of_factorsIn (Z : SubSemiring R) (S : Scheme n m p r R) (t : Fin r)
    (h : FactorsIn Z S t) : OuterIn Z S t :=
  fun a b c d e f => Z.mul_mem (Z.mul_mem (h.1 a b) (h.2.1 c d)) (h.2.2 e f)

theorem mat_mem_mul (Z : SubSemiring R) {k l s : Nat} (A : Mat k l R) (B : Mat l s R)
    (hA : ∀ a b, Z.mem (A a b)) (hB : ∀ a b, Z.mem (B a b)) : ∀ a b, Z.mem ((A * B) a b) :=
  fun a b => Z.sum_mem l _ fun c => Z.mul_mem (hA a c) (hB c b)

/-- **Theorem 2.** If both terms have integral outer products, every word has integral trace.
Each monomial of the trace is a product of one outer product entry of each term. -/
theorem integral_pair_has_int_trace (Z : SubSemiring R) (S : Scheme n m p r R) (i j : Fin r)
    (ai bi : Bool) (hi : OuterIn Z S i) (hj : OuterIn Z S j) :
    Z.mem (Mat.trace (word S i j ai bi)) := by
  simp only [word, Mat.trace, Mat.mul_apply, sumF_mul]
  refine Z.sum_mem _ _ fun x0 => ?_
  refine Z.sum_mem _ _ fun x5 => ?_
  refine Z.sum_mem _ _ fun x4 => ?_
  refine Z.sum_mem _ _ fun x3 => ?_
  refine Z.sum_mem _ _ fun x2 => ?_
  refine Z.sum_mem _ _ fun x1 => ?_
  cases ai <;> cases bi <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact Z.mem_of_eq (Z.mul_mem (hi x0 x1 x4 x5 x5 x0) (hj x3 x4 x1 x2 x2 x3))
      (by simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm])
  · exact Z.mem_of_eq (Z.mul_mem (hi x0 x1 x4 x5 x2 x3) (hj x3 x4 x1 x2 x5 x0))
      (by simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm])
  · exact Z.mem_of_eq (Z.mul_mem (hi x0 x1 x1 x2 x5 x0) (hj x3 x4 x4 x5 x2 x3))
      (by simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm])
  · exact Z.mem_of_eq (Z.mul_mem (hi x0 x1 x1 x2 x2 x3) (hj x3 x4 x4 x5 x5 x0))
      (by simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm])

/-- The factor-integral version of Theorem 2. -/
theorem integral_factors_has_int_trace (Z : SubSemiring R) (S : Scheme n m p r R) (i j : Fin r)
    (ai bi : Bool) (hi : FactorsIn Z S i) (hj : FactorsIn Z S j) :
    Z.mem (Mat.trace (word S i j ai bi)) :=
  integral_pair_has_int_trace Z S i j ai bi (outerIn_of_factorsIn Z S i hi)
    (outerIn_of_factorsIn Z S j hj)

/-- Single-term version: an integral term has integral `tr (U t V t W t)`. -/
theorem integral_single_has_int_trace (Z : SubSemiring R) (S : Scheme n m p r R) (t : Fin r)
    (ht : OuterIn Z S t) : Z.mem (Mat.trace (single S t)) := by
  simp only [single, Mat.trace, Mat.mul_apply, sumF_mul]
  exact Z.sum_mem _ _ fun x0 => Z.sum_mem _ _ fun x2 => Z.sum_mem _ _ fun x1 => ht _ _ _ _ _ _

end FmmRigidity
