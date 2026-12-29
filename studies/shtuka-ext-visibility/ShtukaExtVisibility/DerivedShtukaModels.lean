import ShtukaExtVisibility.ParabolicOneBit
import ShtukaExtVisibility.BruhatTitsApex

/-! Finite matrix tests at 5. The rigidified graded lattices are standard.
One block has rank two, or there are two even rank-one blocks. -/
namespace ShtukaExtVisibility.Models

open Global
abbrev Q := Upper.Q

structure Matrix where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving DecidableEq

namespace Matrix

def eye : Matrix := ⟨1,0,0,1⟩
def symplectic : Matrix := ⟨0,1,-1,0⟩
def ofUpper (g : Q) : Matrix := ⟨g.a,g.c,0,g.d⟩
def det (m : Matrix) := m.a*m.d - m.b*m.c
def transpose (m : Matrix) : Matrix := ⟨m.a,m.c,m.b,m.d⟩
def scale (r : Rat) (m : Matrix) : Matrix := ⟨r*m.a,r*m.b,r*m.c,r*m.d⟩
def mul (m n : Matrix) : Matrix :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d,
   m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d⟩

def pull (m g : Matrix) := (g.transpose.mul m).mul g
def SPD (h : Matrix) := h.b = h.c ∧ 0 < h.a ∧ 0 < h.det

theorem alternating (g : Q) :
    symplectic.pull (ofUpper g) = symplectic.scale (g.a*g.d) := by
  simp only [pull, symplectic, ofUpper, mul, transpose, scale, Matrix.mk.injEq]
  grind

end Matrix

inductive Grading where
  | lines
  | evenPlane
  | oddPlane
  deriving DecidableEq

structure Generator where
  action : Q
  twist : Rat

structure Datum where
  generators : List Generator
  grading : Grading
  lattice : Q
  splitting : Q
  metric : Matrix
  complexStructure : Matrix
  archWeight : Nat

def Integral (x : Rat) := x.den % 5 ≠ 0
def UnitAtFive (x : Rat) := Integral x ∧ x.num % 5 ≠ 0

def Unimodular (g : Q) := UnitAtFive g.a ∧ UnitAtFive g.d ∧ Integral g.c

/-- The wedge of v and gv vanishes on a common residual line. -/
def InvariantLine (D : Datum) :=
  ∃ x y : Fin 5, (x ≠ 0 ∨ y ≠ 0) ∧ ∀ g ∈ D.generators,
    let u : Rat := x.val
    let v : Rat := y.val
    (u*(g.action.d*v) - v*(g.action.a*u + g.action.c*v)).num % 5 = 0

def DS1 (D : Datum) : Prop :=
  (∀ g ∈ D.generators, UnitAtFive g.action.a ∧ UnitAtFive g.action.d) ∧
  (D.grading ≠ .lines → (∀ g ∈ D.generators, Unimodular g.action) ∧ ¬ InvariantLine D)

/-- The strict entry of B⁻¹gB for a triangular lattice basis B. -/
def entry (B g : Q) := ((g.a - g.d)*B.c + g.c*B.d) / B.a

def DS2 (D : Datum) : Prop :=
  UnitAtFive D.lattice.a ∧ UnitAtFive D.lattice.d ∧
  (D.grading ≠ .lines → Integral D.lattice.c) ∧
  ∀ g ∈ D.generators, Integral g.action.a ∧ Integral g.action.d ∧
    Integral (entry D.lattice g.action)

/-- Scale is absorbed into the existential form. Its Gram matrix on the
total lattice must already be integral and perfect. -/
def Perfect (m : Matrix) :=
  Integral m.a ∧ Integral m.b ∧ Integral m.c ∧ Integral m.d ∧ UnitAtFive m.det

def DS3 (D : Datum) : Prop :=
  ∃ ψ : Matrix, ψ.det ≠ 0 ∧ (D.grading = .lines → ψ.a = 0 ∧ ψ.d = 0) ∧
    Perfect (ψ.pull (.ofUpper D.lattice)) ∧
    ∀ g ∈ D.generators, ψ.pull (.ofUpper g.action) = ψ.scale g.twist

def DS4 (D : Datum) : Prop :=
  D.splitting.a = 1 ∧ D.splitting.d = 1 ∧
  (D.grading ≠ .lines → D.splitting.c = 0) ∧
  D.metric.SPD ∧ (D.grading = .lines → D.metric.b = 0) ∧
  (D.grading = .oddPlane →
    D.complexStructure.mul D.complexStructure = Matrix.eye.scale (-1) ∧
    D.metric.pull D.complexStructure = D.metric)

def testScalars : List Rat := [2,3,5/7,12,-1/10]

def readout (D : Datum) (u : Rat) (ps : List Prime) :=
  mass ps (apex u) * u.abs ^ D.archWeight

def DS5 (D : Datum) : Prop :=
  ∀ u ∈ testScalars, u ≠ 0 → ∀ ps, Complete ps u → readout D u ps = 1

def DerivedShtukaOf (D : Datum) := DS1 D ∧ DS2 D ∧ DS3 D ∧ DS4 D ∧ DS5 D

def standard (gs : List Generator) (grading : Grading) : Datum :=
  ⟨gs,grading,.diag 1 1,.diag 1 1,.eye,.symplectic,1⟩

def torus : Generator := ⟨.diag 2 1,2⟩
def shear (c : Rat) : Generator := ⟨⟨1,c,1⟩,1⟩
def extension (c : Rat) := standard [torus,shear c] .lines
def kummer := extension 5
def reducible := standard [torus] .evenPlane
def fractional := extension (1/5)
def wrongTwist := standard [⟨.diag 4 1,2⟩] .lines
def indefinite := { kummer with metric := ⟨1,0,0,-1⟩ }
def weightZero := { kummer with archWeight := 0 }

theorem standard_duality {gs : List Generator} {gr : Grading}
    (h : ∀ g ∈ gs, g.action.a * g.action.d = g.twist) : DS3 (standard gs gr) := by
  refine ⟨.symplectic, ?_, fun _ => ⟨rfl,rfl⟩, ?_, ?_⟩
  · unfold Matrix.det Matrix.symplectic
    grind
  · change Perfect (Matrix.symplectic.pull (.ofUpper (Upper.diag 1 1)))
    rw [Matrix.alternating]
    unfold Perfect UnitAtFive Integral
    decide +kernel
  · intro g hg
    rw [Matrix.alternating,h g hg]

theorem standard_metric (gs : List Generator) (gr : Grading) : DS4 (standard gs gr) := by
  refine ⟨rfl, rfl, fun _ => rfl, ?_,fun _ => rfl,fun _ => ?_⟩
  · change Matrix.eye.SPD
    unfold Matrix.SPD
    decide +kernel
  · change Matrix.symplectic.mul Matrix.symplectic = Matrix.eye.scale (-1) ∧
      Matrix.eye.pull Matrix.symplectic = Matrix.eye
    decide +kernel

theorem weight_one {D : Datum} (h : D.archWeight = 1) {u : Rat} (hu : u ≠ 0)
    {ps : List Prime} (hs : Complete ps u) : readout D u ps = 1 := by
  rw [readout,h,Rat.pow_one,product_formula hu hs]

theorem adelic {D : Datum} (h : D.archWeight = 1) : DS5 D :=
  fun _ _ hu _ hs => weight_one h hu hs

theorem extension_graded (c : Rat) : DS1 (extension c) := by
  refine ⟨?_,fun h => False.elim (h rfl)⟩
  simp only [extension,standard,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true, and_true, torus,shear,Upper.diag,UnitAtFive,Integral]
  decide +kernel

theorem extension_dual (c : Rat) : DS3 (extension c) := by
  apply standard_duality
  simp [torus,shear,Upper.diag]

theorem kummer_integral : DS2 kummer := by
  simp only [DS2,kummer,extension,standard,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true,ne_eq,not_true_eq_false,UnitAtFive,Integral]
  decide +kernel

theorem kummer_derived : DerivedShtukaOf kummer :=
  ⟨extension_graded _,kummer_integral,extension_dual _,standard_metric _ _,adelic rfl⟩

theorem fails_graded : ¬ DS1 reducible := by
  intro h
  apply (h.2 (by decide)).2
  refine ⟨1,0,.inl (by decide),?_⟩
  simp only [reducible,standard,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true]
  decide +kernel

theorem fails_integral : ¬ DS2 fractional := by
  intro h
  have hh := (h.2.2.2 (shear (1/5)) (by simp [fractional,extension,standard])).2.2
  exact (show ¬ Integral (entry (Upper.diag 1 1) (shear (1/5)).action) by
    unfold Integral; decide +kernel) hh

theorem fails_dual : ¬ DS3 wrongTwist := by
  rintro ⟨ψ,hn,hg,_,he⟩
  have e := he ⟨Upper.diag 4 1,2⟩ (by simp [wrongTwist,standard])
  have ha := hg rfl
  simp only [Matrix.pull, Matrix.ofUpper, Matrix.mul, Matrix.transpose,
    Matrix.scale, Upper.diag,Matrix.mk.injEq] at e
  unfold Matrix.det at hn
  grind

theorem fails_metric : ¬ DS4 indefinite := by
  intro h
  have hh := h.2.2.2.1.2.2
  exact (show ¬ 0 < (Matrix.mk 1 0 0 (-1)).det by decide +kernel) hh

theorem fails_adelic : ¬ DS5 weightZero := by
  intro h
  have hn : (2 : Rat) ≠ 0 := by grind
  obtain ⟨ps,hs⟩ := complete_exists hn
  have hh := h 2 (by simp [testScalars]) hn ps hs
  change mass ps (apex 2) * (2 : Rat).abs ^ (0 : Nat) = 1 at hh
  rw [Rat.pow_zero, Rat.mul_one] at hh
  have hp := product_formula hn hs
  rw [hh,Rat.one_mul, Rat.abs_of_nonneg (by grind)] at hp
  grind

theorem first_only : ¬ DS1 reducible ∧ DS2 reducible ∧ DS3 reducible ∧
    DS4 reducible ∧ DS5 reducible := by
  refine ⟨fails_graded,?_,?_,standard_metric _ _,adelic rfl⟩
  · simp only [DS2,reducible,standard,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true,ne_eq,UnitAtFive,Integral]
    decide +kernel
  · apply standard_duality
    simp [torus,Upper.diag]

theorem second_only : DS1 fractional ∧ ¬ DS2 fractional ∧ DS3 fractional ∧
    DS4 fractional ∧ DS5 fractional :=
  ⟨extension_graded _,fails_integral,extension_dual _,standard_metric _ _,adelic rfl⟩

theorem third_only : DS1 wrongTwist ∧ DS2 wrongTwist ∧ ¬ DS3 wrongTwist ∧
    DS4 wrongTwist ∧ DS5 wrongTwist := by
  refine ⟨⟨?_,fun h => False.elim (h rfl)⟩,?_,fails_dual,standard_metric _ _,adelic rfl⟩
  · simp only [wrongTwist,standard,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true,UnitAtFive,Integral]
    decide +kernel
  · simp only [DS2,wrongTwist,standard,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true,ne_eq,not_true_eq_false,UnitAtFive,Integral]
    decide +kernel

theorem fourth_only : DS1 indefinite ∧ DS2 indefinite ∧ DS3 indefinite ∧
    ¬ DS4 indefinite ∧ DS5 indefinite :=
  ⟨extension_graded _,kummer_integral,extension_dual _,fails_metric,adelic rfl⟩

theorem fifth_only : DS1 weightZero ∧ DS2 weightZero ∧ DS3 weightZero ∧
    DS4 weightZero ∧ ¬ DS5 weightZero :=
  ⟨extension_graded _,kummer_integral,extension_dual _,standard_metric [torus,shear 5] .lines,fails_adelic⟩

inductive Test where
  | graded | integral | dual | metric | adelic
  deriving DecidableEq

def holds (D : Datum) : Test → Prop
  | .graded => DS1 D
  | .integral => DS2 D
  | .dual => DS3 D
  | .metric => DS4 D
  | .adelic => DS5 D

def witness : Test → Datum
  | .graded => reducible
  | .integral => fractional
  | .dual => wrongTwist
  | .metric => indefinite
  | .adelic => weightZero

theorem independence (i j : Test) : holds (witness i) j ↔ i ≠ j := by
  cases i with
  | graded =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := first_only
    cases j <;> simp [holds,witness,h₁,h₂,h₃,h₄,h₅]
  | integral =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := second_only
    cases j <;> simp [holds,witness,h₁,h₂,h₃,h₄,h₅]
  | dual =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := third_only
    cases j <;> simp [holds,witness,h₁,h₂,h₃,h₄,h₅]
  | metric =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := fourth_only
    cases j <;> simp [holds,witness,h₁,h₂,h₃,h₄,h₅]
  | adelic =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := fifth_only
    cases j <;> simp [holds,witness,h₁,h₂,h₃,h₄,h₅]

theorem pairwise_independence {i j : Test} (h : i ≠ j) :
    (∃ D, holds D i ∧ ¬ holds D j) ∧ (∃ D, holds D j ∧ ¬ holds D i) :=
  ⟨⟨witness j,(independence j i).mpr (Ne.symm h),fun e => (independence j j).mp e rfl⟩,
   ⟨witness i,(independence i j).mpr h,fun e => (independence i i).mp e rfl⟩⟩

def algebra (D : Datum) := Upper.Generated (fun x => ∃ g ∈ D.generators, g.action = x)

/-- The nondegeneracy condition required of a trace-dual lattice. -/
def ShtukaOfTraceRigidity (D : Datum) : Prop :=
  ∀ x, algebra D x → (∀ y, algebra D y → Upper.trace (x.mul y) = 0) → x = Upper.diag 0 0

theorem kummer_matrix_unit : algebra kummer ⟨0,1,0⟩ := by
  have hu : algebra kummer (shear 5).action :=
    .gen ⟨shear 5,by simp [kummer,extension,standard],rfl⟩
  have he : Upper.scale (1/5) ((shear 5).action.sub (Upper.diag 1 1)) = ⟨0,1,0⟩ := by
    simp only [shear,Upper.diag,Upper.scale,Upper.sub,Upper.mk.injEq]
    grind
  rw [← he]
  exact .scale _ (.sub hu .unit)

theorem kummer_obstruction : DerivedShtukaOf kummer ∧ ¬ ShtukaOfTraceRigidity kummer := by
  refine ⟨kummer_derived,?_⟩
  intro h
  have he := h _ kummer_matrix_unit (by
    intro y _
    simp [Upper.trace,Upper.mul,Rat.add_zero])
  have := congrArg Upper.c he
  change (1 : Rat) = 0 at this
  grind

end ShtukaExtVisibility.Models
