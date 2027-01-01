/-
Pure Init. The parameters D,L count the full and omitted ordered squared mass
of one block, k is its clique number, m counts blocks and b counts independent
layers of relative mass 1/k. The common denominator is cleared by k^2.
-/
namespace BraidA

-- Direct inductions keep even the distributive and associative steps axiom free.
theorem distribute (a b c : Nat) : (a+b)*c = a*c+b*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ a, Nat.mul_succ b, ih,
        ← Nat.add_assoc, Nat.add_right_comm (a*c) (b*c) a, Nat.add_assoc (a*c+a)]

theorem associate (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

def width (k m b : Nat) := m * k + b
def total (k m b D : Nat) := width k m b * width k m b * D
def loss (k m b D L : Nat) := m * k * (k * L) + b * D

theorem joinIdentity (k m b D L e : Nat) (h : k * L + e = D) :
    width k m b * loss k m b D L + width k m b * (m * k * e) =
    total k m b D := by
  unfold total loss
  rw [← Nat.mul_add, Nat.add_right_comm (m*k*(k*L)) (b*D) (m*k*e),
      ← Nat.mul_add, h, ← distribute, ← associate]
  rfl

theorem joinStrict (k m b D L : Nat) (hk : 0 < k) (hm : 0 < m)
    (h : k * L < D) :
    width k m b * loss k m b D L < total k m b D := by
  have hmk := Nat.mul_pos hm hk
  have hw : 0 < width k m b := Nat.lt_of_lt_of_le hmk (Nat.le_add_right _ _)
  have hl : loss k m b D L < width k m b * D :=
    Nat.lt_of_lt_of_eq (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hmk) (b*D))
      (distribute (m*k) b D).symm
  exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hl hw)
    (associate (width k m b) (width k m b) D).symm

/-- The cubic at 56/45 is -1189/45^3, giving a rational lower endpoint. -/
theorem rootEndpoint :
    56^3 + 56^2*45 + 1189 = 2*56*45^2 + 45^3 := by decide +kernel

/-- At the endpoint the retained fraction is 21316/42525. -/
theorem cycleEndpoint :
    (2*45 + 56)^2 = 21316 ∧ 21*45^2 = 42525 ∧
    21316 + 21209 = 42525 ∧ 2*21209 + 107 = 42525 := by decide +kernel

theorem allWidths (m b : Nat) (hm : 0 < m) :
    width 2 m b * loss 2 m b 42525 21209 < total 2 m b 42525 :=
  joinStrict 2 m b 42525 21209 (by decide +kernel) hm (by decide +kernel)

theorem cycleMargin (m b : Nat) :
    width 2 m b * loss 2 m b 42525 21209 + width 2 m b * (m * 2 * 107) =
      total 2 m b 42525 :=
  joinIdentity 2 m b 42525 21209 107 cycleEndpoint.2.2.2

/-- Moments for (1,1,2)/4. Clear E by 4^2 and F and H by 4^3.
    The last equality gives H = 2r^3 for r = 1/4. -/
theorem orbitMoment :
    1*1 + 2*1*2 = 5 ∧ 1*1*2 = 2 ∧
    4^2 = 3*5 + 1^2 ∧ 27*2 + 2*4^3 = 9*5*4 + 2*1^3 := by
  decide +kernel

/-- Every width at least two has the required form, with at most one extra layer. -/
theorem everyWidth (n : Nat) :
    ∃ m b : Nat, 0 < m ∧ b ≤ 1 ∧ width 2 m b = n + 2 ∧
      width 2 m b * loss 2 m b 42525 21209 < total 2 m b 42525 := by
  induction n with
  | zero => exact ⟨1, 0, Nat.zero_lt_succ _, Nat.zero_le _, rfl, allWidths _ _ (Nat.zero_lt_succ _)⟩
  | succ n ih =>
    obtain ⟨m, b, hm, hb, he, _⟩ := ih
    cases b with
    | zero =>
      exact ⟨m, 1, hm, Nat.le.refl, congrArg Nat.succ he, allWidths _ _ hm⟩
    | succ b =>
      have bz : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hb)
      subst b
      have addTwo : width 2 (m+1) 0 = n.succ + 2 := by
        unfold width
        rw [Nat.succ_mul]
        exact congrArg Nat.succ he
      exact ⟨m+1, 0, Nat.zero_lt_succ _, Nat.zero_le _, addTwo,
        allWidths _ _ (Nat.zero_lt_succ _)⟩

/- An independent integral specialization at clique number three. -/
def rows : List (Int × Int × Int) :=
  [(339,271,429), (1000,-286,-536), (295,-73,529), (840,-98,-481),
   (614,42,-331), (415,149,694), (424,147,691), (805,-372,-401), (564,-354,-216)]
def masks : List Nat := [120,408,480,179,331,205,309,302,214]

def atIndex {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: t, i+1 => atIndex d t i

def edge (i j : Nat) := atIndex 0 masks i / 2^j % 2 == 1
def gram (i j : Nat) : Int :=
  let (a,b,c) := atIndex (0,0,0) rows i
  let (x,y,z) := atIndex (0,0,0) rows j
  a*x + b*y + c*z

def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumN n f + f n

def mass (omitOnly : Bool) : Nat :=
  sumN 9 fun i => sumN 9 fun j =>
    if omitOnly && edge i j then 0 else (gram i j).toNat ^ 2

theorem positiveGraph : ∀ i, i < 9 → edge i i = false ∧
    ∀ j, j < 9 → edge i j = edge j i ∧ 54 ≤ gram i j := by decide +kernel

theorem cliqueThree :
    (edge 0 3 && edge 0 4 && edge 3 4) = true ∧
    ∀ i, i < 9 → ∀ j, j < i → ∀ u, u < j → ∀ v, v < u →
      (edge i j && edge i u && edge i v && edge j u && edge j v && edge u v) = false := by
  decide +kernel

theorem integralMass :
    mass false = 21108989361466 ∧ mass true = 7036242657860 ∧
    3 * mass true + 261387886 = mass false := by decide +kernel

theorem integralFamily (m b : Nat) (hm : 0 < m) :
    width 3 m b * loss 3 m b (mass false) (mass true) < total 3 m b (mass false) :=
  joinStrict 3 m b _ _ (by decide +kernel) hm (by decide +kernel)

end BraidA
#print axioms BraidA.distribute
#print axioms BraidA.associate
#print axioms BraidA.joinIdentity
#print axioms BraidA.joinStrict
#print axioms BraidA.rootEndpoint
#print axioms BraidA.cycleEndpoint
#print axioms BraidA.allWidths
#print axioms BraidA.cycleMargin
#print axioms BraidA.orbitMoment
#print axioms BraidA.everyWidth
#print axioms BraidA.positiveGraph
#print axioms BraidA.cliqueThree
#print axioms BraidA.integralMass
#print axioms BraidA.integralFamily
