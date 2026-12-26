/-
Integral inequalities for the weak circular threshold. Scale the class
masses to have total (m+2)t. These lemmas verify the arithmetic of the
dense stretch, the five exceptional pairs and one change. The graph and remaining
arc arguments are separate.
-/
namespace OddGirth.CycleWindow

private theorem amgm (x y : Nat) : 4*(x*y) ≤ (x+y)*(x+y) := by
  rcases Nat.le_total x y with h | h
  · have a : 4*(x*y) + (y-x)*(y-x) = (x+y)*(x+y) := by
      generalize ht : y-x = t
      have e : y = x+t := by omega
      rw [e]
      grind only
    omega
  · have a : 4*(x*y) + (x-y)*(x-y) = (x+y)*(x+y) := by
      generalize ht : x-y = t
      have e : x = y+t := by omega
      rw [e]
      grind only
    omega

private theorem scaleSquare {n x t y : Nat} (h : n*x ≤ y*t) :
    (n*n)*(x*x) ≤ (y*y)*(t*t) := by
  have g := Nat.mul_le_mul h h
  rw [show n*x*(n*x) = n*n*(x*x) by grind only,
      show y*t*(y*t) = y*y*(t*t) by grind only] at g
  exact g

private theorem initMajor {t r x b : Nat} (ht : 0 < t) (h : 2*(t*t) ≤ r*(x+b))
    (hs : 40*(r+b) ≤ 89*t) : 3*t < 5*x := by
  by_cases a : 3*t < 5*x
  · exact a
  have w : 40*(r+(x+b)) ≤ 113*t := by omega
  have e := scaleSquare w
  have g := amgm r (x+b)
  have tpos := Nat.mul_pos ht ht
  omega

/-- The starting vertex has a large neighbour mass and the two adjacent
joins have a small combined surplus. -/
theorem start {t r x q b e : Nat} (ht : 0 < t) (small : 80*r ≤ 89*t)
    (adj₁ : 40*(r+(x+q)) ≤ 89*t) (adj₂ : 40*(r+(b+e)) ≤ 89*t)
    (mass : 2*(t*t) ≤ r*(x+b)) :
    r < 2*x ∧ r < 2*b ∧ t < 2*x ∧ t < 2*b ∧ 2*q < t ∧ 2*e < t := by
  have hx := initMajor ht mass (by omega)
  have hb := initMajor (x := b) (b := x) ht (by rwa [Nat.add_comm b x]) (by omega)
  have lower : 4*t ≤ 2*r + (x+b) := by
    apply Nat.mul_self_le_mul_self_iff.mp
    have g := amgm (2*r) (x+b)
    rw [Nat.mul_assoc] at g
    rw [show 4*t*(4*t) = 16*(t*t) by grind only]
    omega
  omega

/-- Propagate the majority row across a join. The missing rectangle has
masses M and e. The next class of mass z consists of e and the new majority. -/
theorem propagate {t u z M e : Nat} (ht : 0 < t) (join : 40*(u+z) ≤ 89*t)
    (old : t ≤ 2*M) (missing : M*e + t*t ≤ u*z) :
    2*e < t ∧ t+2*e < 2*z := by
  have tt := Nat.mul_pos ht ht
  have oldProd := Nat.mul_le_mul_right e old
  rw [Nat.mul_assoc] at oldProd
  constructor
  · by_cases h : t ≤ 2*e
    · have hn := Nat.mul_le_mul old h
      rw [show 2*M*(2*e) = 4*(M*e) by grind only] at hn
      have a := amgm u z
      have b := scaleSquare join
      omega
    omega
  · by_cases h : 2*z ≤ t+2*e
    · have hn := Nat.mul_le_mul_left t h
      rw [Nat.mul_add, show t*(2*z) = 2*(t*z) by grind only,
          show t*(2*e) = 2*(t*e) by grind only] at hn
      have hu : t ≤ 2*u := by
        by_cases h' : 2*u ≤ t
        · have g := Nat.mul_le_mul_right z h'
          rw [Nat.mul_assoc] at g
          omega
        omega
      let w := 2*u-t
      have hw : 2*u = t+w := by unfold w; omega
      have g : 4*(u*z) = 2*(t*z)+w*(2*z) := by
        calc
          _ = (2*u)*(2*z) := by grind only
          _ = (t+w)*(2*z) := by rw [hw]
          _ = _ := by grind only
      have limit : 20*(w+2*z) ≤ 69*t := by omega
      have qa := amgm w (2*z)
      have qb := scaleSquare limit
      omega
    omega

private theorem gapSide {t r x q p : Nat} (heavy : r < 2*x)
    (outer : t*t ≤ x*p + r*q) (inner : t*t ≤ r*(x+q)) :
    r*r + 2*(t*t) ≤ r*(p + 2*(x+q)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x by omega)
  let u := 2*x-r
  have hu : 2*x = r+u := by unfold u; omega
  have a := Nat.mul_le_mul_left r outer
  have b := Nat.mul_le_mul_left u inner
  have eq₁ : x*(r*r+2*(t*t)) = x*(r*r) + r*(t*t) + u*(t*t) := by
    calc
      _ = x*(r*r) + (2*x)*(t*t) := by grind only
      _ = _ := by rw [hu]; grind only
  have eq₂ : x*(r*(p + 2*(x+q))) = x*(r*r) + r*(x*p+r*q) + u*(r*(x+q)) := by
    calc
      _ = r*(x*p) + (2*x)*(r*(x+q)) := by grind only
      _ = _ := by rw [hu]; grind only
  omega

/-- The five exceptional pairs have sum of endpoint masses at least 12t,
hence total surplus at least 2t. P' and D stand for the two outer masses. -/
theorem five {t r x q b e p d P' D : Nat}
    (hr : 0 < r) (hx : r < 2*x) (hb : r < 2*b)
    (hp : t*t ≤ p*P') (hd : t*t ≤ d*D)
    (pa : t*t ≤ x*p + r*q) (bc : t*t ≤ b*d + r*e)
    (left : t*t ≤ r*(x+q)) (right : t*t ≤ r*(b+e)) :
    12*t ≤ P' + 2*(p+q+x+r+b+e+d) + D := by
  have a := gapSide hx pa left
  have z := gapSide hb bc right
  have ag {u v : Nat} (h : t*t ≤ u*v) : 2*t ≤ u+v := by
    apply Nat.mul_self_le_mul_self_iff.mp
    rw [show 2*t*(2*t) = 4*(t*t) by grind only]
    have pair := amgm u v
    omega
  have m := ag hp
  have n := ag hd
  have main : 8*t ≤ p+d+2*(x+q+b+e+r) := by
    apply Nat.le_of_mul_le_mul_left _ hr
    have ag₀ : 2*(r*t) ≤ r*r + t*t := by
      have h := amgm r t
      rw [show (r+t)*(r+t) = r*r + t*t + 2*(r*t) by grind only] at h
      omega
    rw [show r*(8*t) = 8*(r*t) by grind only]
    rw [show r*(p+d+2*(x+q+b+e+r)) =
      r*(p+2*(x+q)) + r*(d+2*(b+e)) + 2*(r*r) by grind only]
    omega
  omega

/-- Five product inequalities at one change imply a surplus of at least
two units over the four consecutive pairs. Here z is the combined weight
of the two minority cells in the two columns that change rows. -/
theorem turn {t H u z b c d J : Nat}
    (hu : t*t ≤ u*H) (hz : t*t ≤ u*z) (flip : t*t ≤ z*(b+c))
    (hb : t*t ≤ b*(c+d)) (hd : t*t ≤ d*J) :
    10*t ≤ H+2*(u+z+b+c+d)+J := by
  have ag {x y : Nat} (h : t*t ≤ x*y) : 2*t ≤ x+y := by
    apply Nat.mul_self_le_mul_self_iff.mp
    rw [show 2*t*(2*t) = 4*(t*t) by grind only]
    have pair := amgm x y
    omega
  have a := ag hu
  have f := ag hz
  have g := ag flip
  have h := ag hb
  have i := ag hd
  omega

#print axioms start
#print axioms propagate
#print axioms five
#print axioms turn
end OddGirth.CycleWindow
