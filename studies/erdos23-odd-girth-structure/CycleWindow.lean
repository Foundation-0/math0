/-
Integral inequalities at a light center of the weak circular coloring.
Scale all class weights to total (m+2)t. The named results give the
initial vote directions, the surplus lower bound with its equality
condition, the five surrounding pairs and the four pairs at a change.
The graph interpretation and the count of light centers are separate.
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

private theorem pairSum {t x y : Nat} (h : t*t ≤ x*y) : 2*t ≤ x+y := by
  apply Nat.mul_self_le_mul_self_iff.mp
  rw [show 2*t*(2*t) = 4*(t*t) by grind only]
  have pair := amgm x y
  omega

private theorem squareGap (a b : Nat) : 2*(a*b) ≤ a*a+b*b := by
  have h := amgm a b
  rw [show (a+b)*(a+b) = a*a+b*b+2*(a*b) by grind only] at h
  omega

/-- The two incident product bounds and the chosen vertex force
q+e ≤ s, where s is the surplus of the two joins. -/
theorem start {t r x q b e p d s : Nat}
    (light : 2*s < t) (total : x+q+b+e+2*r = 4*t+s)
    (left : t*t ≤ r*(x+q)) (right : t*t ≤ r*(b+e))
    (avg : 2*(t*t) ≤ r*(x+b))
    (pa : t*t ≤ x*p + r*q) (bc : t*t ≤ b*d + r*e) :
    q+e ≤ s ∧ q < p ∧ e < d := by
  have lower : 4*t ≤ 2*r+(x+b) := by
    apply Nat.mul_self_le_mul_self_iff.mp
    have g := amgm (2*r) (x+b)
    rw [Nat.mul_assoc] at g
    rw [show 4*t*(4*t) = 16*(t*t) by grind only]
    omega
  have small : q+e ≤ s := by omega
  have vote {a j k : Nat} (u : a+j+r ≤ 2*t+s) (v : j ≤ s)
      (w : t*t ≤ a*k+r*j) : j < k := by
    apply Nat.lt_of_not_le
    intro h
    have g : t*t ≤ j*(a+r) := by
      apply Nat.le_trans w
      rw [Nat.mul_comm j, Nat.add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    have h₁ := Nat.mul_le_mul_left j (show (a+r)+j ≤ 2*t+s by omega)
    have h₂ := Nat.mul_le_mul_left (2*t) v
    have h₃ := Nat.mul_le_mul_right (s-j) (show j ≤ 2*t by omega)
    have eq₁ : j*((a+r)+j) = j*(a+r)+j*j := by grind only
    have eq₂ : j*(2*t+s) = 2*(t*j)+j*s := by grind only
    have eq₃ : j*(s-j)+j*j = j*s := by rw [← Nat.mul_add, Nat.sub_add_cancel v]
    have eq₄ : 2*t*(s-j)+2*(t*j) = 2*s*t := by
      rw [show 2*(t*j) = 2*t*j by grind only, ← Nat.mul_add,
        Nat.sub_add_cancel v, Nat.mul_right_comm]
    have strict := Nat.mul_lt_mul_of_pos_right light (show 0 < t by omega)
    omega
  have a := pairSum left
  have z := pairSum right
  exact ⟨small, vote (by omega) (by omega) pa, vote (by omega) (by omega) bc⟩

/-- Polynomial estimate corresponding to (r²+r/2)(1/2-2A) < 1
in units with t=1, where delta=(r-t)². -/
private theorem ratio {r t delta : Nat} (ht : 0 < t)
    (gap : r*r+t*t = 2*(r*t)+delta) :
    r*t*(2*r+t) < 4*t*t*t + 4*delta*(2*r+t) := by
  have cube := Nat.mul_pos (Nat.mul_pos ht ht) ht
  rcases Nat.le_total r t with h | h
  · have m := Nat.mul_le_mul (Nat.mul_le_mul_right t h)
      (show 2*r+t ≤ 3*t by omega)
    rw [show t*t*(3*t) = 3*(t*t*t) by grind only] at m
    rw [show 4*t*t*t = 4*(t*t*t) by grind only]
    omega
  · obtain ⟨u, hu⟩ : ∃ u, r = t+u := ⟨r-t, by omega⟩
    subst r
    have g : (t+u)*(t+u)+t*t = 2*((t+u)*t)+u*u := by grind only
    have hd : delta = u*u := by omega
    rw [hd]
    have m := Nat.mul_le_mul_left (5*t) (squareGap t (4*u))
    have cert : 8*((t+u)*t*(2*(t+u)+t)) + 3*(t*t*t) + 64*(u*u*u)
        + 5*t*(t*t+4*u*(4*u)) =
        8*(4*t*t*t + 4*(u*u)*(2*(t+u)+t)) + 5*t*(2*(t*(4*u))) := by grind only
    omega

private theorem clearance {r t h s delta : Nat} (ht : 0 < t)
    (gap : r*r+t*t = 2*(r*t)+delta) (hs : 0 < s) (light : 2*s < t)
    (rel : h+2*delta = r*s) :
    (r+s)*h < 2*s*(t*t) := by
  have higher := Nat.mul_lt_mul_of_pos_left (ratio ht gap) hs
  have limit := Nat.mul_le_mul_right (2*delta*(2*r+t)) (Nat.le_of_lt light)
  have step := Nat.mul_le_mul_right (t*h) (Nat.le_of_lt light)
  apply Nat.lt_of_mul_lt_mul_left (a := 2*t)
  calc
    _ = 2*r*(t*h)+2*s*(t*h) := by grind only
    _ ≤ 2*r*(t*h)+t*(t*h) := Nat.add_le_add_left step _
    _ = t*(2*r+t)*h := by grind only
    _ < 2*t*(2*s*(t*t)) := by
      have eq : t*(2*r+t)*h+t*(2*delta*(2*r+t)) = s*(r*t*(2*r+t)) := by
        calc
          _ = t*(2*r+t)*(h+2*delta) := by grind only
          _ = _ := by rw [rel]; grind only
      have eq₂ : s*(4*t*t*t + 4*delta*(2*r+t)) =
          2*t*(2*s*(t*t)) + 2*s*(2*delta*(2*r+t)) := by grind only
      omega

/-- A denominator-cleared form of the two-variable concavity step.
The quantities P,D are the nonnegative parts of losses r-p,r-d. -/
private theorem concavity {r a b w P D : Nat} (hw : 0 < w)
    (p : P*(w+a) ≤ r*a) (d : D*(w+b) ≤ r*b) :
    (P+D)*(2*w+a+b) ≤ 2*r*(a+b) := by
  apply Nat.le_of_mul_le_mul_left _
    (show 0 < (w+a)*(w+b) from Nat.mul_pos (by omega) (by omega))
  calc
    _ = (2*w+a+b)*(P*(w+a)*(w+b) + D*(w+b)*(w+a)) := by grind only
    _ ≤ (2*w+a+b)*(r*a*(w+b) + r*b*(w+a)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ p) (Nat.mul_le_mul_right _ d))
    _ ≤ _ := by
      have h := Nat.mul_le_mul_left (r*w) (squareGap a b)
      have eq : (2*w+a+b)*(r*a*(w+b)+r*b*(w+a)) + r*w*(a*a+b*b) =
          (w+a)*(w+b)*(2*r*(a+b)) + r*w*(2*(a*b)) := by grind only
      omega

private theorem sideLoss {r x q p a b w t : Nat}
    (inner : r*(x+q) = t*t+a) (outer : t*t ≤ x*p+r*q)
    (room : w+(a+b) = t*t) (mass : t*t ≤ r*x+b) :
    (r-p)*(w+a) ≤ r*a := by
  have g : (r-p)*x ≤ a := by
    rcases Nat.le_total r p with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul]
      exact Nat.zero_le _
    · have v : (r-p)*x+p*x = r*x := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h]
      rw [Nat.mul_add] at inner
      rw [Nat.mul_comm x p] at outer
      omega
  calc
    _ ≤ (r-p)*(r*x) := Nat.mul_le_mul_left _ (by omega)
    _ = r*((r-p)*x) := by grind only
    _ ≤ _ := Nat.mul_le_mul_left _ g

private theorem lossBound {r t s a b delta P D : Nat} (ht : 0 < t)
    (light : 2*s < t) (gap : r*r+t*t = 2*(r*t)+delta)
    (rel : a+b+2*delta = r*s)
    (bound : ∀ w, 0 < w → w+(a+b) = t*t → (P+D)*(2*w+a+b) ≤ 2*r*(a+b)) :
    P+D ≤ 2*s ∧ (P+D = 2*s → s = 0) := by
  have tt := Nat.mul_pos ht ht
  by_cases zero : s = 0
  · subst s
    rw [Nat.mul_zero] at rel
    have ab : a+b = 0 := by omega
    have h := bound (t*t) tt (by omega)
    rw [ab, Nat.mul_zero] at h
    have p := Nat.le_of_mul_le_mul_right
      (Nat.le_trans h (Nat.zero_le (0*(2*(t*t)+a+b)))) (show 0 < 2*(t*t)+a+b by omega)
    omega
  have clear := clearance ht gap (by omega : 0 < s) light rel
  have room : a+b < t*t := by
    rcases Nat.le_total r s with h | h
    · have u := Nat.mul_le_mul_right s h
      have v := Nat.mul_self_lt_mul_self_iff.mpr (by omega : s < t)
      omega
    · apply Nat.lt_of_mul_lt_mul_left (a := 2*s)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2*s ≤ r+s)) clear
  let w := t*t-(a+b)
  have hw : 0 < w := by unfold w; omega
  have ew : w+(a+b) = t*t := by unfold w; omega
  have h := bound w hw ew
  have g : 2*r*(a+b) < 2*s*(2*w+a+b) := by
    have eq : 2*s*(2*w+a+b)+2*(s*(a+b)) = 2*(2*s*(t*t)) := by
      rw [← ew]
      grind only
    rw [Nat.add_mul] at clear
    rw [Nat.mul_assoc]
    omega
  have lt := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h g)
  omega

/-- The three exceptional pairs have surplus B-q-e in the paper's
notation. This theorem proves B ≥ 2t and rules out equality when the
center has positive surplus. The condition 2s < t follows from 125s < 59t. -/
theorem center {t r x q b e p d s : Nat}
    (light : 2*s < t) (total : x+q+b+e+2*r = 4*t+s)
    (left : t*t ≤ r*(x+q)) (right : t*t ≤ r*(b+e))
    (avg : 2*(t*t) ≤ r*(x+b))
    (pa : t*t ≤ x*p + r*q) (bc : t*t ≤ b*d + r*e) :
    8*t ≤ p+d+2*(x+q+b+e+r) ∧
    (8*t = p+d+2*(x+q+b+e+r) → s = 0) := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le left
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le right
  obtain ⟨delta, eq⟩ := Nat.exists_eq_add_of_le (squareGap r t)
  have rel : a+z+2*delta = r*s := by
    have big := congrArg (fun k => r*k) total
    change r*(x+q+b+e+2*r) = r*(4*t+s) at big
    rw [show r*(x+q+b+e+2*r) = r*(x+q)+r*(b+e)+2*(r*r) by grind only,
      show r*(4*t+s) = 4*(r*t)+r*s by grind only] at big
    omega
  have losses := lossBound (P := r-p) (D := r-d) (by omega : 0 < t) light eq rel (by
    intro w hw room
    have mass₁ : t*t ≤ r*x+z := by
      rw [Nat.mul_add] at avg hz
      omega
    have mass₂ : t*t ≤ r*b+a := by
      rw [Nat.mul_add] at avg ha
      omega
    have h₁ := sideLoss ha pa room mass₁
    have h₂ := sideLoss hz bc (by omega : w+(z+a) = t*t) mass₂
    exact concavity hw h₁ h₂)
  omega

/-- Sum across the five special pairs including both outer endpoints.
P' and D are their endpoint masses. The two outer product inequalities
follow from the votes at P and C and the dot products on the two seams. -/
theorem five {t r x q b e p d s P' D : Nat}
    (light : 125*s < 59*t) (total : x+q+b+e+2*r = 4*t+s)
    (left : t*t ≤ r*(x+q)) (right : t*t ≤ r*(b+e))
    (avg : 2*(t*t) ≤ r*(x+b))
    (pa : t*t ≤ x*p + r*q) (bc : t*t ≤ b*d + r*e)
    (hp : t*t ≤ p*P') (hd : t*t ≤ d*D) :
    12*t ≤ P'+2*(p+q+x+r+b+e+d)+D ∧
    (12*t = P'+2*(p+q+x+r+b+e+d)+D → s = 0) := by
  have c := center (s := s) (by omega) total left right avg pa bc
  have a := pairSum hp
  have z := pairSum hd
  omega

/-- Rational lower bound 707/250 on an endpoint sum when the product is
at least 2t². Subtracting 2t gives the surplus bound 207/250. -/
theorem change {t a b : Nat} (h : 2*(t*t) ≤ a*b) :
    707*t ≤ 250*(a+b) := by
  apply Nat.mul_self_le_mul_self_iff.mp
  have w := amgm a b
  rw [show 707*t*(707*t) = 499849*(t*t) by grind only,
    show 250*(a+b)*(250*(a+b)) = 62500*((a+b)*(a+b)) by grind only]
  omega

/-- The join between the two columns around a bottom-to-top vote
has surplus at least (707/250-2)t. The middle column has mass u. -/
theorem heavy {t a b u : Nat} (left : t*t ≤ a*u) (right : t*t ≤ b*u) :
    707*t ≤ 250*(a+b+u) := by
  apply change
  rw [Nat.add_mul]
  omega

/-- Lower bound for the four joins used at a short run of length three.
Here a,b are the two column masses at the change and p,q lower-bound
the masses needed on the outer side of each. -/
theorem outermost {t a b p q : Nat}
    (cross : 2*(t*t) ≤ a*b) (left : t*t ≤ a*p) (right : t*t ≤ b*q) :
    707*t ≤ 100*(2*a+2*b+p+q) := by
  have z : 2*(t*t) ≤ a*q+b*p := by
    apply pairSum
    rw [show a*q*(b*p) = a*p*(b*q) by grind only]
    exact Nat.mul_le_mul left right
  have c : 4*(t*t) ≤ (a+b)*(p+q) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have g := change cross
  by_cases h : a+b = 0
  · omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a+b by omega)
  let x := a+b
  have w : 250*x ≤ 1000*x := by omega
  have r : 707*t ≤ 250*x := g
  have cert : 250*x*(707*t)+707*t*(1000*x) ≤
      250*x*(1000*x)+707*t*(707*t) := by
    have v := Nat.mul_le_mul_right (250*x-707*t) (Nat.le_trans r w)
    have eq₁ : 707*t*(250*x-707*t)+707*t*(707*t) = 250*x*(707*t) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel r, Nat.mul_comm]
    have eq₂ : 1000*x*(250*x-707*t)+707*t*(1000*x) = 250*x*(1000*x) := by
      rw [Nat.mul_comm (707*t), ← Nat.mul_add, Nat.sub_add_cancel r, Nat.mul_comm]
    omega
  have lin : 1250*(x*(707*t)) ≤ 1250*(x*(100*(2*x))) + 499849*(t*t) := by
    rw [show 1250*(x*(707*t)) = 250*x*(707*t)+707*t*(1000*x) by grind only,
      show 1250*(x*(100*(2*x))) = 250*x*(1000*x) by grind only,
      show 499849*(t*t) = 707*t*(707*t) by grind only]
    exact cert
  have eq : (a+b)*(100*(2*a+2*b+p+q)) =
      x*(100*(2*x))+100*((a+b)*(p+q)) := by unfold x; grind only
  change 1250*((a+b)*(707*t)) ≤ _ at lin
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
#print axioms center
#print axioms five
#print axioms change
#print axioms heavy
#print axioms outermost
#print axioms turn
end OddGirth.CycleWindow
