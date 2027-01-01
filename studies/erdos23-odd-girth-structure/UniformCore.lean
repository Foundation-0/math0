/-
Integer forms of three inequalities in Uniform.md.

The cut argument, trigonometric steps and integral estimate are on paper.
No graph or calculus library is needed here. Degree masses in the third
inequality can be scaled by a common denominator.
-/

namespace OddGirth.Uniform

/-- If the target rate is p/(2q), cutting an induced bipartite ball
against an optimally colored complement of mass b gives (1).
The parameters left and right are the two orientation costs. -/
theorem boundary {p q n b cost rest left right x y : Nat}
    (bad : p * (n*n) < 2*q * cost)
    (small : 2*q * rest ≤ p * (b*b))
    (flip : cost ≤ rest + min left right)
    (capacity : left + right ≤ x*y) :
    p * (n*n) < p * (b*b) + q * (x*y) := by
  have h : 2 * min left right ≤ left + right := by omega
  have upper := Nat.mul_le_mul_left (2*q) flip
  rw [Nat.mul_add] at upper
  have fee := Nat.mul_le_mul_left q (Nat.le_trans h capacity)
  rw [← Nat.mul_assoc, Nat.mul_comm q 2] at fee
  omega

private theorem amgm {a b c : Nat} (h : c*c ≤ a*b) : 2*c ≤ a+b := by
  have sq : 4*(a*b) ≤ (a+b)*(a+b) := by
    rcases Nat.le_total a b with h' | h'
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
      have e : 4*(a*(a+d)) + d*d = (a+(a+d))*(a+(a+d)) := by grind only
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
      have e : 4*((b+d)*b) + d*d = (b+d+b)*(b+d+b) := by grind only
      omega
  apply Nat.mul_self_le_mul_self_iff.mp
  have e : 2*c*(2*c) = 4*(c*c) := by grind only
  omega

/-- The algebra behind (2). The residual masses a,b,c are the masses
outside three consecutive balls. Any z up to the geometric mean of
(n² − a²) and (n² − c²) can be used in place of the square root. -/
theorem angle {a b c n z : Nat} (h₁ : a ≤ n) (h₂ : b ≤ a) (h₃ : c ≤ b)
    (hz : z*z ≤ (n-a)*(n+a)*((n-c)*(n+c))) :
    2*(n*n)*((a-b)*(b-c)) + ((n-b)*(n+b))*(a*c+z)
    ≤ n*n*((n-b)*(n+b)) := by
  let u := (n-a)*(n-c)*((n+b)*(n+b))
  let v := (n+a)*(n+c)*((n-b)*(n-b))
  let d := (n-b)*(n+b)
  have sq : (d*z)*(d*z) ≤ u*v := by
    have e : u*v = d*d*((n-a)*(n+a)*((n-c)*(n+c))) := by
      unfold u v d
      grind only
    rw [e, show d*z*(d*z) = d*d*(z*z) by grind only]
    exact Nat.mul_le_mul_left _ hz
  have fm := amgm sq
  have eqn : 4*(n*n)*((a-b)*(b-c)) + 2*d*(a*c) + u + v = 2*(n*n)*d := by
    unfold d u v
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h₁
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h₂
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h₃
    rw [show c+r+m-(c+r) = m by omega,
        show c+r-c = r by omega,
        show c+r+m+l-(c+r+m) = l by omega,
        show c+r+m+l-(c+r) = m+l by omega,
        show c+r+m+l-c = r+m+l by omega]
    grind only
  change _ + d*(a*c+z) ≤ n*n*d
  rw [Nat.mul_add]
  simp only [Nat.mul_assoc] at eqn fm ⊢
  omega

/-- Four times b² times the capped square in (4). -/
def penalty (b d : Nat) : Nat :=
  min (4*(b*b)) (if d ≤ 2*b then (2*b-d)*(2*b-d) else (d-2*b)*(d-2*b))

private theorem atom {b d y : Nat} (hd : d ≤ y) :
    penalty b d + (4*b-y)*d ≤ 4*(b*b) := by
  unfold penalty
  by_cases hy : 4*b ≤ y
  · rw [Nat.sub_eq_zero_of_le hy, Nat.zero_mul, Nat.add_zero]
    exact Nat.min_le_left _ _
  have hi := Nat.mul_le_mul_right d hd
  have eqn : (4*b-y)*d + y*d = 4*b*d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  split
  · have e : (2*b-d)*(2*b-d) + 4*b*d = 4*(b*b) + d*d := by
      generalize hv : 2*b-d = v
      have h : v+d = 2*b := by omega
      grind only
    omega
  · have e : (d-2*b)*(d-2*b) + 4*b*d = 4*(b*b) + d*d := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 2*b ≤ d by omega)
      rw [show 2*b+r-2*b = r by omega]
      grind only
    omega

abbrev Layer := List (Nat × Nat)

def sumLayer (f : Nat → Nat) : Layer → Nat
  | [] => 0
  | (w,d)::xs => w*f d + sumLayer f xs

private theorem sumAtom {b y : Nat} {xs : Layer} (h : ∀ a ∈ xs, a.2 ≤ y) :
    sumLayer (penalty b) xs + (4*b-y)*sumLayer id xs
      ≤ 4*(b*b)*sumLayer (fun _ => 1) xs := by
  induction xs with
  | nil => simp [sumLayer]
  | cons a xs ih =>
    obtain ⟨w,d⟩ := a
    have prev := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have one := Nat.mul_le_mul_left w (atom (b := b) (d := d) (h (w,d) (by simp)))
    simp only [sumLayer, id, Nat.mul_one, Nat.mul_add]
    rw [Nat.mul_left_comm (4*b-y) w d, Nat.mul_comm (4*(b*b)) w]
    rw [Nat.mul_add] at one
    omega

/-- Integer layer inequality (4), multiplied by 2b² and rearranged.
Each pair in xs holds one vertex's mass and weighted degree. -/
theorem degreePenalty {b y : Nat} {xs : Layer}
    (cap : ∀ a ∈ xs, a.2 ≤ y) (heavy : 2*(b*b) ≤ sumLayer id xs) :
    sumLayer (penalty b) xs + 8*b*(b*b)
      ≤ 2*y*(b*b) + 4*(b*b)*sumLayer (fun _ => 1) xs := by
  have a := sumAtom (b := b) cap
  have u := Nat.mul_le_mul_left (4*b-y) heavy
  have low : 8*b*(b*b) ≤ 2*y*(b*b) + (4*b-y)*(2*(b*b)) := by
    have h := Nat.mul_le_mul_right (2*(b*b)) (show 4*b ≤ y+(4*b-y) by omega)
    rw [Nat.add_mul, show 4*b*(2*(b*b)) = 8*b*(b*b) by grind only,
        show y*(2*(b*b)) = 2*y*(b*b) by grind only] at h
    exact h
  omega

#print axioms boundary
#print axioms angle
#print axioms degreePenalty
end OddGirth.Uniform
