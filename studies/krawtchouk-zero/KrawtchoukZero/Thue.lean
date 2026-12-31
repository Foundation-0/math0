import KrawtchoukZero.SmallOffsets

namespace KrawtchoukZero

/-- Binary cubic used for the offset-seven reduction. -/
def H (Y X : Int) : Int := Y^3 - 21*Y^2*X + 35*Y*X^2 - 7*X^3

theorem offset_seven_even (a b : Int) :
    8 * offsetPoly a b 7 0 3 =
      H (2*(2*b+1)+1) (2*(2*a)+1) + 32*(3*(2*(2*b+1)+1)-7*(2*(2*a)+1)) := by
  simp [offsetPoly, sumTo, falling, choose, Int.pow_succ, Int.pow_zero, H]
  grind

private theorem thue_homogeneous (g X Y : Int) : H (g*Y) (g*X) = g^3 * H Y X := by
  unfold H
  grind

private theorem thue_coordinates (X Y : Int) :
    let t := 3*Y-7*X
    let s := 2*X-Y
    H Y X = t*(13*t^2+154*t*s+588*s^2)+728*s^3 := by
  dsimp [H]
  grind

private theorem primitive_coordinates (X Y : Int) (h : Int.gcd X Y = 1) :
    Int.gcd (3*Y-7*X) (2*X-Y) = 1 := by
  apply Int.gcd_eq_one_iff.mpr
  intro d ht hs
  have hx : d ∣ X := by
    have hd := Int.dvd_add ht (Int.dvd_mul_of_dvd_right (b := 3) hs)
    have he : (3*Y-7*X) + 3*(2*X-Y) = -X := by grind
    rw [he] at hd
    exact Int.dvd_neg.mp hd
  have hy : d ∣ Y := by
    have hd := Int.dvd_add (Int.dvd_mul_of_dvd_right (b := 2) hx) (Int.dvd_neg.mpr hs)
    have he : 2*X + -(2*X-Y) = Y := by grind
    rwa [he] at hd
  exact Int.gcd_eq_one_iff.mp h d hx hy

private theorem thue_divisor (g X Y : Int) (hcop : Int.gcd X Y = 1)
    (he : g^2*H Y X = -32*(3*Y-7*X)) : H Y X ∣ (23296 : Int) := by
  let t := 3*Y-7*X
  let s := 2*X-Y
  let h := H Y X
  have ht : h ∣ 32*t := by
    refine ⟨-(g^2), ?_⟩
    change 32*t = h * -(g^2)
    change g^2*h = -32*t at he
    grind
  have hst : Int.gcd t (s^3) = 1 :=
    Int.gcd_pow_right_of_gcd_eq_one (k := 3) (primitive_coordinates X Y hcop)
  have h1 : h ∣ 23296*t := by
    have ha : (23296 : Int)*t = 728*(32*t) := by grind
    rw [ha]
    exact Int.dvd_mul_of_dvd_right ht
  have h2 : h ∣ 23296*s^3 := by
    have ha := thue_coordinates X Y
    change h = t*(13*t^2+154*t*s+588*s^2)+728*s^3 at ha
    have hm : 23296*s^3 = 32*h - (32*t)*(13*t^2+154*t*s+588*s^2) := by
      rw [ha]
      grind
    rw [hm]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (Int.dvd_refl h)) (Int.dvd_mul_of_dvd_left ht)
  have hd := Int.dvd_coe_gcd h1 h2
  rw [Int.gcd_mul_left, hst] at hd
  exact hd

/-- Normalize the even first coordinate of the seven branch. -/
theorem offset_seven_thue_even (A B k : Nat) (hm : A+B = 2*k+7)
    (hp : A%2 = 0) (hz : coeff A B k = 0) :
    ∃ g X Y t : Int, 0 < g ∧
      2*(A : Int)+1 = g*X ∧ 2*(B : Int)+1 = g*Y ∧ Int.gcd X Y = 1 ∧
      t = 3*Y-7*X ∧ g^2*H Y X = -32*t ∧ H Y X ≠ 0 ∧ H Y X ∣ (23296 : Int) := by
  let a := A/2
  let b := B/2
  let x := 2*(A : Int)+1
  let y := 2*(B : Int)+1
  have ha : x = 2*(2*(a : Int))+1 := by dsimp [x,a]; omega
  have hb : y = 2*(2*(b : Int)+1)+1 := by dsimp [y,b]; omega
  have hpoly := (coeff_eq_zero_iff_offset A B k a b 3 0 1 (by dsimp [a]; omega)
    (by dsimp [b]; omega) (by decide) (by decide) (by dsimp [a,b]; omega)).mp hz
  have hf := offset_seven_even (a : Int) (b : Int)
  change offsetPoly (a : Int) (b : Int) 7 0 3 = 0 at hpoly
  rw [hpoly, Int.mul_zero, ← ha, ← hb] at hf
  let g : Nat := Int.gcd x y
  let X : Int := x / g
  let Y : Int := y / g
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_left y (by dsimp [x]; omega)
  have hX : x = (g : Int)*X := (Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)).symm
  have hY : y = (g : Int)*Y := (Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)).symm
  have hcop : Int.gcd X Y = 1 := Int.gcd_ediv_gcd_ediv_gcd hg
  rw [hX, hY, thue_homogeneous] at hf
  have hcleared : (g : Int)*(g^2*H Y X) = (g : Int)*(-32*(3*Y-7*X)) := by grind
  have he := Int.eq_of_mul_eq_mul_left (by omega : (g : Int) ≠ 0) hcleared
  have hd := thue_divisor (g : Int) X Y hcop he
  have hnz : H Y X ≠ 0 := by
    intro h0
    obtain ⟨z,hz⟩ := hd
    rw [h0, Int.zero_mul] at hz
    contradiction
  exact ⟨g,X,Y,3*Y-7*X,by omega,hX,hY,hcop,rfl,he,hnz,hd⟩

/-- Every ordered offset-seven zero maps to the finite Thue problem. The finite
enumeration over the divisors of 23296 is external, using PARI/GP 2.19.1. -/
theorem offset_seven_thue (A B k : Nat) (_hk : A ≤ k)
    (hm : A+B = 2*k+7) (hz : coeff A B k = 0) :
    ∃ U V : Nat, ((U=A ∧ V=B) ∨ (U=B ∧ V=A)) ∧ U%2 = 0 ∧ V%2 = 1 ∧
      ∃ g X Y t : Int, 0 < g ∧ 2*(U : Int)+1 = g*X ∧ 2*(V : Int)+1 = g*Y ∧
        Int.gcd X Y = 1 ∧ t = 3*Y-7*X ∧ g^2*H Y X = -32*t ∧
        H Y X ≠ 0 ∧ H Y X ∣ (23296 : Int) := by
  by_cases h : A%2 = 0
  · exact ⟨A,B,Or.inl ⟨rfl,rfl⟩,h,by omega,offset_seven_thue_even A B k hm h hz⟩
  · have h' : B%2 = 0 := by omega
    have hz' : coeff B A k = 0 := by rw [coeff_swap A B k, hz, Int.mul_zero]
    exact ⟨B,A,Or.inr ⟨rfl,rfl⟩,h',by omega,offset_seven_thue_even B A k (by omega) h' hz'⟩

end KrawtchoukZero
