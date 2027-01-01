import Init

/-! Exact arithmetic for the linearisation at -sin(n x). Fourier ratios
and determinant variables are rational. The README describes the analytic
hypotheses needed to interpret the residue counts as dimensions. -/

namespace DeGregorio

def o (s : Rat) := -((s-1)^2)/(2*s)
def b (s : Rat) := (s^2-1)/(2*s)
def w (s : Rat) := (s-1)^2*(s+1)
def f (s : Rat) := w s/(2*s^2)
def C (s : Rat) := (s-1)^2*(s+2)/(s+1)
def c (s : Rat) := C s/4
def D (x : Rat) := (2+x*(1-x))/4
def Cp (s : Rat) := (s-1)*(2*s^2+5*s+5)/(s+1)^2

/-- The four Fourier contributions, with d the direction relative to sign k. -/
def link (s d : Rat) := (1+d-d*s-1/s)/2

theorem fourier_links (s : Rat) (hs : 0 < s) :
    link s 1 = o s ∧ link s (-1) = b s := by
  unfold link o b
  grind

theorem zero_column : o 1 = 0 ∧ b 1 = 0 := by unfold o b; grind

theorem skew_weight (s : Rat) (hs : 0 < s) :
    w (s+1) * o s + w s * b (s+1) = 0 := by
  unfold w o b
  grind

/-- A neighbouring pair contributes zero to the weighted energy derivative. -/
theorem energy_identity (s u v : Rat) (hs : 0 < s) :
    2*w s*u*(b (s+1)*v) + 2*w (s+1)*v*(o s*u) = 0 := by
  calc
    _ = 2*u*v*(w (s+1)*o s + w s*b (s+1)) := by grind
    _ = 0 := by rw [skew_weight s hs]; grind

theorem tail_product (s : Rat) (hs : 0 < s) :
    -(o s * b (s+1)) = c s ∧ f s * f (s+1) = c s := by
  unfold o b c C f w
  grind

theorem central_product (x : Rat) (hx : 0 < x) (h1 : x < 1) :
    b x * b (1-x) = D x ∧ f x * f (1-x) = D x := by
  unfold b D f w
  grind

theorem resonance (x : Rat) (hx : 0 < x) (h1 : x < 1) :
    c x * c (1-x) = D x * f (x+1) * f (1-x+1) := by
  rw [← (tail_product x hx).2, ← (tail_product (1-x) (by grind)).2,
      ← (central_product x hx h1).2]
  grind

theorem moment_kernel (s : Rat) (hs : 1 < s) :
    1/f s = 1/(s-1)^2 + 3/(2*(s-1)) + 1/(2*(s+1)) := by
  unfold f w
  grind

theorem flux (U W K t : Rat) :
    let J := t*U-K
    let V := W+t*(J-K)
    V*U-J^2 = U*W-K^2 := by grind

/-- Numerator after clearing the tail ratio f(x+1)/f(x+2) < x. -/
theorem tail_polynomial (x : Rat) (hx : 0 < x) :
    0 < (x+1)^4*(x+3)-x*(x+2)^3 := by
  have he : (x+1)^4*(x+3)-x*(x+2)^3 =
      x^5+6*x^4+12*x^3+10*x^2+5*x+3 := by grind
  rw [he]
  have h2 := Rat.pow_pos (n := 2) hx
  have h3 := Rat.pow_pos (n := 3) hx
  have h4 := Rat.pow_pos (n := 4) hx
  have h5 := Rat.pow_pos (n := 5) hx
  grind

theorem bridge_polynomial (x : Rat) (hx : 0 < x) (h1 : x < 1) :
    0 < (2+x*(1-x))*(x+1)-(1-x)*(x+2) := by
  have h : 0 < x*(1-x) := Rat.mul_pos hx (by grind)
  have he : (2+x*(1-x))*(x+1)-(1-x)*(x+2) = x*(4+x*(1-x)) := by grind
  rw [he]
  exact Rat.mul_pos hx (by grind)

theorem f_shift_pos (x : Rat) (hx : 0 < x) : 0 < f (x+1) := by
  unfold f w
  rw [Rat.div_def]
  apply Rat.mul_pos
  · exact Rat.mul_pos (Rat.pow_pos (by grind)) (by grind)
  · exact Rat.inv_pos.mpr (Rat.mul_pos (by decide) (Rat.pow_pos (by grind)))

theorem tail_ratio (x : Rat) (hx : 0 < x) :
    f (x+1)/f (x+1+1) < x := by
  rw [Rat.div_lt_iff (f_shift_pos (x+1) (by grind))]
  have hp := Rat.mul_pos hx (tail_polynomial x hx)
  have hd : 0 < 2*(x+1)^2*(x+2)^2 :=
    Rat.mul_pos (Rat.mul_pos (by decide) (Rat.pow_pos (by grind))) (Rat.pow_pos (by grind))
  rw [Rat.lt_iff_sub_pos, ← Rat.mul_pos_iff_of_pos_left hd]
  have he : 2*(x+1)^2*(x+2)^2*(x*f (x+1+1)-f (x+1)) =
      x*((x+1)^4*(x+3)-x*(x+2)^3) := by
    have clear (z : Rat) (hz : 0 < z) : f z * (2*z^2) = (z-1)^2*(z+1) :=
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (by decide) (Rat.pow_pos hz)))
    calc
      _ = x*(x+1)^2 * (f (x+1+1) * (2*(x+1+1)^2)) -
          (x+2)^2 * (f (x+1) * (2*(x+1)^2)) := by grind
      _ = _ := by rw [clear _ (by grind), clear _ (by grind)]; grind
  rw [he]
  exact hp

theorem bridge_ratio (x : Rat) (hx : 0 < x) (h1 : x < 1) :
    c x < D x * (1-x) := by
  have hp := Rat.mul_pos (show 0 < 1-x by grind) (bridge_polynomial x hx h1)
  rw [Rat.lt_iff_sub_pos, ← Rat.mul_pos_iff_of_pos_left (show 0 < 4*(x+1) by grind)]
  have he : 4*(x+1)*(D x*(1-x)-c x) =
      (1-x)*((2+x*(1-x))*(x+1)-(1-x)*(x+2)) := by
    unfold c C D
    grind
  rw [he]
  exact hp

theorem D_pos (x : Rat) (hx : 0 < x) (h1 : x < 1) : 0 < D x := by
  have := Rat.mul_pos hx (show 0 < 1-x by grind)
  unfold D
  grind

theorem axis_margin (x q : Rat) (hx : 0 < x) (h1 : x < 1) (hq : 0 ≤ q) :
    0 < (q+D x)*(1-f (x+1)/f (x+1+1))-c x := by
  have hd := D_pos x hx h1
  have ht := tail_ratio x hx
  have hb := bridge_ratio x hx h1
  have hm := Rat.mul_lt_mul_of_pos_left ht hd
  have hn := Rat.mul_nonneg hq (show 0 ≤ 1-f (x+1)/f (x+1+1) by grind)
  grind

/- On the imaginary axis write X = u - i*t*v and Y = r - i*t*l.
   The normalised expression makes sense at t = 0 by continuation. -/
def axis (q A B a b d u v r l : Rat) :=
  -(A*u)*((q+d)*(1-B*l)-b) - B*r*((q+d)*(1-A*v)-a)

theorem imaginary_part (t A B a b d u v r l : Rat) :
    let reU := A*u
    let imU := t-A*t*v
    let reV := B*r
    let imV := t-B*t*l
    (a-t*imU)*(t*reV) + (t*reU)*(b-t*imV) - d*(reU*imV+imU*reV) =
      t * axis (t^2) A B a b d u v r l := by
  unfold axis
  grind

theorem dominated_margin (x q v : Rat) (hx : 0 < x) (h1 : x < 1) (hq : 0 ≤ q)
    (hv : v ≤ 1/f (x+1+1)) :
    0 < (q+D x)*(1-f (x+1)*v)-c x := by
  have h := axis_margin x q hx h1 hq
  have hd := D_pos x hx h1
  have ha := Rat.mul_le_mul_of_nonneg_left hv (Rat.le_of_lt (f_shift_pos x hx))
  have hm := Rat.mul_le_mul_of_nonneg_left ha (show 0 ≤ q+D x by grind)
  grind

theorem axis_negative (x q u v r l : Rat) (hx : 0 < x) (h1 : x < 1) (hq : 0 ≤ q)
    (hu : 0 < u) (hr : 0 < r) (hv : v ≤ 1/f (x+1+1)) (hl : l ≤ 1/f (1-x+1+1)) :
    axis q (f (x+1)) (f (1-x+1)) (c x) (c (1-x)) (D x) u v r l < 0 := by
  have hy : 0 < 1-x := by grind
  have h := dominated_margin (1-x) q l hy (by grind) hq hl
  have he : D (1-x) = D x := by unfold D; grind
  rw [he] at h
  have hA := Rat.mul_pos (Rat.mul_pos (f_shift_pos x hx) hu) h
  have hB := Rat.mul_pos (Rat.mul_pos (f_shift_pos (1-x) hy) hr)
    (dominated_margin x q v hx h1 hq hv)
  unfold axis
  grind

theorem schur (z U V a b d : Rat) (hU : U ≠ 0) (hV : V ≠ 0) :
    ((z+a/U)*(z+b/V)-d)*U*V = (z*U+a)*(z*V+b)-d*U*V := by grind

theorem slack (x : Rat) (hx : 0 < x) (h1 : x < 1) :
    let p := x*(1-x)
    let h := 5*p/4
    D x-h-c x-c (1-x)-c x*c (1-x)/h = p*(4-11*p)/(20*(2+p)) := by
  have hp := Rat.mul_pos hx (show 0 < 1-x by grind)
  unfold D c C
  grind

theorem slack_pos (x : Rat) (hx : 0 < x) (h1 : x < 1) :
    let h := 5*x*(1-x)/4
    0 < D x-h-c x-c (1-x)-c x*c (1-x)/h := by
  have hp := Rat.mul_pos hx (show 0 < 1-x by grind)
  have hs : 0 ≤ (2*x-1)^2 := Lean.Grind.OrderedRing.sq_nonneg
  dsimp
  rw [show 5*x*(1-x)/4 = 5*(x*(1-x))/4 by grind, slack x hx h1, Rat.lt_div_iff (by grind),
      Rat.zero_mul]
  exact Rat.mul_pos hp (by grind)

theorem middle_sector (x : Rat) (hx : 3/10 ≤ x) (hh : x ≤ 1/2) :
    1/4 < 5*x*(1-x)/4 := by
  have := Rat.mul_nonneg (show 0 ≤ x-3/10 by grind) (show 0 ≤ 7/10-x by grind)
  grind

/- The trial ratio at u=1/s has numerator T over 2. The denominator of
   the backwards step is z/f(s)+r(s+1), with numerator B over E. -/
namespace Outgoing

def T (u z : Rat) := 2-2*z*u+(z^2-3*z)*u^2
def E (u : Rat) := 2*(1-u)^2*(1+u)^2
def B (u z : Rat) :=
  4*z*u*(1+u)+(1-u)^2*(2*(1+u)^2-2*z*u*(1+u)+(z^2-3*z)*u^2)

theorem denominator (u z : Rat) (hu : 0 < u) (hl : u < 1) :
    E u * (z/f (1/u) + T (u/(1+u)) z/2) = B u z := by
  have h : 1/f (1/u) = 2*u/((1-u)^2*(1+u)) := by
    unfold f w
    grind
  have hz : z/f (1/u) = z*(1/f (1/u)) := by grind
  rw [hz, h]
  have simp1 : E u * (z*(2*u/((1-u)^2*(1+u)))) = 4*z*u*(1+u) := by
    have hd : 0 < (1-u)^2*(1+u) := Rat.mul_pos (Rat.pow_pos (by grind)) (by grind)
    calc
      _ = 2*z*(1+u)*((2*u/((1-u)^2*(1+u)))*((1-u)^2*(1+u))) := by unfold E; grind
      _ = _ := by rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)]; grind
  have simp2 : (1+u)^2*T (u/(1+u)) z =
      2*(1+u)^2-2*z*u*(1+u)+(z^2-3*z)*u^2 := by
    have he : u/(1+u)*(1+u) = u := Rat.div_mul_cancel (by grind)
    unfold T
    grind
  rw [Rat.mul_add, simp1]
  unfold B
  rw [←simp2]
  unfold E
  grind

theorem denominator_order (u z : Rat) :
    B u z - E u*(1+z*u) =
    -u^2*z*(2*u^3-u^2*z+5*u^2+2*u*z-12*u-z-3) := by
  unfold B E
  grind

theorem residual_order (u z : Rat) :
    T u z * B u z - 2 * E u =
    u^3*z*(u^3*(z^3-8*z^2+17*z-6) + u^2*(-2*z^3+12*z^2-14*z-4)
        + u*(z^3+4*z^2-27*z+2) - 16*z+24) := by
  unfold T B E
  grind

theorem disk_slack (s : Rat) (hs : 0 < s) :
    1/s^2-(1+1/s)/(s+1)^2 = 1/(s^2*(s+1)) := by
  simp only [Rat.div_def, show ∀ a : Rat, a^2 = a*a by intro a; grind, Rat.inv_mul_rev]
  grind

end Outgoing

namespace Slope

/- Each polynomial certificate uses the nonnegative coordinates x and
   3 - 10*x. The term of index j is c_j x^j (3 - 10*x)^(d-j). -/
def homogeneous (x : Rat) : List Int → Rat
  | [] => 0
  | a :: p => a * (3 - 10*x)^p.length + x * homogeneous x p

theorem homogeneous_nonneg {x : Rat} (hx : 0 ≤ x) (ht : 10*x ≤ 3)
    {p : List Int} (hp : ∀ a ∈ p, 0 ≤ a) : 0 ≤ homogeneous x p := by
  induction p with
  | nil => exact Rat.le_refl
  | cons a p ih =>
    simp only [List.forall_mem_cons] at hp
    have ha : (0 : Rat) ≤ a := by simpa using Rat.intCast_le_intCast.mpr hp.1
    exact Rat.add_nonneg (Rat.mul_nonneg ha (Rat.pow_nonneg (by grind)))
      (Rat.mul_nonneg hx (ih hp.2))

def N (x : Rat) := (x-1)^2 * (x+2)
def M (x : Rat) := (x-1) * (2*x^2+5*x+5)
def D (x : Rat) := x+2+N (1+x)

theorem c_eq {x : Rat} (hx : 0 ≤ x) : C x * (x+1) = N x :=
  Rat.div_mul_cancel (by grind)

theorem cp_eq {x : Rat} (hx : 0 ≤ x) : Cp x * (x+1)^2 = M x :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by grind)))

theorem d_pos {x : Rat} (hx : 0 ≤ x) : 0 < D x := by
  have h := Rat.mul_nonneg (Rat.pow_nonneg (n := 2) hx) (show 0 ≤ 1+x+2 by grind)
  unfold D N
  grind

theorem d_eq {x : Rat} (hx : 0 ≤ x) :
    (1+C (1+x)) * (x+2) = D x := by
  have h := c_eq (show 0 ≤ 1+x by grind)
  unfold D
  grind

theorem d_ne {x : Rat} (hx : 0 ≤ x) : 1+C (1+x) ≠ 0 := by
  have := d_eq hx
  have := d_pos hx
  grind

def left (x : Rat) := Cp x / (1+C (1+x))
def right (y : Rat) := 1+C y / (1+C (1+y))
def factor (y : Rat) := -Cp y + C y * Cp (1+y)

theorem left_eq {x : Rat} (hx : 0 ≤ x) :
    left x * ((x+1)^2 * D x) = M x * (x+2) := by
  have h : left x * (1+C (1+x)) = Cp x := Rat.div_mul_cancel (d_ne hx)
  rw [←d_eq hx, ←cp_eq hx, ←h]
  grind

theorem right_eq {y : Rat} (hy : 0 ≤ y) :
    right y * ((y+1) * D y) = (y+1) * D y + N y * (y+2) := by
  have h : C y / (1+C (1+y)) * (1+C (1+y)) = C y := Rat.div_mul_cancel (d_ne hy)
  rw [←d_eq hy, ←c_eq hy]
  unfold right
  grind

theorem factor_eq {y : Rat} (hy : 0 ≤ y) :
    factor y * ((y+1)^2 * (y+2)^2) =
      -M y * (y+2)^2 + N y * M (1+y) * (y+1) := by
  rw [←cp_eq hy, ←c_eq hy, ←cp_eq (show 0 ≤ 1+y by grind)]
  unfold factor
  grind

def first : List Int :=
  [140, 11160, 390123, 7822581, 98656560, 805223106, 4196874462,
   13129290846, 21075548247, 10774701455]

def second : List Int :=
  [1692, 146376, 5597091, 124271883, 1767229587, 16709049261,
   105176866950, 425974259160, 1012943817540, 1105044711300, 102726480960]

theorem first_identity (x y : Rat) (hy : y = 1-x) :
    homogeneous x first =
      3^9 * (-2 * (M x * (x+2)) * ((y+1)*D y + N y*(y+2))
        - 5 * ((x+1)^2 * D x) * ((y+1) * D y)) := by
  subst y
  simp only [first, homogeneous, List.length_cons, List.length_nil, N, D, M]
  grind

theorem second_identity (x y : Rat) (hy : y = 1-x) :
    homogeneous x second =
      3^10 * (47 * (x+1) * ((y+1)^2 * (y+2)^2)
        - 20 * (x+1+N x) * (-M y * (y+2)^2 + N y * M (1+y) * (y+1))) := by
  subst y
  simp only [second, homogeneous, List.length_cons, List.length_nil, N, M]
  grind

theorem first_bound {x y : Rat} (hx : 0 ≤ x) (ht : 10*x ≤ 3) (hy : y = 1-x) :
    2 * (left x * right y) ≤ -5 := by
  have h : 0 ≤ homogeneous x first := homogeneous_nonneg hx ht (by decide)
  have hy₀ : 0 ≤ y := by grind
  have hd := Rat.mul_pos (Rat.mul_pos (Rat.pow_pos (n := 2) (show 0 < x+1 by grind))
    (d_pos hx)) (Rat.mul_pos (show 0 < y+1 by grind) (d_pos hy₀))
  rw [first_identity x y hy, ←left_eq hx, ←right_eq hy₀] at h
  apply Rat.le_of_mul_le_mul_right _ hd
  grind

theorem second_bound {x y : Rat} (hx : 0 ≤ x) (ht : 10*x ≤ 3) (hy : y = 1-x) :
    20 * ((1+C x) * factor y) ≤ 47 := by
  have h : 0 ≤ homogeneous x second := homogeneous_nonneg hx ht (by decide)
  have hy₀ : 0 ≤ y := by grind
  have hd := Rat.mul_pos (show 0 < x+1 by grind) (Rat.mul_pos
    (Rat.pow_pos (n := 2) (show 0 < y+1 by grind))
    (Rat.pow_pos (n := 2) (show 0 < y+2 by grind)))
  rw [second_identity x y hy, ←factor_eq hy₀, ←c_eq hx] at h
  apply Rat.le_of_mul_le_mul_right _ hd
  grind

theorem slope_bound {x y : Rat} (hx : 0 ≤ x) (ht : 10*x ≤ 3) (hy : y = 1-x) :
    Cp x / (1+C (1+x)) * (1+C y / (1+C (1+y))) +
      (1+C x) * (-Cp y + C y * Cp (1+y)) - (1-2*x) ≤ -649/1250 := by
  have h₁ := first_bound hx ht hy
  have h₂ := second_bound hx ht hy
  unfold left right at h₁
  unfold factor at h₂
  grind

end Slope

namespace Recurrence

/- h and dh are the finite recurrence and its derivative, evaluated
   together using the quotient rule. -/
def h : Nat → Rat → Rat
  | 0, _ => 1
  | k+1, s => 1 + C s / h k (s+1)

def dh : Nat → Rat → Rat
  | 0, _ => 0
  | k+1, s => Cp s / h k (s+1) - C s * dh k (s+1) / (h k (s+1))^2

theorem C_derivative (s : Rat) :
    ((2*(s-1)*(s+2)+(s-1)^2)*(s+1)-(s-1)^2*(s+2))/(s+1)^2 = Cp s := by
  unfold Cp
  grind

theorem C_nonneg {s : Rat} (hs : 0 ≤ s) : 0 ≤ C s := by
  unfold C
  rw [Rat.div_def]
  exact Rat.mul_nonneg (Rat.mul_nonneg Lean.Grind.OrderedRing.sq_nonneg (by grind))
    (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))

theorem C_tail {s : Rat} (hs : 1 ≤ s) : 0 ≤ Cp s := by
  have h := Rat.pow_nonneg (n := 2) (show 0 ≤ s by grind)
  unfold Cp
  rw [Rat.div_def]
  exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by grind))))

theorem C_centre {s : Rat} (hs : 0 ≤ s) (hs' : s ≤ 1) : Cp s ≤ 0 := by
  have h := Rat.pow_nonneg (n := 2) hs
  have he : -Cp s = (1-s)*(2*s^2+5*s+5)*((s+1)^2)⁻¹ := by unfold Cp; grind
  have hp : 0 ≤ -Cp s := by
    rw [he]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by grind))))
  grind

theorem h_ge (k : Nat) (s : Rat) (hs : 0 ≤ s) : 1 ≤ h k s := by
  induction k generalizing s with
  | zero => exact Rat.le_refl
  | succ k ih =>
    have hi := ih (s+1) (by grind)
    have := Rat.mul_nonneg (C_nonneg hs) (Rat.le_of_lt
      (Rat.inv_pos.mpr (show 0 < h k (s+1) by grind)))
    rw [h]
    grind

theorem h_le (k : Nat) (s : Rat) (hs : 0 ≤ s) : h k s ≤ 1+C s := by
  have hc := C_nonneg hs
  cases k with
  | zero => rw [h]; grind
  | succ k =>
    have hi := h_ge k (s+1) (by grind)
    have hm := Rat.mul_le_mul_of_nonneg_left hi hc
    rw [h]
    have he : C s / h k (s+1) ≤ C s := by
      apply Rat.not_lt.mp
      rw [Rat.lt_div_iff (by grind)]
      grind
    grind

/-- Comparison of logarithmic derivatives with denominators cleared. -/
theorem log_slope (s : Rat) (hs : 1 ≤ s) :
    C s * Cp (s+1) ≤ Cp s * C (s+1) := by
  let t := s-1
  have ht : 0 ≤ t := by unfold t; grind
  have hd : 0 < (s+1)^2*(s+2)^2 := Rat.mul_pos (Rat.pow_pos (by grind)) (Rat.pow_pos (by grind))
  have he : (s+1)^2*(s+2)^2*(Cp s * C (s+1) - C s * Cp (s+1)) =
      2*t*(t+1)*(t^3+8*t^2+25*t+24)*(s+2) := by
    have hc (r : Rat) (hr : 0 < r) : C r * (r+1) = (r-1)^2*(r+2) :=
      Rat.div_mul_cancel (by grind)
    have hp (r : Rat) (hr : 0 < r) : Cp r * (r+1)^2 = (r-1)*(2*r^2+5*r+5) :=
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by grind)))
    calc
      _ = Cp s * (s+1)^2 * (C (s+1) * (s+1+1)) * (s+2)
          - C s * (s+1) * (Cp (s+1) * (s+1+1)^2) * (s+1) := by grind
      _ = _ := by
        rw [hc _ (by grind), hc _ (by grind), hp _ (by grind), hp _ (by grind)]
        unfold t
        grind
  rw [Rat.le_iff_sub_nonneg]
  apply Rat.le_of_mul_le_mul_left _ hd
  rw [Rat.mul_zero, he]
  have h2 := Rat.pow_nonneg (n := 2) ht
  have h3 := Rat.pow_nonneg (n := 3) ht
  exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind))
    (by grind)

/-- If r is the next h and v its derivative, r >= 1 and v >= 0
    give the upper derivative bound directly. -/
theorem quotient_bound (u b r v : Rat) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hr : 1 ≤ r) (hv : 0 ≤ v) : b/r-u*v/r^2 ≤ b := by
  have hr' : 0 < r := by grind
  have hm := Rat.mul_le_mul_of_nonneg_left hr hb
  have hq : b/r ≤ b := by
    apply Rat.not_lt.mp
    rw [Rat.lt_div_iff hr']
    grind
  have hn := Rat.mul_nonneg (Rat.mul_nonneg hu hv)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n := 2) hr')))
  grind

theorem quotient_step (u b r v : Rat) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hr : 1 ≤ r) (hv : 0 ≤ v) (hv' : u*v ≤ b*r) :
    let d := b/r-u*v/r^2
    0 ≤ d ∧ d ≤ b ∧ u*d ≤ b*(1+u/r) := by
  have hr' : 0 < r := by grind
  have hp := Rat.pow_pos (n := 2) hr'
  have hn := Rat.mul_nonneg (Rat.mul_nonneg hu hv)
    (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  have hm := Rat.mul_le_mul_of_nonneg_left (show b/r-u*v/r^2 ≤ b/r by grind) hu
  refine ⟨?_, quotient_bound u b r v hu hb hr hv, ?_⟩
  · apply Rat.le_of_mul_le_mul_right _ hp
    have he : (b/r-u*v/r^2)*r^2 = b*r-u*v := by grind
    rw [he, Rat.zero_mul]
    grind
  · grind

theorem tail_derivative (k : Nat) (s : Rat) (hs : 1 ≤ s) :
    0 ≤ dh k s ∧ dh k s ≤ Cp s ∧ C s * dh k s ≤ Cp s * h k s := by
  have hb := C_tail hs
  have hu := C_nonneg (show 0 ≤ s by grind)
  induction k generalizing s with
  | zero => rw [dh, h]; grind
  | succ k ih =>
    have hr := h_ge k (s+1) (by grind)
    have hx : 1 ≤ s+1 := by grind
    have hz : 0 < C (s+1) := by
      unfold C
      rw [Rat.div_def]
      exact Rat.mul_pos (Rat.mul_pos (Rat.pow_pos (by grind)) (by grind))
        (Rat.inv_pos.mpr (by grind))
    obtain ⟨hv, _, hv'⟩ := ih (s+1) hx (C_tail hx) (Rat.le_of_lt hz)
    rw [dh, h]
    apply quotient_step _ _ _ _ hu hb hr hv
    have hm := Rat.mul_le_mul_of_nonneg_left hv' hu
    have hn := Rat.mul_le_mul_of_nonneg_right (log_slope s hs) (show 0 ≤ h k (s+1) by grind)
    apply Rat.le_of_mul_le_mul_left _ hz
    grind

theorem centre_step (u b r v R V : Rat) (hu : 0 ≤ u) (hb : b ≤ 0) (hr : 1 ≤ r)
    (hR : r ≤ R) (hv : 0 ≤ v) (hV : v ≤ V) :
    1+u/R ≤ 1+u/r ∧ b-u*V ≤ b/r-u*v/r^2 ∧ b/r-u*v/r^2 ≤ b/R ∧ b/R ≤ 0 := by
  have hp : 0 < r := by grind
  have hP : 0 < R := by grind
  have hq : 0 < r^2 := Rat.pow_pos hp
  have h1 : u/R ≤ u/r := by
    apply Rat.not_lt.mp
    rw [Rat.div_lt_iff hp, ← Rat.mul_lt_mul_right hP, show u/R*r*R = u*r by grind]
    have := Rat.mul_le_mul_of_nonneg_left hR hu
    grind
  have h2 : b ≤ b/r := by
    apply Rat.not_lt.mp
    rw [Rat.div_lt_iff hp]
    have := Rat.mul_le_mul_of_nonneg_left hr (show 0 ≤ -b by grind)
    grind
  have h3 : b/r ≤ b/R := by
    apply Rat.not_lt.mp
    rw [Rat.div_lt_iff hP, ← Rat.mul_lt_mul_right hp, show b/r*R*r = b*R by grind]
    have := Rat.mul_le_mul_of_nonneg_left hR (show 0 ≤ -b by grind)
    grind
  have h4 : 0 ≤ u*v/r^2 :=
    Rat.mul_nonneg (Rat.mul_nonneg hu hv) (Rat.le_of_lt (Rat.inv_pos.mpr hq))
  have h5 : u*v/r^2 ≤ u*V := by
    apply Rat.not_lt.mp
    rw [Rat.lt_div_iff hq]
    have := Rat.mul_le_mul_of_nonneg_left hr (Rat.le_of_lt hp)
    have h6 := Rat.mul_le_mul_of_nonneg_left hV hu
    have h7 := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ r^2 by grind)
      (Rat.mul_nonneg hu (show 0 ≤ V by grind))
    grind
  have h8 : b/R ≤ 0 := by
    apply Rat.not_lt.mp
    rw [Rat.lt_div_iff hP, Rat.zero_mul]
    exact Rat.not_lt.mpr hb
  grind

theorem centre (k : Nat) (s : Rat) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    1+C s/(1+C (1+s)) ≤ h (k+1) s ∧
    Cp s-C s*Cp (1+s) ≤ dh (k+1) s ∧
    dh (k+1) s ≤ Cp s/(1+C (1+s)) ∧ Cp s/(1+C (1+s)) ≤ 0 := by
  obtain ⟨hv, hV, _⟩ := tail_derivative k (s+1) (by grind)
  rw [dh, h, Rat.add_comm 1 s]
  exact centre_step _ _ _ _ _ _ (C_nonneg hs) (C_centre hs hs')
    (h_ge k (s+1) (by grind)) (h_le k (s+1) (by grind)) hv hV

def dF (k : Nat) (x : Rat) :=
  dh k x * h k (1-x) - h k x * dh k (1-x) - (1-2*x)

theorem transverse (k : Nat) (x : Rat) (hx : 0 ≤ x) (ht : x ≤ 3/10) :
    dF (k+1) x ≤ -649/1250 := by
  let y := 1-x
  have hy : 0 ≤ y := by unfold y; grind
  obtain ⟨_, _, hdx, hneg⟩ := centre k x hx (by grind)
  obtain ⟨hly, hdy, hup, hneg'⟩ := centre k y hy (by unfold y; grind)
  have hx' := h_ge (k+1) x hx
  have hy' := h_ge (k+1) y hy
  have ha := Rat.mul_le_mul_of_nonneg_right hdx (show 0 ≤ h (k+1) y by grind)
  have hb := Rat.mul_le_mul_of_nonneg_left hly (show 0 ≤ -(Cp x/(1+C (1+x))) by grind)
  have hc := Rat.mul_le_mul_of_nonneg_left hdy (show 0 ≤ h (k+1) x by grind)
  have hd := Rat.mul_le_mul_of_nonneg_right (h_le (k+1) x hx)
    (show 0 ≤ -Cp y+C y*Cp (1+y) by grind)
  apply Rat.le_trans _ (Slope.slope_bound hx (by grind) (show y = 1-x from rfl))
  change dh (k+1) x*h (k+1) y-h (k+1) x*dh (k+1) y-(1-2*x) ≤ _
  grind

end Recurrence

namespace Barrier

/- Ascending integer coefficients, with trailing zeros retained. -/
abbrev Poly := List Int

def eval (t : Rat) : Poly → Rat
  | [] => 0
  | a :: p => a + t * eval t p

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def scale (c : Int) (p : Poly) : Poly := p.map (c * ·)
def sub (p q : Poly) : Poly := add p (scale (-1) q)

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

def pow (p : Poly) : Nat → Poly
  | 0 => [1]
  | n + 1 => mul (pow p n) p

def compose : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add [a] (mul (compose p q) q)

theorem eval_add (t : Rat) (p q : Poly) :
    eval t (add p q) = eval t p + eval t q := by
  induction p generalizing q with
  | nil => simp [add, eval, Rat.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [add, eval, Rat.add_zero]
    | cons b q => rw [add, eval, eval, eval, ih, Rat.intCast_add]; grind

theorem eval_scale (t : Rat) (c : Int) (p : Poly) :
    eval t (scale c p) = c * eval t p := by
  induction p with
  | nil => simp [scale, eval]
  | cons a p ih =>
    change ((c * a : Int) : Rat) + t * eval t (scale c p) = _
    rw [ih, Rat.intCast_mul, eval]; grind

theorem eval_sub (t : Rat) (p q : Poly) :
    eval t (sub p q) = eval t p - eval t q := by
  rw [sub, eval_add, eval_scale, Rat.intCast_neg, Rat.intCast_one]; grind

theorem eval_mul (t : Rat) (p q : Poly) :
    eval t (mul p q) = eval t p * eval t q := by
  induction p with
  | nil => simp [mul, eval]
  | cons a p ih =>
    rw [mul, eval_add, eval_scale, eval, ih, eval, Rat.intCast_zero]; grind

theorem eval_pow (t : Rat) (p : Poly) (n : Nat) :
    eval t (pow p n) = eval t p ^ n := by
  induction n with
  | zero => simp [pow, eval, Rat.add_zero]
  | succ n ih => rw [pow, eval_mul, ih, Rat.pow_succ]

theorem eval_compose (t : Rat) (p q : Poly) :
    eval t (compose p q) = eval (eval t q) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [compose, eval_add, eval_mul, ih, eval, eval, eval]; grind

theorem nonneg {t : Rat} (ht : 0 ≤ t) {p : Poly} (hp : ∀ a ∈ p, 0 ≤ a) :
    0 ≤ eval t p := by
  induction p with
  | nil => exact Rat.le_refl
  | cons a p ih =>
    simp only [List.forall_mem_cons] at hp
    exact Rat.add_nonneg (by simpa using Rat.intCast_le_intCast.mpr hp.1)
      (Rat.mul_nonneg ht (ih hp.2))

theorem positive {t : Rat} (ht : 0 ≤ t) {a : Int} {p : Poly} (ha : 0 < a)
    (hp : ∀ b ∈ p, 0 ≤ b) : 0 < eval t (a :: p) := by
  have h₁ : (0 : Rat) < a := by simpa using Rat.intCast_lt_intCast.mpr ha
  have h₂ := Rat.mul_nonneg ht (nonneg ht hp)
  rw [eval]; grind

def P : Poly :=
  [359461, 321907, -18400, -71776, -18176, 21248, 45056, -20480, -16384, 32768]

/- Numerator of (p(s)/(d*s^m) - 1) * q(s+1)/(d*(s+1)^m) - C(s)
   over d^2*s^m*(s+1)^m, where m is positive. -/
def defect (d : Int) (m : Nat) (p q : Poly) : Poly :=
  sub (mul (sub p (scale d (pow [0,1] m))) (compose q [1,1]))
    (scale (d*d) (mul (mul (pow [0,1] m) (pow [1,1] (m-1)))
      (mul (pow [-1,1] 2) [2,1])))

theorem eval_defect (s : Rat) (d : Int) (m : Nat) (p q : Poly) :
    eval s (defect d m p q) =
      (eval s p - d * s^m) * eval (s+1) q -
      (d : Rat)^2 * ((s^m * (s+1)^(m-1)) * ((s-1)^2 * (s+2))) := by
  have h₁ : eval s [0,1] = s := by simp [eval, Rat.add_zero, Rat.zero_add]
  have h₂ : eval s [1,1] = s+1 := by simp [eval, Rat.add_zero]; grind
  have h₃ : eval s [-1,1] = s-1 := by simp [eval]; grind
  have h₄ : eval s [2,1] = s+2 := by simp [eval]; grind
  simp only [defect, eval_sub, eval_mul, eval_scale, eval_pow, eval_compose,
    Rat.intCast_mul, h₁, h₂, h₃, h₄]
  grind

/- h(s) = s * sum_{j=0}^16 a_j / s^j. The polynomial below is
   2^31 * s^15 * h(s). Coefficients in degrees 16 to 32 of its
   cleared residual are the equations through order 16 in 1/s. -/
def laurent : Poly :=
  [668089300283075, -122100323359680, -29744602484416, 5480858266112,
   1793156333056, -319941386240, -155661312000, 23557636096, 21096497152,
   -1205862400, -4703911936, -1191182336, 1392508928, 2952790016,
   -1342177280, -1073741824, 2147483648]

theorem laurent_prefix : scale 32768 (laurent.drop 7) = scale (2^31) P := by
  decide +kernel

theorem laurent_residual :
    (defect (2^31) 15 laurent laurent).drop 16 = List.replicate 17 0 := by
  decide +kernel

def plus : Poly := add P [32*32768]
def minus : Poly := sub P [32*32768]
def gap : Poly := compose (sub minus (scale 32768 (pow [0,1] 8))) [4,1]
def upper : Poly := compose (defect 32768 8 plus minus) [4,1]
def lower : Poly := compose (scale (-1) (defect 32768 8 minus plus)) [4,1]

theorem gap_coefficients : gap =
    [5230529521, 12593797235, 13433795488, 8332924832, 3312399616, 875025152,
     153612288, 17281024, 1130496, 32768] := by decide +kernel

theorem upper_coefficients : upper =
    [86189217816546660, 151237856350794511, 116437091919934985,
     51370829170270848, 14204841939962816, 2520759404420608,
     280337554540032, 17862715211776, 499258695680,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem lower_coefficients : lower =
    [21856050914488988, 39651355838549233, 31746290722195959,
     14642046148877696, 4252212542043200, 795651132793344,
     93608068053504, 6326540599296, 187936071680,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem shifted_signs {t : Rat} (ht : 0 ≤ t) :
    0 < eval t gap ∧ 0 < eval t upper ∧ 0 < eval t lower := by
  rw [gap_coefficients, upper_coefficients, lower_coefficients]
  exact ⟨positive ht (by decide) (by decide), positive ht (by decide) (by decide),
    positive ht (by decide) (by decide)⟩

def H (p : Poly) (s : Rat) : Rat := eval s p / (32768 * s^8)

theorem clear_defect {s : Rat} (hs : 0 < s) (p q : Poly) :
    eval s (defect 32768 8 p q) =
      (32768 * s^8) * (32768 * (s+1)^8) * ((H p s - 1) * H q (s+1) - C s) := by
  have h₁ : 0 < s+1 := by grind
  have hm : (0 : Rat) < 32768 := by decide
  have hp : H p s * (32768 * s^8) = eval s p :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos hm (Rat.pow_pos hs)))
  have hq : H q (s+1) * (32768 * (s+1)^8) = eval (s+1) q :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos hm (Rat.pow_pos h₁)))
  have hc : C s * (s+1) = (s-1)^2 * (s+2) := Rat.div_mul_cancel (Rat.ne_of_gt h₁)
  rw [eval_defect, ←hp, ←hq, ←hc]
  grind

theorem barriers {s : Rat} (hs : 4 ≤ s) :
    1 < H minus s ∧
    (H minus s - 1) * H plus (s+1) < C s ∧
    C s < (H plus s - 1) * H minus (s+1) := by
  have hs₀ : 0 < s := by grind
  have hs₁ : 0 < s+1 := by grind
  have hm : (0 : Rat) < 32768 := by decide
  have hd : 0 < 32768 * s^8 := Rat.mul_pos hm (Rat.pow_pos hs₀)
  have hdd := Rat.mul_pos hd (Rat.mul_pos hm (Rat.pow_pos (n := 8) hs₁))
  have h₄ : eval (s-4) [4,1] = s := by simp [eval]; grind
  obtain ⟨hg, hu, hl⟩ := shifted_signs (t := s-4) (by grind)
  rw [gap, eval_compose, h₄, eval_sub, eval_scale, eval_pow] at hg
  rw [upper, eval_compose, h₄, clear_defect hs₀, Rat.mul_pos_iff_of_pos_left hdd] at hu
  rw [lower, eval_compose, h₄, eval_scale, clear_defect hs₀] at hl
  refine ⟨(Rat.lt_div_iff hd).mpr ?_, ?_, (Rat.lt_iff_sub_pos _ _).mpr hu⟩
  · have hx : eval s [0,1] = s := by simp [eval, Rat.add_zero, Rat.zero_add]
    rw [hx] at hg
    grind
  · have h : 0 < (H plus (s+1) * (1 - H minus s) + C s) :=
      (Rat.mul_pos_iff_of_pos_left hdd).mp (by grind)
    grind

end Barrier

namespace Cutoff

def scale : Nat := 10^18
def left : Nat := 222056183900900592
def right : Nat := 222056183900900593

/-- Numerator and denominator, without cancellation. -/
abbrev Pair := Nat × Nat

/-- Homogeneous Horner evaluation of d^9 P(m/d) on the ten coefficients of P. -/
def homogeneous (m d : Int) : List Int → Int
  | [] => 0
  | a :: as => a * d^as.length + m * homogeneous m d as

/-- At s = m/d, scale H by 32768 m^8 d. The endpoint tests check positivity
of the seeds so conversion to Nat loses nothing. -/
def seed (m d : Nat) (upper : Bool) : Pair :=
  let pad : Int := (if upper then 32 else -32) * 32768 * (d : Int)^9
  ((homogeneous m d Barrier.P + pad).toNat, 32768*m^8*d)

/-- C(m/d), using the absolute difference to avoid a signed numerator. -/
def coeff (m d : Nat) : Pair :=
  ((m-d + (d-m))^2 * (m+2*d), (m+d)*d^2)

def step (c h : Pair) : Pair :=
  (c.2*h.1 + c.1*h.2, c.2*h.1)

/-- The difference from one, multiplied by h, equals c. -/
theorem step_identity (c h : Pair) :
    ((step c h).1 - (step c h).2) * h.1 * c.2 =
    c.1 * (step c h).2 * h.2 := by
  simp only [step, Nat.add_sub_cancel_left]
  ac_rfl

def leRatio (a b : Pair) : Prop := a.1 * b.2 ≤ b.1 * a.2

theorem step_reverses (c a b : Pair) (h : leRatio a b) :
    leRatio (step c b) (step c a) := by
  unfold leRatio at *
  simp only [step, Nat.add_mul]
  rw [Nat.mul_comm (c.2 * b.1) (c.2 * a.1)]
  apply Nat.add_le_add_left
  calc
    _ = c.1 * c.2 * (a.1 * b.2) := by ac_rfl
    _ ≤ c.1 * c.2 * (b.1 * a.2) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

def retreat (d : Nat) : Nat → Nat → Pair → Pair
  | 0, _, h => h
  | k+1, m, h => retreat d k (m-d) (step (coeff (m-d) d) h)

theorem retreat_even (d k m : Nat) (a b : Pair) (h : leRatio a b) :
    leRatio (retreat d (2*k) m a) (retreat d (2*k) m b) := by
  induction k generalizing m a b with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ]
    simp only [retreat]
    exact ih _ _ _ (step_reverses _ _ _ (step_reverses _ _ _ h))

theorem retreat_positive (d k m : Nat) (hd : 0 < d) (a : Pair)
    (h : 0 < a.1 ∧ 0 < a.2) :
    0 < (retreat d k m a).1 ∧ 0 < (retreat d k m a).2 := by
  induction k generalizing m a with
  | zero => exact h
  | succ k ih =>
    apply ih
    have hc : 0 < (coeff (m-d) d).2 :=
      Nat.mul_pos (by omega) (Nat.pow_pos hd)
    have hh := Nat.mul_pos hc h.1
    exact ⟨Nat.add_pos_left hh _, hh⟩

def endpoint (r : Nat) (upper : Bool) : Pair :=
  let m := r + 128 * scale
  retreat scale 128 m (seed m scale upper)

def validSeed (r : Nat) (upper : Bool) : Bool :=
  let h := seed (r + 128 * scale) scale upper
  0 < h.1 && 0 < h.2

/-- Compare 10^21 F with an integer after clearing the positive denominator. -/
def bound (r : Nat) (upper : Bool) (target : Int) : Bool :=
  let a := endpoint r upper
  let b := endpoint (scale-r) upper
  let p : Nat := a.1*b.1*scale^2
  let q : Nat := (2*scale^2 + r*(scale-r))*a.2*b.2
  let lhs := ((p : Int) - (q : Int)) * 10^21
  let rhs := target * Int.ofNat (a.2*b.2*scale^2)
  validSeed r upper && validSeed (scale-r) upper &&
    (if upper then lhs < rhs else rhs < lhs)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem lower_sign : bound left false 319 = true ∧ bound left true 324 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem upper_sign : bound right false (-2756) = true ∧ bound right true (-2751) = true := by
  decide +kernel

/-- Nonzero residues; assigning one growing mode to each is an unproved analytic premise. -/
def residues (n : Nat) := List.range' 1 (n-1)

theorem index_three_halves (n : Nat) : (residues n).length = n - 1 :=
  List.length_range'

/-- Abstract cutoff predicate; its spectral interpretation is not formalized. -/
def survivors (n : Nat) (beyond : Nat → Bool) : List Nat :=
  (residues n).filter (fun r => beyond r && beyond (n-r))

/-- Conditional residue count given the floor property of beyond, including integral n theta. -/
theorem index_two (n q : Nat) (beyond : Nat → Bool)
    (floor : ∀ r, beyond r = true ↔ q < r) :
    (survivors n beyond).length = n - 1 - 2*q := by
  let test := fun r => beyond r && beyond (n-r)
  change ((List.range' 1 (n-1)).filter test).length = _
  by_cases h : 2*q < n
  · let len := n - 1 - 2*q
    have l : (List.range' 1 q).filter test = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      rw [List.mem_range'_1] at hr
      simp only [test, Bool.and_eq_true, floor]
      omega
    have c : (List.range' (1+q) len).filter test = List.range' (1+q) len := by
      apply List.filter_eq_self.mpr
      intro r hr
      rw [List.mem_range'_1] at hr
      simp only [test, Bool.and_eq_true, floor]
      omega
    have u : (List.range' (1+q+len) q).filter test = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      rw [List.mem_range'_1] at hr
      simp only [test, Bool.and_eq_true, floor]
      omega
    have split : List.range' 1 (n-1) = List.range' 1 q ++
        List.range' (1+q) len ++ List.range' (1+q+len) q := by
      rw [List.range'_append_1, Nat.add_assoc 1 q len, List.range'_append_1]
      congr 1
      omega
    rw [split, List.filter_append, List.filter_append, l, c, u]
    simp [len]
  · have empty : (List.range' 1 (n-1)).filter test = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r _
      simp only [test, Bool.and_eq_true, floor]
      omega
    rw [empty, List.length_nil]
    omega

theorem rational_index_two (n p d : Nat) (hd : 0 < d) :
    (survivors n (fun r => decide (n*p < r*d))).length = n - 1 - 2*(n*p/d) := by
  apply index_two
  intro r
  rw [decide_eq_true_eq, Nat.div_lt_iff_lt_mul hd]

/-- Conditional count from a supplied enclosure of the abstract predicate; not a spectral theorem. -/
theorem enclosed_indices (n : Nat) (beyond : Nat → Bool)
    (bounds : ∀ r, (n*right < r*scale → beyond r = true) ∧
      (beyond r = true → n*left < r*scale))
    (equal : n*left/scale = n*right/scale) :
    (survivors n beyond).length = n - 1 - 2*(n*left/scale) := by
  apply index_two
  intro r
  have hd : 0 < scale := by decide
  constructor
  · exact fun h => (Nat.div_lt_iff_lt_mul hd).mpr ((bounds r).2 h)
  · rw [equal, Nat.div_lt_iff_lt_mul hd]
    exact (bounds r).1

theorem small_dimensions (beyond : Nat → Nat → Bool)
    (bounds : ∀ n r, (n*right < r*scale → beyond n r = true) ∧
      (beyond n r = true → n*left < r*scale)) :
    (List.range' 2 8).map (fun n => (survivors n (beyond n)).length) =
      [1,2,3,2,3,4,5,6] := by
  have equal : (List.range' 2 8).all (fun n => n*left/scale == n*right/scale) = true := by
    decide +kernel
  rw [List.all_eq_true] at equal
  calc
    _ = (List.range' 2 8).map (fun n => n - 1 - 2*(n*left/scale)) :=
      List.map_congr_left (fun n hn => enclosed_indices n _ (bounds n) (eq_of_beq (equal n hn)))
    _ = _ := by decide +kernel

def value (a : Pair) := (a.1 : Rat) / (a.2 : Rat)

theorem homogeneous_eval (p : List Int) (m d : Int) (hd : (d : Rat) ≠ 0) :
    (homogeneous m d p : Rat) * d =
    (d : Rat)^p.length * Barrier.eval ((m : Rat)/d) p := by
  induction p with
  | nil => simp [homogeneous, Barrier.eval]
  | cons a p ih =>
    rw [homogeneous, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul,
      Rat.intCast_pow, List.length_cons, Rat.pow_succ, Barrier.eval]
    calc
      _ = a * (d : Rat)^p.length * d + m * ((homogeneous m d p : Rat) * d) := by grind
      _ = _ := by rw [ih]; grind

theorem coeff_value (m d : Nat) (hd : 0 < d) :
    value (coeff m d) = C ((m : Rat)/d) := by
  have hd' := Rat.natCast_pos.mpr hd
  have hm : 0 ≤ (m : Rat) := Rat.natCast_nonneg
  have ha : (((m-d+(d-m) : Nat) : Rat))^2 = ((m : Rat)-d)^2 := by
    rcases Nat.le_total d m with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]
      have e : ((m-d : Nat) : Rat)+d = m := by rw [← Rat.natCast_add, Nat.sub_add_cancel h]
      grind
    · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add]
      have e : ((d-m : Nat) : Rat)+m = d := by rw [← Rat.natCast_add, Nat.sub_add_cancel h]
      grind
  unfold coeff value
  dsimp only
  rw [Rat.natCast_mul, Rat.natCast_pow, ha]
  simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_pow, Rat.natCast_ofNat]
  let z := (m : Rat)/d
  have hz : z * d = m := Rat.div_mul_cancel (Rat.ne_of_gt hd')
  have hz' : 0 ≤ z := Rat.mul_nonneg hm (Rat.le_of_lt (Rat.inv_pos.mpr hd'))
  have hc : C z * (z+1) = (z-1)^2*(z+2) := Rat.div_mul_cancel (by grind)
  have hn := Rat.ne_of_gt (Rat.mul_pos (show 0 < (m : Rat)+d by grind)
    (Rat.pow_pos (n := 2) hd'))
  have he : ((m : Rat)-d)^2 * (m+2*(d : Rat)) = C z * ((m+(d : Rat))*d^2) := by
    rw [←hz, show z*d+d=(z+1)*d by grind, show z*d-d=(z-1)*d by grind,
        show z*d+2*d=(z+2)*d by grind]
    grind
  rw [he, Rat.mul_div_cancel hn]

theorem step_value (c a : Pair) (hc : 0 < c.2) (hp : 0 < a.1) (hq : 0 < a.2) :
    value (step c a) = 1 + value c / value a := by
  have h1 := Rat.natCast_pos.mpr hc
  have h2 := Rat.natCast_pos.mpr hp
  have h3 := Rat.natCast_pos.mpr hq
  simp only [step, value, Rat.natCast_mul, Rat.natCast_add]
  grind

theorem seed_value (m d : Nat) (u : Bool) (hm : 0 < m) (hd : 0 < d)
    (hs : 0 < (seed m d u).1) :
    value (seed m d u) =
    Barrier.H (if u then Barrier.plus else Barrier.minus) ((m : Rat)/d) := by
  have hm' := Rat.natCast_pos.mpr hm
  have hd' := Rat.natCast_pos.mpr hd
  let z := (m : Rat)/d
  let pol := if u then Barrier.plus else Barrier.minus
  have hz : z * d = m := Rat.div_mul_cancel (Rat.ne_of_gt hd')
  have hz' : 0 < z := Rat.mul_pos hm' (Rat.inv_pos.mpr hd')
  have hh := homogeneous_eval Barrier.P m d (by simpa using Rat.ne_of_gt hd')
  rw [show Barrier.P.length = 10 from rfl, Rat.intCast_natCast, Rat.intCast_natCast] at hh
  have he : (homogeneous m d Barrier.P : Rat) =
      (d : Rat)^9 * Barrier.eval z Barrier.P := by
    have hf : (homogeneous m d Barrier.P : Rat)*d = ((d : Rat)^9*Barrier.eval z Barrier.P)*d :=
      by rw [hh]; unfold z; grind
    have := congrArg (fun a : Rat => a / d) hf
    simpa only [Rat.mul_div_cancel (Rat.ne_of_gt hd')] using this
  let pad : Int := (if u then 32 else -32) * 32768 * (d : Int)^9
  have hcast : ((seed m d u).1 : Rat) = ((homogeneous m d Barrier.P + pad : Int) : Rat) := by
    change (((homogeneous m d Barrier.P + pad).toNat : Nat) : Rat) = _
    change 0 < (homogeneous m d Barrier.P + pad).toNat at hs
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega)]
  have hnum : ((seed m d u).1 : Rat) = (d : Rat)^9 * Barrier.eval z pol := by
    rw [hcast, Rat.intCast_add, he]
    cases u <;>
      simp only [pol, pad, Bool.false_eq_true, ite_false, ite_true, Barrier.plus, Barrier.minus,
        Barrier.eval_add, Barrier.eval_sub, Barrier.eval, Rat.intCast_mul, Rat.intCast_pow,
        Rat.intCast_natCast, Rat.intCast_ofNat, Rat.intCast_neg] <;> grind
  have hden : ((seed m d u).2 : Rat) = 32768*(m : Rat)^8*d := by
    simp only [seed, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  have hp : Barrier.H pol z * (32768*z^8) = Barrier.eval z pol :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (by decide) (Rat.pow_pos hz')))
  have hmul : ((seed m d u).1 : Rat) = Barrier.H pol z * (32768*(m : Rat)^8*d) := by
    rw [hnum, ←hp, ←hz]
    grind
  have hn := Rat.ne_of_gt (Rat.mul_pos
    (Rat.mul_pos (show (0 : Rat) < 32768 by decide) (Rat.pow_pos (n := 8) hm')) hd')
  unfold value
  rw [hmul, hden, Rat.mul_div_cancel hn]

end Cutoff

end DeGregorio
