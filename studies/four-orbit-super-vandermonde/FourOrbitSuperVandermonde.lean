import Init

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

structure Row where
  x : Int
  y : Int
  z : Int
  w : Int

def minor (a b c : Row) :=
  a.y*(b.z*c.w-b.w*c.z) - a.z*(b.y*c.w-b.w*c.y) + a.w*(b.y*c.z-b.z*c.y)

def det (a b c d : Row) :=
  a.x*minor b c d - b.x*minor a c d + c.x*minor a b d - d.x*minor a b c

def f (q x : Int) := q*x*(1+x)
def orbit (q x : Int) : Row := ⟨x, f q x, f q (f q x), f q (f q (f q x))⟩
def D (q a b c d : Int) := det (orbit q a) (orbit q b) (orbit q c) (orbit q d)

def liftRow (q t : Int) (r : Row) : Row :=
  let y := q*(r.x+r.y)
  let z := q*y+q^3*(r.y+r.z)
  ⟨t*r.x,t*y,t*z,t*(q*z+q^5*(r.y+r.z+q*r.w))⟩

def red (q x : Int) : Row :=
  ⟨1,x,x^2*(2+x),x^2*(1+x)^3*(2+q*x*(1+x))⟩

theorem step (q x : Int) : orbit q x = liftRow q x (red q x) := by
  unfold orbit f liftRow red
  dsimp only
  congr 1 <;> grind only

theorem cols (q a b c d : Int) (A B C E : Row) :
    det (liftRow q a A) (liftRow q b B) (liftRow q c C) (liftRow q d E) =
    q^10*a*b*c*d*det A B C E := by
  unfold det minor liftRow
  dsimp only
  grind only

def H (q s h k : Int) := 6+4*q+(2+6*q)*s+4*q*h+q*k

def R (q a b c d : Int) :=
  let s := a+b
  let h := a^2+b*s
  let k := a^3+b*h
  let t := s+c
  let i := h+c*t
  let j := k+c*i
  let u := t+d
  let l := i+d*u
  10+2*q+2*a*H q a (a^2) (a^3)+b*(2+a)*H q s h k+
    c*(2+s)*H q t i j+d*(2+t)*H q u l (j+d*l)

def V (a b c d : Int) := (b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c)

theorem rows (q a b c d : Int) :
    det (red q a) (red q b) (red q c) (red q d) = V a b c d * R q a b c d := by
  unfold det minor red V R H
  dsimp only
  grind only

def B (q a b c d : Int) := q^10*a*b*c*d*V a b c d

theorem factor (q a b c d : Int) : D q a b c d = B q a b c d * R q a b c d := by
  unfold D B
  rw [step, step, step, step, cols, rows, ← Int.mul_assoc]

theorem positive (q a b c d : Int) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) : 0 < R q a b c d := by
  unfold R H
  dsimp only
  repeat first | assumption | apply Int.add_pos | apply Int.mul_pos | apply Int.pow_pos | decide

theorem regular (q a b c d : Int) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) : D q a b c d ≠ 0 ↔ V a b c d ≠ 0 := by
  rw [factor]
  have hr := positive q a b c d hq ha hb hc hd
  simp [B, Int.mul_eq_zero, Int.pow_ne_zero (Int.ne_of_gt hq),
    Int.ne_of_gt ha, Int.ne_of_gt hb, Int.ne_of_gt hc, Int.ne_of_gt hd, Int.ne_of_gt hr]

def Exact (p : Int) (n : Nat) (x : Int) := p^n ∣ x ∧ ¬ p^(n+1) ∣ x

def Prime (p : Int) := 1 < p ∧ ∀ x y : Int, p ∣ x*y → p ∣ x ∨ p ∣ y

theorem shift {p x : Int} {n : Nat} (hp : Prime p) (hx : Exact p n x)
    (y : Int) (k : Nat) : p^(n+k) ∣ x*y ↔ p^k ∣ y := by
  obtain ⟨h, e⟩ := hx
  obtain ⟨u, rfl⟩ := h
  have h0 : p ≠ 0 := Int.ne_of_gt (Int.lt_trans (by decide) hp.1)
  rw [Int.pow_succ, Int.mul_dvd_mul_iff_left (Int.pow_ne_zero h0)] at e
  rw [Int.pow_add, Int.mul_assoc, Int.mul_dvd_mul_iff_left (Int.pow_ne_zero h0)]
  suffices ∀ z : Int, p^k ∣ u*z → p^k ∣ z from
    ⟨this y, Int.dvd_mul_of_dvd_right⟩
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    rw [Int.pow_succ, Int.mul_comm (p^k)] at hz ⊢
    obtain ⟨t, rfl⟩ := (hp.2 u z (Int.dvd_trans (Int.dvd_mul_right p _) hz)).resolve_left e
    rw [Int.mul_left_comm, Int.mul_dvd_mul_iff_left h0] at hz
    exact Int.mul_dvd_mul (Int.dvd_refl p) (ih t hz)

theorem valuation {q a b c d p : Int} {n : Nat} (hp : Prime p)
    (hx : Exact p n (B q a b c d)) (k : Nat) :
    Exact p (n+k) (D q a b c d) ↔ Exact p k (R q a b c d) := by
  unfold Exact
  rw [factor, Nat.add_assoc, shift hp hx, shift hp hx]

def L (q a b c d : Int) := 10+2*q+(12+8*q)*(a+b+c+d)

theorem jet (q g a b c d : Int) :
    g^2 ∣ R q (g*a) (g*b) (g*c) (g*d) - L q (g*a) (g*b) (g*c) (g*d) := by
  let s := a+b
  let h := a^2+b*s
  let k := a^3+b*h
  let t := s+c
  let i := h+c*t
  let j := k+c*i
  let u := t+d
  let l := i+d*u
  let F := fun (x y z w v : Int) =>
    x*(y*(6+4*q)+(2+g*y)*((2+6*q)*z+4*q*g*w+q*g^2*v))
  refine ⟨F a 0 a (a^2) (a^3) + F b a s h k + F c s t i j + F d t u l (j+d*l), ?_⟩
  unfold L R H
  dsimp only [F,l,u,j,i,t,k,h,s]
  grind only

theorem law {q a b c d p g : Int} {n : Nat} (hp : Prime p)
    (hx : Exact p n (B q (g*a) (g*b) (g*c) (g*d))) (k : Nat) (hk : p^k ∣ g^2) :
    p^(n+k) ∣ D q (g*a) (g*b) (g*c) (g*d) ↔ p^k ∣ L q (g*a) (g*b) (g*c) (g*d) := by
  rw [factor, shift hp hx]
  exact Int.dvd_iff_dvd_of_dvd_sub (Int.dvd_trans hk (jet q g a b c d))

def hank (G : Int → Int → Int → Int → Int → Int) (q x : Int) :=
  G q x (f q x) (f q (f q x)) (f q (f q (f q x)))

theorem sharp :
    Exact 5 30 (hank B 5 40) ∧ Exact 5 32 (hank D 5 40) ∧
    Exact 5 3 (hank L 5 40) ∧ Exact 5 33 (hank D 15 30) ∧
    Exact 5 30 (hank B 15 30) ∧ Exact 5 2 (hank L 15 30) := by
  unfold Exact
  decide +kernel

def root (F : Int → Int) (m : Int) : Nat → Int
  | 0 => 0
  | k+1 => let r := root F m k; r + m*F r

theorem liftLaw (F : Int → Int) (m p S : Int) (hp : Prime p)
    (hs : p ∣ 1+m*S) (hf : ∀ x y, F x = F y + S*(x-y)) (q : Int) (k : Nat) :
    p^k ∣ F q ↔ p^k ∣ q-root F m k := by
  have hu : Exact p 0 S := by
    simp only [Exact, Nat.zero_add, Int.pow_zero, Int.pow_one, Int.one_dvd, true_and]
    intro h
    have := (Int.dvd_add_left (Int.dvd_mul_of_dvd_right (b := m) h)).mp hs
    have h1 := hp.1
    exact absurd (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega)) (by decide)
  have hr : p^k ∣ F (root F m k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let r := root F m k
      have e : F (r+m*F r) = F r*(1+m*S) := by rw [hf _ r]; grind only
      rw [root, e, Int.pow_succ]
      exact Int.mul_dvd_mul ih hs
  have h := shift hp hu (q-root F m k) k
  rw [Nat.zero_add] at h
  rw [hf q (root F m k), Int.dvd_add_right hr, h]

theorem allDepths {p m a b c d q : Int} {n : Nat} (hp : Prime p) (hm : p = 1+2*m)
    (hx : Exact p n (B q (p*a) (p*b) (p*c) (p*d))) (k : Nat) :
    p^(n+k) ∣ D q (p*a) (p*b) (p*c) (p*d) ↔
    p^k ∣ q-root (fun z => R z (p*a) (p*b) (p*c) (p*d)) m k := by
  rw [factor, shift hp hx]
  let F := fun z => R z (p*a) (p*b) (p*c) (p*d)
  apply liftLaw F m p (F 1-F 0) hp
  · obtain ⟨u, hu⟩ := jet 1 p a b c d
    obtain ⟨v, hv⟩ := jet 0 p a b c d
    refine ⟨1+m*(8*(a+b+c+d)+p*(u-v)), ?_⟩
    unfold L at hu hv
    dsimp only [F]
    grind only
  · intro x y
    unfold F R H
    dsimp only
    grind only

/-!
## Extensions: General Positive Hankel Positivity and `p = 2, 3` Lifting Walls
-/

/-- Strict positivity of every strictly ordered positive four-orbit determinant. -/
theorem order_pos (q a b c d : Int) (hq : 0 < q) (ha : 0 < a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : 0 < D q a b c d := by
  have hb : 0 < b := Int.lt_trans ha hab
  have hc : 0 < c := Int.lt_trans hb hbc
  have hd : 0 < d := Int.lt_trans hc hcd
  have hba : 0 < b - a := by omega
  have hca : 0 < c - a := by omega
  have hda : 0 < d - a := by omega
  have hcb : 0 < c - b := by omega
  have hdb : 0 < d - b := by omega
  have hdc : 0 < d - c := by omega
  have hV : 0 < V a b c d := by
    unfold V
    repeat first | assumption | apply Int.mul_pos
  have hB : 0 < B q a b c d := by
    unfold B
    repeat first | assumption | apply Int.mul_pos | apply Int.pow_pos
  rw [factor]
  exact Int.mul_pos hB (positive q a b c d hq ha hb hc hd)

/-- Strict monotonicity of the quadratic map `f_q(x) = q x (1 + x)` on positive integers. -/
theorem orbit_lt (q x : Int) (hq : 0 < q) (hx : 0 < x) : x < f q x := by
  unfold f
  have h1 : 1 ≤ q := by omega
  have h2 : 2 ≤ 1 + x := by omega
  have hqx : x ≤ q * x := by
    have := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ x)
    omega
  have hmul : 2 * x ≤ q * x * (1 + x) := by
    have := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ q * x)
    omega
  omega

/-- Every positive quadratic-orbit order-four Hankel determinant is strictly positive. -/
theorem hankel_pos (q x : Int) (hq : 0 < q) (hx : 0 < x) : 0 < hank D q x := by
  unfold hank
  have h1 : x < f q x := orbit_lt q x hq hx
  have hx1 : 0 < f q x := Int.lt_trans hx h1
  have h2 : f q x < f q (f q x) := orbit_lt q (f q x) hq hx1
  have hx2 : 0 < f q (f q x) := Int.lt_trans hx1 h2
  have h3 : f q (f q x) < f q (f q (f q x)) := orbit_lt q (f q (f q x)) hq hx2
  exact order_pos q x (f q x) (f q (f q x)) (f q (f q (f q x))) hq hx h1 h2 h3

/-- Explicit primality proofs in Pure-`Init` for `p = 2, 3, 5`. -/
theorem prime_two : Prime 2 := by
  refine ⟨by decide, fun x y hxy => ?_⟩
  have hmod : (x * y) % 2 = 0 := Int.emod_eq_zero_of_dvd hxy
  rw [Int.mul_emod] at hmod
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl (Int.dvd_of_emod_eq_zero hx)
  · exact Or.inl (Int.dvd_of_emod_eq_zero hx)
  · exact Or.inr (Int.dvd_of_emod_eq_zero hy)
  · rw [hx, hy] at hmod; omega

theorem prime_three : Prime 3 := by
  refine ⟨by decide, fun x y hxy => ?_⟩
  have hmod : (x * y) % 3 = 0 := Int.emod_eq_zero_of_dvd hxy
  rw [Int.mul_emod] at hmod
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
  · exact Or.inl (Int.dvd_of_emod_eq_zero hx)
  · exact Or.inl (Int.dvd_of_emod_eq_zero hx)
  · exact Or.inl (Int.dvd_of_emod_eq_zero hx)
  · exact Or.inr (Int.dvd_of_emod_eq_zero hy)
  · rw [hx, hy] at hmod; omega
  · rw [hx, hy] at hmod; omega
  · exact Or.inr (Int.dvd_of_emod_eq_zero hy)
  · rw [hx, hy] at hmod; omega
  · rw [hx, hy] at hmod; omega

theorem prime_five : Prime 5 := by
  refine ⟨by decide, fun x y hxy => ?_⟩
  have hmod : (x * y) % 5 = 0 := Int.emod_eq_zero_of_dvd hxy
  rw [Int.mul_emod] at hmod
  by_cases hx : x % 5 = 0
  · exact Or.inl (Int.dvd_of_emod_eq_zero hx)
  · by_cases hy : y % 5 = 0
    · exact Or.inr (Int.dvd_of_emod_eq_zero hy)
    · exfalso
      have hxr : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
      have hyr : y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
      rcases hxr with h | h | h | h <;> rcases hyr with g | g | g | g <;>
        (rw [h, g] at hmod; omega)

private theorem even_mul_succ (t : Int) : 2 ∣ t * (t + 1) := by
  have h : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases h with h | h
  · exact Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h)
  · exact Int.dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega : (t + 1) % 2 = 0))

private theorem emod2_add {x x' y y' : Int} (hx : x % 2 = x' % 2) (hy : y % 2 = y' % 2) :
    (x + y) % 2 = (x' + y') % 2 := by
  rw [Int.add_emod, hx, hy, ← Int.add_emod]

private theorem emod2_mul {x x' y y' : Int} (hx : x % 2 = x' % 2) (hy : y % 2 = y' % 2) :
    (x * y) % 2 = (x' * y') % 2 := by
  rw [Int.mul_emod, hx, hy, ← Int.mul_emod]

private theorem emod2_pow {x x' : Int} (hx : x % 2 = x' % 2) (k : Nat) :
    (x ^ k) % 2 = (x' ^ k) % 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Int.pow_succ, Int.pow_succ]; exact emod2_mul ih hx

private theorem H_emod2 {q q' s s' h h' k k' : Int}
    (hq : q % 2 = q' % 2) (hs : s % 2 = s' % 2) (hh : h % 2 = h' % 2) (hk : k % 2 = k' % 2) :
    H q s h k % 2 = H q' s' h' k' % 2 := by
  unfold H
  exact emod2_add
    (emod2_add
      (emod2_add
        (emod2_add rfl (emod2_mul rfl hq))
        (emod2_mul (emod2_add rfl (emod2_mul rfl hq)) hs))
      (emod2_mul (emod2_mul rfl hq) hh))
    (emod2_mul hq hk)

/-- Universal 2-divisibility: `R_q(a, b, c, d)` is ALWAYS even for ALL integer parameters
`q, a, b, c, d ∈ ℤ` (no parity hypothesis on nodes required). -/
theorem residual_even (q a b c d : Int) : 2 ∣ R q a b c d := by
  let q0 := q % 2; let a0 := a % 2; let b0 := b % 2; let c0 := c % 2; let d0 := d % 2
  have hq : q % 2 = q0 % 2 := (Int.emod_emod q 2).symm
  have ha : a % 2 = a0 % 2 := (Int.emod_emod a 2).symm
  have hb : b % 2 = b0 % 2 := (Int.emod_emod b 2).symm
  have hc : c % 2 = c0 % 2 := (Int.emod_emod c 2).symm
  have hd : d % 2 = d0 % 2 := (Int.emod_emod d 2).symm
  have hs : (a + b) % 2 = (a0 + b0) % 2 := emod2_add ha hb
  have hh : (a^2 + b * (a + b)) % 2 = (a0^2 + b0 * (a0 + b0)) % 2 :=
    emod2_add (emod2_pow ha 2) (emod2_mul hb hs)
  have hk : (a^3 + b * (a^2 + b * (a + b))) % 2 = (a0^3 + b0 * (a0^2 + b0 * (a0 + b0))) % 2 :=
    emod2_add (emod2_pow ha 3) (emod2_mul hb hh)
  have ht : (a + b + c) % 2 = (a0 + b0 + c0) % 2 := emod2_add hs hc
  have hi : (a^2 + b * (a + b) + c * (a + b + c)) % 2 =
      (a0^2 + b0 * (a0 + b0) + c0 * (a0 + b0 + c0)) % 2 :=
    emod2_add hh (emod2_mul hc ht)
  have hj : (a^3 + b * (a^2 + b * (a + b)) + c * (a^2 + b * (a + b) + c * (a + b + c))) % 2 =
      (a0^3 + b0 * (a0^2 + b0 * (a0 + b0)) + c0 * (a0^2 + b0 * (a0 + b0) + c0 * (a0 + b0 + c0))) % 2 :=
    emod2_add hk (emod2_mul hc hi)
  have hu : (a + b + c + d) % 2 = (a0 + b0 + c0 + d0) % 2 := emod2_add ht hd
  have hl : (a^2 + b * (a + b) + c * (a + b + c) + d * (a + b + c + d)) % 2 =
      (a0^2 + b0 * (a0 + b0) + c0 * (a0 + b0 + c0) + d0 * (a0 + b0 + c0 + d0)) % 2 :=
    emod2_add hi (emod2_mul hd hu)
  have hm : (a^3 + b * (a^2 + b * (a + b)) + c * (a^2 + b * (a + b) + c * (a + b + c)) +
      d * (a^2 + b * (a + b) + c * (a + b + c) + d * (a + b + c + d))) % 2 =
      (a0^3 + b0 * (a0^2 + b0 * (a0 + b0)) + c0 * (a0^2 + b0 * (a0 + b0) + c0 * (a0 + b0 + c0)) +
      d0 * (a0^2 + b0 * (a0 + b0) + c0 * (a0 + b0 + c0) + d0 * (a0 + b0 + c0 + d0))) % 2 :=
    emod2_add hj (emod2_mul hd hl)
  have hR : R q a b c d % 2 = R q0 a0 b0 c0 d0 % 2 := by
    unfold R
    dsimp only
    exact emod2_add
      (emod2_add
        (emod2_add
          (emod2_add
            (emod2_add rfl (emod2_mul rfl hq))
            (emod2_mul (emod2_mul rfl ha) (H_emod2 hq ha (emod2_pow ha 2) (emod2_pow ha 3))))
          (emod2_mul (emod2_mul hb (emod2_add rfl ha)) (H_emod2 hq hs hh hk)))
        (emod2_mul (emod2_mul hc (emod2_add rfl hs)) (H_emod2 hq ht hi hj)))
      (emod2_mul (emod2_mul hd (emod2_add rfl ht)) (H_emod2 hq hu hl hm))
  apply Int.dvd_of_emod_eq_zero
  rw [hR]
  have hq0 : q0 = 0 ∨ q0 = 1 := by omega
  have ha0 : a0 = 0 ∨ a0 = 1 := by omega
  have hb0 : b0 = 0 ∨ b0 = 1 := by omega
  have hc0 : c0 = 0 ∨ c0 = 1 := by omega
  have hd0 : d0 = 0 ∨ d0 = 1 := by omega
  rcases hq0 with h0 | h0 <;> rcases ha0 with h1 | h1 <;> rcases hb0 with h2 | h2 <;>
    rcases hc0 with h3 | h3 <;> rcases hd0 with h4 | h4 <;>
    (rw [h0, h1, h2, h3, h4]; decide)

/-- Explicit halved residual `R^*(q; a, b, c, d)` on even nodes `(2a, 2b, 2c, 2d)`. -/
def Rhalf (q a b c d : Int) :=
  let s := 2*a + 2*b
  let h := (2*a)^2 + (2*b)*s
  let k := (2*a)^3 + (2*b)*h
  let t := s + 2*c
  let i := h + (2*c)*t
  let j := k + (2*c)*i
  let u := t + 2*d
  let l := i + (2*d)*u
  5 + q + 2*a*H q (2*a) ((2*a)^2) ((2*a)^3) + b*(2+2*a)*H q s h k +
    c*(2+s)*H q t i j + d*(2+t)*H q u l (j+2*d*l)

theorem R_even_eq_two_Rhalf (q a b c d : Int) :
    R q (2*a) (2*b) (2*c) (2*d) = 2 * Rhalf q a b c d := by
  unfold R Rhalf H
  dsimp only
  grind only

private theorem even_slope_term (x y w v : Int) :
    2 ∣ x + x * (y + (1 + y) * (3 * (y + x) + 4 * w + 2 * v)) := by
  have heq : x + x * (y + (1 + y) * (3 * (y + x) + 4 * w + 2 * v)) =
      (x * (x + 1)) * (1 + y) + (y * (y + 1)) * x + 2 * (x * (1 + y) * (y + x + 2 * w + v)) := by
    grind only
  rw [heq]
  exact Int.dvd_add
    (Int.dvd_add (Int.dvd_mul_of_dvd_left (even_mul_succ x))
      (Int.dvd_mul_of_dvd_left (even_mul_succ y)))
    (Int.dvd_mul_right 2 _)

/-- Exact 2-adic slope wall and mod-32 rigidity: on even nodes `(2a, 2b, 2c, 2d)`,
the `q`-slope `S(2X) = R_1(2X) - R_0(2X)` satisfies `S(2X) ≡ 2 (mod 32)`, explaining
why `v_2(S) = 1` blocks unshifted `allDepths` at `p = 2` while giving `S^* ≡ 1 (mod 16)`
after peeling off the universal factor of `2`. -/
theorem two_adic_slope_mod32 (a b c d : Int) :
    32 ∣ (R 1 (2*a) (2*b) (2*c) (2*d) - R 0 (2*a) (2*b) (2*c) (2*d)) - 2 := by
  let s := a + b
  let h := a^2 + b * s
  let k := a^3 + b * h
  let t := s + c
  let i := h + c * t
  let j := k + c * i
  let u := t + d
  let l := i + d * u
  let m := j + d * l
  let E := fun (x y z w v : Int) => x * (y + (1 + y) * (3 * z + 4 * w + 2 * v))
  have h16 : (R 1 (2*a) (2*b) (2*c) (2*d) - R 0 (2*a) (2*b) (2*c) (2*d)) - 2 =
      16 * ((a + E a 0 (0 + a) (a^2) (a^3)) + (b + E b a (a + b) h k) +
            (c + E c s (s + c) i j) + (d + E d t (t + d) l m)) := by
    unfold R H
    dsimp only [E, m, l, u, j, i, t, k, h, s]
    grind only
  have h2 : 2 ∣ (a + E a 0 (0 + a) (a^2) (a^3)) + (b + E b a (a + b) h k) +
      (c + E c s (s + c) i j) + (d + E d t (t + d) l m) := by
    exact Int.dvd_add
      (Int.dvd_add
        (Int.dvd_add (even_slope_term a 0 (a^2) (a^3)) (even_slope_term b a h k))
        (even_slope_term c s i j))
      (even_slope_term d t l m)
  obtain ⟨w, hw⟩ := h2
  refine ⟨w, ?_⟩
  rw [h16, hw]
  grind only

/-- Extra 2-adic jet congruence: on even nodes `(2a, 2b, 2c, 2d)`, `R_q - L_q` is divisible
by `8 = 2^3` (one power of `2` beyond `g^2 = 4`). -/
theorem two_adic_jet_boost (q a b c d : Int) :
    8 ∣ R q (2*a) (2*b) (2*c) (2*d) - L q (2*a) (2*b) (2*c) (2*d) := by
  let s := a + b
  let h := a^2 + b * s
  let k := a^3 + b * h
  let t := s + c
  let i := h + c * t
  let j := k + c * i
  let u := t + d
  let l := i + d * u
  let G := fun (x y z w v : Int) =>
    x * (y * (3 + 2 * q) + (1 + y) * ((2 + 6 * q) * z + 8 * q * w + 4 * q * v))
  refine ⟨G a 0 a (a^2) (a^3) + G b a s h k + G c s t i j + G d t u l (j + d * l), ?_⟩
  unfold L R H
  dsimp only [G, l, u, j, i, t, k, h, s]
  grind only

/-- Accelerated prime-power lifting law: if `p^e ∣ 1 + m * S` (`e ≥ 1`), each iteration
of `root F m` multiplies precision by `p^e`. -/
theorem liftLawPow (F : Int → Int) (m p S : Int) (e : Nat) (he : 0 < e) (hp : Prime p)
    (hs : p^e ∣ 1 + m * S) (hf : ∀ x y, F x = F y + S * (x - y)) (q : Int) (k : Nat) :
    p^(e * k) ∣ F q ↔ p^(e * k) ∣ q - root F m k := by
  have h1 : p ∣ 1 + m * S := by
    have hpe : p ∣ p^e := by
      cases e with
      | zero => omega
      | succ e' => rw [Int.pow_succ]; exact Int.dvd_mul_left _ _
    exact Int.dvd_trans hpe hs
  have hu : Exact p 0 S := by
    simp only [Exact, Nat.zero_add, Int.pow_zero, Int.pow_one, Int.one_dvd, true_and]
    intro h
    have := (Int.dvd_add_left (Int.dvd_mul_of_dvd_right (b := m) h)).mp h1
    have hp1 := hp.1
    exact absurd (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega)) (by decide)
  have hr : p^(e * k) ∣ F (root F m k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let r := root F m k
      have heq : F (r + m * F r) = F r * (1 + m * S) := by rw [hf _ r]; grind only
      rw [root, heq, Nat.mul_succ, Int.pow_add]
      exact Int.mul_dvd_mul ih hs
  have h := shift hp hu (q - root F m k) (e * k)
  rw [Nat.zero_add] at h
  rw [hf q (root F m k), Int.dvd_add_right hr, h]

/-- Shifted all-depth 2-adic lifting theorem: peeling off the universal extra factor of `2`
recovers exact all-depth classification at `p = 2` for every `k ≥ 0`. -/
theorem allDepths_two {a b c d q : Int} {n : Nat}
    (hx : Exact 2 n (B q (2*a) (2*b) (2*c) (2*d))) (k : Nat) :
    2^(n + 1 + k) ∣ D q (2*a) (2*b) (2*c) (2*d) ↔
    2^k ∣ q - root (fun z => Rhalf z a b c d) (-1) k := by
  have hB2 : Exact 2 (n + 1) (B q (2*a) (2*b) (2*c) (2*d) * 2) := by
    obtain ⟨h1, h2⟩ := hx
    refine ⟨?_, ?_⟩
    · rw [Int.pow_succ]; exact Int.mul_dvd_mul h1 (Int.dvd_refl 2)
    · intro hbad
      rw [Int.pow_succ, Int.mul_dvd_mul_iff_right (by decide : (2 : Int) ≠ 0)] at hbad
      exact h2 hbad
  rw [factor, R_even_eq_two_Rhalf, ← Int.mul_assoc, shift prime_two hB2]
  let F := fun z => Rhalf z a b c d
  apply liftLaw F (-1) 2 (F 1 - F 0) prime_two
  · obtain ⟨u, hu⟩ := two_adic_slope_mod32 a b c d
    have h2 : 2 * (F 1 - F 0) = R 1 (2*a) (2*b) (2*c) (2*d) - R 0 (2*a) (2*b) (2*c) (2*d) := by
      dsimp only [F]; rw [R_even_eq_two_Rhalf, R_even_eq_two_Rhalf]; omega
    refine ⟨-8 * u, ?_⟩
    omega
  · intro x y
    unfold F Rhalf H
    dsimp only
    grind only

/-- Quartic-rate 2-adic lifting: because `S^*(2X) ≡ 1 (mod 16)`, each step of `root Rhalf (-1)`
adds `4` bits (`2^4 = 16`) of 2-adic precision. -/
theorem allDepths_two_quartic {a b c d q : Int} {n : Nat}
    (hx : Exact 2 n (B q (2*a) (2*b) (2*c) (2*d))) (k : Nat) :
    2^(n + 1 + 4 * k) ∣ D q (2*a) (2*b) (2*c) (2*d) ↔
    2^(4 * k) ∣ q - root (fun z => Rhalf z a b c d) (-1) k := by
  have hB2 : Exact 2 (n + 1) (B q (2*a) (2*b) (2*c) (2*d) * 2) := by
    obtain ⟨h1, h2⟩ := hx
    refine ⟨?_, ?_⟩
    · rw [Int.pow_succ]; exact Int.mul_dvd_mul h1 (Int.dvd_refl 2)
    · intro hbad
      rw [Int.pow_succ, Int.mul_dvd_mul_iff_right (by decide : (2 : Int) ≠ 0)] at hbad
      exact h2 hbad
  rw [factor, R_even_eq_two_Rhalf, ← Int.mul_assoc, shift prime_two hB2]
  let F := fun z => Rhalf z a b c d
  apply liftLawPow F (-1) 2 (F 1 - F 0) 4 (by decide) prime_two
  · obtain ⟨u, hu⟩ := two_adic_slope_mod32 a b c d
    have h2 : 2 * (F 1 - F 0) = R 1 (2*a) (2*b) (2*c) (2*d) - R 0 (2*a) (2*b) (2*c) (2*d) := by
      dsimp only [F]; rw [R_even_eq_two_Rhalf, R_even_eq_two_Rhalf]; omega
    refine ⟨-u, ?_⟩
    omega
  · intro x y
    unfold F Rhalf H
    dsimp only
    grind only

/-- Explicit `p = 3` all-depth lifting (confirming no lifting wall at `p = 3`, with `m = 1`). -/
theorem allDepths_three {a b c d q : Int} {n : Nat}
    (hx : Exact 3 n (B q (3*a) (3*b) (3*c) (3*d))) (k : Nat) :
    3^(n + k) ∣ D q (3*a) (3*b) (3*c) (3*d) ↔
    3^k ∣ q - root (fun z => R z (3*a) (3*b) (3*c) (3*d)) 1 k :=
  allDepths prime_three (m := 1) (by decide) hx k

/-- Sharp `p = 3` Hankel cubic boundary witnesses defeating `3^3` extension of `law`
in both directions: `(q, u_0) = (1, 12)` gives `(v_3(B), v_3(D), v_3(L)) = (17, 19, 3)`
and `(1, 48)` gives `(17, 20, 2)`. -/
theorem sharp_three :
    Exact 3 17 (hank B 1 12) ∧ Exact 3 19 (hank D 1 12) ∧
    Exact 3 3 (hank L 1 12) ∧ Exact 3 17 (hank B 1 48) ∧
    Exact 3 20 (hank D 1 48) ∧ Exact 3 2 (hank L 1 48) := by
  unfold Exact
  decide +kernel

/-- Sharp `p = 2` even-node boundary witnesses showing `two_adic_jet_boost` (`2^3 ∣ R - L`)
does not extend to `2^4` in either direction. -/
theorem sharp_two_nodes :
    Exact 2 5 (R 3 2 2 2 4) ∧ Exact 2 3 (L 3 2 2 2 4) ∧
    Exact 2 3 (R 3 2 2 4 4) ∧ Exact 2 6 (L 3 2 2 4 4) := by
  unfold Exact
  decide +kernel
