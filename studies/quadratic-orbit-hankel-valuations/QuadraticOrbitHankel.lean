import Init

inductive P where
  | X
  | C (a : Int)
  | add (f g : P)
  | mul (f g : P)
open P
instance : Add P := ⟨P.add⟩
instance : Mul P := ⟨P.mul⟩

@[simp] def ev (t : Int) : P → Int
  | X => t
  | C a => a
  | add f g => ev t f + ev t g
  | mul f g => ev t f * ev t g

def d (x : Int) : P → P
  | X => C 1
  | C _ => C 0
  | add f g => d x f + d x g
  | mul f g => d x f * g + C (ev x f) * d x g

theorem diff (x z : Int) (p : P) :
    ev z p = ev x p + (z-x)*ev z (d x p) := by
  induction p <;> simp [d] <;> grind

def run : List Int → Int → Int
  | [], t => t
  | a::s, t => run s (a*t*(1+t))

theorem block (q a : Int) (s : List Int) (p : P) :
    ∃ r : P, ∀ t, run (q*a::s) (ev t p) =
      (q*a::s).prod * ev t p * (1 + ev t p * (1 + q*ev t r)) := by
  induction s generalizing q a p with
  | nil => exact ⟨C 0, by intro t; simp [run]⟩
  | cons b s ih =>
    obtain ⟨r,h⟩ := ih 1 b (C (q*a)*p*(C 1+p))
    refine ⟨C a*(C 1+p)*(C 1+p)*(C 1+r), ?_⟩
    intro t
    have e := h t
    simp at e
    rw [run, e, List.prod_cons, List.prod_cons]
    simp
    grind

def D (x y z u v w a b c : Int) :=
  x*(v*c-w*b) + y*(w*a-u*c) + z*(u*b-v*a)

def det (f g : Int → Int) (x y z : Int) :=
  D x y z (f x) (f y) (f z) (g x) (g y) (g z)

def area (u v : Int → Int) (x y z : Int) :=
  (u y-u x)*(v z-v x) - (u z-u x)*(v y-v x)

theorem rows (A B : Int) (f g u v : Int → Int)
    (h : ∀ t, f t = A*t*(1+u t)) (j : ∀ t, g t = B*(f t + A^2*t*v t))
    (x y z : Int) :
    det f g x y z = A^3*B*x*y*z*area u v x y z := by
  simp only [det, D, area, j, h]
  grind

theorem extractQ (q x y : Int) (r s : P) :
    ∃ w : P, ∀ z,
    area (fun t => t+q*ev t r) (fun t => t*(1+t)^2+q*ev t s) x y z =
      (y-x)*(z-x)*(z-y)*(2+x+y+z+q*ev z w) := by
  let a := ev y (d x r)
  let b := 1+2*(x+y)+x^2+x*y+y^2+q*ev y (d x s)
  refine ⟨C a*(C (2+x+y)+X)+C (1+q*a)*d y (d x s)+C (-b)*d y (d x r), ?_⟩
  intro z
  simp only [area, ev, a, b]
  rw [diff x y r, diff x z r, diff x y s, diff x z s,
      diff y z (d x r), diff y z (d x s)]
  grind

def scale (l m : List Int) (x y z : Int) :=
  l.prod^3*m.prod*(x*y*z*((y-x)*(z-x)*(z-y)))

theorem factor (q a b x y : Int) (s t : List Int) :
    let l := q*a::s
    let m := q*b::t
    ∃ w : P, ∀ z, det (run l) (fun i => run m (run l i)) x y z =
      scale l m x y z * (2+x+y+z+q*ev z w) := by
  intro l m
  obtain ⟨r,h⟩ := block q a s X
  let R := X*r
  let U := X+C q*R
  let T := C l.prod*X*(C 1+U)
  have H (i) : run l i = l.prod*i*(1+(i+q*ev i R)) := by
    have e := h i
    simp only [ev] at e
    rw [e]
    simp [R]; grind
  obtain ⟨p,j⟩ := block q b t T
  let S := X*(R*(C 2+X+U)+(C 1+U)*(C 1+U)*p)
  have J (i) : run m (run l i) =
      m.prod*(run l i + l.prod^2*i*(i*(1+i)^2+q*ev i S)) := by
    have e := j i
    have f : ev i T = run l i := by simp [T, U, H]
    rw [f] at e
    rw [e, H]
    simp [S,U]; grind
  obtain ⟨w,hw⟩ := extractQ q x y R S
  refine ⟨w, fun z => ?_⟩
  rw [rows _ _ _ _ _ _ H J, hw]
  unfold scale
  grind

def orb (q v : Int) : Nat → Int
  | 0 => v
  | n+1 => q*orb q v n*(1+orb q v n)

theorem walk (q v : Int) (i n : Nat) :
    run (List.replicate n q) (orb q v i) = orb q v (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, run, ← orb, ih, show i+1+n=i+(n+1) by omega]

theorem prodQ (q : Int) (n : Nat) : (List.replicate n q).prod = q^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.prod_cons, ih, Int.pow_succ, Int.mul_comm]

def R (d x a : Int) := ∃ k : Int, x = a*(1+d*k)

theorem R.mul {d x a y b : Int} (h : R d x a) (g : R d y b) : R d (x*y) (a*b) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  exact ⟨u+v+d*u*v, by grind⟩

theorem term (d q b : Int) (n : Nat) : R d (orb q (d*b) n) (q^n*(d*b)) := by
  induction n with
  | zero => exact ⟨0, by simp [orb]⟩
  | succ n ih =>
    obtain ⟨u,h⟩ := ih
    refine ⟨u+q^n*b*(1+d*u)^2, ?_⟩
    rw [orb, h, Int.pow_succ]
    grind

theorem gap (d a b : Int) {i j : Nat} (h : i < j) :
    let q := d*a
    R d (orb q (d*b) j - orb q (d*b) i) (-(q^i*(d*b))) := by
  intro q
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨u,f⟩ := term d q b i
  obtain ⟨v,g⟩ := term d q b j
  refine ⟨u-a*q^m*(1+d*v), ?_⟩
  rw [f,g,e,Int.pow_add,Int.pow_succ]
  unfold q
  grind

theorem hankel (d a b : Int) {i j k r s t : Nat}
    (ij : i < j) (jk : j < k) (rs : r < s) (st : s < t) :
    let q := d*a
    let v := d*b
    let u := orb q v
    ∃ m : Int, D (u (i+r)) (u (j+r)) (u (k+r))
      (u (i+s)) (u (j+s)) (u (k+s)) (u (i+t)) (u (j+t)) (u (k+t)) =
      q^(3*i+2*j+k+3*r+2*s+t)*v^6*(d*m-2) := by
  intro q v u
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le rs
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le st
  let x := u (i+r)
  let y := u (j+r)
  let z := u (k+r)
  obtain ⟨w,H⟩ := factor q 1 1 x y (List.replicate p q) (List.replicate l q)
  have e := H z
  simp only [Int.mul_one, ← List.replicate_succ, scale, prodQ, det, x,y,z,u,walk,
    Nat.add_assoc, show r+(p+1) = s by omega, show s+(l+1) = t by omega] at e
  have X := term d q b (i+r)
  have Y := term d q b (j+r)
  have Z := term d q b (k+r)
  have G := (gap d a b (show i+r < j+r by omega)).mul
    (gap d a b (show i+r < k+r by omega)) |>.mul (gap d a b (show j+r < k+r by omega))
  obtain ⟨h,Hh⟩ := ((X.mul Y).mul Z).mul G
  have div (n) : d ∣ u n := by
    cases n <;> simp [u,orb,v,q,Int.mul_assoc]
  have hd : d ∣ x+y+z+q*ev z w :=
    Int.dvd_add (Int.dvd_add (Int.dvd_add (div _) (div _)) (div _))
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_right d a))
  obtain ⟨c,C⟩ := hd
  have W : 2+x+y+z+q*ev z w = 2+d*c := by rw [← C]; grind
  refine ⟨-2*h-c-d*h*c, ?_⟩
  rw [e,Hh,W,show 3*i+2*j+k+3*r+2*s+t =
      (p+1)*3+(l+1)+(i+r)*3+(j+r)*2+(k+r) by omega]
  simp only [Int.pow_add, Int.pow_mul]
  grind

/-! ### Universal Non-Singularity, Exact p-adic Valuations, Dyadic Sharpness & Chebyshev Orbit -/

private theorem int_pow_ne_zero {x : Int} (hx : x ≠ 0) : ∀ n : Nat, x ^ n ≠ 0
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_ne_zero (int_pow_ne_zero hx n) hx

/-- Universal non-singularity: whenever `q` and `v` are nonzero integers sharing a common
    divisor `d` with `|d| > 2` (in particular whenever `gcd(q, v) > 2`), every 3×3
    quadratic-orbit Hankel minor with `i < j < k` and `r < s < t` is nonzero. -/
theorem hankel_ne_zero (d a b : Int) (hd : 2 < d.natAbs) (ha : a ≠ 0) (hb : b ≠ 0)
    {i j k r s t : Nat} (ij : i < j) (jk : j < k) (rs : r < s) (st : s < t) :
    let q := d * a
    let v := d * b
    let u := orb q v
    D (u (i + r)) (u (j + r)) (u (k + r))
      (u (i + s)) (u (j + s)) (u (k + s))
      (u (i + t)) (u (j + t)) (u (k + t)) ≠ 0 := by
  intro q v u
  obtain ⟨m, hm⟩ := hankel d a b ij jk rs st
  rw [hm]
  have hd0 : d ≠ 0 := by omega
  have hq : q ≠ 0 := Int.mul_ne_zero hd0 ha
  have hv : v ≠ 0 := Int.mul_ne_zero hd0 hb
  have hres : d * m - 2 ≠ 0 := by
    intro h0
    have hdm : d * m = 2 := by omega
    have hnat : d.natAbs * m.natAbs = 2 := by
      have := congrArg Int.natAbs hdm
      simpa [Int.natAbs_mul] using this
    cases hm0 : m.natAbs with
    | zero => rw [hm0, Nat.mul_zero] at hnat; omega
    | succ k' =>
      have : d.natAbs ≤ d.natAbs * (k' + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      rw [hm0] at hnat
      omega
  exact Int.mul_ne_zero (Int.mul_ne_zero (int_pow_ne_zero hq _) (int_pow_ne_zero hv 6)) hres

/-- Elementary primality predicate over `Int`: `p ≥ 2` and `p ∣ x * y → p ∣ x ∨ p ∣ y`. -/
def IsPrimeInt (p : Int) : Prop :=
  2 ≤ p ∧ ∀ x y : Int, p ∣ x * y → p ∣ x ∨ p ∣ y

/-- Exact `p`-adic valuation predicate: `ν_p(x) = n` iff `p^n ∣ x` and `¬ p^(n+1) ∣ x`. -/
def ExactPow (p : Int) (n : Nat) (x : Int) : Prop :=
  p ^ n ∣ x ∧ ¬ p ^ (n + 1) ∣ x

theorem isPrimeInt_two : IsPrimeInt 2 := by
  refine ⟨by omega, fun x y h => ?_⟩
  obtain ⟨k, hk⟩ := h
  by_cases hx : x % 2 = 0
  · exact .inl ⟨x / 2, by omega⟩
  · by_cases hy : y % 2 = 0
    · exact .inr ⟨y / 2, by omega⟩
    · have h1 : (x * y) % 2 = ((x % 2) * (y % 2)) % 2 := Int.mul_emod x y 2
      have h2 : (x * y) % 2 = 0 := by rw [hk]; omega
      have hx1 : x % 2 = 1 := by omega
      have hy1 : y % 2 = 1 := by omega
      rw [hx1, hy1] at h1
      omega

theorem exactPow_mul {p : Int} (hp : IsPrimeInt p) {a b : Nat} {x y : Int}
    (hx : ExactPow p a x) (hy : ExactPow p b y) :
    ExactPow p (a + b) (x * y) := by
  obtain ⟨⟨ux, hux⟩, hnx⟩ := hx
  obtain ⟨⟨uy, huy⟩, hny⟩ := hy
  have hp0 : p ≠ 0 := by have := hp.1; omega
  have hpow0 : ∀ n : Nat, p ^ n ≠ 0 := int_pow_ne_zero hp0
  refine ⟨⟨ux * uy, ?_⟩, ?_⟩
  · rw [hux, huy, Int.pow_add]; grind only
  · intro ⟨w, hw⟩
    have hfac : p ^ (a + b) * (ux * uy) = p ^ (a + b) * (p * w) := by
      calc p ^ (a + b) * (ux * uy) = x * y := by rw [hux, huy, Int.pow_add]; grind only
        _ = p ^ (a + b + 1) * w := hw
        _ = p ^ (a + b) * (p * w) := by rw [Int.pow_succ]; grind only
    have hcancel : ux * uy = p * w := Int.eq_of_mul_eq_mul_left (hpow0 (a + b)) hfac
    have hdiv : p ∣ ux * uy := ⟨w, hcancel⟩
    rcases hp.2 ux uy hdiv with ⟨cx, hcx⟩ | ⟨cy, hcy⟩
    · apply hnx
      exact ⟨cx, by rw [hux, hcx, Int.pow_succ]; grind only⟩
    · apply hny
      exact ⟨cy, by rw [huy, hcy, Int.pow_succ]; grind only⟩

theorem exactPow_pow {p : Int} (hp : IsPrimeInt p) {a : Nat} {x : Int}
    (hx : ExactPow p a x) (k : Nat) :
    ExactPow p (k * a) (x ^ k) := by
  induction k with
  | zero =>
    refine ⟨⟨1, by simp⟩, ?_⟩
    intro ⟨w, hw⟩
    simp only [Nat.zero_mul, Int.pow_zero, Nat.zero_add, Int.pow_one] at hw
    have hp2 := hp.1
    have hnat : p.natAbs * w.natAbs = 1 := by
      have := congrArg Int.natAbs hw
      simpa [Int.natAbs_mul] using this.symm
    cases hw0 : w.natAbs with
    | zero => rw [hw0, Nat.mul_zero] at hnat; omega
    | succ m =>
      have : p.natAbs ≤ p.natAbs * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      rw [hw0] at hnat
      omega
  | succ k ih =>
    rw [Int.pow_succ, Nat.succ_mul]
    exact exactPow_mul hp ih hx

/-- Exact odd-prime `p`-adic valuation law: for any odd prime `p` dividing both `q` and `v`
    with `ν_p(q) = a` and `ν_p(v) = b`, every 3×3 Hankel minor satisfies
    `ν_p(D) = (3i + 2j + k + 3r + 2s + t) * a + 6 * b`. -/
theorem hankel_odd_prime_val (p q v : Int) (a b : Nat)
    (hp : IsPrimeInt p) (hodd : ¬ p ∣ 2)
    (hpq : p ∣ q) (hpv : p ∣ v)
    (ha : ExactPow p a q) (hb : ExactPow p b v)
    {i j k r s t : Nat} (ij : i < j) (jk : j < k) (rs : r < s) (st : s < t) :
    let u := orb q v
    ExactPow p ((3 * i + 2 * j + k + 3 * r + 2 * s + t) * a + 6 * b)
      (D (u (i + r)) (u (j + r)) (u (k + r))
         (u (i + s)) (u (j + s)) (u (k + s))
         (u (i + t)) (u (j + t)) (u (k + t))) := by
  obtain ⟨aq, rfl⟩ := hpq
  obtain ⟨bv, rfl⟩ := hpv
  intro u
  obtain ⟨m, hm⟩ := hankel p aq bv ij jk rs st
  rw [hm]
  have hres : ExactPow p 0 (p * m - 2) := by
    refine ⟨⟨p * m - 2, by simp⟩, ?_⟩
    intro ⟨w, hw⟩
    simp only [Nat.zero_add, Int.pow_one] at hw
    apply hodd
    exact ⟨m - w, by grind only⟩
  have h1 := exactPow_pow hp ha (3 * i + 2 * j + k + 3 * r + 2 * s + t)
  have h2 := exactPow_pow hp hb 6
  have h3 := exactPow_mul hp (exactPow_mul hp h1 h2) hres
  simpa [Nat.add_zero] using h3

/-- Exact 2-adic valuation law under the dyadic hypothesis `4 ∣ q` and `4 ∣ v`:
    `ν_2(D) = (3i + 2j + k + 3r + 2s + t) * ν_2(q) + 6 * ν_2(v) + 1`. -/
theorem hankel_dyadic_val (q v : Int) (a b : Nat)
    (h4q : (4 : Int) ∣ q) (h4v : (4 : Int) ∣ v)
    (ha : ExactPow 2 a q) (hb : ExactPow 2 b v)
    {i j k r s t : Nat} (ij : i < j) (jk : j < k) (rs : r < s) (st : s < t) :
    let u := orb q v
    ExactPow 2 ((3 * i + 2 * j + k + 3 * r + 2 * s + t) * a + 6 * b + 1)
      (D (u (i + r)) (u (j + r)) (u (k + r))
         (u (i + s)) (u (j + s)) (u (k + s))
         (u (i + t)) (u (j + t)) (u (k + t))) := by
  obtain ⟨aq, rfl⟩ := h4q
  obtain ⟨bv, rfl⟩ := h4v
  intro u
  obtain ⟨m, hm⟩ := hankel 4 aq bv ij jk rs st
  rw [hm]
  have hres : ExactPow 2 1 (4 * m - 2) := by
    refine ⟨⟨2 * m - 1, by omega⟩, ?_⟩
    intro ⟨w, hw⟩
    change 4 * m - 2 = 4 * w at hw
    omega
  have h1 := exactPow_pow isPrimeInt_two ha (3 * i + 2 * j + k + 3 * r + 2 * s + t)
  have h2 := exactPow_pow isPrimeInt_two hb 6
  exact exactPow_mul isPrimeInt_two (exactPow_mul isPrimeInt_two h1 h2) hres

/-- Sharpness witness for the dyadic hypothesis `4 ∣ gcd(q, v)`:
    at `q = 6, v = 2` (so `gcd(q, v) = 2`) and `I = J = (0, 1, 2)`,
    the actual 2-adic valuation is `19` rather than `E * 1 + 6 * 1 + 1 = 15`. -/
theorem dyadic_sharpness_witness :
    let u := orb 6 2
    ExactPow 2 19
      (D (u 0) (u 1) (u 2) (u 1) (u 2) (u 3) (u 2) (u 3) (u 4)) := by
  have hval :
      D (orb 6 2 0) (orb 6 2 1) (orb 6 2 2)
        (orb 6 2 1) (orb 6 2 2) (orb 6 2 3)
        (orb 6 2 2) (orb 6 2 3) (orb 6 2 4) =
      (2 : Int) ^ 19 * 24692623023001635 := by
    decide
  refine ⟨⟨24692623023001635, hval⟩, ?_⟩
  intro ⟨w, hw⟩
  rw [hval] at hw
  have h20 : (2 : Int) ^ 20 = (2 : Int) ^ 19 * 2 := by decide
  rw [h20] at hw
  have h19 : (2 : Int) ^ 19 ≠ 0 := by decide
  have hcancel : (24692623023001635 : Int) = 2 * w :=
    Int.eq_of_mul_eq_mul_left h19 (by grind only)
  omega

/-- Chebyshev squaring map `T₂(x) = 2x² - 1` and its `n`-fold iterate `T_{2^n}`. -/
def T2 (x : Int) : Int := 2 * x ^ 2 - 1

def iterT2 : Nat → Int → Int
  | 0, x => x
  | n + 1, x => T2 (iterT2 n x)

/-- At `q = 4`, the quadratic orbit conjugates directly to the Chebyshev doubling orbit
    `1 + 2 u_n = T_{2^n}(1 + 2v)`. -/
theorem chebyshev_orbit (v : Int) (n : Nat) :
    1 + 2 * orb 4 v n = iterT2 n (1 + 2 * v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orb, iterT2, ← ih]
    unfold T2
    grind
