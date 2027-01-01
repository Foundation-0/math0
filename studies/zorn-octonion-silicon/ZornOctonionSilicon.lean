/-
Zorn's split-octonion vector-matrix algebra over `Int`.
`(a, b, u, v) * (c, d, p, q) = (a*c + u·q, b*d + v·p, a•p + d•u − v×q, c•v + b•q + u×p)`.
Pure Init. No imports.
-/

@[ext] structure Vec3 where
  a : Int
  b : Int
  c : Int

def Vec3.zero : Vec3 := ⟨0, 0, 0⟩

def Vec3.add (u v : Vec3) : Vec3 := ⟨u.a + v.a, u.b + v.b, u.c + v.c⟩

def Vec3.neg (u : Vec3) : Vec3 := ⟨-u.a, -u.b, -u.c⟩

def Vec3.sub (u v : Vec3) : Vec3 := Vec3.add u (Vec3.neg v)

def Vec3.smul (k : Int) (u : Vec3) : Vec3 := ⟨k * u.a, k * u.b, k * u.c⟩

def dot (u v : Vec3) : Int := u.a * v.a + u.b * v.b + u.c * v.c

def cross (u v : Vec3) : Vec3 :=
  ⟨u.b * v.c - u.c * v.b, u.c * v.a - u.a * v.c, u.a * v.b - u.b * v.a⟩

@[ext] structure ZornOct where
  a : Int
  b : Int
  u : Vec3
  v : Vec3

def zero : ZornOct := ⟨0, 0, Vec3.zero, Vec3.zero⟩

def one : ZornOct := ⟨1, 1, Vec3.zero, Vec3.zero⟩

def add (x y : ZornOct) : ZornOct := ⟨x.a + y.a, x.b + y.b, Vec3.add x.u y.u, Vec3.add x.v y.v⟩

def neg (x : ZornOct) : ZornOct := ⟨-x.a, -x.b, Vec3.neg x.u, Vec3.neg x.v⟩

def sub (x y : ZornOct) : ZornOct := add x (neg y)

def smul (k : Int) (x : ZornOct) : ZornOct :=
  ⟨k * x.a, k * x.b, Vec3.smul k x.u, Vec3.smul k x.v⟩

def mul (x y : ZornOct) : ZornOct where
  a := x.a * y.a + dot x.u y.v
  b := x.b * y.b + dot x.v y.u
  u := Vec3.sub (Vec3.add (Vec3.smul x.a y.u) (Vec3.smul y.b x.u)) (cross x.v y.v)
  v := Vec3.add (Vec3.add (Vec3.smul y.a x.v) (Vec3.smul x.b y.v)) (cross x.u y.u)

def conj (x : ZornOct) : ZornOct := ⟨x.b, x.a, Vec3.neg x.u, Vec3.neg x.v⟩

def norm (x : ZornOct) : Int := x.a * x.b - dot x.u x.v

def tr (x : ZornOct) : Int := x.a + x.b

macro "zclose" : tactic =>
  `(tactic| (
      ext
      all_goals try ext
      all_goals simp only [mul, conj, norm, tr, one, zero, add, sub, neg, smul,
        Vec3.add, Vec3.sub, Vec3.neg, Vec3.smul, Vec3.zero, dot, cross]
      all_goals grind))

macro "iclose" : tactic =>
  `(tactic| (
      simp only [mul, conj, norm, tr, one, zero, add, sub, neg, smul,
        Vec3.add, Vec3.sub, Vec3.neg, Vec3.smul, Vec3.zero, dot, cross]
      grind))

theorem mul_add_left (x y z : ZornOct) : mul (add x y) z = add (mul x z) (mul y z) := by
  zclose

theorem mul_add_right (x y z : ZornOct) : mul x (add y z) = add (mul x y) (mul x z) := by
  zclose

theorem mul_smul_left (k : Int) (x y : ZornOct) : mul (smul k x) y = smul k (mul x y) := by
  zclose

theorem mul_smul_right (k : Int) (x y : ZornOct) : mul x (smul k y) = smul k (mul x y) := by
  zclose

theorem mul_sub_left (x y z : ZornOct) : mul (sub x y) z = sub (mul x z) (mul y z) := by
  zclose

theorem mul_sub_right (x y z : ZornOct) : mul x (sub y z) = sub (mul x y) (mul x z) := by
  zclose

private theorem add_zero (x : ZornOct) : add x zero = x := by
  zclose

private theorem zero_add (x : ZornOct) : add zero x = x := by
  zclose

private theorem smul_zero (k : Int) : smul k zero = zero := by
  zclose

private theorem zero_smul (x : ZornOct) : smul 0 x = zero := by
  zclose

private theorem smul_add (k : Int) (x y : ZornOct) : smul k (add x y) = add (smul k x) (smul k y) := by
  zclose

private theorem smul_sub (k : Int) (x y : ZornOct) : smul k (sub x y) = sub (smul k x) (smul k y) := by
  zclose

private theorem sub_add_add (a b c d : ZornOct) :
    sub (add a b) (add c d) = add (sub a c) (sub b d) := by
  zclose

private theorem sub_smul_smul (k : Int) (a b : ZornOct) :
    sub (smul k a) (smul k b) = smul k (sub a b) := by
  zclose

private theorem eq_of_sub_eq_zero {x y : ZornOct} (h : sub x y = zero) : x = y := by
  rcases x with ⟨xa, xb, ⟨xu1, xu2, xu3⟩, ⟨xv1, xv2, xv3⟩⟩
  rcases y with ⟨ya, yb, ⟨yu1, yu2, yu3⟩, ⟨yv1, yv2, yv3⟩⟩
  simp only [sub, add, neg, zero, Vec3.add, Vec3.neg, Vec3.zero] at h
  injection h with ha hb hu hv
  injection hu with hua hub huc
  injection hv with hva hvb hvc
  have ea : xa = ya := by omega
  have eb : xb = yb := by omega
  have eu1 : xu1 = yu1 := by omega
  have eu2 : xu2 = yu2 := by omega
  have eu3 : xu3 = yu3 := by omega
  have ev1 : xv1 = yv1 := by omega
  have ev2 : xv2 = yv2 := by omega
  have ev3 : xv3 = yv3 := by omega
  simp [ea, eb, eu1, eu2, eu3, ev1, ev2, ev3]

theorem one_mul (x : ZornOct) : mul one x = x := by
  zclose

theorem mul_one (x : ZornOct) : mul x one = x := by
  zclose

theorem norm_conj (x : ZornOct) : norm (conj x) = norm x := by
  iclose

theorem norm_mul (x y : ZornOct) : norm (mul x y) = norm x * norm y := by
  iclose

theorem conj_mul (x y : ZornOct) : conj (mul x y) = mul (conj y) (conj x) := by
  zclose

theorem quadratic_char (x : ZornOct) :
    mul x x = sub (smul (tr x) x) (smul (norm x) one) := by
  zclose

theorem mul_conj_self (x : ZornOct) : mul x (conj x) = smul (norm x) one := by
  zclose

theorem conj_mul_self (x : ZornOct) : mul (conj x) x = smul (norm x) one := by
  zclose

theorem tr_conj (x : ZornOct) : tr (conj x) = tr x := by
  iclose

theorem left_alternative (x y : ZornOct) : mul x (mul x y) = mul (mul x x) y := by
  zclose

theorem right_alternative (x y : ZornOct) : mul (mul x y) y = mul x (mul y y) := by
  zclose

theorem flexible_law (x y : ZornOct) : mul (mul x y) x = mul x (mul y x) := by
  zclose

def basis8 : Nat → ZornOct
  | 0 => ⟨1, 0, Vec3.zero, Vec3.zero⟩
  | 1 => ⟨0, 1, Vec3.zero, Vec3.zero⟩
  | 2 => ⟨0, 0, ⟨1, 0, 0⟩, Vec3.zero⟩
  | 3 => ⟨0, 0, ⟨0, 1, 0⟩, Vec3.zero⟩
  | 4 => ⟨0, 0, ⟨0, 0, 1⟩, Vec3.zero⟩
  | 5 => ⟨0, 0, Vec3.zero, ⟨1, 0, 0⟩⟩
  | 6 => ⟨0, 0, Vec3.zero, ⟨0, 1, 0⟩⟩
  | 7 => ⟨0, 0, Vec3.zero, ⟨0, 0, 1⟩⟩
  | _ => zero

def coord8 (x : ZornOct) : Nat → Int
  | 0 => x.a
  | 1 => x.b
  | 2 => x.u.a
  | 3 => x.u.b
  | 4 => x.u.c
  | 5 => x.v.a
  | 6 => x.v.b
  | 7 => x.v.c
  | _ => 0

def zsum (n : Nat) (f : Nat → ZornOct) : ZornOct :=
  match n with
  | 0 => zero
  | n + 1 => add (zsum n f) (f n)

private theorem expand8 (x : ZornOct) :
    zsum 8 (fun i => smul (coord8 x i) (basis8 i)) = x := by
  rcases x with ⟨a, b, ⟨u1, u2, u3⟩, ⟨v1, v2, v3⟩⟩
  simp only [zsum, coord8, basis8, smul, add, zero, Vec3.add, Vec3.smul, Vec3.zero,
    Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]

private theorem sub_self (x : ZornOct) : sub x x = zero := by
  zclose

private theorem add_sub_cancel_right (x y : ZornOct) : sub (add x y) y = x := by
  zclose

private theorem zsum_map (D : ZornOct → ZornOct)
    (hadd : ∀ a b, D (add a b) = add (D a) (D b))
    (n : Nat) (f : Nat → ZornOct) :
    D (zsum n f) = zsum n (fun i => D (f i)) := by
  have hD0 : D zero = zero := by
    have h : D zero = add (D zero) (D zero) := by simpa [zero_add] using hadd zero zero
    have hsub : sub (D zero) (D zero) = sub (add (D zero) (D zero)) (D zero) :=
      congrArg (fun t => sub t (D zero)) h
    rw [sub_self, add_sub_cancel_right] at hsub
    exact hsub.symm
  induction n with
  | zero =>
    simp only [zsum]
    exact hD0
  | succ n ih =>
    show D (add (zsum n f) (f n)) = add (zsum n (fun i => D (f i))) (D (f n))
    rw [hadd, ih]

private theorem zsum_of_eq_zero (n : Nat) (f : Nat → ZornOct)
    (hf : ∀ i, i < n → f i = zero) : zsum n f = zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zsum, ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf n (Nat.lt_succ_self n), add_zero]

private theorem linear_kill (D : ZornOct → ZornOct)
    (hadd : ∀ a b, D (add a b) = add (D a) (D b))
    (hsmul : ∀ k a, D (smul k a) = smul k (D a))
    (hbase : ∀ i, i < 8 → D (basis8 i) = zero)
    (a : ZornOct) : D a = zero := by
  rw [← expand8 a, zsum_map D hadd]
  refine zsum_of_eq_zero 8 (fun i => D (smul (coord8 a i) (basis8 i))) ?_
  intro i hi
  rw [hsmul, hbase i hi, smul_zero]

def middleDefect (x y z : ZornOct) : ZornOct :=
  sub (mul (mul x y) (mul z x)) (mul x (mul (mul y z) x))

private theorem middleDefect_add_y (x y1 y2 z : ZornOct) :
    middleDefect x (add y1 y2) z = add (middleDefect x y1 z) (middleDefect x y2 z) := by
  simp only [middleDefect]
  rw [mul_add_right x y1 y2]
  rw [mul_add_left (mul x y1) (mul x y2) (mul z x)]
  rw [mul_add_left y1 y2 z]
  rw [mul_add_left (mul y1 z) (mul y2 z) x]
  rw [mul_add_right x (mul (mul y1 z) x) (mul (mul y2 z) x)]
  rw [sub_add_add]

private theorem middleDefect_smul_y (x : ZornOct) (k : Int) (y z : ZornOct) :
    middleDefect x (smul k y) z = smul k (middleDefect x y z) := by
  simp only [middleDefect]
  rw [mul_smul_right k x y]
  rw [mul_smul_left k (mul x y) (mul z x)]
  rw [mul_smul_left k y z]
  rw [mul_smul_left k (mul y z) x]
  rw [mul_smul_right k x (mul (mul y z) x)]
  rw [sub_smul_smul]

private theorem middleDefect_add_z (x y z1 z2 : ZornOct) :
    middleDefect x y (add z1 z2) = add (middleDefect x y z1) (middleDefect x y z2) := by
  simp only [middleDefect]
  rw [mul_add_left z1 z2 x]
  rw [mul_add_right (mul x y) (mul z1 x) (mul z2 x)]
  rw [mul_add_right y z1 z2]
  rw [mul_add_left (mul y z1) (mul y z2) x]
  rw [mul_add_right x (mul (mul y z1) x) (mul (mul y z2) x)]
  rw [sub_add_add]

private theorem middleDefect_smul_z (x y : ZornOct) (k : Int) (z : ZornOct) :
    middleDefect x y (smul k z) = smul k (middleDefect x y z) := by
  simp only [middleDefect]
  rw [mul_smul_left k z x]
  rw [mul_smul_right k (mul x y) (mul z x)]
  rw [mul_smul_right k y z]
  rw [mul_smul_left k (mul y z) x]
  rw [mul_smul_right k x (mul (mul y z) x)]
  rw [sub_smul_smul]

private theorem basis_lt8 (i : Nat) (hi : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  omega

set_option maxHeartbeats 1200000 in
private theorem middle_basis (x : ZornOct) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    middleDefect x (basis8 i) (basis8 j) = zero := by
  rcases x with ⟨xa, xb, ⟨xu1, xu2, xu3⟩, ⟨xv1, xv2, xv3⟩⟩
  have hi' := basis_lt8 i hi
  have hj' := basis_lt8 j hj
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [middleDefect, basis8]
    zclose

theorem middle_moufang (x y z : ZornOct) :
    mul (mul x y) (mul z x) = mul x (mul (mul y z) x) := by
  apply eq_of_sub_eq_zero
  change middleDefect x y z = zero
  refine linear_kill (fun y => middleDefect x y z)
    (fun y1 y2 => middleDefect_add_y x y1 y2 z)
    (fun k y => middleDefect_smul_y x k y z) ?_ y
  intro i hi
  refine linear_kill (fun z => middleDefect x (basis8 i) z)
    (fun z1 z2 => middleDefect_add_z x (basis8 i) z1 z2)
    (fun k z => middleDefect_smul_z x (basis8 i) k z) ?_ z
  intro j hj
  exact middle_basis x i j hi hj

def leftDefect (x y z : ZornOct) : ZornOct :=
  sub (mul (mul (mul x y) x) z) (mul x (mul y (mul x z)))

private theorem leftDefect_add_y (x y1 y2 z : ZornOct) :
    leftDefect x (add y1 y2) z = add (leftDefect x y1 z) (leftDefect x y2 z) := by
  simp only [leftDefect]
  rw [mul_add_right x y1 y2]
  rw [mul_add_left (mul x y1) (mul x y2) x]
  rw [mul_add_left (mul (mul x y1) x) (mul (mul x y2) x) z]
  rw [mul_add_left y1 y2 (mul x z)]
  rw [mul_add_right x (mul y1 (mul x z)) (mul y2 (mul x z))]
  rw [sub_add_add]

private theorem leftDefect_smul_y (x : ZornOct) (k : Int) (y z : ZornOct) :
    leftDefect x (smul k y) z = smul k (leftDefect x y z) := by
  simp only [leftDefect]
  rw [mul_smul_right k x y]
  rw [mul_smul_left k (mul x y) x]
  rw [mul_smul_left k (mul (mul x y) x) z]
  rw [mul_smul_left k y (mul x z)]
  rw [mul_smul_right k x (mul y (mul x z))]
  rw [sub_smul_smul]

private theorem leftDefect_add_z (x y z1 z2 : ZornOct) :
    leftDefect x y (add z1 z2) = add (leftDefect x y z1) (leftDefect x y z2) := by
  simp only [leftDefect]
  rw [mul_add_right (mul (mul x y) x) z1 z2]
  rw [mul_add_right x z1 z2]
  rw [mul_add_right y (mul x z1) (mul x z2)]
  rw [mul_add_right x (mul y (mul x z1)) (mul y (mul x z2))]
  rw [sub_add_add]

private theorem leftDefect_smul_z (x y : ZornOct) (k : Int) (z : ZornOct) :
    leftDefect x y (smul k z) = smul k (leftDefect x y z) := by
  simp only [leftDefect]
  rw [mul_smul_right k (mul (mul x y) x) z]
  rw [mul_smul_right k x z]
  rw [mul_smul_right k y (mul x z)]
  rw [mul_smul_right k x (mul y (mul x z))]
  rw [sub_smul_smul]

set_option maxHeartbeats 1200000 in
private theorem left_basis (x : ZornOct) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    leftDefect x (basis8 i) (basis8 j) = zero := by
  rcases x with ⟨xa, xb, ⟨xu1, xu2, xu3⟩, ⟨xv1, xv2, xv3⟩⟩
  have hi' := basis_lt8 i hi
  have hj' := basis_lt8 j hj
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [leftDefect, basis8]
    zclose

theorem left_moufang (x y z : ZornOct) :
    mul (mul (mul x y) x) z = mul x (mul y (mul x z)) := by
  apply eq_of_sub_eq_zero
  change leftDefect x y z = zero
  refine linear_kill (fun y => leftDefect x y z)
    (fun y1 y2 => leftDefect_add_y x y1 y2 z)
    (fun k y => leftDefect_smul_y x k y z) ?_ y
  intro i hi
  refine linear_kill (fun z => leftDefect x (basis8 i) z)
    (fun z1 z2 => leftDefect_add_z x (basis8 i) z1 z2)
    (fun k z => leftDefect_smul_z x (basis8 i) k z) ?_ z
  intro j hj
  exact left_basis x i j hi hj

def rightDefect (x y z : ZornOct) : ZornOct :=
  sub (mul (mul (mul z x) y) x) (mul z (mul (mul x y) x))

private theorem rightDefect_add_y (x y1 y2 z : ZornOct) :
    rightDefect x (add y1 y2) z = add (rightDefect x y1 z) (rightDefect x y2 z) := by
  simp only [rightDefect]
  rw [mul_add_right (mul z x) y1 y2]
  rw [mul_add_left (mul (mul z x) y1) (mul (mul z x) y2) x]
  rw [mul_add_right x y1 y2]
  rw [mul_add_left (mul x y1) (mul x y2) x]
  rw [mul_add_right z (mul (mul x y1) x) (mul (mul x y2) x)]
  rw [sub_add_add]

private theorem rightDefect_smul_y (x : ZornOct) (k : Int) (y z : ZornOct) :
    rightDefect x (smul k y) z = smul k (rightDefect x y z) := by
  simp only [rightDefect]
  rw [mul_smul_right k (mul z x) y]
  rw [mul_smul_left k (mul (mul z x) y) x]
  rw [mul_smul_right k x y]
  rw [mul_smul_left k (mul x y) x]
  rw [mul_smul_right k z (mul (mul x y) x)]
  rw [sub_smul_smul]

private theorem rightDefect_add_z (x y z1 z2 : ZornOct) :
    rightDefect x y (add z1 z2) = add (rightDefect x y z1) (rightDefect x y z2) := by
  simp only [rightDefect]
  rw [mul_add_left z1 z2 x]
  rw [mul_add_left (mul z1 x) (mul z2 x) y]
  rw [mul_add_left (mul (mul z1 x) y) (mul (mul z2 x) y) x]
  rw [mul_add_left z1 z2 (mul (mul x y) x)]
  rw [sub_add_add]

private theorem rightDefect_smul_z (x y : ZornOct) (k : Int) (z : ZornOct) :
    rightDefect x y (smul k z) = smul k (rightDefect x y z) := by
  simp only [rightDefect]
  rw [mul_smul_left k z x]
  rw [mul_smul_left k (mul z x) y]
  rw [mul_smul_left k (mul (mul z x) y) x]
  rw [mul_smul_left k z (mul (mul x y) x)]
  rw [sub_smul_smul]

set_option maxHeartbeats 1200000 in
private theorem right_basis (x : ZornOct) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    rightDefect x (basis8 i) (basis8 j) = zero := by
  rcases x with ⟨xa, xb, ⟨xu1, xu2, xu3⟩, ⟨xv1, xv2, xv3⟩⟩
  have hi' := basis_lt8 i hi
  have hj' := basis_lt8 j hj
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [rightDefect, basis8]
    zclose

theorem right_moufang (x y z : ZornOct) :
    mul (mul (mul z x) y) x = mul z (mul (mul x y) x) := by
  apply eq_of_sub_eq_zero
  change rightDefect x y z = zero
  refine linear_kill (fun y => rightDefect x y z)
    (fun y1 y2 => rightDefect_add_y x y1 y2 z)
    (fun k y => rightDefect_smul_y x k y z) ?_ y
  intro i hi
  refine linear_kill (fun z => rightDefect x (basis8 i) z)
    (fun z1 z2 => rightDefect_add_z x (basis8 i) z1 z2)
    (fun k z => rightDefect_smul_z x (basis8 i) k z) ?_ z
  intro j hj
  exact right_basis x i j hi hj

def e1 : ZornOct := ⟨0, 0, ⟨1, 0, 0⟩, Vec3.zero⟩
def e2 : ZornOct := ⟨0, 0, ⟨0, 1, 0⟩, Vec3.zero⟩
def e3 : ZornOct := ⟨0, 0, ⟨0, 0, 1⟩, Vec3.zero⟩

theorem zorn_not_associative :
    ∃ x y z : ZornOct, mul (mul x y) z ≠ mul x (mul y z) := by
  refine ⟨e1, e2, e3, ?_⟩
  intro h
  have ha : (mul (mul e1 e2) e3).a = (mul e1 (mul e2 e3)).a := congrArg ZornOct.a h
  simp only [mul, e1, e2, e3, dot, cross, Vec3.add, Vec3.sub, Vec3.smul, Vec3.zero] at ha
  omega

def modN (m : Nat) (a : Int) : Int := a % (m : Int)

def modVec (m : Nat) (u : Vec3) : Vec3 := ⟨modN m u.a, modN m u.b, modN m u.c⟩

def modZorn (m : Nat) (x : ZornOct) : ZornOct :=
  ⟨modN m x.a, modN m x.b, modVec m x.u, modVec m x.v⟩

private theorem modZorn_idem (m : Nat) (x : ZornOct) : modZorn m (modZorn m x) = modZorn m x := by
  rcases x with ⟨a, b, ⟨u1, u2, u3⟩, ⟨v1, v2, v3⟩⟩
  simp only [modZorn, modVec, modN, Int.emod_emod]

theorem modZorn_add (m : Nat) (x y : ZornOct) :
    modZorn m (add x y) = modZorn m (add (modZorn m x) (modZorn m y)) := by
  rcases x with ⟨xa, xb, ⟨xu1, xu2, xu3⟩, ⟨xv1, xv2, xv3⟩⟩
  rcases y with ⟨ya, yb, ⟨yu1, yu2, yu3⟩, ⟨yv1, yv2, yv3⟩⟩
  simp only [modZorn, modVec, modN, add, Vec3.add, Int.add_emod, Int.emod_emod]

theorem modZorn_mul (m : Nat) (x y : ZornOct) :
    modZorn m (mul x y) = modZorn m (mul (modZorn m x) (modZorn m y)) := by
  rcases x with ⟨xa, xb, ⟨xu1, xu2, xu3⟩, ⟨xv1, xv2, xv3⟩⟩
  rcases y with ⟨ya, yb, ⟨yu1, yu2, yu3⟩, ⟨yv1, yv2, yv3⟩⟩
  simp only [modZorn, modVec, modN, mul, dot, cross, Vec3.add, Vec3.sub, Vec3.neg, Vec3.smul,
    ← Int.sub_eq_add_neg, Int.add_emod, Int.sub_emod, Int.mul_emod, Int.emod_emod]

private theorem modZorn_smul_of_emod (m : Nat) (k : Int) (x : ZornOct)
    (hk : k % (m : Int) = 0) : modZorn m (smul k x) = zero := by
  rcases x with ⟨a, b, ⟨u1, u2, u3⟩, ⟨v1, v2, v3⟩⟩
  ext <;> try ext
  all_goals
    simp only [modZorn, modVec, modN, smul, zero, Vec3.smul, Vec3.zero]
    rw [Int.mul_emod, hk, Int.zero_mul, Int.zero_emod]

@[ext] structure Quat where
  r : Int
  i : Int
  j : Int
  k : Int

def qzero : Quat := ⟨0, 0, 0, 0⟩
def qone : Quat := ⟨1, 0, 0, 0⟩

def qadd (x y : Quat) : Quat := ⟨x.r + y.r, x.i + y.i, x.j + y.j, x.k + y.k⟩
def qneg (x : Quat) : Quat := ⟨-x.r, -x.i, -x.j, -x.k⟩
def qsub (x y : Quat) : Quat := qadd x (qneg y)
def qsmul (k : Int) (x : Quat) : Quat := ⟨k * x.r, k * x.i, k * x.j, k * x.k⟩

def qmul (x y : Quat) : Quat :=
  ⟨x.r * y.r - x.i * y.i - x.j * y.j - x.k * y.k,
   x.r * y.i + x.i * y.r + x.j * y.k - x.k * y.j,
   x.r * y.j - x.i * y.k + x.j * y.r + x.k * y.i,
   x.r * y.k + x.i * y.j - x.j * y.i + x.k * y.r⟩

def qconj (x : Quat) : Quat := ⟨x.r, -x.i, -x.j, -x.k⟩

def qnorm (x : Quat) : Int := x.r * x.r + x.i * x.i + x.j * x.j + x.k * x.k

def pureS (u v : Int) : Quat := ⟨0, u, v, 0⟩

macro "qclose" : tactic =>
  `(tactic| (
      ext
      all_goals simp only [qmul, qadd, qsub, qneg, qsmul, qconj, qnorm, qzero, qone, pureS]
      all_goals grind))

theorem qmul_add_left (x y z : Quat) : qmul x (qadd y z) = qadd (qmul x y) (qmul x z) := by
  qclose

theorem qmul_smul_left (k : Int) (x y : Quat) : qmul (qsmul k x) y = qsmul k (qmul x y) := by
  qclose

theorem qmul_smul_right (k : Int) (x y : Quat) : qmul x (qsmul k y) = qsmul k (qmul x y) := by
  qclose

theorem qmul_one_left (x : Quat) : qmul qone x = x := by
  qclose

theorem qmul_assoc (x y z : Quat) : qmul (qmul x y) z = qmul x (qmul y z) := by
  qclose

theorem qconj_mul (x y : Quat) : qconj (qmul x y) = qmul (qconj y) (qconj x) := by
  qclose

theorem qmul_qconj_self (x : Quat) : qmul (qconj x) x = qsmul (qnorm x) qone := by
  qclose

private theorem qadd_zero (x : Quat) : qadd x qzero = x := by
  qclose

private theorem qnorm_pureS (u v : Int) : qnorm (pureS u v) = u * u + v * v := by
  simp only [qnorm, pureS]
  grind

private theorem qadd_sub_smul (a w : Quat) (n : Int) :
    qadd (qsub a w) (qsmul n w) = qadd a (qsmul (n - 1) w) := by
  qclose

private theorem conj_sigma_mul (u v : Int) (d r : Quat) :
    qmul (qconj (qmul (pureS u v) d)) (qmul (pureS u v) r) =
      qsmul (qnorm (pureS u v)) (qmul (qconj d) r) := by
  let σ := pureS u v
  calc
    qmul (qconj (qmul σ d)) (qmul σ r)
        = qmul (qmul (qconj d) (qconj σ)) (qmul σ r) := by rw [qconj_mul]
    _ = qmul (qconj d) (qmul (qconj σ) (qmul σ r)) := by rw [qmul_assoc]
    _ = qmul (qconj d) (qmul (qmul (qconj σ) σ) r) := by rw [← qmul_assoc (qconj σ) σ r]
    _ = qmul (qconj d) (qmul (qsmul (qnorm σ) qone) r) := by rw [qmul_qconj_self]
    _ = qmul (qconj d) (qsmul (qnorm σ) (qmul qone r)) := by rw [qmul_smul_left]
    _ = qmul (qconj d) (qsmul (qnorm σ) r) := by rw [qmul_one_left]
    _ = qsmul (qnorm σ) (qmul (qconj d) r) := by rw [qmul_smul_right]

private theorem sigma_assoc_right (u v : Int) (d r q c : Quat) :
    qadd (qmul (qmul (pureS u v) d) q) (qmul (qmul (pureS u v) r) (qconj c)) =
      qmul (pureS u v) (qadd (qmul d q) (qmul r (qconj c))) := by
  let σ := pureS u v
  rw [qmul_add_left, ← qmul_assoc, ← qmul_assoc]

@[ext] structure SplitOct where
  q : Quat
  r : Quat

def sadd (x y : SplitOct) : SplitOct := ⟨qadd x.q y.q, qadd x.r y.r⟩

def cdMul (x y : SplitOct) : SplitOct :=
  ⟨qadd (qmul x.q y.q) (qmul (qconj y.r) x.r),
   qadd (qmul y.r x.q) (qmul x.r (qconj y.q))⟩

def cdDivMul (x y : SplitOct) : SplitOct :=
  ⟨qsub (qmul x.q y.q) (qmul (qconj y.r) x.r),
   qadd (qmul y.r x.q) (qmul x.r (qconj y.q))⟩

def twist (u v : Int) (x : SplitOct) : SplitOct :=
  ⟨x.q, qmul (pureS u v) x.r⟩

def phi (x : SplitOct) : ZornOct :=
  ⟨x.q.r + x.r.r, x.q.r - x.r.r,
   ⟨-x.q.i + x.r.i, -x.q.j + x.r.j, -x.q.k + x.r.k⟩,
   ⟨x.q.i + x.r.i, x.q.j + x.r.j, x.q.k + x.r.k⟩⟩

macro "pclose" : tactic =>
  `(tactic| (
      ext
      all_goals try ext
      all_goals simp only [phi, sadd, cdMul, qadd, qmul, qconj, qnorm, qzero, qsmul, qsub, qneg,
        mul, norm, add, sub, smul, zero, one,
        Vec3.add, Vec3.sub, Vec3.neg, Vec3.smul, Vec3.zero, dot, cross]
      all_goals grind))

theorem phi_add (x y : SplitOct) : phi (sadd x y) = add (phi x) (phi y) := by
  pclose

private theorem phi_qsmul_left (k : Int) (w : Quat) :
    phi ⟨qsmul k w, qzero⟩ = smul k (phi ⟨w, qzero⟩) := by
  rcases w with ⟨wr, wi, wj, wk⟩
  simp only [phi, qsmul, qzero, smul, Vec3.smul, Int.add_zero, Int.sub_zero, Int.mul_neg]

theorem phi_norm (x : SplitOct) : norm (phi x) = qnorm x.q - qnorm x.r := by
  simp only [phi, norm, qnorm, dot]
  grind

theorem phi_cdMul (x y : SplitOct) : phi (cdMul x y) = mul (phi x) (phi y) := by
  pclose

theorem cdNorm_mul (x y : SplitOct) :
    qnorm (cdMul x y).q - qnorm (cdMul x y).r =
      (qnorm x.q - qnorm x.r) * (qnorm y.q - qnorm y.r) := by
  rw [← phi_norm, ← phi_norm, ← phi_norm, phi_cdMul, norm_mul]

theorem phi_cdMul_mod (m : Nat) (x y : SplitOct) :
    modZorn m (phi (cdMul x y)) = modZorn m (mul (phi x) (phi y)) := by
  rw [phi_cdMul]

private theorem twist_bridge (u v : Int) (x y : SplitOct) :
    cdMul (twist u v x) (twist u v y) =
      sadd (twist u v (cdDivMul x y))
        ⟨qsmul (u * u + v * v + 1) (qmul (qconj y.r) x.r), qzero⟩ := by
  apply SplitOct.ext
  · simp only [cdMul, twist, sadd, cdDivMul]
    let σ := pureS u v
    let w : Quat := qmul (qconj y.r) x.r
    have hconj : qmul (qconj (qmul σ y.r)) (qmul σ x.r) = qsmul (qnorm σ) w := by
      simpa [σ, w] using conj_sigma_mul u v y.r x.r
    have hN : (u * u + v * v + 1) - 1 = qnorm σ := by
      simp only [σ, qnorm_pureS]
      grind
    calc
      qadd (qmul x.q y.q) (qmul (qconj (qmul σ y.r)) (qmul σ x.r))
          = qadd (qmul x.q y.q) (qsmul (qnorm σ) w) := by rw [hconj]
      _ = qadd (qmul x.q y.q) (qsmul ((u * u + v * v + 1) - 1) w) := by rw [← hN]
      _ = qadd (qsub (qmul x.q y.q) w) (qsmul (u * u + v * v + 1) w) := by
            rw [← qadd_sub_smul]
  · simp only [cdMul, twist, sadd, cdDivMul, qadd_zero]
    exact sigma_assoc_right u v y.r x.r x.q y.q

theorem twist_div_iso (m : Nat) (u v : Int)
    (hN : (u * u + v * v + 1) % (m : Int) = 0) (x y : SplitOct) :
    modZorn m (phi (twist u v (cdDivMul x y))) =
      modZorn m (mul (phi (twist u v x)) (phi (twist u v y))) := by
  have hbr := twist_bridge u v x y
  rw [← phi_cdMul, hbr, phi_add, phi_qsmul_left, modZorn_add,
    modZorn_smul_of_emod m _ _ hN, add_zero, modZorn_idem]

theorem twist_div_iso_of_i (m : Nat) (i : Int) (hi : (i * i + 1) % (m : Int) = 0)
    (x y : SplitOct) :
    modZorn m (phi (twist i 0 (cdDivMul x y))) =
      modZorn m (mul (phi (twist i 0 x)) (phi (twist i 0 y))) := by
  exact twist_div_iso m i 0 (by simpa [Int.zero_mul, Int.add_zero] using hi) x y

def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hgp : Nat.gcd p a = 1 ∨ Nat.gcd p a = p := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  cases hgp with
  | inl h1 =>
    exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left (by simpa [Nat.Coprime] using h1) h)
  | inr h2 =>
    exact Or.inl (by rw [← h2]; exact Nat.gcd_dvd_right p a)

private theorem not_dvd_pos_lt {p k : Nat} (hk : 0 < k) (hlt : k < p) : ¬ p ∣ k := by
  intro h
  have : k = 0 := Nat.eq_zero_of_dvd_of_lt h hlt
  omega

private theorem dvd_sub_of_mod_eq {p a b : Nat} (h : a % p = b % p) (hab : a ≤ b) :
    p ∣ b - a := by
  refine ⟨b / p - a / p, ?_⟩
  have ha := Nat.mod_add_div a p
  have hb := Nat.mod_add_div b p
  have hsub : b - a = p * (b / p) - p * (a / p) := by omega
  rw [hsub, ← Nat.mul_sub_left_distrib]

private theorem diff_of_squares {i j : Nat} (hij : i ≤ j) :
    j * j - i * i = (j - i) * (j + i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have h1 : (i + k) * (i + k) = i * i + k * (i + k + i) := by grind
  have h2 : i + k - i = k := Nat.add_sub_cancel_left i k
  rw [h1, h2, Nat.add_sub_cancel_left]

private theorem sq_mod_ne (p i j : Nat) (hp : IsPrime p) (hodd : p % 2 = 1)
    (hij : i < j) (hj : j ≤ p / 2) : i * i % p ≠ j * j % p := by
  intro hmod
  have hijle : i ≤ j := Nat.le_of_lt hij
  have hdiff : p ∣ j * j - i * i :=
    dvd_sub_of_mod_eq hmod (Nat.mul_le_mul hijle hijle)
  rw [diff_of_squares hijle] at hdiff
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  have hfac := isPrime_dvd_mul hp hdiff
  have hji : 0 < j - i := Nat.sub_pos_of_lt hij
  have hji_lt : j - i < p := by
    have hdiv : p / 2 < p := Nat.div_lt_self hp0 (by decide : 1 < 2)
    have : j - i ≤ j := Nat.sub_le j i
    have : j ≤ p / 2 := hj
    omega
  have hsum_lt : i + j < p := by
    have h2 : 1 + 2 * (p / 2) = p := by
      simpa [hodd] using Nat.mod_add_div p 2
    have : i + j < j + j := by omega
    have : j + j = 2 * j := by rw [Nat.two_mul]
    have : 2 * j ≤ 2 * (p / 2) := Nat.mul_le_mul_left 2 hj
    omega
  have hsum_pos : 0 < i + j := by omega
  cases hfac with
  | inl h1 => exact not_dvd_pos_lt hji hji_lt h1
  | inr h2 => exact not_dvd_pos_lt hsum_pos hsum_lt (by simpa [Nat.add_comm] using h2)

def sqList (p : Nat) : List Nat := (List.range (p / 2 + 1)).map (fun i => i * i % p)

def shiftList (p : Nat) : List Nat := (sqList p).map (fun s => p - 1 - s)

def bothList (p : Nat) : List Nat := sqList p ++ shiftList p

private theorem sqList_length (p : Nat) : (sqList p).length = p / 2 + 1 := by
  simp [sqList, List.length_map, List.length_range]

private theorem sqList_get (p i : Nat) (hi : i < (sqList p).length) :
    (sqList p)[i] = (i * i) % p := by
  have hi' : i < (List.range (p / 2 + 1)).length := by
    simpa [sqList, List.length_map, List.length_range] using hi
  simp [sqList, List.getElem_map, List.getElem_range]

private theorem sqList_lt (p i : Nat) (hp : 0 < p) (hi : i < (sqList p).length) :
    (sqList p)[i] < p := by
  rw [sqList_get p i hi]
  exact Nat.mod_lt _ hp

private theorem sqList_inj (p i j : Nat) (hp : IsPrime p) (hodd : p % 2 = 1)
    (hij : i < j) (hj : j < (sqList p).length) :
    (sqList p)[i] ≠ (sqList p)[j] := by
  intro heq
  have hvi := sqList_get p i (Nat.lt_trans hij hj)
  have hvj := sqList_get p j hj
  have hmod : i * i % p = j * j % p := by
    rw [← hvi, ← hvj, heq]
  have hjle : j ≤ p / 2 := by
    have : j < p / 2 + 1 := by simpa [sqList_length] using hj
    omega
  exact sq_mod_ne p i j hp hodd hij hjle hmod

private theorem shift_get (p k : Nat) (hk : k < (shiftList p).length) :
    (shiftList p)[k] = p - 1 - (sqList p)[k]'(by simpa [shiftList, List.length_map] using hk) := by
  simp [shiftList, List.getElem_map]

private theorem squash_lt {b x y : Nat} (hx : x < b + 1) (hy : y < b + 1) (hne : y ≠ x) :
    (if y < x then y else y - 1) < b := by
  by_cases h : y < x <;> simp [h] <;> omega

private theorem squash_inj {x y1 y2 : Nat} (h1 : y1 ≠ x) (h2 : y2 ≠ x)
    (he : (if y1 < x then y1 else y1 - 1) = (if y2 < x then y2 else y2 - 1)) : y1 = y2 := by
  by_cases a : y1 < x <;> by_cases b : y2 < x <;> simp [a, b] at he <;> omega

private theorem exists_index_dup (b : Nat) (xs : List Nat) (hlen : b < xs.length)
    (hlt : ∀ i, (hi : i < xs.length) → xs[i] < b) :
    ∃ i j, ∃ hij : i < j, ∃ hj : j < xs.length, xs[i]'(Nat.lt_trans hij hj) = xs[j]'hj := by
  induction b generalizing xs with
  | zero =>
    have h0 : 0 < xs.length := hlen
    exact absurd (hlt 0 h0) (Nat.not_lt_zero _)
  | succ b ih =>
    cases xs with
    | nil => cases hlen
    | cons x xs =>
      by_cases hx : x ∈ xs
      · obtain ⟨i, hi, he⟩ := (List.mem_iff_getElem).1 hx
        refine ⟨0, i + 1, Nat.zero_lt_succ i, ?_, ?_⟩
        · simp only [List.length_cons]
          exact Nat.succ_lt_succ hi
        · simp [List.getElem_cons_zero, List.getElem_cons_succ, he]
      · let squash : Nat → Nat := fun y => if y < x then y else y - 1
        let ys := xs.map squash
        have hlen' : b < ys.length := by
          simp only [ys, List.length_map]
          simp only [List.length_cons] at hlen
          omega
        have hlt' : ∀ i, (hi : i < ys.length) → ys[i] < b := by
          intro i hi
          have hi' : i < xs.length := by simpa [ys, List.length_map] using hi
          have hxlt : x < b + 1 := by
            have := hlt 0 (by simp [List.length_cons])
            simpa [List.getElem_cons_zero] using this
          have hylt : xs[i] < b + 1 := by
            have := hlt (i + 1) (by simpa [List.length_cons] using Nat.succ_lt_succ hi')
            simpa [List.getElem_cons_succ] using this
          have hne : xs[i] ≠ x := by
            intro heq
            exact hx (by simpa [heq] using List.getElem_mem hi')
          have hys : ys[i] = squash (xs[i]) := by
            simp [ys, squash]
          rw [hys]
          exact squash_lt hxlt hylt hne
        obtain ⟨i, j, hij, hj, heq⟩ := ih ys hlen' hlt'
        have hjxs : j < xs.length := by simpa [ys, List.length_map] using hj
        have hixs : i < xs.length := Nat.lt_trans hij hjxs
        have hyi : ys[i]'(by simpa [ys, List.length_map] using hixs) = squash (xs[i]) := by
          simp [ys, squash]
        have hyj : ys[j] = squash (xs[j]) := by
          simp [ys, squash]
        have hseq : squash (xs[i]) = squash (xs[j]) := by
          have heq' : ys[i] = ys[j] := heq
          rw [← hyi, ← hyj]
          -- index proofs may not line up; rewrite via simp
          simpa [hyi, hyj] using heq
        have hnei : xs[i] ≠ x := by
          intro heq'
          exact hx (by simpa [heq'] using List.getElem_mem hixs)
        have hnej : xs[j] ≠ x := by
          intro heq'
          exact hx (by simpa [heq'] using List.getElem_mem hjxs)
        have heqt : xs[i] = xs[j] := squash_inj hnei hnej (by simpa [squash] using hseq)
        refine ⟨i + 1, j + 1, Nat.succ_lt_succ hij, ?_, ?_⟩
        · simp only [List.length_cons]
          exact Nat.succ_lt_succ hjxs
        · simp [List.getElem_cons_succ, heqt]

private theorem sum_sq_mod_int (p u v : Nat) (hp : 0 < p)
    (h : (u * u + v * v) % p = p - 1) :
    ((u : Int) * u + (v : Int) * v + 1) % (p : Int) = 0 := by
  have hnat : u * u + v * v + 1 = p * ((u * u + v * v) / p + 1) := by
    have hd := Nat.mod_add_div (u * u + v * v) p
    have h1 : u * u + v * v + 1 = p + p * ((u * u + v * v) / p) := by omega
    rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have hcast : ((u * u + v * v + 1 : Nat) : Int) % (p : Int) = 0 := by
    rw [hnat, Int.natCast_mul, Int.mul_emod_right]
  simpa [Int.natCast_add, Int.natCast_mul] using hcast

theorem odd_prime_sum_two_squares (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    ∃ u v, u < p ∧ v < p ∧ (u * u + v * v) % p = p - 1 := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  have hlen : p < (bothList p).length := by
    have h2 : (bothList p).length = (p / 2 + 1) + (p / 2 + 1) := by
      simp [bothList, shiftList, sqList, List.length_append, List.length_map, List.length_range]
    have hmod := Nat.mod_add_div p 2
    have : (p / 2 + 1) + (p / 2 + 1) = p + 1 := by
      omega
    omega
  have hlt : ∀ i, (hi : i < (bothList p).length) → (bothList p)[i] < p := by
    intro i hi
    let n := (sqList p).length
    by_cases hn : i < n
    · have heq : (bothList p)[i] = (sqList p)[i]'hn := by
        simp only [bothList]
        exact List.getElem_append_left hn
      rw [heq]
      exact sqList_lt p i hp0 hn
    · have hle : n ≤ i := Nat.le_of_not_lt hn
      have hsh : i - n < (shiftList p).length := by
        have hlen' : i < n + (shiftList p).length := by
          simpa [bothList, List.length_append, n] using hi
        omega
      have hsq_lt : i - n < (sqList p).length := by
        simpa [shiftList, List.length_map] using hsh
      have heq : (bothList p)[i] = (shiftList p)[i - n]'hsh := by
        simp only [bothList]
        exact List.getElem_append_right hle
      rw [heq, shift_get p (i - n) hsh]
      have hs : (sqList p)[i - n]'hsq_lt < p := sqList_lt p (i - n) hp0 hsq_lt
      omega
  obtain ⟨i, j, hij, hj, heq⟩ := exists_index_dup p (bothList p) hlen hlt
  let n := (sqList p).length
  have hn : n = p / 2 + 1 := sqList_length p
  by_cases hjn : j < n
  · have hin : i < n := Nat.lt_trans hij hjn
    have hleft : (bothList p)[i]'(Nat.lt_trans hij hj) = (sqList p)[i]'hin := by
      simp only [bothList]
      exact List.getElem_append_left hin
    have hright : (bothList p)[j]'hj = (sqList p)[j]'hjn := by
      simp only [bothList]
      exact List.getElem_append_left hjn
    have hsqeq : (sqList p)[i]'hin = (sqList p)[j]'hjn := by rw [← hleft, ← hright, heq]
    exact False.elim (sqList_inj p i j hp hodd hij hjn hsqeq)
  · by_cases hin : i < n
    · let b := j - n
      have hboth : (bothList p).length = n + n := by
        simp [bothList, shiftList, n, List.length_append, List.length_map]
      have hb : b < (sqList p).length := by
        have hblen : j < n + n := Nat.lt_of_lt_of_eq hj hboth
        have hbn : n ≤ j := Nat.le_of_not_lt hjn
        have : b < n := by omega
        exact this
      have hvi : (bothList p)[i]'(Nat.lt_trans hij hj) = (i * i) % p := by
        have hget : (bothList p)[i]'(Nat.lt_trans hij hj) = (sqList p)[i]'hin := by
          simp only [bothList]
          exact List.getElem_append_left hin
        rw [hget, sqList_get p i hin]
      have hvb : (sqList p)[b]'hb = (b * b) % p := sqList_get p b hb
      have hshift : (bothList p)[j]'hj = p - 1 - (sqList p)[b]'hb := by
        have hbn : n ≤ j := Nat.le_of_not_lt hjn
        have hshb : b < (shiftList p).length := by simpa [shiftList, List.length_map] using hb
        have happ : (bothList p)[j]'hj = (shiftList p)[b]'hshb := by
          simp only [bothList]
          exact List.getElem_append_right hbn
        rw [happ, shift_get p b hshb]
      have hsum_res : (i * i) % p + (b * b) % p = p - 1 := by
        have hsleq : (sqList p)[b]'hb ≤ p - 1 := by
          have : (sqList p)[b]'hb < p := sqList_lt p b hp0 hb
          omega
        have : (bothList p)[i]'(Nat.lt_trans hij hj) = p - 1 - (sqList p)[b]'hb := by
          rw [← hshift, heq]
        have : (i * i) % p = p - 1 - (b * b) % p := by rw [← hvi, this, hvb]
        omega
      have hmod : (i * i + b * b) % p = p - 1 := by
        have hadd := Nat.add_mod (i * i) (b * b) p
        have hlt_p : p - 1 < p := by omega
        rw [hadd, hsum_res, Nat.mod_eq_of_lt hlt_p]
      have hi_lt : i < p := by
        have : i < p / 2 + 1 := by simpa [n, hn] using hin
        omega
      have hb_lt : b < p := by
        have : b < p / 2 + 1 := by simpa [n, hn] using hb
        omega
      exact ⟨i, b, hi_lt, hb_lt, hmod⟩
    · have hni : n ≤ i := Nat.le_of_not_lt hin
      have hnj : n ≤ j := Nat.le_of_not_lt hjn
      have hl : (bothList p).length = n + n := by
        simp [bothList, shiftList, n, List.length_append, List.length_map]
      have hbi : i - n < (sqList p).length := by
        have hboth : j < n + n := Nat.lt_of_lt_of_eq hj hl
        have : i - n < n := by omega
        exact this
      have hbj : j - n < (sqList p).length := by
        have hboth : j < n + n := Nat.lt_of_lt_of_eq hj hl
        have : j - n < n := by omega
        exact this
      have hshi : i - n < (shiftList p).length := by simpa [shiftList, List.length_map] using hbi
      have hshj : j - n < (shiftList p).length := by simpa [shiftList, List.length_map] using hbj
      have hi_eq : (bothList p)[i]'(Nat.lt_trans hij hj) = p - 1 - (sqList p)[i - n]'hbi := by
        have happ : (bothList p)[i]'(Nat.lt_trans hij hj) = (shiftList p)[i - n]'hshi := by
          simp only [bothList]
          exact List.getElem_append_right hni
        rw [happ, shift_get p (i - n) hshi]
      have hj_eq : (bothList p)[j]'hj = p - 1 - (sqList p)[j - n]'hbj := by
        have happ : (bothList p)[j]'hj = (shiftList p)[j - n]'hshj := by
          simp only [bothList]
          exact List.getElem_append_right hnj
        rw [happ, shift_get p (j - n) hshj]
      have hsq : (sqList p)[i - n]'hbi = (sqList p)[j - n]'hbj := by
        have h1 : (bothList p)[i]'(Nat.lt_trans hij hj) = (bothList p)[j]'hj := heq
        rw [hi_eq, hj_eq] at h1
        have hsi : (sqList p)[i - n]'hbi < p := sqList_lt p (i - n) hp0 hbi
        have hsj : (sqList p)[j - n]'hbj < p := sqList_lt p (j - n) hp0 hbj
        omega
      have hij' : i - n < j - n := by omega
      exact False.elim (sqList_inj p (i - n) (j - n) hp hodd hij' hbj hsq)

theorem odd_prime_split_iso (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    ∃ u v : Nat, u < p ∧ v < p ∧
      ((u : Int) * ↑u + (v : Int) * ↑v + 1) % (↑p) = 0 ∧
      ∀ x y : SplitOct,
        modZorn p (phi (twist (↑u) (↑v) (cdDivMul x y))) =
          modZorn p (mul (phi (twist (↑u) (↑v) x)) (phi (twist (↑u) (↑v) y))) := by
  obtain ⟨u, v, hu, hv, hmod⟩ := odd_prime_sum_two_squares p hp hodd
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  have hsum := sum_sq_mod_int p u v hp0 hmod
  refine ⟨u, v, hu, hv, hsum, ?_⟩
  intro x y
  exact twist_div_iso p (↑u) (↑v) hsum x y

theorem odd_prime_isotropic (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    ∃ u v : Nat, u < p ∧ v < p ∧
      ((1 + (u : Int) * ↑u + (v : Int) * ↑v) % (↑p) = 0) ∧
      modZorn p (phi ⟨⟨1, ↑u, ↑v, 0⟩, qzero⟩) ≠ zero := by
  obtain ⟨u, v, hu, hv, hmod, _⟩ := odd_prime_split_iso p hp hodd
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · simpa [Int.add_assoc, Int.add_left_comm, Int.add_comm] using hmod
  · intro h
    have ha := congrArg ZornOct.a h
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
    have hone : (1 : Int) % (↑p) = 1 := by
      apply Int.emod_eq_of_lt
      · exact Int.natCast_nonneg 1
      · exact_mod_cast (hp.1 : 1 < p)
    simp only [modZorn, modVec, modN, phi, qzero, zero, Int.add_zero] at ha
    rw [hone] at ha
    omega

private theorem nat_mul_dvd_of_coprime {p q n : Nat} (hc : Nat.Coprime p q)
    (hp : p ∣ n) (hq : q ∣ n) : p * q ∣ n := by
  rcases hp with ⟨a, rfl⟩
  have hqa : q ∣ a :=
    Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hc) (by simpa [Nat.mul_comm] using hq)
  rcases hqa with ⟨b, rfl⟩
  exact ⟨b, by rw [Nat.mul_assoc]⟩

private theorem int_mul_dvd_of_coprime (p q : Nat) (z : Int) (hc : Nat.Coprime p q)
    (hp : (↑p : Int) ∣ z) (hq : (↑q : Int) ∣ z) : (↑(p * q) : Int) ∣ z := by
  have hp' : p ∣ z.natAbs := by
    rcases hp with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have h := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul] using h
  have hq' : q ∣ z.natAbs := by
    rcases hq with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have h := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul] using h
  have hmul : p * q ∣ z.natAbs := nat_mul_dvd_of_coprime hc hp' hq'
  rcases hmul with ⟨k, hk⟩
  rcases Int.natAbs_eq z with hz | hz
  · exact ⟨(k : Int), by rw [hz, hk, Int.natCast_mul]⟩
  · exact ⟨-(k : Int), by rw [hz, hk, Int.natCast_mul, Int.mul_neg]⟩

def crtInt (p q : Nat) (a b : Int) : Int :=
  let e := Nat.extendedGcd p q
  a * (q : Int) * e.coeffB + b * (p : Int) * e.coeffA

def crtZorn (p q : Nat) (x y : ZornOct) : ZornOct :=
  ⟨crtInt p q x.a y.a, crtInt p q x.b y.b,
   ⟨crtInt p q x.u.a y.u.a, crtInt p q x.u.b y.u.b, crtInt p q x.u.c y.u.c⟩,
   ⟨crtInt p q x.v.a y.v.a, crtInt p q x.v.b y.v.b, crtInt p q x.v.c y.v.c⟩⟩

private theorem crtInt_emod_left (p q : Nat) (a b : Int) (hc : Nat.Coprime p q) :
    crtInt p q a b % (↑p) = a % (↑p) := by
  let e := Nat.extendedGcd p q
  have hbez : (1 : Int) = (↑p) * e.coeffA + (↑q) * e.coeffB := by
    simpa [Nat.Coprime.gcd_eq_one hc] using Nat.extendedGcd_bezout p q
  have hqt : (↑q) * e.coeffB = 1 - (↑p) * e.coeffA := by
    have hsum : (↑p) * e.coeffA + (↑q) * e.coeffB = 1 := hbez.symm
    calc
      (↑q) * e.coeffB = (↑p) * e.coeffA + (↑q) * e.coeffB - (↑p) * e.coeffA := by
        rw [Int.add_comm ((↑p) * e.coeffA), Int.add_sub_cancel]
      _ = 1 - (↑p) * e.coeffA := by rw [hsum]
  simp only [crtInt, e] at *
  have hmul : a * (↑q) * e.coeffB = a * ((↑q) * e.coeffB) := by
    rw [Int.mul_assoc]
  rw [hmul, hqt]
  -- (a * (1 - ↑p * s) + b * ↑p * s) % ↑p = a % ↑p
  have : a * (1 - (↑p) * e.coeffA) + b * (↑p) * e.coeffA =
      a + (b * e.coeffA - a * e.coeffA) * (↑p) := by
    grind
  rw [this, Int.add_mul_emod_self_right]

private theorem crtInt_emod_right (p q : Nat) (a b : Int) (hc : Nat.Coprime p q) :
    crtInt p q a b % (↑q) = b % (↑q) := by
  let e := Nat.extendedGcd p q
  have hbez : (1 : Int) = (↑p) * e.coeffA + (↑q) * e.coeffB := by
    simpa [Nat.Coprime.gcd_eq_one hc] using Nat.extendedGcd_bezout p q
  have hps : (↑p) * e.coeffA = 1 - (↑q) * e.coeffB := by
    have hsum : (↑p) * e.coeffA + (↑q) * e.coeffB = 1 := hbez.symm
    calc
      (↑p) * e.coeffA = (↑p) * e.coeffA + (↑q) * e.coeffB - (↑q) * e.coeffB := by
        rw [Int.add_sub_cancel]
      _ = 1 - (↑q) * e.coeffB := by rw [hsum]
  simp only [crtInt]
  have hmul : b * (↑p) * e.coeffA = b * ((↑p) * e.coeffA) := by rw [Int.mul_assoc]
  rw [Int.add_comm, hmul, hps]
  have : b * (1 - (↑q) * e.coeffB) + a * (↑q) * e.coeffB =
      b + (a * e.coeffB - b * e.coeffB) * (↑q) := by
    grind
  rw [this, Int.add_mul_emod_self_right]

private theorem crtInt_spec (p q : Nat) (z : Int) (hc : Nat.Coprime p q) :
    crtInt p q (z % (↑p)) (z % (↑q)) % (↑(p * q)) = z % (↑(p * q)) := by
  have hp : (↑p : Int) ∣ crtInt p q (z % ↑p) (z % ↑q) - z := by
    have h1 : crtInt p q (z % ↑p) (z % ↑q) % ↑p = (z % ↑p) % ↑p :=
      crtInt_emod_left p q (z % ↑p) (z % ↑q) hc
    rw [Int.emod_emod] at h1
    have h2 : crtInt p q (z % ↑p) (z % ↑q) % ↑p = z % ↑p := h1
    exact Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).1 h2)
  have hq : (↑q : Int) ∣ crtInt p q (z % ↑p) (z % ↑q) - z := by
    have h1 : crtInt p q (z % ↑p) (z % ↑q) % ↑q = (z % ↑q) % ↑q :=
      crtInt_emod_right p q (z % ↑p) (z % ↑q) hc
    rw [Int.emod_emod] at h1
    exact Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).1 h1)
  have hdiv := int_mul_dvd_of_coprime p q (crtInt p q (z % ↑p) (z % ↑q) - z) hc hp hq
  have hsub : (crtInt p q (z % ↑p) (z % ↑q) - z) % (↑(p * q)) = 0 :=
    Int.emod_eq_zero_of_dvd hdiv
  exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 hsub

private theorem crtZorn_mod (p q : Nat) (x : ZornOct) (hc : Nat.Coprime p q) :
    modZorn (p * q) (crtZorn p q (modZorn p x) (modZorn q x)) = modZorn (p * q) x := by
  rcases x with ⟨a, b, ⟨u1, u2, u3⟩, ⟨v1, v2, v3⟩⟩
  simp only [modZorn, modVec, modN, crtZorn, crtInt_spec p q _ hc]

def modEntry (m : Nat) (A : Nat → Nat → ZornOct) : Nat → Nat → ZornOct :=
  fun i j => modZorn m (A i j)

def matEntryMul (n : Nat) (A B : Nat → Nat → ZornOct) (i j : Nat) : ZornOct :=
  zsum n (fun k => mul (A i k) (B k j))

private theorem zsum_mod (m n : Nat) (f g : Nat → ZornOct)
    (h : ∀ i, i < n → modZorn m (f i) = modZorn m (g i)) :
    modZorn m (zsum n f) = modZorn m (zsum n g) := by
  induction n with
  | zero => simp [zsum]
  | succ n ih =>
    rw [zsum, zsum, modZorn_add]
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    rw [ih', hn, ← modZorn_add]

private theorem matEntry_mod (m n : Nat) (A B : Nat → Nat → ZornOct) (i j : Nat) :
    modZorn m (matEntryMul n A B i j) =
      modZorn m (matEntryMul n (modEntry m A) (modEntry m B) i j) := by
  unfold matEntryMul
  refine zsum_mod m n _ _ ?_
  intro k hk
  rw [modZorn_mul]
  rfl

theorem crt_matMul_sound (p q n i j : Nat) (_hp : 0 < p) (_hq : 0 < q) (hc : Nat.Coprime p q)
    (A B : Nat → Nat → ZornOct) :
    modZorn (p * q) (matEntryMul n A B i j) =
      modZorn (p * q)
        (crtZorn p q
          (modZorn p (matEntryMul n (modEntry p A) (modEntry p B) i j))
          (modZorn q (matEntryMul n (modEntry q A) (modEntry q B) i j))) := by
  have hmp := matEntry_mod p n A B i j
  have hmq := matEntry_mod q n A B i j
  rw [← hmp, ← hmq]
  exact (crtZorn_mod p q (matEntryMul n A B i j) hc).symm

theorem coprime_of_distinct_primes {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  have hg : Nat.gcd p q = 1 ∨ Nat.gcd p q = p := hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q)
  cases hg with
  | inl h => simpa [Nat.Coprime] using h
  | inr h =>
    have hdiv : p ∣ q := by
      rw [← h]
      exact Nat.gcd_dvd_right p q
    have heq : p = q := by
      have hq' := hq.2 p hdiv
      cases hq' with
      | inl h1 =>
        have : 1 < p := hp.1
        omega
      | inr h2 => exact h2
    exact absurd heq hne

theorem crt_matMul_odd_primes (p q n i j : Nat) (hp : IsPrime p) (hq : IsPrime q)
    (hop : p % 2 = 1) (hoq : q % 2 = 1) (hne : p ≠ q)
    (A B : Nat → Nat → ZornOct) :
    modZorn (p * q) (matEntryMul n A B i j) =
      modZorn (p * q)
        (crtZorn p q
          (modZorn p (matEntryMul n (modEntry p A) (modEntry p B) i j))
          (modZorn q (matEntryMul n (modEntry q A) (modEntry q B) i j))) ∧
      (p * q) % 2 = 1 := by
  have hc := coprime_of_distinct_primes hp hq hne
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq.1
  refine ⟨crt_matMul_sound p q n i j hp0 hq0 hc A B, ?_⟩
  rw [Nat.mul_mod, hop, hoq]

theorem gemm_collapse (n : Nat) (hn : 0 < n) :
    ((1 + 3) + (1 + 3) + (3 + 3 + 6) + (3 + 3 + 6)) * n * n * n < (8 * 8) * n * n * n := by
  have hcount : (1 + 3) + (1 + 3) + (3 + 3 + 6) + (3 + 3 + 6) < 8 * 8 := by decide
  have h1 : ((1 + 3) + (1 + 3) + (3 + 3 + 6) + (3 + 3 + 6)) * n < (8 * 8) * n :=
    Nat.mul_lt_mul_of_pos_right hcount hn
  have h2 : ((1 + 3) + (1 + 3) + (3 + 3 + 6) + (3 + 3 + 6)) * n * n < (8 * 8) * n * n :=
    Nat.mul_lt_mul_of_pos_right h1 hn
  exact Nat.mul_lt_mul_of_pos_right h2 hn

theorem fused_gemm_count (m k n : Nat) :
    8 * m * (4 * k) * n =
      ((1 + 3) + (1 + 3) + (3 + 3 + 6) + (3 + 3 + 6)) * m * k * n := by
  grind

theorem gemm_collapse_rect (m k n : Nat) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) :
    8 * m * (4 * k) * n < (8 * 8) * m * k * n := by
  have hpos : 0 < m * k * n := Nat.mul_pos (Nat.mul_pos hm hk) hn
  have hlt : 32 * (m * k * n) < 64 * (m * k * n) :=
    Nat.mul_lt_mul_of_pos_right (by decide : 32 < 64) hpos
  have hL : 8 * m * (4 * k) * n = 32 * (m * k * n) := by grind
  have hR : (8 * 8) * m * k * n = 64 * (m * k * n) := by grind
  simpa [hL, hR] using hlt

/- Binet–Cauchy is the sign lock: opposite cross-product signs cancel in `norm (mul x y)`. -/
theorem binet_cauchy (a b c d : Vec3) :
    dot (cross a b) (cross c d) = dot a c * dot b d - dot a d * dot b c := by
  simp only [dot, cross]
  grind

theorem cross_swap (u v : Vec3) : cross u v = Vec3.neg (cross v u) := by
  simp only [cross, Vec3.neg]
  ext <;> grind

theorem scalar_triple_cycle (u v w : Vec3) :
    dot (cross u v) w = dot u (cross v w) := by
  simp only [dot, cross]
  grind

theorem artin_hensel_step (e : Int) :
    (3 * e ^ 2 - 2 * e ^ 3) ^ 2 - (3 * e ^ 2 - 2 * e ^ 3) =
      (e ^ 2 - e) ^ 2 * (4 * (e ^ 2 - e) - 3) := by
  grind

theorem artin_hensel_sq (m e : Int) (h : m ∣ e ^ 2 - e) :
    m * m ∣ (3 * e ^ 2 - 2 * e ^ 3) ^ 2 - (3 * e ^ 2 - 2 * e ^ 3) := by
  rw [artin_hensel_step]
  obtain ⟨k, hk⟩ := h
  refine ⟨k * k * (4 * (m * k) - 3), ?_⟩
  rw [hk]
  grind

theorem int_sq_sub_even (e : Int) : (2 : Int) ∣ e ^ 2 - e := by
  have hfac : e ^ 2 - e = e * (e - 1) := by grind
  rw [hfac]
  rcases Int.emod_two_eq e with h0 | h1
  · exact Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h0)
  · have h1' : (e - 1) % 2 = 0 := by omega
    exact Int.dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h1')

def hensel (e : Int) : Int := 3 * e ^ 2 - 2 * e ^ 3

private theorem hensel_sq (m e : Int) (h : m ∣ e ^ 2 - e) :
    m * m ∣ hensel e ^ 2 - hensel e := by
  simpa [hensel] using artin_hensel_sq m e h

private theorem int_four : (2 * 2 : Int) = 4 := by decide
private theorem int_sixteen : (4 * 4 : Int) = 16 := by decide
private theorem int_256 : (16 * 16 : Int) = 256 := by decide
private theorem int_65536 : (256 * 256 : Int) = 65536 := by decide
private theorem int_2_32 : (2 : Int) ^ 32 = 65536 * 65536 := by decide

theorem artin_hensel_mod256 (e : Int) :
    (256 : Int) ∣ (hensel (hensel (hensel e))) ^ 2 - hensel (hensel (hensel e)) := by
  have h1 : (4 : Int) ∣ hensel e ^ 2 - hensel e := by
    rw [← int_four]
    exact hensel_sq 2 e (int_sq_sub_even e)
  have h2 : (16 : Int) ∣ (hensel (hensel e)) ^ 2 - hensel (hensel e) := by
    rw [← int_sixteen]
    exact hensel_sq 4 (hensel e) h1
  rw [← int_256]
  exact hensel_sq 16 (hensel (hensel e)) h2

theorem artin_hensel_mod65536 (e : Int) :
    (65536 : Int) ∣
      (hensel (hensel (hensel (hensel e)))) ^ 2 - hensel (hensel (hensel (hensel e))) := by
  have h3 : (256 : Int) ∣ (hensel (hensel (hensel e))) ^ 2 - hensel (hensel (hensel e)) :=
    artin_hensel_mod256 e
  rw [← int_65536]
  exact hensel_sq 256 (hensel (hensel (hensel e))) h3

theorem artin_hensel_mod_2_32 (e : Int) :
    (2 : Int) ^ 32 ∣
      (hensel (hensel (hensel (hensel (hensel e))))) ^ 2 -
        hensel (hensel (hensel (hensel (hensel e)))) := by
  have h4 : (65536 : Int) ∣
      (hensel (hensel (hensel (hensel e)))) ^ 2 - hensel (hensel (hensel (hensel e))) :=
    artin_hensel_mod65536 e
  rw [int_2_32]
  exact hensel_sq 65536 (hensel (hensel (hensel (hensel e)))) h4

def peirceE : ZornOct := ⟨1, 0, Vec3.zero, Vec3.zero⟩
def peirceF : ZornOct := ⟨0, 1, Vec3.zero, Vec3.zero⟩
def v1 : ZornOct := ⟨0, 0, Vec3.zero, ⟨1, 0, 0⟩⟩
def v2 : ZornOct := ⟨0, 0, Vec3.zero, ⟨0, 1, 0⟩⟩
def v3 : ZornOct := ⟨0, 0, Vec3.zero, ⟨0, 0, 1⟩⟩

theorem extract_a (x : ZornOct) :
    mul peirceE (mul x peirceE) = ⟨x.a, 0, Vec3.zero, Vec3.zero⟩ := by
  dsimp only [peirceE]
  zclose

theorem extract_b (x : ZornOct) :
    mul (mul peirceF x) peirceF = ⟨0, x.b, Vec3.zero, Vec3.zero⟩ := by
  dsimp only [peirceF]
  zclose

theorem extract_u1 (x : ZornOct) :
    mul (mul v1 (mul peirceE x)) peirceF = ⟨0, x.u.a, Vec3.zero, Vec3.zero⟩ := by
  dsimp only [peirceE, peirceF, v1]
  zclose

theorem extract_u2 (x : ZornOct) :
    mul (mul v2 (mul peirceE x)) peirceF = ⟨0, x.u.b, Vec3.zero, Vec3.zero⟩ := by
  dsimp only [peirceE, peirceF, v2]
  zclose

theorem extract_u3 (x : ZornOct) :
    mul (mul v3 (mul peirceE x)) peirceF = ⟨0, x.u.c, Vec3.zero, Vec3.zero⟩ := by
  dsimp only [peirceE, peirceF, v3]
  zclose

theorem extract_v1 (x : ZornOct) :
    mul (mul peirceF (mul x e1)) peirceF = ⟨0, x.v.a, Vec3.zero, Vec3.zero⟩ := by
  dsimp only [peirceF, e1]
  zclose

theorem extract_v2 (x : ZornOct) :
    mul (mul peirceF (mul x e2)) peirceF = ⟨0, x.v.b, Vec3.zero, Vec3.zero⟩ := by
  dsimp only [peirceF, e2]
  zclose

theorem extract_v3 (x : ZornOct) :
    mul (mul peirceF (mul x e3)) peirceF = ⟨0, x.v.c, Vec3.zero, Vec3.zero⟩ := by
  dsimp only [peirceF, e3]
  zclose

def oneFromE (x : ZornOct) : ZornOct :=
  add x (mul (mul (mul x e2) (mul x e3)) e1)

def oneFromF (x : ZornOct) : ZornOct :=
  add (mul e1 (mul (mul e2 x) (mul e3 x))) x

private theorem oneFromE_peirce : oneFromE peirceE = one := by
  dsimp only [oneFromE, peirceE, e1, e2, e3]
  zclose

private theorem oneFromF_peirce : oneFromF peirceF = one := by
  dsimp only [oneFromF, peirceF, e1, e2, e3]
  zclose

private theorem modZorn_mul_congr (m : Nat) {a b c d : ZornOct}
    (ha : modZorn m a = modZorn m b) (hc : modZorn m c = modZorn m d) :
    modZorn m (mul a c) = modZorn m (mul b d) := by
  rw [modZorn_mul, ha, hc, ← modZorn_mul]

private theorem modZorn_add_congr (m : Nat) {a b c d : ZornOct}
    (ha : modZorn m a = modZorn m b) (hc : modZorn m c = modZorn m d) :
    modZorn m (add a c) = modZorn m (add b d) := by
  rw [modZorn_add, ha, hc, ← modZorn_add]

private theorem oneFromE_mod (m : Nat) {x y : ZornOct} (h : modZorn m x = modZorn m y) :
    modZorn m (oneFromE x) = modZorn m (oneFromE y) := by
  unfold oneFromE
  refine modZorn_add_congr m h ?_
  refine modZorn_mul_congr m ?_ rfl
  refine modZorn_mul_congr m ?_ ?_
  · exact modZorn_mul_congr m h rfl
  · exact modZorn_mul_congr m h rfl

private theorem oneFromF_mod (m : Nat) {x y : ZornOct} (h : modZorn m x = modZorn m y) :
    modZorn m (oneFromF x) = modZorn m (oneFromF y) := by
  unfold oneFromF
  refine modZorn_add_congr m ?_ h
  refine modZorn_mul_congr m rfl ?_
  refine modZorn_mul_congr m ?_ ?_
  · exact modZorn_mul_congr m rfl h
  · exact modZorn_mul_congr m rfl h

private theorem oneFromE_of_mod (x : ZornOct) (h : modZorn 2 x = modZorn 2 peirceE) :
    modZorn 2 (oneFromE x) = modZorn 2 one := by
  rw [oneFromE_mod 2 h, oneFromE_peirce]

private theorem oneFromF_of_mod (x : ZornOct) (h : modZorn 2 x = modZorn 2 peirceF) :
    modZorn 2 (oneFromF x) = modZorn 2 one := by
  rw [oneFromF_mod 2 h, oneFromF_peirce]

private theorem mod_span_a (t : Int) (h : t % 2 = 1) :
    modZorn 2 (⟨t, 0, Vec3.zero, Vec3.zero⟩ : ZornOct) = modZorn 2 peirceE := by
  have h1 : (1 : Int) % 2 = 1 := by decide
  simp only [modZorn, modVec, modN, peirceE, Vec3.zero, Int.zero_emod]
  change (⟨t % 2, 0, Vec3.zero, Vec3.zero⟩ : ZornOct) = ⟨1 % 2, 0, Vec3.zero, Vec3.zero⟩
  rw [h, h1]

private theorem mod_span_b (t : Int) (h : t % 2 = 1) :
    modZorn 2 (⟨0, t, Vec3.zero, Vec3.zero⟩ : ZornOct) = modZorn 2 peirceF := by
  have h1 : (1 : Int) % 2 = 1 := by decide
  simp only [modZorn, modVec, modN, peirceF, Vec3.zero, Int.zero_emod]
  change (⟨0, t % 2, Vec3.zero, Vec3.zero⟩ : ZornOct) = ⟨0, 1 % 2, Vec3.zero, Vec3.zero⟩
  rw [h, h1]

theorem reach_one_from_a (x : ZornOct) (ha : x.a % 2 = 1) :
    modZorn 2 (oneFromE (mul peirceE (mul x peirceE))) = modZorn 2 one := by
  apply oneFromE_of_mod
  rw [extract_a]
  exact mod_span_a x.a ha

theorem reach_one_from_b (x : ZornOct) (hb : x.b % 2 = 1) :
    modZorn 2 (oneFromF (mul (mul peirceF x) peirceF)) = modZorn 2 one := by
  apply oneFromF_of_mod
  rw [extract_b]
  exact mod_span_b x.b hb

theorem reach_one_from_u1 (x : ZornOct) (hu : x.u.a % 2 = 1) :
    modZorn 2 (oneFromF (mul (mul v1 (mul peirceE x)) peirceF)) = modZorn 2 one := by
  apply oneFromF_of_mod
  rw [extract_u1]
  exact mod_span_b x.u.a hu

theorem reach_one_from_u2 (x : ZornOct) (hu : x.u.b % 2 = 1) :
    modZorn 2 (oneFromF (mul (mul v2 (mul peirceE x)) peirceF)) = modZorn 2 one := by
  apply oneFromF_of_mod
  rw [extract_u2]
  exact mod_span_b x.u.b hu

theorem reach_one_from_u3 (x : ZornOct) (hu : x.u.c % 2 = 1) :
    modZorn 2 (oneFromF (mul (mul v3 (mul peirceE x)) peirceF)) = modZorn 2 one := by
  apply oneFromF_of_mod
  rw [extract_u3]
  exact mod_span_b x.u.c hu

theorem reach_one_from_v1 (x : ZornOct) (hv : x.v.a % 2 = 1) :
    modZorn 2 (oneFromF (mul (mul peirceF (mul x e1)) peirceF)) = modZorn 2 one := by
  apply oneFromF_of_mod
  rw [extract_v1]
  exact mod_span_b x.v.a hv

theorem reach_one_from_v2 (x : ZornOct) (hv : x.v.b % 2 = 1) :
    modZorn 2 (oneFromF (mul (mul peirceF (mul x e2)) peirceF)) = modZorn 2 one := by
  apply oneFromF_of_mod
  rw [extract_v2]
  exact mod_span_b x.v.b hv

theorem reach_one_from_v3 (x : ZornOct) (hv : x.v.c % 2 = 1) :
    modZorn 2 (oneFromF (mul (mul peirceF (mul x e3)) peirceF)) = modZorn 2 one := by
  apply oneFromF_of_mod
  rw [extract_v3]
  exact mod_span_b x.v.c hv

private theorem zorn_f2_zero_of_even (x : ZornOct)
    (ha : x.a % 2 = 0) (hb : x.b % 2 = 0)
    (hua : x.u.a % 2 = 0) (hub : x.u.b % 2 = 0) (huc : x.u.c % 2 = 0)
    (hva : x.v.a % 2 = 0) (hvb : x.v.b % 2 = 0) (hvc : x.v.c % 2 = 0) :
    modZorn 2 x = zero := by
  rcases x with ⟨a, b, ⟨ua, ub, uc⟩, ⟨va, vb, vc⟩⟩
  simp only [modZorn, modVec, modN, zero, Vec3.zero]
  change (⟨a % 2, b % 2, ⟨ua % 2, ub % 2, uc % 2⟩, ⟨va % 2, vb % 2, vc % 2⟩⟩ : ZornOct) =
    ⟨0, 0, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
  rw [ha, hb, hua, hub, huc, hva, hvb, hvc]

theorem zorn_f2_coord (x : ZornOct) (h : modZorn 2 x ≠ zero) :
    x.a % 2 = 1 ∨ x.b % 2 = 1 ∨ x.u.a % 2 = 1 ∨ x.u.b % 2 = 1 ∨
      x.u.c % 2 = 1 ∨ x.v.a % 2 = 1 ∨ x.v.b % 2 = 1 ∨ x.v.c % 2 = 1 := by
  rcases Int.emod_two_eq x.a with ha | ha
  · rcases Int.emod_two_eq x.b with hb | hb
    · rcases Int.emod_two_eq x.u.a with hua | hua
      · rcases Int.emod_two_eq x.u.b with hub | hub
        · rcases Int.emod_two_eq x.u.c with huc | huc
          · rcases Int.emod_two_eq x.v.a with hva | hva
            · rcases Int.emod_two_eq x.v.b with hvb | hvb
              · rcases Int.emod_two_eq x.v.c with hvc | hvc
                · exact False.elim (h (zorn_f2_zero_of_even x ha hb hua hub huc hva hvb hvc))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hvc))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hvb))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hva)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl huc))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hub)))
      · exact Or.inr (Or.inr (Or.inl hua))
    · exact Or.inr (Or.inl hb)
  · exact Or.inl ha

theorem zorn_f2_simple (x : ZornOct) (h : modZorn 2 x ≠ zero) :
    modZorn 2 (oneFromE (mul peirceE (mul x peirceE))) = modZorn 2 one ∨
      modZorn 2 (oneFromF (mul (mul peirceF x) peirceF)) = modZorn 2 one ∨
      modZorn 2 (oneFromF (mul (mul v1 (mul peirceE x)) peirceF)) = modZorn 2 one ∨
      modZorn 2 (oneFromF (mul (mul v2 (mul peirceE x)) peirceF)) = modZorn 2 one ∨
      modZorn 2 (oneFromF (mul (mul v3 (mul peirceE x)) peirceF)) = modZorn 2 one ∨
      modZorn 2 (oneFromF (mul (mul peirceF (mul x e1)) peirceF)) = modZorn 2 one ∨
      modZorn 2 (oneFromF (mul (mul peirceF (mul x e2)) peirceF)) = modZorn 2 one ∨
      modZorn 2 (oneFromF (mul (mul peirceF (mul x e3)) peirceF)) = modZorn 2 one := by
  rcases zorn_f2_coord x h with ha | hb | hua | hub | huc | hva | hvb | hvc
  · exact Or.inl (reach_one_from_a x ha)
  · exact Or.inr (Or.inl (reach_one_from_b x hb))
  · exact Or.inr (Or.inr (Or.inl (reach_one_from_u1 x hua)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (reach_one_from_u2 x hub))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (reach_one_from_u3 x huc)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (reach_one_from_v1 x hva))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (reach_one_from_v2 x hvb)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (reach_one_from_v3 x hvc)))))))

theorem zorn_unit_of_odd_norm (x : ZornOct) (h : norm x % 2 = 1) :
    modZorn 2 (mul x (conj x)) = modZorn 2 one := by
  rw [mul_conj_self]
  have h1 : (1 : Int) % 2 = 1 := by decide
  simp only [smul, one, Vec3.smul, Vec3.zero, modZorn, modVec, modN,
    Int.mul_one, Int.mul_zero, Int.zero_emod]
  change (⟨norm x % 2, norm x % 2, Vec3.zero, Vec3.zero⟩ : ZornOct) =
    ⟨1 % 2, 1 % 2, Vec3.zero, Vec3.zero⟩
  rw [h, h1]
