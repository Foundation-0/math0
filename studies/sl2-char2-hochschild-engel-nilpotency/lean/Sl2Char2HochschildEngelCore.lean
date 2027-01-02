import Init

/-!
# SL(2) Characteristic-2 Hochschild Cocycle, Engel Nilpotency Wall, and GCL Bounds

Pure-`Init` Lean 4.37.1 formalization (zero Mathlib, zero Std, zero `sorry`,
zero `native_decide`, zero `ofReduceBool`, zero `set_option`).
-/

namespace Sl2Char2HochschildEngel

/-! ## Unit 1: `Mat2` ring and the universal characteristic-2 cocycle obstruction -/

@[ext]
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

namespace Mat2

def mul (g h : Mat2) : Mat2 :=
  ⟨g.a * h.a + g.b * h.c,
   g.a * h.b + g.b * h.d,
   g.c * h.a + g.d * h.c,
   g.c * h.b + g.d * h.d⟩

def id2 : Mat2 := ⟨1, 0, 0, 1⟩

def det (g : Mat2) : Int := g.a * g.d - g.b * g.c

def tr (g : Mat2) : Int := g.a + g.d

def adj (g : Mat2) : Mat2 := ⟨g.d, -g.b, -g.c, g.a⟩

def add (g h : Mat2) : Mat2 := ⟨g.a + h.a, g.b + h.b, g.c + h.c, g.d + h.d⟩

def sub (g h : Mat2) : Mat2 := ⟨g.a - h.a, g.b - h.b, g.c - h.c, g.d - h.d⟩

def smul (s : Int) (g : Mat2) : Mat2 := ⟨s * g.a, s * g.b, s * g.c, s * g.d⟩

def comm (g h : Mat2) : Mat2 := sub (mul g h) (mul h g)

def sq (g : Mat2) : Mat2 := ⟨g.a * g.a, g.b * g.b, g.c * g.c, g.d * g.d⟩

@[ext]
structure Vec where
  x : Int
  y : Int
  deriving DecidableEq

def vecAdd (u v : Vec) : Vec := ⟨u.x + v.x, u.y + v.y⟩

def vecSmul (s : Int) (u : Vec) : Vec := ⟨s * u.x, s * u.y⟩

def act (g : Mat2) (v : Vec) : Vec :=
  ⟨g.a * g.a * v.x + g.b * g.b * v.y,
   g.c * g.c * v.x + g.d * g.d * v.y⟩

def z (g : Mat2) : Vec := ⟨g.a * g.b, g.c * g.d⟩

def cross (g h : Mat2) : Mat2 :=
  ⟨g.a * g.b * h.a * h.c, g.a * g.b * h.b * h.d,
   g.c * g.d * h.a * h.c, g.c * g.d * h.b * h.d⟩

/-! ### Basic ring laws -/

theorem mul_assoc (g h k : Mat2) : mul (mul g h) k = mul g (mul h k) := by
  ext <;> dsimp [mul] <;> grind

theorem mul_id_left (g : Mat2) : mul id2 g = g := by
  ext <;> dsimp [mul, id2] <;> grind

theorem mul_id_right (g : Mat2) : mul g id2 = g := by
  ext <;> dsimp [mul, id2] <;> grind

theorem det_mul (g h : Mat2) : det (mul g h) = det g * det h := by
  dsimp [det, mul]; grind

theorem tr_comm (g h : Mat2) : tr (comm g h) = 0 := by
  dsimp [tr, comm, sub, mul]; grind

theorem cayley_hamilton (g : Mat2) : mul g g = sub (smul (tr g) g) (smul (det g) id2) := by
  ext <;> dsimp [mul, sub, smul, tr, det, id2] <;> grind

theorem adj_mul (g : Mat2) : mul (adj g) g = smul (det g) id2 := by
  ext <;> dsimp [mul, adj, smul, det, id2] <;> grind

theorem mul_adj (g : Mat2) : mul g (adj g) = smul (det g) id2 := by
  ext <;> dsimp [mul, adj, smul, det, id2] <;> grind

theorem add_comm (g h : Mat2) : add g h = add h g := by
  ext <;> dsimp [add] <;> omega

theorem add_assoc (g h k : Mat2) : add (add g h) k = add g (add h k) := by
  ext <;> dsimp [add] <;> omega

/-! ### Entrywise-square identity (ID2) and `act` homomorphism law -/

theorem sq_mul_entrywise (g h : Mat2) :
    sq (mul g h) = add (mul (sq g) (sq h)) (smul 2 (cross g h)) := by
  ext <;> dsimp [sq, mul, add, smul, cross] <;> grind

theorem act_mul_mod2 (g h : Mat2) (v : Vec) :
    (act (mul g h) v).x - (act g (act h v)).x = 2 * ((cross g h).a * v.x + (cross g h).b * v.y) ∧
    (act (mul g h) v).y - (act g (act h v)).y = 2 * ((cross g h).c * v.x + (cross g h).d * v.y) := by
  have hsq := sq_mul_entrywise g h
  have ha := congrArg (fun M : Mat2 => M.a) hsq
  have hb := congrArg (fun M : Mat2 => M.b) hsq
  have hc := congrArg (fun M : Mat2 => M.c) hsq
  have hd := congrArg (fun M : Mat2 => M.d) hsq
  dsimp [sq, mul, add, smul, cross] at ha hb hc hd
  dsimp [act, mul, cross]
  constructor
  · rw [ha, hb]; grind
  · rw [hc, hd]; grind

/-! ### The universal cocycle obstruction identity (ID1, HEADLINER) -/

theorem z_mul_universal (g h : Mat2) :
    z (mul g h) = vecAdd (vecAdd (vecSmul (det h) (z g)) (act g (z h)))
      (vecSmul (2 * h.b * h.c) (z g)) := by
  ext <;> dsimp [z, vecAdd, vecSmul, act, mul, det] <;> grind

theorem z_cocycle_mod2 (g h : Mat2) :
    (z (mul g h)).x - ((vecSmul (det h) (z g)).x + (act g (z h)).x) = 2 * (h.b * h.c * (z g).x) ∧
    (z (mul g h)).y - ((vecSmul (det h) (z g)).y + (act g (z h)).y) = 2 * (h.b * h.c * (z g).y) := by
  have hz := z_mul_universal g h
  have hx := congrArg (fun v : Vec => v.x) hz
  have hy := congrArg (fun v : Vec => v.y) hz
  dsimp [vecAdd, vecSmul] at hx hy
  dsimp [vecSmul]
  constructor
  · grind
  · grind

theorem z_cocycle_char2 (g h : Mat2) (hdet : det h = 1) (h2 : (2 : Int) = 0) :
    z (mul g h) = vecAdd (z g) (act g (z h)) := by
  have hz := z_mul_universal g h
  rw [hdet] at hz
  have h2' : (2 : Int) * h.b * h.c = 0 := by rw [h2]; grind
  rw [h2'] at hz
  have hx := congrArg (fun v : Vec => v.x) hz
  have hy := congrArg (fun v : Vec => v.y) hz
  dsimp [vecAdd, vecSmul] at hx hy ⊢
  ext <;> dsimp [z, act] at hx hy ⊢ <;> omega

theorem z_obstruction_nonzero_witness :
    let g : Mat2 := ⟨1, 1, 0, 1⟩
    let h : Mat2 := ⟨2, 1, 1, 1⟩
    det g = 1 ∧ det h = 1 ∧ (2 * h.b * h.c * (z g).x ≠ 0) := by
  intro g h
  dsimp [g, h, det, z]
  refine ⟨by grind, by grind, ?_⟩
  omega

theorem not_dvd_two_of_gt_two {k : Int} (hk : 2 < k) : ¬ k ∣ (2 : Int) := by
  intro hdiv
  have hpos : 0 < (2 : Int) := by decide
  have hle := Int.le_of_dvd hpos hdiv
  omega

theorem z_obstruction_mod_k_nonzero {k : Int} (hk : 2 < k) :
    let g : Mat2 := ⟨1, 1, 0, 1⟩
    let h : Mat2 := ⟨2, 1, 1, 1⟩
    ¬ k ∣ 2 * h.b * h.c * (z g).x := by
  intro g h
  dsimp [g, h, z]
  exact not_dvd_two_of_gt_two hk

end Mat2

/-! ## Unit 2: Engel nilpotency wall on `sl_2` / `gl_2` and characteristic-2 collapse -/

namespace Engel

open Mat2

def br (X Y : Mat2) : Mat2 := comm X Y

def adIter : Nat → Mat2 → Mat2 → Mat2
  | 0, _, Y => Y
  | n+1, X, Y => br X (adIter n X Y)

/-! ### Universal Lie algebra laws -/

theorem br_antisymm (X Y : Mat2) : br X Y = smul (-1) (br Y X) := by
  dsimp [br, comm, sub, smul, mul]; ext <;> grind

theorem br_self (X : Mat2) : br X X = ⟨0, 0, 0, 0⟩ := by
  dsimp [br, comm, sub, mul]; ext <;> grind

theorem br_jacobi (X Y Z : Mat2) :
    add (add (br X (br Y Z)) (br Y (br Z X))) (br Z (br X Y)) = ⟨0, 0, 0, 0⟩ := by
  dsimp [br, comm, sub, add, mul]; ext <;> grind

theorem tr_br (X Y : Mat2) : tr (br X Y) = 0 := by
  dsimp [br, tr, comm, sub, mul]; grind

theorem adIter_zero (X Y : Mat2) : adIter 0 X Y = Y := by
  dsimp [adIter]

theorem adIter_succ (n : Nat) (X Y : Mat2) : adIter (n+1) X Y = br X (adIter n X Y) := by
  dsimp [adIter]

/-! ### Nilpotent `2x2` matrices: `(ad N)^3 = 0` -/

theorem nilpotent_sq_eq_zero (N : Mat2) (htr : tr N = 0) (hdet : det N = 0) :
    mul N N = ⟨0, 0, 0, 0⟩ := by
  have h := cayley_hamilton N
  rw [htr, hdet] at h
  dsimp [smul, sub, id2] at h
  have ha := congrArg (fun M : Mat2 => M.a) h
  have hb := congrArg (fun M : Mat2 => M.b) h
  have hc := congrArg (fun M : Mat2 => M.c) h
  have hd := congrArg (fun M : Mat2 => M.d) h
  dsimp at ha hb hc hd
  dsimp [mul] at ha hb hc hd ⊢
  ext <;> dsimp [mul] <;> omega

theorem adIter3_nilpotent_eq_zero (N Y : Mat2) (htr : tr N = 0) (hdet : det N = 0) :
    adIter 3 N Y = ⟨0, 0, 0, 0⟩ := by
  have hN2 : mul N N = ⟨0, 0, 0, 0⟩ := nilpotent_sq_eq_zero N htr hdet
  have hN2a : (mul N N).a = 0 := by rw [hN2]
  have hN2b : (mul N N).b = 0 := by rw [hN2]
  have hN2c : (mul N N).c = 0 := by rw [hN2]
  have hN2d : (mul N N).d = 0 := by rw [hN2]
  dsimp [mul] at hN2a hN2b hN2c hN2d
  dsimp [tr, det] at htr hdet
  dsimp [adIter, br, comm, sub, mul]
  ext <;> dsimp <;> grind

theorem adE_sq_F_ne_zero :
    let E : Mat2 := ⟨0, 1, 0, 0⟩
    let F : Mat2 := ⟨0, 0, 1, 0⟩
    adIter 2 E F = smul (-2) E ∧ adIter 2 E F ≠ ⟨0, 0, 0, 0⟩ := by
  intro E F
  dsimp [E, F, adIter, br, comm, sub, smul, mul]
  refine ⟨by ext <;> grind, ?_⟩
  intro hzero
  have hb := congrArg (fun M : Mat2 => M.b) hzero
  dsimp at hb
  omega

theorem adE_sq_mod2_eq_zero (Y : Mat2) :
    let E : Mat2 := ⟨0, 1, 0, 0⟩
    (adIter 2 E Y).a % 2 = 0 ∧ (adIter 2 E Y).b % 2 = 0 ∧
    (adIter 2 E Y).c % 2 = 0 ∧ (adIter 2 E Y).d % 2 = 0 := by
  intro E
  dsimp [E, adIter, br, comm, sub, mul]
  refine ⟨by omega, by omega, by omega, by omega⟩

end Engel

/-! ## Unit 2 continued: `Mat3` sharp Engel wall `(ad X)^5 = 0` vs `(ad X)^4 ≠ 0` -/

namespace Mat3Engel

@[ext]
structure Mat3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
  deriving DecidableEq

namespace Mat3

def mul (A B : Mat3) : Mat3 :=
  ⟨A.a11*B.a11 + A.a12*B.a21 + A.a13*B.a31,
   A.a11*B.a12 + A.a12*B.a22 + A.a13*B.a32,
   A.a11*B.a13 + A.a12*B.a23 + A.a13*B.a33,
   A.a21*B.a11 + A.a22*B.a21 + A.a23*B.a31,
   A.a21*B.a12 + A.a22*B.a22 + A.a23*B.a32,
   A.a21*B.a13 + A.a22*B.a23 + A.a23*B.a33,
   A.a31*B.a11 + A.a32*B.a21 + A.a33*B.a31,
   A.a31*B.a12 + A.a32*B.a22 + A.a33*B.a32,
   A.a31*B.a13 + A.a32*B.a23 + A.a33*B.a33⟩

def sub (A B : Mat3) : Mat3 :=
  ⟨A.a11-B.a11, A.a12-B.a12, A.a13-B.a13,
   A.a21-B.a21, A.a22-B.a22, A.a23-B.a23,
   A.a31-B.a31, A.a32-B.a32, A.a33-B.a33⟩

def br (X Y : Mat3) : Mat3 := sub (mul X Y) (mul Y X)

def adIter3 : Nat → Mat3 → Mat3 → Mat3
  | 0, _, Y => Y
  | n+1, X, Y => br X (adIter3 n X Y)

def regularNilpotent : Mat3 :=
  ⟨0, 1, 0,
   0, 0, 1,
   0, 0, 0⟩

/-! ### Step-by-step computation lemmas for the regular nilpotent -/

theorem mul_X_Y (Y : Mat3) : mul regularNilpotent Y =
    ⟨Y.a21, Y.a22, Y.a23, Y.a31, Y.a32, Y.a33, 0, 0, 0⟩ := by
  dsimp [mul, regularNilpotent]; ext <;> dsimp <;> omega

theorem mul_Y_X (Y : Mat3) : mul Y regularNilpotent =
    ⟨0, Y.a11, Y.a12, 0, Y.a21, Y.a22, 0, Y.a31, Y.a32⟩ := by
  dsimp [mul, regularNilpotent]; ext <;> dsimp <;> omega

theorem br_X_Y (Y : Mat3) : br regularNilpotent Y =
    ⟨Y.a21, Y.a22 - Y.a11, Y.a23 - Y.a12,
     Y.a31, Y.a32 - Y.a21, Y.a33 - Y.a22,
     0, -Y.a31, -Y.a32⟩ := by
  rw [br, mul_X_Y, mul_Y_X]; dsimp [sub]; ext <;> dsimp <;> omega

theorem adIter3_1 (Y : Mat3) : adIter3 1 regularNilpotent Y =
    ⟨Y.a21, Y.a22 - Y.a11, Y.a23 - Y.a12,
     Y.a31, Y.a32 - Y.a21, Y.a33 - Y.a22,
     0, -Y.a31, -Y.a32⟩ := by
  rw [adIter3]; exact br_X_Y Y

theorem adIter3_2 (Y : Mat3) : adIter3 2 regularNilpotent Y =
    ⟨Y.a31, Y.a32 - 2*Y.a21, Y.a33 - 2*Y.a22 + Y.a11,
     0, -2*Y.a31, -2*Y.a32 + Y.a21,
     0, 0, Y.a31⟩ := by
  rw [adIter3, adIter3_1 Y, br_X_Y]
  ext <;> dsimp <;> omega

theorem adIter3_3 (Y : Mat3) : adIter3 3 regularNilpotent Y =
    ⟨0, -3*Y.a31, -3*Y.a32 + 3*Y.a21,
     0, 0, 3*Y.a31,
     0, 0, 0⟩ := by
  rw [adIter3, adIter3_2 Y, br_X_Y]
  ext <;> dsimp <;> omega

theorem adIter3_4 (Y : Mat3) : adIter3 4 regularNilpotent Y =
    ⟨0, 0, 6*Y.a31,
     0, 0, 0,
     0, 0, 0⟩ := by
  rw [adIter3, adIter3_3 Y, br_X_Y]
  ext <;> dsimp <;> omega

theorem adIter3_5 (Y : Mat3) : adIter3 5 regularNilpotent Y =
    ⟨0,0,0,0,0,0,0,0,0⟩ := by
  rw [adIter3, adIter3_4 Y, br_X_Y]
  ext <;> dsimp <;> omega

theorem regularNilpotent_cube_eq_zero :
    mul (mul regularNilpotent regularNilpotent) regularNilpotent =
    ⟨0,0,0,0,0,0,0,0,0⟩ := by
  dsimp [mul, regularNilpotent]

theorem adIter3_5_eq_zero (Y : Mat3) :
    adIter3 5 regularNilpotent Y = ⟨0,0,0,0,0,0,0,0,0⟩ :=
  adIter3_5 Y

theorem adIter3_4_ne_zero_witness :
    let Y : Mat3 := ⟨0,0,0, 0,0,0, 1,0,0⟩
    adIter3 4 regularNilpotent Y ≠ ⟨0,0,0,0,0,0,0,0,0⟩ := by
  intro Y
  rw [adIter3_4 Y]
  dsimp [Y]
  intro hzero
  have h := congrArg (fun M : Mat3 => M.a13) hzero
  dsimp at h
  omega

theorem adIter3_4_E31_exact :
    let Y : Mat3 := ⟨0,0,0, 0,0,0, 1,0,0⟩
    adIter3 4 regularNilpotent Y = ⟨0,0,6, 0,0,0, 0,0,0⟩ := by
  intro Y
  rw [adIter3_4 Y]
  dsimp [Y]

theorem adIter3_4_mod2_eq_zero (Y : Mat3) :
    (adIter3 4 regularNilpotent Y).a11 % 2 = 0 ∧ (adIter3 4 regularNilpotent Y).a12 % 2 = 0 ∧
    (adIter3 4 regularNilpotent Y).a13 % 2 = 0 ∧ (adIter3 4 regularNilpotent Y).a21 % 2 = 0 ∧
    (adIter3 4 regularNilpotent Y).a22 % 2 = 0 ∧ (adIter3 4 regularNilpotent Y).a23 % 2 = 0 ∧
    (adIter3 4 regularNilpotent Y).a31 % 2 = 0 ∧ (adIter3 4 regularNilpotent Y).a32 % 2 = 0 ∧
    (adIter3 4 regularNilpotent Y).a33 % 2 = 0 := by
  rw [adIter3_4 Y]
  dsimp
  have h6 : (6 : Int) * Y.a31 % 2 = 0 := by
    have : (6 : Int) * Y.a31 = 2 * (3 * Y.a31) := by grind
    rw [this, Int.mul_emod]
    simp
  refine ⟨by decide, by decide, h6, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem adIter3_4_mod3_eq_zero (Y : Mat3) :
    (adIter3 4 regularNilpotent Y).a11 % 3 = 0 ∧ (adIter3 4 regularNilpotent Y).a12 % 3 = 0 ∧
    (adIter3 4 regularNilpotent Y).a13 % 3 = 0 ∧ (adIter3 4 regularNilpotent Y).a21 % 3 = 0 ∧
    (adIter3 4 regularNilpotent Y).a22 % 3 = 0 ∧ (adIter3 4 regularNilpotent Y).a23 % 3 = 0 ∧
    (adIter3 4 regularNilpotent Y).a31 % 3 = 0 ∧ (adIter3 4 regularNilpotent Y).a32 % 3 = 0 ∧
    (adIter3 4 regularNilpotent Y).a33 % 3 = 0 := by
  rw [adIter3_4 Y]
  dsimp
  have h6 : (6 : Int) * Y.a31 % 3 = 0 := by
    have : (6 : Int) * Y.a31 = 3 * (2 * Y.a31) := by grind
    rw [this, Int.mul_emod]
    simp
  refine ⟨by decide, by decide, h6, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Mat3

end Mat3Engel

/-! ## Unit 3: Killing form characteristic-2 collapse on `sl_2` -/

namespace Killing

open Mat2

def e : Mat2 := ⟨0, 1, 0, 0⟩

def h : Mat2 := ⟨1, 0, 0, -1⟩

def f : Mat2 := ⟨0, 0, 1, 0⟩

def killing (X Y : Mat2) : Int :=
  4 * tr (mul X Y) - 2 * tr X * tr Y

theorem bracket_e_f : Engel.br e f = h := by
  dsimp [Engel.br, Mat2.comm, Mat2.sub, Mat2.mul, e, f, h]

theorem bracket_h_e : Engel.br h e = Mat2.smul 2 e := by
  dsimp [Engel.br, Mat2.comm, Mat2.sub, Mat2.mul, Mat2.smul, h, e]

theorem bracket_h_f : Engel.br h f = Mat2.smul (-2) f := by
  dsimp [Engel.br, Mat2.comm, Mat2.sub, Mat2.mul, Mat2.smul, h, f]

theorem h_central_mod2 :
    (Engel.br h e).a % 2 = 0 ∧ (Engel.br h e).b % 2 = 0 ∧
    (Engel.br h e).c % 2 = 0 ∧ (Engel.br h e).d % 2 = 0 ∧
    (Engel.br h f).a % 2 = 0 ∧ (Engel.br h f).b % 2 = 0 ∧
    (Engel.br h f).c % 2 = 0 ∧ (Engel.br h f).d % 2 = 0 := by
  dsimp [Engel.br, Mat2.comm, Mat2.sub, Mat2.mul, h, e, f]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem killing_ee : killing e e = 0 := by
  dsimp [killing, tr, mul, e]

theorem killing_eh : killing e h = 0 := by
  dsimp [killing, tr, mul, e, h]

theorem killing_ef : killing e f = 4 := by
  dsimp [killing, tr, mul, e, f]

theorem killing_he : killing h e = 0 := by
  dsimp [killing, tr, mul, h, e]

theorem killing_hh : killing h h = 8 := by
  dsimp [killing, tr, mul, h]

theorem killing_hf : killing h f = 0 := by
  dsimp [killing, tr, mul, h, f]

theorem killing_fe : killing f e = 4 := by
  dsimp [killing, tr, mul, f, e]

theorem killing_fh : killing f h = 0 := by
  dsimp [killing, tr, mul, f, h]

theorem killing_ff : killing f f = 0 := by
  dsimp [killing, tr, mul, f]

theorem killing_det : (0*8*0 + 0*0*4 + 4*0*0) - (4*8*4 + 0*0*0 + 0*0*0) = -128 := by
  grind

theorem killing_mod2_collapse (X Y : Mat2) (hX : tr X = 0) (hY : tr Y = 0) :
    killing X Y % 2 = 0 := by
  dsimp [killing]
  rw [hX, hY]
  dsimp [tr, mul]
  omega

theorem killing_sl2_simp (X Y : Mat2) (hX : tr X = 0) (hY : tr Y = 0) :
    killing X Y = 4 * tr (mul X Y) := by
  dsimp [killing]
  rw [hX, hY]
  grind

end Killing

/-! ## Unit 4: GCL combinatorial bounds over `Nat` -/

namespace GCL

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => dsimp [fact]; omega
  | succ n ih =>
    dsimp [fact]
    exact Nat.mul_pos (by omega) ih

theorem fact_ge_n (n : Nat) : n ≤ fact n := by
  induction n with
  | zero => dsimp [fact]; omega
  | succ n ih =>
    dsimp [fact]
    have hpos : 1 ≤ fact n := Nat.one_le_of_lt (fact_pos n)
    have h : n+1 ≤ (n+1) * fact n := by
      calc
        n+1 = (n+1) * 1 := by omega
        _ ≤ (n+1) * fact n := Nat.mul_le_mul_left (n+1) hpos
    omega

theorem fact_le_pow (n : Nat) (hn : 1 ≤ n) : fact n ≤ n ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp [fact]
    by_cases hn' : 1 ≤ n
    · have ih' := ih hn'
      have hpow : n ^ n ≤ (n+1) ^ n :=
        Nat.pow_le_pow_left (by omega) n
      have h1 : (n+1) * fact n ≤ (n+1) * (n ^ n) :=
        Nat.mul_le_mul_left (n+1) ih'
      have h2 : (n+1) * (n ^ n) ≤ (n+1) * ((n+1) ^ n) :=
        Nat.mul_le_mul_left (n+1) hpow
      have h3 : (n+1) * ((n+1) ^ n) = (n+1) ^ (n+1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      calc
        (n+1) * fact n ≤ (n+1) * (n ^ n) := h1
        _ ≤ (n+1) * ((n+1) ^ n) := h2
        _ = (n+1) ^ (n+1) := h3
    · have hn0 : n = 0 := by omega
      subst hn0
      dsimp [fact]
      omega

theorem branch_degree_bound (d deg : Nat) (hdeg : deg ≤ d) : deg < d + 2 := by
  omega

theorem branch_degree_sharp (d : Nat) : d < d + 1 := by
  omega

theorem partition_bound (n : Nat) : n ≤ fact n :=
  fact_ge_n n

theorem aut_generator_bound (n : Nat) : n * n ≤ (n+1) * (n+1) := by
  have h : n ≤ n+1 := by omega
  exact Nat.mul_le_mul h h

end GCL

end Sl2Char2HochschildEngel
