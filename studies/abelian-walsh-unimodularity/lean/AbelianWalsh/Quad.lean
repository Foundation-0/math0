/-
The determinant -2 obstruction (linear core of the no-quad lemma), over a commutative ring without
zero divisors in which 2 is not 0, acting on any module.
-/

namespace AbelianWalsh

/-- The laws of a commutative ring. -/
class CRing (R : Type) extends Add R, Mul R, Neg R, Zero R, One R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg : ∀ a : R, a + -a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

/-- A module over a commutative ring. -/
class CMod (R : Type) [CRing R] (E : Type) extends Add E, Zero E, Neg E where
  smul : R → E → E
  add_assoc : ∀ x y z : E, x + y + z = x + (y + z)
  add_comm : ∀ x y : E, x + y = y + x
  zero_add : ∀ x : E, 0 + x = x
  add_neg : ∀ x : E, x + -x = 0
  smul_add : ∀ (a : R) (x y : E), smul a (x + y) = smul a x + smul a y
  add_smul : ∀ (a b : R) (x : E), smul (a + b) x = smul a x + smul b x
  mul_smul : ∀ (a b : R) (x : E), smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x : E, smul 1 x = x

/-- No zero divisors, and `2 ≠ 0`. Every field of characteristic not two qualifies. -/
structure OddDomain (R : Type) [CRing R] : Prop where
  two_ne_zero : (1 : R) + 1 ≠ 0
  no_zero_div : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0

section ring
variable {R : Type} [CRing R]

theorem CRing.add_zero (a : R) : a + 0 = a := by rw [CRing.add_comm, CRing.zero_add]

theorem CRing.add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have k := congrArg (-a + ·) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.add_comm (-a), CRing.add_neg, CRing.zero_add,
    CRing.zero_add] at k
  exact k

theorem CRing.mul_zero (a : R) : a * 0 = 0 := by
  refine CRing.add_left_cancel (a := a * 0) ?_
  rw [← CRing.left_distrib, CRing.add_zero, CRing.add_zero]

theorem CRing.zero_mul (a : R) : 0 * a = 0 := by rw [CRing.mul_comm, CRing.mul_zero]

theorem CRing.mul_neg (a b : R) : a * -b = -(a * b) := by
  refine CRing.add_left_cancel (a := a * b) ?_
  rw [← CRing.left_distrib, CRing.add_neg, CRing.mul_zero, CRing.add_neg]

/-- Cancel a nonzero factor on the left. -/
theorem OddDomain.of_mul {a b : R} (d : OddDomain R) (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  (d.no_zero_div a b h).resolve_left ha

/-- Three sums of pairs vanish only if all three terms do. -/
theorem OddDomain.pairs (d : OddDomain R) (x y z : R) (h1 : x + y = 0) (h2 : x + z = 0)
    (h3 : y + z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have swap : ∀ a b c e : R, (a + b) + (c + e) = (a + c) + (b + e) := fun a b c e => by
    rw [CRing.add_assoc, CRing.add_assoc, ← CRing.add_assoc b c e, CRing.add_comm b c,
      CRing.add_assoc c b e]
  have xx : x + x = 0 := by
    have k : (x + y) + (x + z) = 0 := by rw [h1, h2, CRing.zero_add]
    rw [swap, h3, CRing.add_zero] at k
    exact k
  have x0 : x = 0 := by
    refine d.of_mul d.two_ne_zero ?_
    rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm, CRing.one_mul]
    exact xx
  rw [x0, CRing.zero_add] at h1 h2
  exact ⟨x0, h1, h2⟩

/-- The determinant of a three by three matrix, expanded along its first row. -/
def det3 (a b c d e f g h i : R) : R :=
  a * (e * i + -(f * h)) + -(b * (d * i + -(f * g))) + c * (d * h + -(e * g))

theorem CRing.neg_zero : -(0 : R) = 0 := by
  have h := CRing.add_neg (0 : R)
  rw [CRing.zero_add] at h; exact h

theorem CRing.neg_add (x y : R) : -x + -y = -(x + y) := by
  refine CRing.add_left_cancel (a := x + y) ?_
  rw [CRing.add_neg, CRing.add_assoc, ← CRing.add_assoc y, CRing.add_comm y, CRing.add_assoc (-x),
    CRing.add_neg, CRing.add_zero, CRing.add_neg]

/-- **The determinant of the diagonal points.** In the basis `v1, v2, v3`, with
`v4 = a v1 + b v2 + c v3`, the diagonal points of the quadrangle are `(a, b, 0)`, `(a, 0, c)` and
`(0, b, c)`. Their determinant is `-2abc`. -/
theorem quad_det (a b c : R) : det3 a b 0 a 0 c 0 b c = -((1 + 1) * (a * (b * c))) := by
  unfold det3
  rw [CRing.zero_mul c, CRing.zero_add, CRing.mul_zero c, CRing.neg_zero, CRing.add_zero,
    CRing.zero_mul (a * b + _), CRing.add_zero, CRing.mul_neg, CRing.neg_add, CRing.mul_comm c b,
    ← CRing.mul_assoc b a c, CRing.mul_comm b a, CRing.mul_assoc a b c, CRing.mul_comm (1 + 1),
    CRing.left_distrib, CRing.mul_comm _ 1, CRing.one_mul]

end ring

section module
variable {R E : Type} [CRing R] [CMod R E]

/-- Scalar multiplication. -/
def sm (a : R) (x : E) : E := CMod.smul a x

theorem CMod.add_zero' (x : E) : x + 0 = x := by
  rw [CMod.add_comm (R := R), CMod.zero_add (R := R)]

theorem CMod.add_left_cancel (R : Type) [CRing R] {E : Type} [CMod R E] {x y z : E}
    (h : x + y = x + z) : y = z := by
  have k := congrArg (-x + ·) h
  rw [← CMod.add_assoc (R := R), ← CMod.add_assoc (R := R), CMod.add_comm (R := R) (-x),
    CMod.add_neg (R := R), CMod.zero_add (R := R), CMod.zero_add (R := R)] at k
  exact k

theorem sm_zero_left (x : E) : sm (0 : R) x = 0 := by
  refine CMod.add_left_cancel R (x := sm (0 : R) x) ?_
  rw [CMod.add_zero' (R := R)]
  unfold sm
  rw [← CMod.add_smul, CRing.zero_add]

theorem sm_zero_right (a : R) : sm a (0 : E) = 0 := by
  refine CMod.add_left_cancel R (x := sm a (0 : E)) ?_
  rw [CMod.add_zero' (R := R)]
  unfold sm
  rw [← CMod.smul_add, CMod.zero_add (R := R)]

theorem sm_add (a : R) (x y : E) : sm a (x + y) = sm a x + sm a y := CMod.smul_add a x y
theorem add_sm (a b : R) (x : E) : sm (a + b) x = sm a x + sm b x := CMod.add_smul a b x
theorem mul_sm (a b : R) (x : E) : sm (a * b) x = sm a (sm b x) := CMod.mul_smul a b x

theorem swap4 (R : Type) [CRing R] {E : Type} [CMod R E] (a b c e : E) :
    (a + b) + (c + e) = (a + c) + (b + e) := by
  rw [CMod.add_assoc (R := R), CMod.add_assoc (R := R), ← CMod.add_assoc (R := R) b c e,
    CMod.add_comm (R := R) b c, CMod.add_assoc (R := R) c b e]

/-- A combination of three vectors. -/
def comb (x y z : R) (v1 v2 v3 : E) : E := sm x v1 + sm y v2 + sm z v3

theorem comb_add (x y z x' y' z' : R) (v1 v2 v3 : E) :
    comb x y z v1 v2 v3 + comb x' y' z' v1 v2 v3 = comb (x + x') (y + y') (z + z') v1 v2 v3 := by
  unfold comb
  rw [swap4 R, swap4 R (sm x v1), add_sm, add_sm, add_sm]

theorem sm_comb (a x y z : R) (v1 v2 v3 : E) :
    sm a (comb x y z v1 v2 v3) = comb (a * x) (a * y) (a * z) v1 v2 v3 := by
  unfold comb
  rw [sm_add, sm_add, mul_sm, mul_sm, mul_sm]

/-- Linear independence of three vectors. -/
def Indep3 (R : Type) [CRing R] {E : Type} [CMod R E] (v1 v2 v3 : E) : Prop :=
  ∀ x y z : R, comb x y z v1 v2 v3 = 0 → x = 0 ∧ y = 0 ∧ z = 0

theorem Indep3.unique {v1 v2 v3 : E} (li : Indep3 R v1 v2 v3) {x y z x' y' z' : R}
    (h : comb x y z v1 v2 v3 = comb x' y' z' v1 v2 v3) : x = x' ∧ y = y' ∧ z = z' := by
  have cancel : ∀ a b : R, a + -b = 0 → a = b := fun a b k => by
    have k' := congrArg (· + b) k
    rw [CRing.add_assoc, CRing.add_comm (-b), CRing.add_neg, CRing.add_zero, CRing.zero_add] at k'
    exact k'
  have k := congrArg (· + comb (-x') (-y') (-z') v1 v2 v3) h
  rw [comb_add, comb_add, CRing.add_neg, CRing.add_neg, CRing.add_neg] at k
  have z0 : comb (0 : R) 0 0 v1 v2 v3 = 0 := by
    unfold comb
    rw [sm_zero_left, sm_zero_left, sm_zero_left, CMod.zero_add (R := R), CMod.zero_add (R := R)]
  rw [z0] at k
  obtain ⟨a, b, c⟩ := li _ _ _ k
  exact ⟨cancel _ _ a, cancel _ _ b, cancel _ _ c⟩

/-- `p`, `q`, `r` satisfy a nontrivial linear relation, that is, they lie in a plane. -/
def Coplanar (R : Type) [CRing R] {E : Type} [CMod R E] (p q r : E) : Prop :=
  ∃ l m n : R, ¬(l = 0 ∧ m = 0 ∧ n = 0) ∧ sm l p + sm m q + sm n r = 0

/-- Nonzero multiples of `a v1 + b v2`, `a v1 + c v3`, `b v2 + c v3` (the three vectors of determinant
-2) are never coplanar. -/
theorem not_coplanar_triple (d : OddDomain R) {v1 v2 v3 : E} (li : Indep3 R v1 v2 v3) (a b c : R)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (w1 w2 w3 : R) (h1 : w1 ≠ 0) (h2 : w2 ≠ 0)
    (h3 : w3 ≠ 0) :
    ¬ Coplanar R (sm w1 (comb a b 0 v1 v2 v3)) (sm w2 (comb a 0 c v1 v2 v3))
      (sm w3 (comb 0 b c v1 v2 v3)) := by
  rintro ⟨l, m, n, nz, h⟩
  rw [sm_comb, sm_comb, sm_comb, sm_comb, sm_comb, sm_comb, comb_add, comb_add] at h
  obtain ⟨e1, e2, e3⟩ := li _ _ _ h
  simp only [CRing.mul_zero, CRing.add_zero, CRing.zero_add] at e1 e2 e3
  have factor : ∀ s l w m w' : R, l * (w * s) + m * (w' * s) = s * (l * w + m * w') := by
    intro s l w m w'
    rw [CRing.left_distrib, CRing.mul_comm s, CRing.mul_comm s, CRing.mul_assoc, CRing.mul_assoc]
  rw [factor] at e1 e2 e3
  obtain ⟨x0, y0, z0⟩ := d.pairs (l * w1) (m * w2) (n * w3)
    (d.of_mul ha e1) (d.of_mul hb e2) (d.of_mul hc e3)
  have kill : ∀ s w : R, w ≠ 0 → s * w = 0 → s = 0 := fun s w hw k =>
    d.of_mul hw (by rw [CRing.mul_comm]; exact k)
  exact nz ⟨kill _ _ h1 x0, kill _ _ h2 y0, kill _ _ h3 z0⟩

/-- **Quad obstruction.** Let `v1, v2, v3` be independent and `v4 = a v1 + b v2 + c v3` with `a, b, c`
nonzero. Then nonzero vectors `p, q, r` in `<v1,v2> ∩ <v3,v4>`, `<v1,v3> ∩ <v2,v4>` and
`<v2,v3> ∩ <v1,v4>` do not lie in a plane. -/
theorem quad_obstruction (d : OddDomain R) (v1 v2 v3 v4 : E) (li : Indep3 R v1 v2 v3) (a b c : R)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h4 : v4 = comb a b c v1 v2 v3)
    (p q r : E) (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0) (plane : Coplanar R p q r)
    (p1 : ∃ s t : R, p = sm s v1 + sm t v2) (p2 : ∃ s t : R, p = sm s v3 + sm t v4)
    (q1 : ∃ s t : R, q = sm s v1 + sm t v3) (q2 : ∃ s t : R, q = sm s v2 + sm t v4)
    (r1 : ∃ s t : R, r = sm s v2 + sm t v3) (r2 : ∃ s t : R, r = sm s v1 + sm t v4) : False := by
  have az : ∀ x : E, x + 0 = x := CMod.add_zero' (R := R)
  have za : ∀ x : E, 0 + x = x := CMod.zero_add (R := R)
  have c12 : ∀ s t : R, sm s v1 + sm t v2 = comb s t 0 v1 v2 v3 := fun s t => by
    unfold comb; rw [sm_zero_left, az]
  have c13 : ∀ s t : R, sm s v1 + sm t v3 = comb s 0 t v1 v2 v3 := fun s t => by
    unfold comb; rw [sm_zero_left, az]
  have c23 : ∀ s t : R, sm s v2 + sm t v3 = comb 0 s t v1 v2 v3 := fun s t => by
    unfold comb; rw [sm_zero_left, za]
  have c3 : ∀ s : R, sm s v3 = comb 0 0 s v1 v2 v3 := fun s => by
    unfold comb; rw [sm_zero_left, sm_zero_left, za, za]
  have c2 : ∀ s : R, sm s v2 = comb 0 s 0 v1 v2 v3 := fun s => by
    unfold comb; rw [sm_zero_left, sm_zero_left, za, az]
  have c1 : ∀ s : R, sm s v1 = comb s 0 0 v1 v2 v3 := fun s => by
    unfold comb; rw [sm_zero_left, sm_zero_left, az, az]
  have zz : comb (0 : R) 0 0 v1 v2 v3 = 0 := by
    unfold comb; rw [sm_zero_left, sm_zero_left, sm_zero_left, za, za]
  -- p is a nonzero multiple of a v1 + b v2
  have P : ∃ w : R, w ≠ 0 ∧ p = sm w (comb a b 0 v1 v2 v3) := by
    obtain ⟨s, t, hs⟩ := p1
    obtain ⟨z, w, hw⟩ := p2
    have k := hs.symm.trans hw
    rw [c12, c3, h4, sm_comb, comb_add] at k
    obtain ⟨e1, e2, _⟩ := li.unique k
    rw [CRing.zero_add] at e1 e2
    refine ⟨w, fun w0 => p0 ?_, ?_⟩
    · rw [hs, c12, e1, e2, w0, CRing.zero_mul, CRing.zero_mul, zz]
    · rw [hs, c12, e1, e2, sm_comb, CRing.mul_zero]
  have Q : ∃ w : R, w ≠ 0 ∧ q = sm w (comb a 0 c v1 v2 v3) := by
    obtain ⟨s, t, hs⟩ := q1
    obtain ⟨z, w, hw⟩ := q2
    have k := hs.symm.trans hw
    rw [c13, c2, h4, sm_comb, comb_add] at k
    obtain ⟨e1, _, e3⟩ := li.unique k
    rw [CRing.zero_add] at e1 e3
    refine ⟨w, fun w0 => q0 ?_, ?_⟩
    · rw [hs, c13, e1, e3, w0, CRing.zero_mul, CRing.zero_mul, zz]
    · rw [hs, c13, e1, e3, sm_comb, CRing.mul_zero]
  have S : ∃ w : R, w ≠ 0 ∧ r = sm w (comb 0 b c v1 v2 v3) := by
    obtain ⟨s, t, hs⟩ := r1
    obtain ⟨z, w, hw⟩ := r2
    have k := hs.symm.trans hw
    rw [c23, c1, h4, sm_comb, comb_add] at k
    obtain ⟨_, e2, e3⟩ := li.unique k
    rw [CRing.zero_add] at e2 e3
    refine ⟨w, fun w0 => r0 ?_, ?_⟩
    · rw [hs, c23, e2, e3, w0, CRing.zero_mul, CRing.zero_mul, zz]
    · rw [hs, c23, e2, e3, sm_comb, CRing.mul_zero]
  obtain ⟨w1, h1, e1⟩ := P
  obtain ⟨w2, h2, e2⟩ := Q
  obtain ⟨w3, h3, e3⟩ := S
  rw [e1, e2, e3] at plane
  exact not_coplanar_triple d li a b c ha hb hc w1 w2 w3 h1 h2 h3 plane

/-- Three vectors in the span of two are coplanar. -/
theorem coplanar_of_span [DecidableEq R] (d : OddDomain R) (u w p q r : E)
    (hp : ∃ s t : R, p = sm s u + sm t w) (hq : ∃ s t : R, q = sm s u + sm t w)
    (hr : ∃ s t : R, r = sm s u + sm t w) : Coplanar R p q r := by
  obtain ⟨a1, b1, ep⟩ := hp
  obtain ⟨a2, b2, eq⟩ := hq
  obtain ⟨a3, b3, er⟩ := hr
  have two : ∀ x y x' y' : R, sm x u + sm y w + (sm x' u + sm y' w) = sm (x + x') u + sm (y + y') w :=
    fun x y x' y' => by rw [swap4 R, add_sm, add_sm]
  have one : ∀ l x y : R, sm l (sm x u + sm y w) = sm (l * x) u + sm (l * y) w :=
    fun l x y => by rw [sm_add, mul_sm, mul_sm]
  have rel : ∀ l m n : R, l * a1 + m * a2 + n * a3 = 0 → l * b1 + m * b2 + n * b3 = 0 →
      sm l p + sm m q + sm n r = 0 := by
    intro l m n h1 h2
    rw [ep, eq, er, one, one, one, two, two, h1, h2, sm_zero_left, sm_zero_left,
      CMod.zero_add (R := R)]
  have one0 : (1 : R) ≠ 0 := fun h => d.two_ne_zero (by rw [h, CRing.zero_add])
  -- the cofactor identity
  have tele : ∀ x y z : R, (x + -y) + (y + -z) + (z + -x) = 0 := by
    intro x y z
    have step : ∀ s t v : R, (s + -t) + (t + -v) = s + -v := fun s t v => by
      rw [CRing.add_assoc, ← CRing.add_assoc (-t), CRing.add_comm (-t), CRing.add_neg,
        CRing.zero_add]
    rw [step, step, CRing.add_neg]
  have cof : ∀ x1 x2 x3 y1 y2 y3 : R,
      (x2 * y3 + -(x3 * y2)) * x1 + (x3 * y1 + -(x1 * y3)) * x2 + (x1 * y2 + -(x2 * y1)) * x3 = 0 := by
    intro x1 x2 x3 y1 y2 y3
    have ex : ∀ s t v : R, (s + -t) * v = v * s + -(v * t) := fun s t v => by
      rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_neg]
    have perm : ∀ s t v : R, s * (t * v) = t * (s * v) := fun s t v => by
      rw [← CRing.mul_assoc, CRing.mul_comm s, CRing.mul_assoc]
    rw [ex, ex, ex, perm x2 x3 y1, perm x3 x1 y2, perm x1 x2 y3]
    have t := tele (x2 * (x1 * y3)) (x1 * (x3 * y2)) (x3 * (x2 * y1))
    rw [CRing.add_assoc (x2 * (x1 * y3) + -(x1 * (x3 * y2))),
      CRing.add_comm (x3 * (x2 * y1) + -(x2 * (x1 * y3)))]
    rw [← CRing.add_assoc (x2 * (x1 * y3) + -(x1 * (x3 * y2)))]
    exact t
  by_cases cz : a2 * b3 + -(a3 * b2) = 0 ∧ a3 * b1 + -(a1 * b3) = 0 ∧ a1 * b2 + -(a2 * b1) = 0
  · have pair : ∀ x y : R, y * x + -x * y = 0 := fun x y => by
      rw [CRing.mul_comm (-x), CRing.mul_neg, CRing.add_neg]
    have nn : ∀ x y : R, x = 0 → -y = 0 → y = 0 := fun x y _ h => by
      have := CRing.add_neg y
      rw [h, CRing.add_zero] at this; exact this
    have three : ∀ x y s : R, x + y + 0 * s = x + y := fun x y s => by
      rw [CRing.zero_mul, CRing.add_zero]
    by_cases ha : a1 = 0 ∧ a2 = 0
    · by_cases hb : b1 = 0 ∧ b2 = 0
      · refine ⟨1, 0, 0, fun h => one0 h.1, rel _ _ _ ?_ ?_⟩
        · rw [three, ha.1, CRing.mul_zero, CRing.zero_mul, CRing.add_zero]
        · rw [three, hb.1, CRing.mul_zero, CRing.zero_mul, CRing.add_zero]
      · refine ⟨b2, -b1, 0, fun h => hb ⟨nn 0 b1 rfl h.2.1, h.1⟩, rel _ _ _ ?_ ?_⟩
        · rw [three, ha.1, ha.2, CRing.mul_zero, CRing.mul_zero, CRing.add_zero]
        · rw [three, pair]
    · refine ⟨a2, -a1, 0, fun h => ha ⟨nn 0 a1 rfl h.2.1, h.1⟩, rel _ _ _ ?_ ?_⟩
      · rw [three, pair]
      · have k := cz.2.2
        have : a2 * b1 + -a1 * b2 = -(a1 * b2 + -(a2 * b1)) := by
          rw [CRing.mul_comm (-a1), CRing.mul_neg, CRing.mul_comm b2]
          refine CRing.add_left_cancel (a := a1 * b2 + -(a2 * b1)) ?_
          rw [CRing.add_neg, CRing.add_comm (a2 * b1), CRing.add_assoc,
            ← CRing.add_assoc (-(a2 * b1)), CRing.add_comm (-(a2 * b1)), CRing.add_assoc,
            CRing.add_comm (-(a2 * b1)), ← CRing.add_assoc, ← CRing.add_assoc, CRing.add_neg,
            CRing.zero_add, CRing.add_neg]
        have neg0 : -(0 : R) = 0 := by
          have := CRing.add_neg (0 : R)
          rw [CRing.zero_add] at this; exact this
        rw [three, this, k, neg0]
  · refine ⟨a2 * b3 + -(a3 * b2), a3 * b1 + -(a1 * b3), a1 * b2 + -(a2 * b1), cz, rel _ _ _ ?_ ?_⟩
    · exact cof a1 a2 a3 b1 b2 b3
    · have neg : ∀ x1 x2 x3 y1 y2 y3 : R, (x2 * y3 + -(x3 * y2)) = (y3 * x2 + -(y2 * x3)) :=
        fun _ x2 x3 _ y2 y3 => by rw [CRing.mul_comm x2, CRing.mul_comm x3]
      have flip : ∀ s t v : R, -(t + -s) = v → s + -t = v := fun s t v h => by
        rw [← h]
        refine CRing.add_left_cancel (a := t + -s) ?_
        rw [CRing.add_neg (t + -s), CRing.add_assoc, ← CRing.add_assoc (-s),
          CRing.add_comm (-s), CRing.add_neg, CRing.zero_add, CRing.add_neg]
      -- the same identity with the roles of the two rows exchanged
      have k := cof b1 b2 b3 a1 a2 a3
      have sw : ∀ x y x' y' : R, x * y' + -(x' * y) = -(y * x' + -(y' * x)) := fun x y x' y' => by
        refine flip _ _ _ ?_
        rw [CRing.mul_comm x' y, CRing.mul_comm x y']
      rw [sw b2 a2 b3 a3, sw b3 a3 b1 a1, sw b1 a1 b2 a2] at k
      have nm : ∀ s t : R, -s * t = -(s * t) := fun s t => by
        rw [CRing.mul_comm, CRing.mul_neg, CRing.mul_comm]
      have na : ∀ s t : R, -s + -t = -(s + t) := fun s t => by
        refine CRing.add_left_cancel (a := s + t) ?_
        rw [CRing.add_neg (s + t), CRing.add_assoc, CRing.add_comm (-s), ← CRing.add_assoc t,
          CRing.add_neg t, CRing.zero_add, CRing.add_neg]
      rw [nm, nm, nm, na, na] at k
      have z := CRing.add_neg ((a2 * b3 + -(a3 * b2)) * b1 + (a3 * b1 + -(a1 * b3)) * b2 +
        (a1 * b2 + -(a2 * b1)) * b3)
      rw [k, CRing.add_zero] at z
      exact z

/-- The source form of the plane hypothesis: `p, q, r` lie in the span of two vectors. -/
theorem quad_obstruction_span [DecidableEq R] (d : OddDomain R) (v1 v2 v3 v4 : E)
    (li : Indep3 R v1 v2 v3) (a b c : R) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h4 : v4 = comb a b c v1 v2 v3) (u w p q r : E) (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0)
    (pL : ∃ s t : R, p = sm s u + sm t w) (qL : ∃ s t : R, q = sm s u + sm t w)
    (rL : ∃ s t : R, r = sm s u + sm t w)
    (p1 : ∃ s t : R, p = sm s v1 + sm t v2) (p2 : ∃ s t : R, p = sm s v3 + sm t v4)
    (q1 : ∃ s t : R, q = sm s v1 + sm t v3) (q2 : ∃ s t : R, q = sm s v2 + sm t v4)
    (r1 : ∃ s t : R, r = sm s v2 + sm t v3) (r2 : ∃ s t : R, r = sm s v1 + sm t v4) : False :=
  quad_obstruction d v1 v2 v3 v4 li a b c ha hb hc h4 p q r p0 q0 r0
    (coplanar_of_span d u w p q r pL qL rL) p1 p2 q1 q2 r1 r2

end module

/-- The integers satisfy the hypotheses, so they are not vacuous. -/
instance : CRing Int :=
  { add_assoc := Int.add_assoc, add_comm := Int.add_comm, zero_add := Int.zero_add,
    add_neg := Int.add_right_neg, mul_assoc := Int.mul_assoc, mul_comm := Int.mul_comm,
    one_mul := Int.one_mul, left_distrib := Int.mul_add }

theorem int_oddDomain : OddDomain Int :=
  ⟨by show (1 : Int) + 1 ≠ 0; decide, fun _ _ h => Int.mul_eq_zero.1 h⟩

/-- "No zero divisors" cannot be dropped. Modulo 6 we have `2 ≠ 0`, yet the nonzero multiples
`3(1,1,0)`, `(1,0,1)`, `(0,1,1)` satisfy a linear relation with a unit coefficient. -/
theorem quad_needs_domain : (1 : Fin 6) + 1 ≠ 0 ∧ (3 : Fin 6) ≠ 0 ∧
    (3 : Fin 6) * 1 = 3 * 1 + 3 * 0 ∧ (3 : Fin 6) * 1 = 3 * 0 + 3 * 1 ∧
    (3 : Fin 6) * 0 = 3 * 1 + 3 * 1 := by decide

end AbelianWalsh
