import Init
set_option Elab.async false

/-! Companion returns, integral Smith reduction and sampling on a circle. -/
namespace Golden

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def id2 : Mat := ⟨1,0,0,1⟩
def diag (x y : Int) : Mat := ⟨x,0,0,y⟩
def mul (A B : Mat) : Mat :=
  ⟨A.a*B.a+A.b*B.c, A.a*B.b+A.b*B.d, A.c*B.a+A.d*B.c, A.c*B.b+A.d*B.d⟩
def det (A : Mat) : Int := A.a*A.d-A.b*A.c
def adj (A : Mat) : Mat := ⟨A.d,-A.b,-A.c,A.a⟩
def subI (A : Mat) : Mat := ⟨A.a-1,A.b,A.c,A.d-1⟩
def mpow (M : Mat) : Nat → Mat
  | 0 => id2
  | n+1 => mul M (mpow M n)

theorem mul_assoc (A B C : Mat) : mul (mul A B) C = mul A (mul B C) := by
  simp only [mul, Mat.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

theorem mul_id (A : Mat) : mul A id2 = A := by simp [mul, id2]
theorem id_mul (A : Mat) : mul id2 A = A := by simp [mul, id2]
theorem det_mul (A B : Mat) : det (mul A B) = det A * det B := by
  unfold det mul
  grind
theorem pow_add (A : Mat) (n k : Nat) :
    mpow A (n+k) = mul (mpow A n) (mpow A k) := by
  induction n with
  | zero => simp [mpow, id_mul]
  | succ n ih => rw [Nat.succ_add, mpow, mpow, ih, mul_assoc]

def M (m e : Int) : Mat := ⟨m,-e,1,0⟩
def alg (m e c u : Int) : Mat := ⟨c+m*u,-e*u,u,c⟩
def norm (m e c u : Int) := c*c + m*c*u + e*u*u
def seq (m e : Int) : Nat → Int × Int
  | 0 => (1,0)
  | n+1 => let z := seq m e n; (-e*z.2,z.1+m*z.2)
def C (m e : Int) (n : Nat) := (seq m e n).1
def U (m e : Int) (n : Nat) := (seq m e n).2
def V (m e : Int) (n : Nat) := 2*C m e n + m*U m e n
def B (m e : Int) (n : Nat) := subI (mpow (M m e) n)
def grid (m e : Int) (n : Nat) := Int.gcd (C m e n - 1) (U m e n)

theorem cs (m e : Int) (n : Nat) : C m e (n+1) = -e*U m e n := rfl
theorem us (m e : Int) (n : Nat) : U m e (n+1) = C m e n + m*U m e n := rfl
theorem recurrence (m e : Int) (n : Nat) :
    U m e (n+2) = m*U m e (n+1) - e*U m e n := by
  rw [us m e (n+1), cs]; grind

theorem power (m e : Int) (n : Nat) :
    mpow (M m e) n = alg m e (C m e n) (U m e n) := by
  induction n with
  | zero => simp [mpow, C, U, seq, alg, id2]
  | succ n ih =>
    rw [mpow, ih, cs, us]
    simp only [M, mul, alg, Mat.mk.injEq]
    grind

theorem pencil (m e : Int) (n : Nat) :
    B m e n = alg m e (C m e n-1) (U m e n) := by
  unfold B
  rw [power]
  simp only [subI, alg, Mat.mk.injEq]
  grind

theorem det_alg (m e c u : Int) : det (alg m e c u) = norm m e c u := by
  unfold det alg norm
  grind

theorem cassini (m e : Int) (n : Nat) :
    norm m e (C m e n) (U m e n) = e^n := by
  rw [← det_alg, ← power]
  induction n with
  | zero => simp [mpow,det,id2]
  | succ n ih =>
    rw [mpow, det_mul, ih, Int.pow_succ]
    simp [det, M, Int.mul_comm]

theorem count_det (m e : Int) (n : Nat) :
    det (B m e n) = 1+e^n-V m e n := by
  rw [pencil, det_alg, ← cassini m e n]
  unfold norm V
  grind

theorem bez (a b : Int) : ∃ x y : Int, a*x+b*y = (Int.gcd a b : Int) := by
  by_cases z : b = 0
  · subst b
    exact ⟨a.sign, 0, by simp⟩
  · have de := Int.emod_def a b
    have bd := Int.emod_lt a z
    have nn := Int.emod_nonneg a z
    have smaller : (a%b).natAbs < b.natAbs := by omega
    obtain ⟨x,y,h⟩ := bez b (a%b)
    have g : Int.gcd b (a%b) = Int.gcd a b := by
      rw [Int.gcd_comm, de, Int.sub_eq_add_neg, ← Int.mul_neg, Int.gcd_add_mul_left_left]
    rw [g, de] at h
    exact ⟨y, x-(a/b)*y, by grind⟩
termination_by b.natAbs

structure Smith (A : Mat) (g : Nat) (h : Int) where
  L : Mat
  Li : Mat
  R : Mat
  Ri : Mat
  left : mul Li L = id2
  right : mul Ri R = id2
  back : mul R Ri = id2
  reduce : mul L (mul A R) = diag g h
  chain : (g : Int) ∣ h
  product : (g : Int)*h = det A

theorem smith_alg (m e c u : Int) :
    ∃ h, Nonempty (Smith (alg m e c u) (Int.gcd c u) h) := by
  let g : Int := Int.gcd c u
  obtain ⟨p,hp⟩ : g ∣ c := Int.gcd_dvd_left c u
  obtain ⟨q,hq⟩ : g ∣ u := Int.gcd_dvd_right c u
  by_cases z : g = 0
  · have zc : c = 0 := by rw [hp, z, Int.zero_mul]
    have zu : u = 0 := by rw [hq, z, Int.zero_mul]
    refine ⟨0, ⟨⟨id2,id2,id2,id2,rfl,rfl,rfl,?_,Int.dvd_zero _,?_⟩⟩⟩
    · rw [id_mul, mul_id, zc, zu]; simp [alg, diag]
    · rw [zc, zu]; simp [det, alg]
  obtain ⟨x,y,hb⟩ := bez c u
  have xy : p*x+q*y = 1 := by
    apply Int.eq_of_mul_eq_mul_left z
    change c*x+u*y = g at hb
    grind
  let t := (p+m*q)*y-e*q*x
  let N := norm m e p q
  refine ⟨g*N, ⟨⟨⟨0,1,1,-t⟩,⟨t,1,1,0⟩,⟨y,p,x,-q⟩,⟨q,p,x,-y⟩,
    ?_,?_,?_,?_,Int.dvd_mul_right g N,?_⟩⟩⟩
  · simp [mul,id2]; omega
  · simp only [mul,id2,Mat.mk.injEq]; grind
  · simp only [mul,id2,Mat.mk.injEq]; grind
  · change mul _ (mul _ _) = diag g _
    rw [hp,hq]
    simp only [mul,diag,alg,Mat.mk.injEq,t,N,norm]
    exact ⟨by grind,by grind,by grind,by grind⟩
  · change g * (g*N) = _
    rw [hp,hq,det_alg]
    unfold N norm
    grind

theorem smith (m e : Int) (n : Nat) :
    ∃ h, Nonempty (Smith (B m e n) (grid m e n) h) := by
  rw [pencil]
  exact smith_alg ..

def d2 (m e : Int) (n : Nat) := (1+e^n-V m e n).natAbs / grid m e n

theorem factors {m e h : Int} {n : Nat} (s : Smith (B m e n) (grid m e n) h) :
    h.natAbs = d2 m e n ∧ grid m e n ∣ h.natAbs ∧
    grid m e n * h.natAbs = (1+e^n-V m e n).natAbs := by
  have p := congrArg Int.natAbs (s.product.trans (count_det m e n))
  rw [Int.natAbs_mul,Int.natAbs_natCast] at p
  have d := Int.natAbs_dvd_natAbs.mpr s.chain
  rw [Int.natAbs_natCast] at d
  refine ⟨?_,d,p⟩
  unfold d2
  rw [← p]
  by_cases z : grid m e n = 0
  · rw [z] at d
    simp at d
    simp [d]
  · rw [Nat.mul_div_cancel_left _ (by omega)]

/-- A left unit does not change coefficient content. -/
theorem strip (m e c u a b f j : Int)
    (hu : norm m e c u = 1 ∨ norm m e c u = -1)
    (hf : mul (alg m e c u) (alg m e a b) = alg m e f j) :
    Int.gcd f j = Int.gcd a b := by
  have h1 := congrArg Mat.d hf
  have h2 := congrArg Mat.c hf
  simp only [mul,alg] at h1 h2
  unfold norm at hu
  apply Nat.dvd_antisymm
  · have ha : (Int.gcd f j : Int) ∣ (c+m*u)*f+e*u*j :=
      Int.dvd_add (Int.dvd_mul_of_dvd_right (Int.gcd_dvd_left ..))
        (Int.dvd_mul_of_dvd_right (Int.gcd_dvd_right ..))
    have hb : (Int.gcd f j : Int) ∣ c*j-u*f :=
      Int.dvd_sub (Int.dvd_mul_of_dvd_right (Int.gcd_dvd_right ..))
        (Int.dvd_mul_of_dvd_right (Int.gcd_dvd_left ..))
    apply Int.dvd_gcd
    · rcases hu with hh | hh
      · rwa [show (c+m*u)*f+e*u*j = a by grind] at ha
      · rwa [show (c+m*u)*f+e*u*j = -a by grind, Int.dvd_neg] at ha
    · rcases hu with hh | hh
      · rwa [show c*j-u*f = b by grind] at hb
      · rwa [show c*j-u*f = -b by grind, Int.dvd_neg] at hb
  · apply Int.dvd_gcd
    · rw [← h1]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_right
        (Int.dvd_mul_of_dvd_right (Int.gcd_dvd_right ..)))
        (Int.dvd_mul_of_dvd_right (Int.gcd_dvd_left ..))
    · rw [← h2]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_right (Int.dvd_add (Int.gcd_dvd_left ..)
        (Int.dvd_mul_of_dvd_right (Int.gcd_dvd_right ..))))
        (Int.dvd_mul_of_dvd_right (Int.gcd_dvd_right ..))

theorem half_scalar (m e : Int) (r : Nat) (h : e^r = -1) :
    grid m e (r+r) = (V m e r).natAbs := by
  rw [← Int.gcd_zero_right]
  apply strip m e (C m e r) (U m e r)
  · exact Or.inr ((cassini ..).trans h)
  · rw [← pencil, B, pow_add, power]
    have hn := (cassini m e r).trans h
    unfold norm at hn
    simp only [subI, alg, mul, V, Mat.mk.injEq]
    grind

theorem half_disc (m e : Int) (r : Nat) (h : e^r = 1) :
    grid m e (r+r) = (U m e r).natAbs * Int.gcd m 2 := by
  rw [← Int.neg_gcd (a := m), ← Int.gcd_mul_left]
  apply strip m e (C m e r) (U m e r)
  · exact Or.inl ((cassini ..).trans h)
  · rw [← pencil, B, pow_add, power]
    have hn := (cassini m e r).trans h
    unfold norm at hn
    simp only [subI, alg, mul, Mat.mk.injEq]
    grind

theorem odd_pos (m : Int) (r : Nat) :
    grid m 1 (r+r+1) = (U m 1 (r+1)+U m 1 r).natAbs := by
  let w := U m 1 (r+1)+U m 1 r
  have hw : Int.gcd (-w) w = w.natAbs := by simp
  rw [← hw]
  apply strip m 1 (C m 1 r) (U m 1 r)
  · exact Or.inl (by rw [cassini, Int.one_pow])
  · rw [← pencil, B, mpow, pow_add, power]
    have hn := cassini m 1 r
    rw [Int.one_pow] at hn; unfold norm at hn
    simp only [M,subI,alg,mul,Mat.mk.injEq,w,us]
    grind

theorem parity_state (m : Int) (n : Nat) :
    (m%2 = 0 → (C m (-1) n % 2 = 1 ∧ U m (-1) n % 2 = 0 ∧ n%2 = 0) ∨
      (C m (-1) n % 2 = 0 ∧ U m (-1) n % 2 = 1 ∧ n%2 = 1)) ∧
    (m%2 = 1 → (C m (-1) n % 2 = 1 ∧ U m (-1) n % 2 = 0 ∧ n%3 = 0) ∨
      (C m (-1) n % 2 = 0 ∧ U m (-1) n % 2 = 1 ∧ n%3 = 1) ∨
      (C m (-1) n % 2 = 1 ∧ U m (-1) n % 2 = 1 ∧ n%3 = 2)) := by
  induction n with
  | zero => simp [C,U,seq]
  | succ n ih =>
    rw [cs,us,Int.neg_neg,Int.one_mul,Int.add_emod,Int.mul_emod]
    constructor
    · intro h
      rw [h,Int.zero_mul]
      have := ih.1 h
      omega
    · intro h
      rw [h,Int.one_mul]
      have := ih.2 h
      omega

theorem odd_neg (m : Int) (r : Nat) :
    grid m (-1) (r+r+1) = if m%2 = 1 ∧ (r+r+1)%3 = 0 then 2 else 1 := by
  let n := r+r+1
  have hn : (-1 : Int)^n = -1 := by
    unfold n
    rw [Int.pow_succ, ← Nat.two_mul, Int.pow_mul]
    change (1 : Int)^r * (-1) = -1
    rw [Int.one_pow]; decide
  have hn' := (cassini m (-1) n).trans hn
  unfold norm at hn'
  let g := grid m (-1) n
  obtain ⟨p,hp⟩ : (g : Int) ∣ C m (-1) n-1 := Int.gcd_dvd_left ..
  obtain ⟨q,hq⟩ : (g : Int) ∣ U m (-1) n := Int.gcd_dvd_right ..
  have hd : g ∣ 2 := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨-(p*(C m (-1) n + 1) + q*(m*C m (-1) n - U m (-1) n)), ?_⟩
    grind
  have bound := Nat.le_of_dvd (by decide) hd
  have pos : g ≠ 0 := by intro h; rw [h] at hd; simp at hd
  have he : 2 ∣ g ↔ m%2 = 1 ∧ n%3 = 0 := by
    unfold g grid
    rw [Int.dvd_gcd_iff,Int.dvd_iff_emod_eq_zero,Int.dvd_iff_emod_eq_zero]
    have par := parity_state m n
    have hodd : n % 2 = 1 := by unfold n; omega
    change ((C m (-1) n - 1)%2 = 0 ∧ U m (-1) n%2 = 0) ↔ _
    by_cases h : m%2 = 0
    · have := par.1 h; omega
    · have := par.2 (by omega); omega
  change g = if m%2 = 1 ∧ n%3 = 0 then 2 else 1
  split <;> omega

/- Integer-linear operations on an additive group. In a circle, lin a b x y
   is the class of a*x+b*y. No real library or trusted computation is used. -/
structure Linear (X : Type) where
  z : X
  lin : Int → Int → X → X → X
  fst : ∀ x y, lin 1 0 x y = x
  snd : ∀ x y, lin 0 1 x y = y
  zero : ∀ x y, lin 0 0 x y = z
  zz : ∀ a b, lin a b z z = z
  comp : ∀ a b c d f j x y,
    lin a b (lin c d x y) (lin f j x y) = lin (a*c+b*f) (a*d+b*j) x y

variable {X : Type} (T : Linear X)
def act (A : Mat) (p : X × X) :=
  (T.lin A.a A.b p.1 p.2, T.lin A.c A.d p.1 p.2)
def sm (k : Int) (x : X) := T.lin k 0 x T.z
def ker (A : Mat) (p : X × X) := act T A p = (T.z,T.z)

theorem act_id (p : X × X) : act T id2 p = p := by
  simp [act,id2,T.fst,T.snd]
theorem act_zero (A : Mat) : act T A (T.z,T.z) = (T.z,T.z) := by
  simp [act,T.zz]
theorem act_comp (A D : Mat) (p : X × X) :
    act T A (act T D p) = act T (mul A D) p := by
  simp [act,mul,T.comp]
theorem ker_left {L Li A : Mat} (hl : mul Li L = id2) (p : X × X) :
    ker T (mul L A) p ↔ ker T A p := by
  unfold ker
  rw [← act_comp]
  constructor
  · intro h
    have hh := congrArg (act T Li) h
    rwa [act_comp,hl,act_id,act_zero] at hh
  · intro h; rw [h,act_zero]

theorem mix_first (k : Int) (x y : X) : sm T k x = T.lin k 0 x y := by
  have h := T.comp k 0 1 0 0 0 x y
  simpa [sm,T.fst,T.zero] using h
theorem mix_second (k : Int) (x y : X) : sm T k y = T.lin 0 k x y := by
  have h := T.comp k 0 0 1 0 0 x y
  simpa [sm,T.snd,T.zero] using h
theorem sm_mul (a b : Int) (x : X) : sm T a (sm T b x) = sm T (a*b) x := by
  have h := T.comp a 0 b 0 0 0 x T.z
  simpa [sm,T.zero] using h
theorem combine (a b c d : Int) (x : X) :
    T.lin a b (sm T c x) (sm T d x) = sm T (a*c+b*d) x := by
  simp [sm,T.comp]
theorem kill_dvd {a b : Int} {x : X} (h : a ∣ b) (hx : sm T a x = T.z) :
    sm T b x = T.z := by
  obtain ⟨k,rfl⟩ := h
  rw [Int.mul_comm,← sm_mul,hx]
  exact T.zz ..
theorem kill_gcd (a b : Int) (x : X) :
    sm T (Int.gcd a b) x = T.z ↔ sm T a x = T.z ∧ sm T b x = T.z := by
  constructor
  · intro h
    exact ⟨kill_dvd T (Int.gcd_dvd_left ..) h, kill_dvd T (Int.gcd_dvd_right ..) h⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨i,j,h⟩ := bez a b
    rw [← h, Int.mul_comm a, Int.mul_comm b, ← combine, ha,hb,T.zz]

theorem ker_diag (a b : Int) (p : X × X) :
    ker T (diag a b) p ↔ sm T a p.1 = T.z ∧ sm T b p.2 = T.z := by
  rw [mix_first T a p.1 p.2, mix_second T b p.1 p.2]
  simp [ker,act,diag]

theorem smith_chart {A : Mat} {g : Nat} {h : Int}
    (s : Smith A g h) (p : X × X) :
    ker T A (act T s.R p) ↔ sm T g p.1 = T.z ∧ sm T h p.2 = T.z := by
  rw [← ker_diag, ← s.reduce, ker_left T s.left]
  unfold ker
  rw [act_comp]

/-- A cover by a uniquely divisible group, with kernel the integral translates
    of one infinite-order element. For R/Z take lift space R and shift y k = y+k. -/
structure Cover (Y : Type) where
  proj : Y → X
  onto : ∀ x, ∃ y, proj y = x
  unit : Int → Y
  inj : ∀ a b, unit a = unit b → a = b
  shift : Y → Int → Y
  plus : ∀ a b, shift (unit a) b = unit (a+b)
  fiber : ∀ x y, proj x = proj y ↔ ∃ k, x = shift y k
  origin : proj (unit 0) = T.z
  times : Int → Y → Y
  map : ∀ d y, sm T d (proj y) = proj (times d y)
  cancel : ∀ d : Int, d ≠ 0 → ∀ x y, times d x = times d y → x = y
  distribute : ∀ d x k, times d (shift x k) = shift (times d x) (d*k)
  part : Int → Int → Y
  divide : ∀ d : Int, d ≠ 0 → ∀ i, times d (part d i) = unit i

variable {Y : Type} (H : Cover T Y)
def frac (d i : Int) := H.proj (H.part d i)

theorem frac_eq {d : Int} (hd : d ≠ 0) (i j : Int) :
    frac T H d i = frac T H d j ↔ d ∣ i-j := by
  unfold frac
  rw [H.fiber]
  constructor
  · rintro ⟨k,h⟩
    have ht := congrArg (H.times d) h
    rw [H.divide d hd, H.distribute, H.divide d hd, H.plus] at ht
    have e := H.inj _ _ ht
    exact ⟨k, by omega⟩
  · rintro ⟨k,h⟩
    refine ⟨k,H.cancel d hd _ _ ?_⟩
    rw [H.divide d hd, H.distribute, H.divide d hd, H.plus]
    exact congrArg H.unit (by omega)

theorem torsion {d : Int} (hd : d ≠ 0) (x : X) :
    sm T d x = T.z ↔ ∃ i : Fin d.natAbs, x = frac T H d i.val := by
  constructor
  · obtain ⟨y,rfl⟩ := H.onto x
    rw [H.map, ← H.origin, H.fiber]
    rintro ⟨j,h⟩
    rw [H.plus,Int.zero_add] at h
    have hy : y = H.part d j := H.cancel d hd _ _ (h.trans (H.divide d hd j).symm)
    let r := j % d
    have hn := Int.emod_nonneg j hd
    have hl := Int.emod_lt j hd
    refine ⟨⟨r.toNat,by unfold r; omega⟩,?_⟩
    rw [hy]
    apply (frac_eq T H hd j _).mpr
    change d ∣ j - (r.toNat : Int)
    unfold r
    rw [Int.toNat_of_nonneg hn,Int.emod_def]
    exact ⟨j/d, by omega⟩
  · rintro ⟨i,rfl⟩
    unfold frac
    rw [H.map,H.divide d hd, ← H.origin, H.fiber]
    exact ⟨i.val,by rw [H.plus,Int.zero_add]⟩

theorem frac_inj {d : Int} (hd : d ≠ 0) (i j : Fin d.natAbs)
    (h : frac T H d i.val = frac T H d j.val) : i = j := by
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((frac_eq T H hd _ _).mp h) (by omega)
  apply Fin.ext; omega

/-- An explicit enumeration, with completeness and no repeats. -/
def EnumBy (I Z : Type) (P : Z → Prop) :=
  ∃ f : I → Z, (∀ z, P z ↔ ∃ i, z = f i) ∧ ∀ i j, f i = f j → i = j

include H in
theorem kernel_enum {A : Mat} {g : Nat} {h : Int} (s : Smith A g h)
    (hg : (g : Int) ≠ 0) (hh : h ≠ 0) :
    EnumBy (Fin (g : Int).natAbs × Fin h.natAbs) (X × X) (ker T A) := by
  let f := fun i : Fin (g : Int).natAbs × Fin h.natAbs =>
    (frac T H g i.1.val,frac T H h i.2.val)
  refine ⟨fun i => act T s.R (f i), ?_, ?_⟩
  · intro p
    constructor
    · intro hp
      have inv : act T s.R (act T s.Ri p) = p := by rw [act_comp,s.back,act_id]
      have he := (smith_chart T s (act T s.Ri p)).mp (by rwa [inv])
      obtain ⟨i,hi⟩ := (torsion T H hg _).mp he.1
      obtain ⟨j,hj⟩ := (torsion T H hh _).mp he.2
      have ef : act T s.Ri p = f (i,j) := Prod.ext hi hj
      exact ⟨(i,j),by dsimp only; rw [← ef, inv]⟩
    · rintro ⟨i,rfl⟩
      exact (smith_chart T s _).mpr ⟨(torsion T H hg _).mpr ⟨i.1,rfl⟩,
        (torsion T H hh _).mpr ⟨i.2,rfl⟩⟩
  · intro i j eq
    have ee := congrArg (act T s.Ri) eq
    rw [act_comp,act_comp,s.right,act_id,act_id] at ee
    exact Prod.ext (frac_inj T H hg _ _ (congrArg Prod.fst ee))
      (frac_inj T H hh _ _ (congrArg Prod.snd ee))

theorem subtract_zero (x y : X) : T.lin 1 (-1) x y = T.z ↔ x = y := by
  constructor
  · intro h
    have hc := T.comp 1 1 1 (-1) 0 1 x y
    rw [h,T.snd] at hc
    have hz := T.comp 1 1 0 0 0 1 x y
    rw [T.zero,T.snd] at hz
    have hx : T.lin 1 1 T.z y = x := hc.trans (T.fst _ _)
    have hy : T.lin 1 1 T.z y = y := hz.trans (T.snd _ _)
    exact hx.symm.trans hy
  · rintro rfl
    have hh := T.comp 1 (-1) 1 0 1 0 x x
    rw [T.fst] at hh
    exact hh.trans (T.zero ..)

theorem fixed_iff (A : Mat) (p : X × X) :
    act T A p = p ↔ ker T (subI A) p := by
  cases p with
  | mk x y =>
    simp only [act,ker,subI,Prod.mk.injEq]
    rw [← subtract_zero T _ x, ← subtract_zero T _ y]
    have h1 := T.comp 1 (-1) A.a A.b 1 0 x y
    have h2 := T.comp 1 (-1) A.c A.d 0 1 x y
    rw [T.fst] at h1
    rw [T.snd] at h2
    rw [h1,h2]
    simp [Int.sub_eq_add_neg]

include H in
theorem torus_count (m e : Int) (n : Nat) (hn : 1+e^n-V m e n ≠ 0) :
    EnumBy (Fin (grid m e n) × Fin (d2 m e n)) (X × X)
      (fun p => act T (mpow (M m e) n) p = p) ∧
    grid m e n * d2 m e n = (1+e^n-V m e n).natAbs := by
  obtain ⟨h,⟨s⟩⟩ := smith m e n
  obtain ⟨hd,_,hp⟩ := factors s
  have nz := s.product.trans (count_det m e n)
  have gh : (grid m e n : Int) ≠ 0 := fun z => hn (by rw [← nz,z,Int.zero_mul])
  have hh : h ≠ 0 := fun z => hn (by rw [← nz,z,Int.mul_zero])
  have en := kernel_enum T H s gh hh
  rw [Int.natAbs_natCast,hd] at en
  have hf : (fun p => act T (mpow (M m e) n) p = p) = ker T (B m e n) :=
    funext fun p => propext (fixed_iff T _ p)
  rw [hf,← hd]
  rw [← hd] at en
  exact ⟨en,hp⟩

/-- The primitive covector is (a,b), with a*u + b*v = 1. -/
structure Probe where
  a : Int
  b : Int
  u : Int
  v : Int
  prim : a*u + b*v = 1

namespace Probe
variable (P : Probe)
def obs (p : X × X) := T.lin P.a P.b p.1 p.2
def read (p : X × X) := T.lin P.v (-P.u) p.1 p.2
def ray (x : X) := (sm T P.b x,sm T (-P.a) x)
def D (m e : Int) := norm m e P.b P.a
def t (m e : Int) := P.v*(m*P.b+e*P.a)-P.u*P.b
def loss (m e : Int) (n : Nat) := Int.gcd (P.D m e) (P.t m e ^ n - 1)
def silent (m e : Int) (n : Nat) (p : X × X) :=
  P.obs T p = T.z ∧ P.obs T (act T (M m e) p) = T.z ∧ act T (mpow (M m e) n) p = p

theorem obs_ray (x : X) : P.obs T (P.ray T x) = T.z := by
  unfold obs ray
  dsimp only
  rw [combine,show P.a*P.b + P.b*(-P.a) = 0 by grind]
  exact T.zero ..

theorem read_ray (x : X) : P.read T (P.ray T x) = x := by
  unfold read ray
  dsimp only
  have hp := P.prim
  rw [combine,show P.v*P.b + -P.u*(-P.a) = 1 by grind]
  exact T.fst ..

theorem on_ray {p : X × X} (h : P.obs T p = T.z) : P.ray T (P.read T p) = p := by
  have hp := P.prim
  unfold obs at h
  unfold ray read sm

  -- Recovering the original coordinates also uses the vanished observation.
  have h1 := T.comp P.b P.u P.v (-P.u) P.a P.b p.1 p.2
  have h2 := T.comp (-P.a) P.v P.v (-P.u) P.a P.b p.1 p.2
  rw [h,show P.b*P.v+P.u*P.a=1 by grind,
    show P.b*(-P.u)+P.u*P.b=0 by grind,T.fst] at h1
  rw [h,show -P.a*P.v+P.v*P.a=0 by grind,
    show -P.a*(-P.u)+P.v*P.b=1 by grind,T.snd] at h2
  have del (k j : Int) (y : X) : T.lin k j y T.z = sm T k y := by
    have hc := T.comp k j 1 0 0 0 y T.z
    simpa [T.fst,T.zero,sm] using hc
  rw [del] at h1 h2

  exact Prod.ext h1 h2

theorem image_ray (m e : Int) (x : X) :
    act T (M m e) (P.ray T x) = (sm T (m*P.b+e*P.a) x,sm T P.b x) := by
  simp [act, M, ray, combine, Int.neg_mul_neg]

theorem next_obs (m e : Int) (x : X) :
    P.obs T (act T (M m e) (P.ray T x)) = sm T (P.D m e) x := by
  rw [image_ray]
  simp only [obs,combine]
  unfold D norm
  congr 1
  grind

theorem step (m e : Int) (x : X) (hx : sm T (P.D m e) x = T.z) :
    act T (M m e) (P.ray T x) = P.ray T (sm T (P.t m e) x) := by
  have h := P.on_ray T ((P.next_obs T m e x).trans hx)
  refine h.symm.trans ?_
  simp only [image_ray, read, combine, t, Int.sub_eq_add_neg, Int.neg_mul]

theorem steps (m e : Int) (n : Nat) (x : X) (hx : sm T (P.D m e) x = T.z) :
    act T (mpow (M m e) n) (P.ray T x) = P.ray T (sm T (P.t m e ^ n) x) := by
  induction n with
  | zero => simp [mpow,act_id,sm,T.fst]
  | succ n ih =>
    rw [mpow, ← act_comp, ih, P.step T m e, sm_mul, Int.pow_succ, Int.mul_comm]
    rw [sm_mul, Int.mul_comm, ← sm_mul, hx]
    exact T.zz ..

theorem silent_ray (m e : Int) (n : Nat) (x : X) :
    P.silent T m e n (P.ray T x) ↔ sm T (P.loss m e n) x = T.z := by
  unfold silent loss
  rw [P.obs_ray,P.next_obs,kill_gcd]
  have eq (a : Int) : sm T (a-1) x = T.z ↔ sm T a x = x := by
    have h := combine T 1 (-1) a 1 x
    have hs : sm T 1 x = x := T.fst ..
    rw [hs, show 1*a+ -1*1 = a-1 by omega] at h
    rw [← h,subtract_zero]
  rw [eq]
  constructor
  · rintro ⟨_,hd,hf⟩
    rw [P.steps T m e n x hd] at hf
    have hh := congrArg (P.read T) hf
    rw [P.read_ray,P.read_ray] at hh
    exact ⟨hd,hh⟩
  · rintro ⟨hd,hf⟩
    exact ⟨rfl,hd,by rw [P.steps T m e n x hd,hf]⟩

include H in
theorem loss_count (m e : Int) (n : Nat) (h : P.loss m e n ≠ 0) :
    EnumBy (Fin (P.loss m e n)) (X × X) (P.silent T m e n) := by
  have hd : (P.loss m e n : Int) ≠ 0 := by omega
  have fracLaw := torsion T H hd
  rw [Int.natAbs_natCast] at fracLaw
  refine ⟨fun i => P.ray T (frac T H (P.loss m e n) i.val),?_,?_⟩
  · intro p
    constructor
    · intro hp
      have hr := P.on_ray T hp.1
      have ht := (P.silent_ray T m e n (P.read T p)).mp (by rwa [hr])
      obtain ⟨i,hi⟩ := (fracLaw _).mp ht
      exact ⟨i,hr.symm.trans (congrArg (P.ray T) hi)⟩
    · rintro ⟨i,rfl⟩
      exact (P.silent_ray T m e n _).mpr ((fracLaw _).mpr ⟨i,rfl⟩)
  · intro i j hij
    have ht := congrArg (P.read T) hij
    dsimp only at ht
    rw [P.read_ray,P.read_ray] at ht
    have eq := frac_eq T H hd _ _ |>.mp ht
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs eq (by rw [Int.natAbs_natCast]; omega)
    apply Fin.ext; omega
end Probe

namespace Probe
variable (P : Probe)

theorem relation (m e : Int) : P.D m e ∣ P.t m e * (m-P.t m e) - e := by
  have hp := P.prim
  refine ⟨(m*P.u*P.v - e*P.v*P.v - P.u*P.u),?_⟩
  unfold t D norm
  grind

theorem evaluate (m e : Int) (n : Nat) :
    P.D m e ∣ P.t m e ^ n - (C m e n + U m e n * P.t m e) := by
  induction n with
  | zero => simp [C,U,seq]
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨s,hs⟩ := P.relation m e
    refine ⟨k*P.t m e-U m e n*s, ?_⟩
    rw [cs,us,Int.pow_succ]; grind

theorem loss_lucas (m e : Int) (n : Nat) :
    P.loss m e n = Int.gcd (P.D m e) (C m e n-1+U m e n*P.t m e) := by
  obtain ⟨k,hk⟩ := P.evaluate m e n
  unfold loss
  rw [show P.t m e ^ n - 1 = C m e n-1+U m e n*P.t m e+P.D m e*k by omega,
    Int.gcd_add_mul_left_right]

theorem interlace (m e : Int) (n : Nat) :
    Int.gcd (P.D m e) (grid m e n) ∣ P.loss m e n ∧
    P.loss m e n ∣ (P.D m e).natAbs ∧
    grid m e n * P.loss m e n ∣ (1+e^n-V m e n).natAbs := by
  rw [P.loss_lucas]
  let a := C m e n - 1
  let b := U m e n
  let g : Int := grid m e n
  have ha : g ∣ a := Int.gcd_dvd_left ..
  have hb : g ∣ b := Int.gcd_dvd_right ..
  refine ⟨Int.dvd_gcd (Int.gcd_dvd_left ..) ?_,Int.gcd_dvd_natAbs_left ..,?_⟩
  · exact Int.dvd_trans (Int.gcd_dvd_right ..) (Int.dvd_add ha (Int.dvd_mul_of_dvd_left hb))
  · rw [← count_det, pencil,det_alg]
    let l : Int := Int.gcd (P.D m e) (a+b*P.t m e)
    have hl : l ∣ a+b*P.t m e := Int.gcd_dvd_right ..
    have hr : l ∣ P.t m e*(m-P.t m e)-e :=
      Int.dvd_trans (Int.gcd_dvd_left ..) (P.relation m e)
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_mul,Int.dvd_natAbs]
    change g*l ∣ norm m e a b
    have h1 := Int.mul_dvd_mul (Int.dvd_add ha
      (Int.dvd_mul_of_dvd_left (c := m-P.t m e) hb)) hl
    have h2 := Int.mul_dvd_mul hb (Int.dvd_mul_of_dvd_right (b := b) hr)
    rw [show norm m e a b = (a+b*(m-P.t m e))*(a+b*P.t m e) -
      b*(b*(P.t m e*(m-P.t m e)-e)) by unfold norm; grind]
    exact Int.dvd_sub h1 h2

theorem loss_upper (m e : Int) (n : Nat) (hg : grid m e n ≠ 0) :
    P.loss m e n ∣ Int.gcd (P.D m e) (d2 m e n) := by
  obtain ⟨h,⟨s⟩⟩ := smith m e n
  obtain ⟨hd,_,hp⟩ := factors s
  have hi := P.interlace m e n
  have hn := hi.2.2
  rw [← hp] at hn
  rw [← hd]
  apply Int.dvd_gcd
  · exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hi.2.1)
  · exact Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mul_dvd_mul_left (by omega) hn)

end Probe

def bronze : Probe := ⟨23,31,-4,3,by decide⟩
theorem bronze_data : bronze.D 1 (-1) = 1145 ∧ bronze.t 1 (-1) = 148 := by decide

theorem period_reduce (a d : Int) (r n : Nat) (h : d ∣ a^r-1) :
    Int.gcd d (a^n-1) = Int.gcd d (a^(n%r)-1) := by
  have shift (i k : Nat) : Int.gcd d (a^(i+r*k)-1) = Int.gcd d (a^i-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨j,hj⟩ := h
      rw [Nat.mul_succ, ← Nat.add_assoc,Int.pow_add]
      have he : a^(i+r*k)*a^r-1 = a^(i+r*k)-1+d*(j*a^(i+r*k)) := by grind
      rw [he,Int.gcd_add_mul_left_right,ih]
  have hi := shift (n%r) (n/r)
  rwa [Nat.mod_add_div] at hi

theorem bronze_cycle (n : Nat) : bronze.loss 1 (-1) n =
    (if n%4 = 0 then 5 else 1) * (if n%114 = 0 then 229 else 1) := by
  unfold Probe.loss
  rw [bronze_data.1,bronze_data.2,period_reduce _ _ 228 n (by decide)]
  have tab : ∀ i : Fin 228, Int.gcd 1145 ((148:Int)^i.val-1) =
      (if i.val%4 = 0 then 5 else 1) * (if i.val%114 = 0 then 229 else 1) := by
    set_option maxRecDepth 5000 in
      decide
  have hi := tab ⟨n%228,by omega⟩
  dsimp only at hi
  rwa [show n%228%4=n%4 by omega,show n%228%114=n%114 by omega] at hi

/-- The binary form is the oriented area of z and Mz. -/
def Q (m e x y : Int) := x*x-m*x*y+e*y*y
def sq (x y : Int) := x*x+y*y

theorem norm_step (m e x y : Int) :
    Q m e (m*x-e*y) x = e*Q m e x y := by unfold Q; grind

theorem conic (m x y : Int) :
    (m*m+4)*sq x y*sq x y-4*Q m (-1) x y*Q m (-1) x y =
      (m*(x*x-y*y)+4*x*y)^2 := by unfold sq Q; grind

private theorem descent (m x y : Int) (hm : m ≠ 0) (h : Q m (-1) x y = 0)
    (hne : x ≠ 0 ∨ y ≠ 0) : False := by
  unfold Q at h
  have xx : x ≠ 0 := by
    intro hx
    have he : y*y = 0 := by grind
    rw [Int.mul_eq_zero] at he
    grind
  have yy : y ≠ 0 := by
    intro hy
    have he : x*x = 0 := by grind
    rw [Int.mul_eq_zero] at he
    grind
  have ne : x.natAbs ≠ y.natAbs := by
    intro he
    have he' : x = y ∨ x = -y := by omega
    have h0 : m*x*y = 0 := by grind
    rw [Int.mul_eq_zero,Int.mul_eq_zero] at h0
    exact h0.elim (fun s => s.elim hm xx) yy
  by_cases lt : x.natAbs < y.natAbs
  · have hh : (m*x+y)*y=x*x := by grind
    have hab := congrArg Int.natAbs hh
    rw [Int.natAbs_mul, Int.natAbs_mul] at hab
    have ht : (m*x+y).natAbs < x.natAbs := by
      have hlt := Nat.mul_lt_mul_of_pos_left lt (Int.natAbs_pos.mpr xx)
      exact Nat.lt_of_mul_lt_mul_right (by rw [hab]; exact hlt)
    exact descent m (m*x+y) x hm (by unfold Q; grind) (Or.inr xx)
  · have hh : (x-m*y)*x=y*y := by grind
    have hab := congrArg Int.natAbs hh
    rw [Int.natAbs_mul, Int.natAbs_mul] at hab
    have ht : (x-m*y).natAbs < y.natAbs := by
      have hlt := Nat.mul_lt_mul_of_pos_left (show y.natAbs < x.natAbs by omega)
        (Int.natAbs_pos.mpr yy)
      exact Nat.lt_of_mul_lt_mul_right (by rw [hab]; exact hlt)
    exact descent m y (x-m*y) hm (by unfold Q; grind) (Or.inl yy)
termination_by x.natAbs+y.natAbs
decreasing_by all_goals omega

theorem anisotropic (m x y : Int) (hm : m ≠ 0) (hne : x ≠ 0 ∨ y ≠ 0) :
    Q m (-1) x y ≠ 0 := fun h => descent m x y hm h hne

theorem separation (m x y : Int) (d : Nat) (hm : m ≠ 0) (hne : x ≠ 0 ∨ y ≠ 0)
    (hd : (d : Int) ∣ Q m (-1) x y) :
    4*(d : Int)*d ≤ (m*m+4)*sq x y*sq x y := by
  have nz := anisotropic m x y hm hne
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_natCast] at hl
  have hq : (d : Int)^2 ≤ (Q m (-1) x y)^2 := by
    rw [← Int.natAbs_pow_two (Q m (-1) x y)]
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
    exact Int.mul_self_le_mul_self (by omega) (by omega)
  have hh := conic m x y
  have hn := Int.sq_nonneg (m*(x*x-y*y)+4*x*y)
  grind

theorem Probe.lattice (P : Probe) (m e : Int) (n : Nat) (x y : Int)
    (h : (P.loss m e n : Int) ∣ P.a*x + P.b*y) :
    (P.loss m e n : Int) ∣ Q m e x y := by
  let k := P.v*x-P.u*y
  obtain ⟨s,hs⟩ := h
  have hp := P.prim
  let l : Int := P.loss m e n
  have hx : x = P.b*k+P.u*(l*s) := by unfold k l; grind
  have hy : y = -P.a*k+P.v*(l*s) := by unfold k l; grind
  obtain ⟨j,hj⟩ : l ∣ P.D m e := Int.gcd_dvd_left ..
  rw [hx,hy]
  refine ⟨j*k*k+s*(2*P.b*k*P.u-m*P.b*k*P.v+m*P.a*k*P.u-2*e*P.a*k*P.v+
    l*s*(P.u*P.u-m*P.u*P.v+e*P.v*P.v)),?_⟩
  change _ = l*_
  unfold D norm at hj
  unfold Q
  grind

theorem Probe.barrier (P : Probe) (m : Int) (n : Nat) (x y : Int)
    (hm : m ≠ 0) (hne : x ≠ 0 ∨ y ≠ 0)
    (h : (P.loss m (-1) n : Int) ∣ P.a*x + P.b*y) :
    4*(P.loss m (-1) n : Int)*P.loss m (-1) n ≤ (m*m+4)*sq x y*sq x y :=
  separation m x y _ hm hne (P.lattice m (-1) n x y h)

def Shortest (d l : Int) : Prop :=
  (∃ x y : Int, (x ≠ 0 ∨ y ≠ 0) ∧ d ∣ 23*x+31*y ∧ sq x y = l ∧
    (¬ d ∣ x ∨ ¬ d ∣ y)) ∧
  ∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) → d ∣ 23*x+31*y → l ≤ sq x y

theorem tight (n : Nat) (d l : Int) (hd : (bronze.loss 1 (-1) n : Int) = d)
    (_hl : 0 < l) (hcut : 5*((l-1)*(l-1)) < 4*d*d)
    (hex : ∃ x y : Int, (x ≠ 0 ∨ y ≠ 0) ∧ d ∣ 23*x+31*y ∧ sq x y = l ∧
      (¬ d ∣ x ∨ ¬ d ∣ y)) : Shortest d l := by
  refine ⟨hex,?_⟩
  intro x y hne h
  rw [← hd] at h
  have hb := bronze.barrier 1 n x y (by decide) hne h
  rw [hd] at hb
  have nn : 0 ≤ sq x y := by
    unfold sq
    have hx := Int.sq_nonneg x
    have hy := Int.sq_nonneg y
    grind
  by_cases hlt : sq x y < l
  · have hh := Int.mul_self_le_mul_self nn (show sq x y ≤ l-1 by omega)
    grind
  · omega

theorem bronze_shortest (n : Nat) :
    let d : Int := bronze.loss 1 (-1) n
    d = 1 ∨ (d = 5 ∧ Shortest d 5) ∨ (d = 229 ∧ Shortest d 205) ∨
      (d = 1145 ∧ Shortest d 1025) := by
  intro d
  have casesD : d = 1 ∨ d = 5 ∨ d = 229 ∨ d = 1145 := by
    unfold d
    rw [bronze_cycle]
    split <;> split <;> decide
  rcases casesD with h|h|h|h
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h,?_⟩)
    rw [h]
    exact tight n _ _ h (by decide) (by decide) ⟨2,-1,by decide⟩
  · refine Or.inr (Or.inr (Or.inl ⟨h,?_⟩))
    rw [h]
    exact tight n _ _ h (by decide) (by decide) ⟨14,-3,by decide⟩
  · refine Or.inr (Or.inr (Or.inr ⟨h,?_⟩))
    rw [h]
    exact tight n _ _ h (by decide) (by decide) ⟨8,31,by decide⟩

/- Cyclic Fibonacci carries. A carry at i contributes +1 at i and i+1
   and -1 at i-1 in this indexing, with a reversal of the power order. -/
namespace Carry

def Period (n : Nat) (c : Nat → Int) := ∀ i, c (i+n) = c i

structure Legal (n : Nat) (c d : Nat → Int) : Prop where
  pc : Period n c
  pd : Period n d
  digit : ∀ i, -1 ≤ d i ∧ d i ≤ 1
  adj : ∀ i, -1 ≤ d i + d (i+1) ∧ d i + d (i+1) ≤ 1
  carry : ∀ i, c (i+2) = c i + c (i+1) - d (i+1)

variable {n : Nat} {c d : Nat → Int}
theorem many (p : Period n c) (j k : Nat) : c (j+k*n) = c j := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, p, ih]

theorem everywhere (hn : 0 < n) (p : Period n c) (P : Int → Int → Int → Prop)
    (i : Nat) (h : ∀ k, P (c (i+k)) (c (i+k+1)) (c (i+k+2))) :
    ∀ j, P (c j) (c (j+1)) (c (j+2)) := by
  intro j
  have hi : i ≤ i*n := by simpa using Nat.mul_le_mul_left i hn
  specialize h (j+i*n-i)
  rw [show i+(j+i*n-i)=j+i*n by omega,show j+i*n+1=j+1+i*n by omega,
      show j+i*n+2=j+2+i*n by omega, many p, many p, many p] at h
  exact h

theorem backstep (hn : 0 < n) (p : Period n c) (i : Nat)
    (h : ∀ k, c (i+2*k+1) ≤ c (i+2*k+3)) : c (i+3) ≤ c (i+1) := by
  have go (k : Nat) : c (i+3) ≤ c (i+2*k+3) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := h (k+1)
      rw [show i+2*(k+1)+1=i+2*k+3 by omega] at hh
      exact Int.le_trans ih hh
  have hh := go (n-1)
  rw [show i+2*(n-1)+3=i+1+2*n by omega,many p] at hh
  exact hh

def Up (c : Nat → Int) (i : Nat) := 0 ≤ c i ∧ 1 ≤ c (i+1)

theorem rise (h : Legal n c d) (i : Nat) (u : Up c i) :
    Up c (i+2) ∧ c (i+1)+c i+c (i+1)-1 ≤ c (i+3) := by
  have ha := h.carry i
  have hb := h.carry (i+1)
  have hd := h.digit (i+1)
  have he := h.adj (i+1)
  unfold Up at *
  change c (i+3) = c (i+1)+c (i+2)-d (i+2) at hb
  change -1 ≤ d (i+1)+d (i+2) ∧ d (i+1)+d (i+2) ≤ 1 at he
  change (0 ≤ c (i+2) ∧ 1 ≤ c (i+3)) ∧ _
  omega

theorem up_law (hn : 0 < n) (h : Legal n c d) (i : Nat) (u : Up c i) :
    ∀ j, c (j+2) = c j := by
  have all (k : Nat) : Up c (i+2*k) := by
    induction k with
    | zero => exact u
    | succ k ih =>
      rw [show i+2*k.succ=i+2*k+2 by omega]
      exact (rise h _ ih).1
  have shape (j : Nat) (w : Up c j) : c j = 0 ∧ c (j+1) = 1 := by
    have aux (k : Nat) : Up c (j+2*k) := by
      induction k with
      | zero => exact w
      | succ k ih =>
        rw [show j+2*k.succ=j+2*k+2 by omega]
        exact (rise h _ ih).1
    have bound := backstep hn h.pc j (fun k => by
      have a := aux k
      have b := (rise h _ a).2
      unfold Up at a
      omega)
    have hh := (rise h j w).2
    unfold Up at w
    omega
  apply everywhere hn h.pc (fun a _ b => b = a) i
  intro k
  have a := shape _ (all (k/2))
  have b := shape _ (all (k/2+1))
  rcases show k=2*(k/2) ∨ k=2*(k/2)+1 by omega with he|he
  · rw [show i+k=i+2*(k/2) by omega,show i+2*(k/2)+2=i+2*(k/2+1) by omega,b.1,a.1]
  · rw [show i+k=i+2*(k/2)+1 by omega,show i+2*(k/2)+1+2=i+2*(k/2+1)+1 by omega,b.2,a.2]

theorem mirror (h : Legal n c d) : Legal n (fun i => -c i) (fun i => -d i) := by
  constructor
  · intro i; dsimp only; rw [h.pc]
  · intro i; dsimp only; rw [h.pd]
  · intro i; have := h.digit i; omega
  · intro i; have := h.adj i; omega
  · intro i; have := h.carry i; omega

theorem rigidity (hn : 0 < n) (h : Legal n c d) : ∀ j, c (j+2) = c j := by
  by_cases up : ∃ i, Up c i
  · obtain ⟨i,u⟩ := up
    exact up_law hn h i u
  by_cases dn : ∃ i, Up (fun j => -c j) i
  · obtain ⟨i,u⟩ := dn
    intro j
    have := up_law hn (mirror h) i u j
    omega
  have rule (i) : (c i = 0 → c (i+1) = 0) ∧
      (0 < c (i+1) → c i < 0) ∧ (c (i+1) < 0 → 0 < c i) := by
    have a : ¬ Up c i := fun hi => up ⟨i,hi⟩
    have b : ¬ Up (fun j => -c j) i := fun hi => dn ⟨i,hi⟩
    unfold Up at *
    dsimp only at b
    omega
  by_cases z : ∃ i, c i = 0
  · obtain ⟨i,hi⟩ := z
    have all (k : Nat) : c (i+k) = 0 := by
      induction k with
      | zero => exact hi
      | succ k ih => exact (rule _).1 ih
    exact everywhere hn h.pc (fun a _ b => b = a) i
      (fun k => (all (k+2)).trans (all k).symm)
  have nz (i) : c i ≠ 0 := fun a => z ⟨i,a⟩
  have mono (i) : (c (i+2)).natAbs ≤ (c i).natAbs ∧
      ((c i).natAbs ≤ (c (i+2)).natAbs → c (i+2) = c i) := by
    have a := rule i
    have b := rule (i+1)
    have f := nz (i+2)
    have g := h.digit (i+1)
    have hh := h.carry i
    rw [show i+1+1=i+2 by omega] at b
    have gg := nz (i+1)
    omega
  intro i
  have all (k : Nat) : (c (i+2*k+2)).natAbs ≤ (c (i+2)).natAbs := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show i+2*k.succ=i+2*k+2 by omega]
      exact Nat.le_trans (mono _).1 ih
  have last := all (n-1)
  rw [show i+2*(n-1)+2=i+2*n by omega,many h.pc] at last
  exact (mono i).2 last

theorem digit_law (hn : 0 < n) (h : Legal n c d) (i : Nat) :
    d i = c i ∧ d (i+2) = d i := by
  have aux (j : Nat) : d (j+1) = c (j+1) := by
    have := h.carry j
    have hh := rigidity hn h j
    omega
  have he := aux (i+n-1)
  rw [show i+n-1+1=i+n by omega,h.pd,h.pc] at he
  exact ⟨he,by rw [aux (i+1),rigidity hn h,he]⟩
end Carry

namespace Carry
variable {n : Nat} {c d : Nat → Int}

def weight (d : Nat → Int) : Nat → Nat
  | 0 => 0
  | k+1 => weight d k + (d k).natAbs

theorem repeated (hn : 0 < n) (h : Legal n c d) (k : Nat) :
    d (2*k) = d 0 ∧ d (2*k+1) = d 1 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ, (digit_law hn h _).2,show 2*k+2+1=2*k+1+2 by omega,
      (digit_law hn h (2*k+1)).2]
    exact ih

theorem minimum (hn : 0 < n) (h : Legal n c d) (hne : ∃ i, d i ≠ 0) :
    n%2 = 0 ∧ (weight d n = n/2 ∨ weight d n = n) := by
  have hh : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    obtain ⟨i,hi⟩ := hne
    have he := repeated hn h (i/2)
    rcases show i=2*(i/2) ∨ i=2*(i/2)+1 by omega with ha|ha
    · rw [ha,he.1] at hi; exact Or.inl hi
    · rw [ha,he.2] at hi; exact Or.inr hi
  have ev : n%2 = 0 := by
    by_cases even : n%2=0
    · exact even
    have hp := h.pd 0
    rw [Nat.zero_add,show n=2*(n/2)+1 by omega,(repeated hn h _).2] at hp
    have aa := h.adj 0
    change -1 ≤ d 0 + d 1 ∧ d 0 + d 1 ≤ 1 at aa
    omega
  have go (k) : weight d (2*k) = k*((d 0).natAbs+(d 1).natAbs) := by
    induction k with
    | zero => simp [weight]
    | succ k ih =>
      rw [Nat.mul_succ,weight,weight,ih,(repeated hn h k).1,(repeated hn h k).2,Nat.succ_mul]
      omega
  have hw := go (n/2)
  rw [show 2*(n/2)=n by omega] at hw
  have aa := h.digit 0
  have bb := h.digit 1
  have hw' : (d 0).natAbs+(d 1).natAbs=1 ∨ (d 0).natAbs+(d 1).natAbs=2 := by omega
  rcases hw' with z|z <;> rw [z] at hw <;> omega

def alt (i : Nat) : Int := ↑(i%2)

theorem attain (k : Nat) : Legal (2*k) alt alt ∧ weight alt (2*k) = k := by
  constructor
  · constructor <;> intro i <;> unfold alt <;> omega
  · induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,weight,weight,ih]
      unfold alt; omega
end Carry

/- Modular return. The bottom coordinates determine the entire matrix. -/
def returns (m e : Int) (q n : Nat) :=
  let A := B m e n
  (q:Int) ∣ A.a ∧ (q:Int) ∣ A.b ∧ (q:Int) ∣ A.c ∧ (q:Int) ∣ A.d

theorem grid_iff (m e : Int) (q n : Nat) :
    returns m e q n ↔ q ∣ grid m e n := by
  unfold returns grid
  rw [pencil, Int.dvd_gcd_iff]
  simp only [alg]
  constructor
  · exact fun h => ⟨h.2.2.2,h.2.2.1⟩
  · rintro ⟨a,b⟩
    exact ⟨Int.dvd_add a (Int.dvd_mul_of_dvd_right b),Int.dvd_mul_of_dvd_right b,b,a⟩

def undo (m e : Int) : Mat := ⟨0,1,-e,e*m⟩

theorem inverse (m e : Int) (he : e*e=1) :
    mul (undo m e) (M m e) = id2 ∧ mul (M m e) (undo m e) = id2 := by
  simp only [mul,M,undo,id2,Mat.mk.injEq]; grind

theorem inverse_pow (A D : Mat) (ha : mul A D = id2) (n : Nat) :
    mul (mpow A n) (mpow D n) = id2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : mpow A (n+1) = mul (mpow A n) A := by rw [pow_add,mpow,mpow,mul_id]
    rw [step,mpow,mul_assoc,← mul_assoc A,ha,id_mul,ih]

def signed (m e z : Int) := if z < 0 then mpow (undo m e) z.natAbs else mpow (M m e) z.natAbs

theorem signed_fixed (m e z : Int) (he : e*e=1) (p : X × X) :
    act T (signed m e z) p = p ↔ act T (mpow (M m e) z.natAbs) p = p := by
  unfold signed
  split
  · constructor
    · intro h
      have hh := congrArg (act T (mpow (M m e) z.natAbs)) h
      rw [act_comp,inverse_pow _ _ (inverse m e he).2,act_id] at hh
      exact hh.symm
    · intro h
      have hh := congrArg (act T (mpow (undo m e) z.natAbs)) h
      rw [act_comp,inverse_pow _ _ (inverse m e he).1,act_id] at hh
      exact hh.symm
  · rfl

theorem phase (m : Int) :
    (m*m-4 < 0 ↔ m.natAbs < 2) ∧ (m*m-4 = 0 ↔ m.natAbs = 2) ∧
    (0 < m*m-4 ↔ 2 < m.natAbs) ∧ (m ≠ 0 → 4 < m*m+4) := by
  rw [← Int.natAbs_mul_self]
  have small : m.natAbs < 2 → m.natAbs*m.natAbs < 4 := by
    intro h
    rcases show m.natAbs = 0 ∨ m.natAbs = 1 by omega with e|e <;> rw [e] <;> decide
  have big : 2 < m.natAbs → 9 ≤ m.natAbs*m.natAbs := fun h => Nat.mul_le_mul h h
  have mid : m.natAbs = 2 → m.natAbs*m.natAbs=4 := by intro h; rw [h]
  have pos : m ≠ 0 → 0 < m.natAbs*m.natAbs := fun h =>
    Nat.mul_pos (Int.natAbs_pos.mpr h) (Int.natAbs_pos.mpr h)
  omega

theorem elliptic :
    mpow (M (-1) 1) 3 = id2 ∧ mpow (M 0 1) 4 = id2 ∧
    mpow (M 1 1) 6 = id2 ∧ mpow (M 0 (-1)) 2 = id2 := by decide

theorem parabolic (s : Int) (hs : s*s=1) (n : Nat) :
    mpow (M (2*s) 1) n =
      ⟨s^n*(1+n),-s^n*s*n,s^n*s*n,s^n*(1-n)⟩ := by
  induction n with
  | zero => simp [mpow,id2]
  | succ n ih =>
    rw [mpow,ih]
    simp only [M,mul,Mat.mk.injEq,Int.natCast_succ, Int.pow_succ]
    grind

private theorem pigeon (k : Nat) (f : Nat → Nat) (hf : ∀ i, i ≤ k → f i < k) :
    ∃ i j, i < j ∧ j ≤ k ∧ f i = f j := by
  induction k generalizing f with
  | zero => have := hf 0 (by decide); omega
  | succ k ih =>
    by_cases h : ∃ i, i ≤ k ∧ f i = f (k+1)
    · obtain ⟨i,hi,he⟩ := h
      exact ⟨i,k+1,by omega,Nat.le_refl _,he⟩
    have ne (i) (hi : i ≤ k) : f i ≠ f (k+1) := fun he => h ⟨i,hi,he⟩
    let g := fun i => if f i < f (k+1) then f i else f i-1
    have hg (i) (hi : i ≤ k) : g i < k := by
      have := hf i (by omega)
      have := hf (k+1) (by omega)
      have := ne i hi
      unfold g
      split <;> omega
    obtain ⟨i,j,hi,hj,he⟩ := ih g hg
    have := ne i (by omega)
    have := ne j hj
    refine ⟨i,j,hi,by omega,?_⟩
    unfold g at he
    split at he <;> split at he <;> omega

private theorem rewind (m e q : Int) (he : e*e=1) (i k : Nat)
    (hc : q ∣ C m e (i+k)-C m e i) (hu : q ∣ U m e (i+k)-U m e i) :
    q ∣ C m e k-1 ∧ q ∣ U m e k := by
  induction i with
  | zero => simpa [C,U,seq] using And.intro hc hu
  | succ i ih =>
    rw [Nat.succ_add, cs, cs] at hc
    rw [Nat.succ_add, us, us] at hu
    have hd : q ∣ U m e (i+k)-U m e i := by
      obtain ⟨j,hj⟩ := hc
      exact ⟨-e*j,by grind⟩
    apply ih _ hd
    have := Int.dvd_sub hu (Int.dvd_mul_of_dvd_right (b := m) hd)
    rwa [show C m e (i+k)+m*U m e (i+k)-(C m e i+m*U m e i)-
      m*(U m e (i+k)-U m e i) = C m e (i+k)-C m e i by grind] at this

theorem pisano (m e : Int) (q : Nat) (he : e*e=1) (hq : 0 < q) :
    ∃ k, 0 < k ∧ k ≤ q*q ∧ returns m e q k := by
  let a := fun i => (C m e i % (q:Int)).toNat
  let b := fun i => (U m e i % (q:Int)).toNat
  have pos : 0 < (q : Int) := by omega
  have small (x : Int) : (x % (q:Int)).toNat < q := by
    have := Int.emod_lt_of_pos x pos
    omega
  have ha (i) : a i < q := small _
  have hb (i) : b i < q := small _
  have block (i) : a i+q*b i < q*(b i+1) := by rw [Nat.mul_succ]; have := ha i; omega
  have bd (i) (_ : i ≤ q*q) : a i+q*b i < q*q :=
    Nat.lt_of_lt_of_le (block i) (Nat.mul_le_mul_left q (hb i))
  obtain ⟨i,j,hij,hj,eq⟩ := pigeon (q*q) (fun i => a i+q*b i) bd
  have ble (i j) (h : a i+q*b i = a j+q*b j) : b j ≤ b i := by
    by_cases hi : b i < b j
    · have := Nat.mul_le_mul_left q (show b i + 1 ≤ b j from hi)
      have := block i
      omega
    · omega
  have bb := Nat.le_antisymm (ble j i eq.symm) (ble i j eq)
  have aa : a i = a j := by rw [bb] at eq; omega
  have conv (x y : Int) (h : (x%(q:Int)).toNat = (y%(q:Int)).toNat) : (q:Int) ∣ y-x := by
    have := Int.emod_nonneg x (show (q:Int) ≠ 0 by omega)
    have := Int.emod_nonneg y (show (q:Int) ≠ 0 by omega)
    rw [Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    omega
  have cc := conv (C m e i) (C m e j) aa
  have uu := conv (U m e i) (U m e j) bb
  let k := j-i
  have hk : i+k=j := by unfold k; omega
  have re := rewind m e q he i k (by rwa [hk]) (by rwa [hk])
  refine ⟨k,by unfold k; omega,by unfold k; omega,?_⟩
  rw [grid_iff]
  exact Int.dvd_gcd re.1 re.2

/- Rational inequalities for the entire positive metallic family. -/
theorem metallic_order (m : Int) (hm : 1 ≤ m) :
    5 ≤ m*m+4 ∧ (m*m+4 = 5 ↔ m=1) ∧ (m ≠ 1 → 8 ≤ m*m+4) := by
  by_cases h : m = 1
  · subst m; decide
  · have hh := Int.mul_self_le_mul_self (a := 2) (b := m) (by decide) (by omega)
    omega

/-- For x=p/q and its two conjugate errors, the product is a nonzero
    integer after clearing q². The Pell witnesses attain absolute value one. -/
theorem rational_gap (m p q : Int) (hm : m ≠ 0) (hq : q ≠ 0) :
    4 ≤ ((2*p-m*q)^2-(m*m+4)*q^2).natAbs := by
  have he : (2*p-m*q)^2-(m*m+4)*q^2 = 4*Q m (-1) p q := by unfold Q; grind
  rw [he,Int.natAbs_mul]
  exact Nat.mul_le_mul_left 4 (Int.natAbs_pos.mpr (anisotropic m p q hm (Or.inr hq)))

theorem pell (m : Int) (n : Nat) :
    Q m (-1) (U m (-1) (n+1)) (U m (-1) n) = (-1:Int)^n := by
  rw [us, ← cassini m (-1) n]
  unfold Q norm
  grind

theorem denominators (m : Int) (hm : 1 ≤ m) (n : Nat) :
    (n : Int) ≤ U m (-1) (n+1) ∧ 1 ≤ U m (-1) (n+1) ∧
      (0 < n → 1 ≤ U m (-1) n) := by
  induction n with
  | zero => simp [U,seq]
  | succ n ih =>
    rw [recurrence,Int.natCast_succ]
    have h := Int.mul_le_mul_of_nonneg_right hm (show 0 ≤ U m (-1) (n+1) by omega)
    have hu : 0 ≤ U m (-1) n := by
      by_cases z : n = 0
      · rw [z]; simp [U,seq]
      · have := ih.2.2 (by omega); omega
    rw [Int.one_mul] at h
    by_cases z : n = 0
    · rw [z] at *
      simp [U,seq]; omega
    · have := ih.2.2 (by omega)
      grind

-- Axiom audit
end Golden
#print axioms Golden.mul_assoc
#print axioms Golden.mul_id
#print axioms Golden.id_mul
#print axioms Golden.det_mul
#print axioms Golden.pow_add
#print axioms Golden.cs
#print axioms Golden.us
#print axioms Golden.recurrence
#print axioms Golden.power
#print axioms Golden.pencil
#print axioms Golden.det_alg
#print axioms Golden.cassini
#print axioms Golden.count_det
#print axioms Golden.bez
#print axioms Golden.smith_alg
#print axioms Golden.smith
#print axioms Golden.factors
#print axioms Golden.strip
#print axioms Golden.half_scalar
#print axioms Golden.half_disc
#print axioms Golden.odd_pos
#print axioms Golden.parity_state
#print axioms Golden.odd_neg
#print axioms Golden.act_id
#print axioms Golden.act_zero
#print axioms Golden.act_comp
#print axioms Golden.ker_left
#print axioms Golden.mix_first
#print axioms Golden.mix_second
#print axioms Golden.sm_mul
#print axioms Golden.combine
#print axioms Golden.kill_dvd
#print axioms Golden.kill_gcd
#print axioms Golden.ker_diag
#print axioms Golden.smith_chart
#print axioms Golden.frac_eq
#print axioms Golden.torsion
#print axioms Golden.frac_inj
#print axioms Golden.kernel_enum
#print axioms Golden.subtract_zero
#print axioms Golden.fixed_iff
#print axioms Golden.torus_count
#print axioms Golden.Probe.obs_ray
#print axioms Golden.Probe.read_ray
#print axioms Golden.Probe.on_ray
#print axioms Golden.Probe.image_ray
#print axioms Golden.Probe.next_obs
#print axioms Golden.Probe.step
#print axioms Golden.Probe.steps
#print axioms Golden.Probe.silent_ray
#print axioms Golden.Probe.loss_count
#print axioms Golden.Probe.relation
#print axioms Golden.Probe.evaluate
#print axioms Golden.Probe.loss_lucas
#print axioms Golden.Probe.interlace
#print axioms Golden.Probe.loss_upper
#print axioms Golden.bronze_data
#print axioms Golden.period_reduce
#print axioms Golden.bronze_cycle
#print axioms Golden.norm_step
#print axioms Golden.conic
#print axioms Golden.descent
#print axioms Golden.anisotropic
#print axioms Golden.separation
#print axioms Golden.Probe.lattice
#print axioms Golden.Probe.barrier
#print axioms Golden.tight
#print axioms Golden.bronze_shortest
#print axioms Golden.Carry.many
#print axioms Golden.Carry.everywhere
#print axioms Golden.Carry.backstep
#print axioms Golden.Carry.rise
#print axioms Golden.Carry.up_law
#print axioms Golden.Carry.mirror
#print axioms Golden.Carry.rigidity
#print axioms Golden.Carry.digit_law
#print axioms Golden.Carry.repeated
#print axioms Golden.Carry.minimum
#print axioms Golden.Carry.attain
#print axioms Golden.grid_iff
#print axioms Golden.inverse
#print axioms Golden.inverse_pow
#print axioms Golden.signed_fixed
#print axioms Golden.phase
#print axioms Golden.elliptic
#print axioms Golden.parabolic
#print axioms Golden.pigeon
#print axioms Golden.rewind
#print axioms Golden.pisano
#print axioms Golden.metallic_order
#print axioms Golden.rational_gap
#print axioms Golden.pell
#print axioms Golden.denominators
