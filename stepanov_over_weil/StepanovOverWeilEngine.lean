import Std

/-!
# Coupled jets and polynomial degree budgets

Finite support is part of the type. The degree of zero is set to zero.
-/
namespace RatPoly
abbrev Seq := Nat → Rat
def tl (f : Seq) : Seq := fun n => f (n+1)
def conv (f g : Seq) : Nat → Rat
  | 0 => f 0 * g 0
  | n+1 => f 0 * g (n+1) + conv (tl f) g n

theorem right_step (f g : Seq) (n : Nat) :
    conv f g (n+1) = conv f (tl g) n + f (n+1) * g 0 := by
  induction n generalizing f with
  | zero => simp [conv, tl]
  | succ n ih =>
    rw [conv, ih, conv]
    simp only [tl]
    grind

theorem swap (f g : Seq) (n : Nat) : conv f g n = conv g f n := by
  induction n generalizing f g with
  | zero => simp [conv, Rat.mul_comm]
  | succ n ih => rw [conv, right_step g f, ih]; grind

theorem combine (a : Rat) (f g h : Seq) (n : Nat) :
    conv (fun i => a * f i + g i) h n = a * conv f h n + conv g h n := by
  induction n generalizing f g with
  | zero => simp only [conv]; grind
  | succ n ih =>
    simp only [conv]
    have e := ih (tl f) (tl g)
    change conv (tl fun i => a * f i + g i) h n = _ at e
    rw [e]
    grind

theorem triple (f g h : Seq) (n : Nat) :
    conv (conv f g) h n = conv f (conv g h) n := by
  induction n generalizing f with
  | zero => simp [conv, Rat.mul_assoc]
  | succ n ih =>
    simp only [conv]
    have e : tl (conv f g) = fun i => f 0 * tl g i + conv (tl f) g i := by
      funext i
      simp only [tl, conv]
    rw [e, combine, ih]
    grind

def Bound (f : Seq) (d : Nat) := ∀ i, d < i → f i = 0

theorem nullconv (g h : Seq) (z : ∀ i, h i = 0) (n : Nat) : conv g h n = 0 := by
  induction n generalizing g with
  | zero => simp [conv,z]
  | succ i ih => rw [conv, ih, z]; simp [Rat.add_zero]

theorem edge {f g : Seq} {m n : Nat} (a : Bound f m) (b : Bound g n) :
    Bound (conv f g) (m+n) ∧ conv f g (m+n) = f m * g n := by
  induction m generalizing f with
  | zero =>
    have z (i) : conv (tl f) g i = 0 := by
      rw [swap]
      exact nullconv _ _ (fun j => a (j+1) (by omega)) _
    have u (i) : conv f g i = f 0 * g i := by
      cases i <;> simp [conv, z, Rat.add_zero]
    rw [Nat.zero_add]
    exact ⟨fun i hi => by rw [u, b _ hi, Rat.mul_zero], u n⟩
  | succ m ih =>
    obtain ⟨lo,eq⟩ := ih (f := tl f) (fun i hi => a _ (Nat.succ_lt_succ hi))
    rw [Nat.succ_add]
    constructor
    · intro i hi
      cases i with
      | zero => omega
      | succ i => rw [conv, b _ (by omega), lo _ (by omega)]; simp [Rat.add_zero]
    · rw [conv, b _ (by omega), eq, Rat.mul_zero, Rat.zero_add]; rfl

structure P where
  c : Seq
  finite : ∃ d, Bound c d

@[ext] theorem ext {f g : P} (h : ∀ i, f.c i = g.c i) : f = g := by
  cases f; cases g; congr; exact funext h

def K (a : Rat) : P :=
  ⟨fun i => if i = 0 then a else 0, 0, fun i h => ite_eq_right (by omega)⟩
instance : NatCast P := ⟨fun n => K n⟩
instance : IntCast P := ⟨fun i => K i⟩
instance (n : Nat) : OfNat P n := ⟨K n⟩
instance : Add P := ⟨fun f g => ⟨fun i => f.c i + g.c i, by
  obtain ⟨m,a⟩ := f.finite
  obtain ⟨n,b⟩ := g.finite
  exact ⟨max m n, fun i hi => by dsimp; rw [a i (by omega), b i (by omega), Rat.add_zero]⟩⟩⟩
instance : Neg P := ⟨fun f => ⟨fun i => -f.c i, by
  obtain ⟨m,a⟩ := f.finite
  exact ⟨m, fun i hi => by dsimp; rw [a _ hi, Rat.neg_zero]⟩⟩⟩
instance : Sub P := ⟨fun f g => f + -g⟩
instance : Mul P := ⟨fun f g => ⟨conv f.c g.c, by
  obtain ⟨m,a⟩ := f.finite
  obtain ⟨n,b⟩ := g.finite
  exact ⟨m+n, (edge a b).1⟩⟩⟩
instance : SMul Nat P := ⟨fun n f => (n : P) * f⟩
instance : SMul Int P := ⟨fun n f => (n : P) * f⟩
def power (f : P) : Nat → P
  | 0 => 1
  | n+1 => power f n * f
instance : Pow P Nat := ⟨power⟩

@[simp] theorem cz (i) : (0 : P).c i = 0 := by change (if i = 0 then (0:Rat) else 0) = 0; simp
@[simp] theorem ck (a i) : (K a).c i = if i = 0 then a else 0 := rfl
@[simp] theorem ca (f g : P) (i) : (f + g).c i = f.c i + g.c i := rfl
@[simp] theorem cn (f : P) (i) : (-f).c i = -f.c i := rfl
@[simp] theorem cs (f g : P) (i) : (f - g).c i = f.c i - g.c i := (Rat.sub_eq_add_neg ..).symm
theorem mc (f g : P) : f*g = g*f := ext (swap f.c g.c)
theorem mulK (f : P) (a : Rat) (i) : (f * K a).c i = f.c i * a := by
  change conv f.c (K a).c i = _
  cases i with
  | zero => simp [conv]
  | succ i =>
    rw [right_step, nullconv _ _ (show ∀ j, tl (K a).c j = 0 by intro j; simp [tl])]
    simp [Rat.zero_add]

@[simp] theorem km (a f i) : (K a * f).c i = a * f.c i := by rw [mc, mulK, Rat.mul_comm]
theorem ka (a b) : K (a+b) = K a + K b := by ext i; simp; split <;> simp [Rat.zero_add]
theorem kk (a b) : K (a*b) = K a * K b := by ext i; simp; split <;> simp
theorem kn (a) : K (-a) = -K a := by ext i; simp; split <;> simp
theorem kz : K 0 = 0 := rfl
theorem ko : K 1 = 1 := rfl
theorem dist (f g h : P) : (f+g)*h = f*h + g*h := by
  ext i
  have e := combine 1 f.c g.c h.c i
  simp only [Rat.one_mul] at e
  exact e
theorem mo (f : P) : f * 1 = f := by ext i; rw [← ko,mulK,Rat.mul_one]
theorem zm (f : P) : 0 * f = 0 := by ext i; rw [← kz, km, ck]; simp
theorem ps (f : P) (n : Nat) : f^(n+1) = f^n*f := rfl
@[simp] theorem pz (f : P) : f^(0:Nat) = 1 := rfl

instance : Lean.Grind.CommRing P where
  add_zero f := by ext; simp [Rat.add_zero]
  add_comm f g := by ext; simp [Rat.add_comm]
  add_assoc f g h := by ext; simp [Rat.add_assoc]
  mul_assoc f g h := ext (triple f.c g.c h.c)
  mul_comm := mc
  mul_one := mo
  one_mul f := (mc ..).trans (mo f)
  mul_zero f := (mc ..).trans (zm f)
  right_distrib := dist
  left_distrib f g h := by rw [mc, dist, mc g, mc h]
  zero_mul := zm
  pow_zero := pz
  pow_succ := ps
  ofNat_succ n := by change K ((↑(n+1) : Rat)) = K (↑n) + K 1; rw [← ka]; congr 1; grind
  neg_add_cancel f := by ext; simp [Rat.neg_add_cancel]
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    change K (↑(-i) : Rat) * a = -(K (↑i) * a)
    ext; simp [Rat.intCast_neg,Rat.neg_mul]
  intCast_neg i := by change K (↑(-i) : Rat) = -K (↑i); rw [Rat.intCast_neg, kn]

def X : P := ⟨fun i => if i = 1 then 1 else 0, 1, fun i h => ite_eq_right (by omega)⟩
theorem cx0 (f : P) : (X*f).c 0 = 0 := Rat.zero_mul _
theorem cx (f : P) (i) : (X*f).c (i+1) = f.c i := by
  change conv X.c f.c (i+1) = _
  have t : tl X.c = (K 1).c := by funext j; simp [tl,X]
  rw [conv,t,show X.c 0 = 0 from rfl,Rat.zero_mul,Rat.zero_add]
  exact (km 1 f i).trans (Rat.one_mul _)

theorem minimum {R : Nat → Prop} (h : ∃ n, R n) : ∃ n, R n ∧ ∀ j, R j → n ≤ j := by
  classical
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j, j < n ∧ R j
    · obtain ⟨j,l,r⟩ := e
      exact ih j l r
    · exact ⟨n,h,fun j r => Nat.le_of_not_gt fun l => e ⟨j,l,r⟩⟩

noncomputable def deg (f : P) := Classical.choose (minimum f.finite)
theorem top (f : P) : Bound f.c (deg f) := (Classical.choose_spec (minimum f.finite)).1
theorem dle {f : P} {d} (h : Bound f.c d) : deg f ≤ d :=
  (Classical.choose_spec (minimum f.finite)).2 d h
theorem witness {f : P} {i} (h : f.c i ≠ 0) : f ≠ 0 := by intro e; simp [e] at h
theorem lead {f : P} (h : f ≠ 0) : f.c (deg f) ≠ 0 := by
  intro e
  by_cases l : deg f = 0
  · apply h; ext i
    rw [cz]
    by_cases hi : i = deg f
    · rw [hi,e]
    exact top f i (by omega)
  · have aux : deg f ≤ deg f - 1 := by
      apply dle
      intro i hi
      by_cases u : i = deg f
      · rw [u,e]
      exact top f i (by omega)
    omega

theorem exactDeg {f : P} {d} (h : Bound f.c d) (u : f.c d ≠ 0) : deg f = d :=
  Nat.le_antisymm (dle h) (Nat.le_of_not_gt fun l => u (top f _ l))

theorem prodLead {f g : P} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f*g).c (deg f + deg g) ≠ 0 := by
  change conv f.c g.c _ ≠ 0
  rw [(edge (top f) (top g)).2, Ne, Rat.mul_eq_zero]
  exact fun h => h.elim (lead hf) (lead hg)
theorem nzm {f g : P} (hf : f ≠ 0) (hg : g ≠ 0) : f*g ≠ 0 := witness (prodLead hf hg)
theorem dm {f g : P} (hf : f ≠ 0) (hg : g ≠ 0) : deg (f*g) = deg f + deg g :=
  exactDeg (edge (top f) (top g)).1 (prodLead hf hg)
theorem no : (1 : P) ≠ 0 := witness (i := 0) (by decide)
theorem nx : X ≠ 0 := witness (i := 1) (by decide)
theorem dx : deg X = 1 := exactDeg (fun _ _ => ite_eq_right (by omega)) (by decide)
theorem dk (a) : deg (K a) = 0 := Nat.eq_zero_of_le_zero (dle (fun _ _ => ite_eq_right (by omega)))
theorem nzp {f : P} (hf : f ≠ 0) (n : Nat) : f^n ≠ 0 := by
  induction n with
  | zero => exact no
  | succ n ih => exact nzm ih hf
theorem dp {f : P} (hf : f ≠ 0) (n : Nat) : deg (f^n) = n * deg f := by
  induction n with
  | zero => rw [pz,←ko,dk,Nat.zero_mul]
  | succ n ih => rw [ps,dm (nzp hf n) hf,ih,Nat.succ_mul]

instance : Dvd P := ⟨fun a b => ∃ q : P, b = a*q⟩
def Cop (a b : P) := ∃ u v : P, u*a + v*b = 1
variable {a b c d : P}
theorem copSym (h : Cop a b) : Cop b a := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨v,u,by grind⟩
theorem copMul (h : Cop a c) (k : Cop b c) : Cop (a*b) c := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨r,s,k⟩ := k
  refine ⟨u*r,v*(r*b+s*c)+u*a*s,?_⟩
  calc
    _ = (u*a+v*c)*(r*b+s*c) := by grind
    _ = 1 := by rw [h,k,mo]
theorem copPow (h : Cop a b) (n : Nat) : Cop (a^n) b := by
  induction n with
  | zero => exact ⟨1,0,by rw [pz]; grind⟩
  | succ n ih => exact copMul ih h
theorem cancelDvd (h : Cop a b) (k : a ∣ b*c) : a ∣ c := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨q,k⟩ := k
  refine ⟨u*c+v*q,?_⟩
  calc
    c = (u*a+v*b)*c := by rw [h]; grind
    _ = u*a*c+v*(b*c) := by grind
    _ = _ := by rw [k]; grind
theorem mulDvd (h : Cop a b) (u : a ∣ c) (v : b ∣ c) : a*b ∣ c := by
  obtain ⟨q,rfl⟩ := v
  obtain ⟨r,rfl⟩ := cancelDvd h u
  exact ⟨r,by grind⟩
theorem dvdDeg (h : a ∣ b) (hb : b ≠ 0) : deg a ≤ deg b := by
  obtain ⟨q,rfl⟩ := h
  have x : a ≠ 0 := by intro e; rw [e,zm] at hb; contradiction
  have y : q ≠ 0 := by intro e; rw [e,mc,zm] at hb; contradiction
  rw [dm x y]; omega
end RatPoly

/-! ## Bezout divisibility, derivatives and polynomial abc -/
namespace RatPoly
variable {a b c d f g : P}

theorem dr (a : P) : a ∣ a := ⟨1,(mo _).symm⟩
theorem dt (h : a ∣ b) (k : b ∣ c) : a ∣ c := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨r,rfl⟩ := k
  exact ⟨q*r,by grind⟩
theorem subDvd (h : a ∣ b) (k : a ∣ c) : a ∣ b-c := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨r,rfl⟩ := k
  exact ⟨q-r,by grind⟩
theorem times (h : a ∣ b) (c : P) : a ∣ b*c := dt h ⟨c,rfl⟩
theorem timesL (h : a ∣ b) (c : P) : a ∣ c*b := by rw [mc]; exact times h c
theorem nonzeroDiv (h : a ∣ b) (hb : b ≠ 0) : a ≠ 0 := by
  obtain ⟨q,rfl⟩ := h
  intro e; rw [e,zm] at hb; contradiction
theorem copSub (h : Cop a b) (i : c ∣ a) (j : d ∣ b) : Cop c d := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨q,rfl⟩ := i
  obtain ⟨r,rfl⟩ := j
  exact ⟨u*q,v*r,by grind⟩

/-- Leading term cancellation, including a constant divisor. -/
theorem reduceLead (hg : g ≠ 0) (le : deg g ≤ deg f) :
    ∃ q : P, f-q*g = 0 ∨ deg (f-q*g) < deg f := by
  let n := deg f - deg g
  let t := X^n*g
  have nt : t ≠ 0 := nzm (nzp nx n) hg
  have et : deg t = deg f := by
    unfold t
    rw [dm (nzp nx n) hg,dp nx,dx,Nat.mul_one,Nat.sub_add_cancel le]
  have lt : t.c (deg f) ≠ 0 := et ▸ lead nt
  let r := f.c (deg f) / t.c (deg f)
  have z : ∀ j, deg f ≤ j → (f-K r*t).c j = 0 := by
    intro j hj
    rw [cs, km]
    rcases Nat.eq_or_lt_of_le hj with h|h
    · rw [← h,Rat.div_mul_cancel lt,Rat.sub_self]
    · rw [top f _ h,top t _ (by omega),Rat.mul_zero,Rat.sub_self]
  refine ⟨K r * X^n, ?_⟩
  rw [show K r * X^n*g = K r*t by unfold t; grind]
  by_cases e : f - K r*t = 0
  · exact Or.inl e
  · exact Or.inr (Nat.lt_of_not_ge fun l => lead e (z _ l))

def Blend (a b g : P) := ∃ u v : P, g = u*a + v*b

theorem leastDivides (hg : g ≠ 0) (bg : Blend a b g)
    (lo : ∀ x, x ≠ 0 → Blend a b x → deg g ≤ deg x)
    (bf : Blend a b f) : g ∣ f := by
  generalize h : deg f = n
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    by_cases z : f = 0
    · exact ⟨0,by grind⟩
    obtain ⟨q,k⟩ := reduceLead hg (lo _ z bf)
    have e : Blend a b (f-q*g) := by
      obtain ⟨u,v,hf⟩ := bf
      obtain ⟨r,s,he⟩ := bg
      exact ⟨u-q*r,v-q*s,by rw [hf,he]; grind⟩
    rcases k with k|k
    · exact ⟨q,by grind⟩
    · obtain ⟨r,j⟩ := ih _ (h ▸ k) e rfl
      exact ⟨r+q,by grind⟩

theorem bezout (a b : P) : ∃ g, g ∣ a ∧ g ∣ b ∧ Blend a b g := by
  have ba : Blend a b a := ⟨1,0,by grind⟩
  have bb : Blend a b b := ⟨0,1,by grind⟩
  by_cases e : ∃ n, ∃ x, x ≠ 0 ∧ Blend a b x ∧ deg x = n
  · obtain ⟨n,⟨g,hg,bg,rfl⟩,lo⟩ := minimum e
    have l : ∀ x, x ≠ 0 → Blend a b x → deg g ≤ deg x :=
      fun x h k => lo _ ⟨x,h,k,rfl⟩
    exact ⟨g,leastDivides hg bg l ba,leastDivides hg bg l bb,bg⟩
  · have ha : a = 0 := Classical.byContradiction fun z => e ⟨_,a,z,ba,rfl⟩
    have hb : b = 0 := Classical.byContradiction fun z => e ⟨_,b,z,bb,rfl⟩
    exact ⟨a,dr _,⟨0,by grind⟩,ba⟩

noncomputable def gcd (a b : P) := Classical.choose (bezout a b)
theorem gcdSpec (a b : P) : gcd a b ∣ a ∧ gcd a b ∣ b ∧ Blend a b (gcd a b) :=
  Classical.choose_spec (bezout a b)
theorem greatest (u : d ∣ a) (v : d ∣ b) : d ∣ gcd a b := by
  obtain ⟨r,s,e⟩ := (gcdSpec a b).2.2
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  exact ⟨r*x+s*y,by rw [e,hx,hy]; grind⟩

/-- Formal derivative and the degree lost to repeated factors. -/
def D (a : P) : P :=
  ⟨fun i => ((i+1 : Nat) : Rat) * a.c (i+1), deg a, by
    intro i h
    dsimp
    rw [top a (i+1) (by omega),Rat.mul_zero]⟩
theorem cd (a i) : (D a).c i = ((i+1 : Nat) : Rat) * a.c (i+1) := rfl
theorem dadd (a b) : D (a+b) = D a + D b := by ext; simp [cd,Rat.mul_add]
theorem dconst (r) : D (K r) = 0 := by ext; simp [cd]
theorem dscale (r a) : D (K r*a) = K r*D a := by ext; simp only [km,cd]; grind
theorem dshift (a) : D (X*a) = a + X*D a := by
  ext i
  cases i with
  | zero => rw [cd,cx,ca,cx0,Rat.add_zero]; exact Rat.one_mul _
  | succ i => rw [cd,cx,ca,cx,cd]; grind

def tailP (a : P) : P := ⟨tl a.c,deg a,fun i h => top a (i+1) (by omega)⟩
theorem splitP (a : P) : a = K (a.c 0) + X*tailP a := by
  ext i
  cases i with
  | zero => simp [cx0,Rat.add_zero]
  | succ i => simp [cx,Rat.zero_add]; rfl

theorem dmul (a b : P) : D (a*b) = D a*b+a*D b := by
  suffices aux : ∀ n, (∀ i, n ≤ i → a.c i = 0) → D (a*b) = D a*b+a*D b from
    aux (deg a+1) (fun i hi => top a i hi)
  intro n
  induction n generalizing a with
  | zero =>
    intro h
    have e : a = 0 := ext fun i => (h i (Nat.zero_le _)).trans (cz _).symm
    have z : D 0 = 0 := dconst 0
    rw [e,zm,z]; grind
  | succ n ih =>
    intro h
    have k := ih (tailP a) (fun i hi => h _ (Nat.succ_le_succ hi))
    rw [splitP a,dist,show X*tailP a*b = X*(tailP a*b) by grind,
      dadd,dscale,dshift,k,dadd,dconst,dshift]
    grind

theorem derivative_zero (h : D a = 0) : deg a = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply dle
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    have e := congrArg (fun f : P => f.c i) h
    change (D a).c i = (0 : P).c i at e
    rw [cd,cz,Rat.mul_eq_zero] at e
    exact e.resolve_left (by intro u; have e : Int.ofNat (i+1) = Int.ofNat 0 := congrArg Rat.num u; exact Nat.succ_ne_zero _ (Int.ofNat_inj.mp e))

theorem drop (h : D a ≠ 0) : deg (D a) < deg a := by
  apply Nat.lt_of_not_ge
  intro l
  apply lead h
  rw [cd,top a _ (by omega),Rat.mul_zero]

noncomputable def rep (a : P) := gcd a (D a)
noncomputable def radical_deg (a : P) := deg a - deg (rep a)
theorem repDvd (a) : rep a ∣ a := (gcdSpec a (D a)).1
theorem repDer (a) : rep a ∣ D a := (gcdSpec a (D a)).2.1

theorem dvdPlus (h : d ∣ a) (k : d ∣ b) : d ∣ a+b := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v,by grind⟩

/-- A factor of multiplicity n+1 contributes at least n to the gcd. -/
theorem derivPower (a : P) (n : Nat) : a^n ∣ D (a^(n+1)) := by
  induction n with
  | zero => exact ⟨D (a^(0+1:Nat)), by rw [pz]; grind⟩
  | succ n ih =>
    rw [ps a (n+1),dmul]
    apply dvdPlus
    · obtain ⟨q,h⟩ := ih
      exact ⟨q,by rw [h,ps]; grind⟩
    · exact ⟨_,rfl⟩

theorem repeated {n : Nat} (h : a^(n+1) ∣ b) : a^n ∣ rep b := by
  obtain ⟨q,rfl⟩ := h
  have u : a^n ∣ a^(n+1) := ⟨a,rfl⟩
  apply greatest (times u q)
  rw [dmul]
  exact dvdPlus (times (derivPower _ _) _) (times u _)

theorem squarePart (u : d ∣ a*b) (v : d ∣ D (a*b)) : d ∣ a*a*rep b := by
  rw [dmul] at v
  have t := subDvd (timesL v a) (times u (D a))
  rw [show a*(D a*b+a*D b)-a*b*D a = a*a*D b by grind] at t
  obtain ⟨r,s,e⟩ := (gcdSpec b (D b)).2.2
  have k := dvdPlus (times u (r*a)) (times t s)
  unfold rep
  rw [e,show a*a*(r*b+s*D b) = a*b*(r*a)+a*a*D b*s by grind]
  exact k

theorem splitRep (h : Cop a b) : rep (a*b) ∣ rep a*rep b := by
  have u := repDvd (a*b)
  have v := repDer (a*b)
  have t := squarePart u v
  have w := squarePart (a := b) (b := a) (d := rep (a*b))
    (by rw [mc b a]; exact u) (by rw [mc b a]; exact v)
  obtain ⟨x,y,e⟩ := copPow (copSym (copPow h 2)) 2
  have r : x*(b*b)+y*(a*a) = 1 := by
    simpa only [show ∀ p : P, p^(2:Nat) = p*p by intro p; rw [show (2:Nat) = 1+1 by rfl,ps,ps,pz]; grind] using e
  have z := dvdPlus (times w (x*rep b)) (times t (y*rep a))
  rw [show b*b*rep a*(x*rep b)+a*a*rep b*(y*rep a) =
    (x*(b*b)+y*(a*a))*(rep a*rep b) by grind,r] at z
  simpa only [show ∀ p : P, 1*p = p by intro p; grind] using z

theorem repNZ (h : a ≠ 0) : rep a ≠ 0 := nonzeroDiv (repDvd _) h
theorem repCop (h : Cop a b) : Cop (rep a) (rep b) := copSub h (repDvd _) (repDvd _)

theorem joinRep (h : Cop a b) : rep a*rep b ∣ rep (a*b) := by
  apply greatest (by
    obtain ⟨q,hq⟩ := repDvd a
    obtain ⟨r,hr⟩ := repDvd b
    exact ⟨q*r,by calc
      a*b = (rep a*q)*(rep b*r) := by exact (congrArg (· * b) hq).trans (congrArg (rep a*q * ·) hr)
      _ = _ := by grind⟩)
  rw [dmul]
  apply mulDvd (repCop h)
  · exact dvdPlus (times (repDer a) _) (times (repDvd a) _)
  · exact dvdPlus (timesL (repDvd b) _) (timesL (repDer b) _)

theorem radicalMul (ha : a ≠ 0) (hb : b ≠ 0) (h : Cop a b) :
    radical_deg (a*b) = radical_deg a + radical_deg b := by
  have e := Nat.le_antisymm (dvdDeg (joinRep h) (repNZ (nzm ha hb)))
    (dvdDeg (splitRep h) (nzm (repNZ ha) (repNZ hb)))
  have x := dvdDeg (repDvd _) ha
  have y := dvdDeg (repDvd _) hb
  rw [dm (repNZ ha) (repNZ hb)] at e
  unfold radical_deg
  rw [dm ha hb]
  omega

def W (a b : P) := a*D b-D a*b

theorem wronskian (e : a+b = c) : W a b = W a c ∧ W a b = W c b := by
  subst c; unfold W; rw [dadd]; constructor <;> grind

theorem forceConst (h : Cop a b) (w : W a b = 0) : D a = 0 := by
  unfold W at w
  have t := cancelDvd (c := D a) h ⟨D b,by grind⟩
  by_cases z : D a = 0
  · exact z
  · exact False.elim (Nat.not_lt_of_ge (dvdDeg t z) (drop z))

theorem wronskian_ne (e : a+b = c) (h : Cop a b)
    (hpos : 0 < max (max (deg a) (deg b)) (deg c)) : W a b ≠ 0 := by
  intro w
  have u := forceConst h w
  have v := forceConst (copSym h) (by unfold W at *; grind)
  have t : D c = 0 := by rw [← e,dadd,u,v]; grind
  rw [derivative_zero u,derivative_zero v,derivative_zero t] at hpos
  omega

theorem copPlus (h : Cop a b) (e : a+b = c) : Cop a c ∧ Cop b c := by
  obtain ⟨u,v,h⟩ := h
  subst c
  exact ⟨⟨u-v,v,by grind⟩,⟨v-u,u,by grind⟩⟩

theorem wronskian_dvd (e : a+b = c) (h : Cop a b) :
    rep a * rep b * rep c ∣ W a b := by
  obtain ⟨i,j⟩ := copPlus h e
  apply mulDvd (copMul (repCop i) (repCop j))
  · apply mulDvd (repCop h)
    · exact subDvd (times (repDvd a) _) (times (repDer a) _)
    · exact subDvd (timesL (repDer b) _) (timesL (repDvd b) _)
  · rw [(wronskian e).1]
    exact subDvd (timesL (repDer c) _) (timesL (repDvd c) _)

theorem termCut (a b : P) (i : Nat) (l : deg a + deg b ≤ i) :
    (a*D b).c i = 0 := by
  by_cases h : D b = 0
  · rw [h,mc,zm,cz]
  have t := drop h
  exact (edge (top a) (top (D b))).1 i (by omega)

theorem wBound (h : W a b ≠ 0) : deg (W a b) < deg a + deg b := by
  apply Nat.lt_of_not_ge
  intro l
  apply lead h
  change (a*D b-D a*b).c (deg (W a b)) = 0
  rw [cs,mc (D a),termCut a b _ l,termCut b a _ (by omega),Rat.sub_self]

/-- The simultaneous degree bound, in its exact gcd and radical forms. -/
theorem mason (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (e : a+b = c)
    (h : Cop a b) (hpos : 0 < max (max (deg a) (deg b)) (deg c)) :
    max (max (deg a) (deg b)) (deg c) + deg (rep a) + deg (rep b) + deg (rep c)
      < deg a + deg b + deg c ∧
    max (max (deg a) (deg b)) (deg c) + 1 ≤ radical_deg (a*b*c) := by
  have w := wronskian_ne e h hpos
  have k := dvdDeg (wronskian_dvd e h) w
  rw [dm (nzm (repNZ ha) (repNZ hb)) (repNZ hc),dm (repNZ ha) (repNZ hb)] at k
  have u := wBound w
  have v := wBound (show W a c ≠ 0 by rwa [← (wronskian e).1])
  have t := wBound (show W c b ≠ 0 by rwa [← (wronskian e).2])
  rw [← (wronskian e).1] at v
  rw [← (wronskian e).2] at t
  obtain ⟨i,j⟩ := copPlus h e
  rw [radicalMul (nzm ha hb) hc (copMul i j),radicalMul ha hb h]
  unfold radical_deg
  omega

theorem radPower (ha : a ≠ 0) {n : Nat} (hn : 0 < n) :
    radical_deg (a^n) ≤ deg a := by
  cases n with
  | zero => omega
  | succ n =>
    have h := dvdDeg (repeated (a := a) (n := n) (dr _)) (repNZ (nzp ha _))
    rw [dp ha] at h
    unfold radical_deg
    rw [dp ha,Nat.succ_mul]
    omega

theorem radicalTriple (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (e : a+b = c) (h : Cop a b) :
    radical_deg (a*b*c) = radical_deg a + radical_deg b + radical_deg c := by
  obtain ⟨i,j⟩ := copPlus h e
  rw [radicalMul (nzm ha hb) hc (copMul i j),radicalMul ha hb h]

/-- Polynomial Fermat over the rationals, with no restriction on the
factorisation fields of the three polynomials. -/
theorem polynomialFermat (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : Cop a b)
    (pos : 0 < max (max (deg a) (deg b)) (deg c)) {n : Nat} (hn : 3 ≤ n) :
    a^n + b^n ≠ c^n := by
  intro e
  have u := nzp ha n
  have v := nzp hb n
  have w := nzp hc n
  have k := copSym (copPow (copSym (copPow h n)) n)
  have big (f : P) (hf : f ≠ 0) : 3 * deg f ≤ deg (f^n) := by
    rw [dp hf]; exact Nat.mul_le_mul_right _ hn
  have x := big a ha
  have y := big b hb
  have z := big c hc
  have m := (mason u v w e k (by omega)).2
  rw [radicalTriple u v w e k] at m
  have l := radPower ha (show 0 < n by omega)
  have r := radPower hb (show 0 < n by omega)
  have s := radPower hc (show 0 < n by omega)
  omega

theorem binomialDegree (n : Nat) :
    deg (X^(n+1) + 1) = n+1 ∧ X^(n+1) + 1 ≠ 0 := by
  have hx : deg (X^(n+1)) = n+1 := by rw [dp nx,dx,Nat.mul_one]
  have h1 : deg (1 : P) = 0 := dk 1
  have hn : (X^(n+1)+1).c (n+1) ≠ 0 := by
    rw [ca,top 1 _ (by omega),Rat.add_zero]
    have h := lead (nzp nx (n+1))
    rwa [hx] at h
  refine ⟨exactDeg ?_ hn,witness hn⟩
  intro i hi
  rw [ca,top _ _ (by omega), top _ _ (by omega),Rat.add_zero]

theorem copOne (f : P) : Cop f 1 := ⟨0,1,by grind⟩

/-- Sharpness for every positive exponent, with the constant summand one. -/
theorem sharpMason (n : Nat) :
    deg (X^(n+1)+1) = n+1 ∧
    radical_deg (X^(n+1)*1*(X^(n+1)+1)) = n+2 := by
  obtain ⟨degree,hc⟩ := binomialDegree n
  have ha := nzp nx (n+1)
  have e : X^(n+1) + (1 : P) = X^(n+1)+1 := rfl
  have l := (mason ha no hc e (copOne _) (by omega)).2
  have p := radPower nx (Nat.zero_lt_succ n)
  rw [dx] at p
  change radical_deg (X^(n+1)) ≤ 1 at p
  have u := radicalTriple ha no hc e (copOne _)
  have h1 : deg (1 : P) = 0 := dk 1
  have r : radical_deg 1 ≤ 0 := by unfold radical_deg; omega
  have s : radical_deg (X^(n+1)+1) ≤ n+1 := by unfold radical_deg; omega
  exact ⟨degree,by omega⟩

/-- The selected gcd is defined up to units. Its having degree zero is
equivalent to the Bezout condition for a nonzero first input. -/
theorem copIff (ha : a ≠ 0) : Cop a b ↔ deg (gcd a b) = 0 := by
  obtain ⟨l,r,u,v,e⟩ := gcdSpec a b
  constructor
  · rintro ⟨x,y,k⟩
    have z := dvdPlus (timesL l x) (timesL r y)
    rw [k] at z
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (dvdDeg z no) (Nat.le_of_eq (dk 1)))
  · intro h
    have nz := lead (nonzeroDiv l ha)
    rw [h] at nz
    have t : gcd a b = K ((gcd a b).c 0) := by
      ext i
      cases i with
      | zero => rfl
      | succ i => rw [top _ _ (by omega)]; simp
    let w := K ((gcd a b).c 0)⁻¹
    refine ⟨w*u,w*v,?_⟩
    calc
      _ = w*(u*a+v*b) := by grind
      _ = w*gcd a b := by rw [← e]
      _ = 1 := by
        change K ((gcd a b).c 0)⁻¹ * gcd a b = 1
        exact (congrArg (w * ·) t).trans (by unfold w; rw [← kk,Rat.inv_mul_cancel _ nz,ko])

/-- At exponent two the coprime Pythagorean identity survives. -/
theorem exponentTwo :
    (X*X-1)^(2:Nat) + (X+X)^(2:Nat) = (X*X+1)^(2:Nat) ∧
    Cop (X*X-1) (X+X) ∧ deg (X*X+1) = 2 := by
  have h (f : P) : f^(2:Nat) = f*f := by
    rw [show (2:Nat) = 1+1 by rfl,ps,ps,pz]; grind
  have half : K (1/2) + K (1/2) = 1 := by rw [← ka, show (1/2+1/2 : Rat) = 1 by decide +kernel,ko]
  refine ⟨by rw [h,h,h]; grind,⟨-1,K (1/2)*X,?_⟩,?_⟩
  · calc
      _ = 1-X*X+(K (1/2)+K (1/2))*(X*X) := by grind
      _ = 1 := by rw [half]; grind
  · rw [← h]; exact (binomialDegree 1).1

end RatPoly

/-! ## Homogeneous systems and uncoupled operators -/
namespace Linear

/-- Insert a zero in slot k, preserving all other coordinates in order. -/
def omitSlot (k : Nat) (v : Nat → Rat) (i : Nat) : Rat :=
  if i < k then v i else if i = k then 0 else v (i - 1)

theorem omit_add (k : Nat) (u v : Nat → Rat) :
    omitSlot k (fun i => u i + v i) = fun i => omitSlot k u i + omitSlot k v i := by
  funext i
  unfold omitSlot
  split
  · rfl
  split
  · exact (Rat.zero_add _).symm
  rfl

theorem omit_scale (k : Nat) (a : Rat) (u : Nat → Rat) :
    omitSlot k (fun i => a * u i) = fun i => a * omitSlot k u i := by
  funext i
  unfold omitSlot
  split
  · rfl
  split
  · exact (Rat.mul_zero _).symm
  rfl

theorem omit_ne (k : Nat) {v : Nat → Rat} (hv : ∃ i, v i ≠ 0) :
    ∃ i, omitSlot k v i ≠ 0 := by
  obtain ⟨i,hi⟩ := hv
  by_cases h : i < k
  · exact ⟨i, by simpa [omitSlot,h] using hi⟩
  · refine ⟨i+1, ?_⟩
    simpa [omitSlot, show ¬ i+1 < k by omega, show i+1 ≠ k by omega] using hi

/-- Exact elimination on the rows of a homogeneous rational system. If the
last row detects a first solution u, solve the earlier rows again with one
nonzero coordinate of u forbidden. This gives an independent second solution.
A single pivot operation now kills the last row as well. -/
theorem kernel {M N : Nat} (Ev : (Nat → Rat) → Nat → Rat)
    (add : ∀ (u v : Nat → Rat) j, Ev (fun i => u i + v i) j = Ev u j + Ev v j)
    (scale : ∀ (a : Rat) (u : Nat → Rat) j, Ev (fun i => a * u i) j = a * Ev u j)
    (lt : N < M) :
    ∃ v : Nat → Rat, (∀ i, M ≤ i → v i = 0) ∧ (∃ i, v i ≠ 0) ∧
      ∀ j, j < N → Ev v j = 0 := by
  induction N generalizing M Ev with
  | zero =>
    refine ⟨fun i => if i = 0 then 1 else 0, ?_, ⟨0, by decide⟩, ?_⟩
    · exact fun i hi => ite_eq_right (by omega)
    · intro j hj
      omega
  | succ n ih =>
    obtain ⟨u,su,⟨k,hk⟩,hu⟩ := ih Ev add scale (show n < M by omega)
    by_cases hp : Ev u n = 0
    · refine ⟨u,su,⟨k,hk⟩,fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
      · exact hu j h
      · exact h ▸ hp
    let G := fun v => Ev (omitSlot k v)
    have ag : ∀ (u v : Nat → Rat) j, G (fun i => u i + v i) j = G u j + G v j := by
      intro u v j
      unfold G
      rw [omit_add,add]
    have sg : ∀ (a : Rat) (u : Nat → Rat) j, G (fun i => a * u i) j = a * G u j := by
      intro a u j
      unfold G
      rw [omit_scale,scale]
    obtain ⟨v,sv,nv,hv⟩ := ih G ag sg (show n < M-1 by omega)
    let w := omitSlot k v
    have sw : ∀ i, M ≤ i → w i = 0 := by
      intro i hi
      unfold w omitSlot
      split
      · exact sv i (by omega)
      split
      · rfl
      exact sv _ (by omega)
    have hw : ∀ j, j < n → Ev w j = 0 := hv
    let b := -(Ev w n) / Ev u n
    refine ⟨fun i => w i + b * u i, ?_, ?_, ?_⟩
    · intro i hi
      change w i + b * u i = 0
      rw [sw i hi, su i hi, Rat.mul_zero, Rat.add_zero]
    · by_cases hb : b = 0
      · obtain ⟨i,hi⟩ := omit_ne k nv
        refine ⟨i, ?_⟩
        change w i + b * u i ≠ 0
        rw [hb,Rat.zero_mul,Rat.add_zero]
        exact hi
      · refine ⟨k, ?_⟩
        have wk : w k = 0 := by simp [w, omitSlot]
        change w k + b * u k ≠ 0
        rw [wk,Rat.zero_add]
        exact fun h => (Rat.mul_eq_zero.mp h).elim hb hk
    · intro j hj
      rw [add,scale]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
      · rw [hu j h, hw j h, Rat.mul_zero, Rat.add_zero]
      · subst j
        unfold b
        rw [Rat.div_mul_cancel hp, Rat.add_neg_cancel]

/-- Dot product against row j of the first M columns. -/
def row (A : Nat → Nat → Rat) (v : Nat → Rat) (j : Nat) : Nat → Rat
  | 0 => 0
  | n+1 => row A v j n + A j n * v n

theorem row_add (A : Nat → Nat → Rat) (u v : Nat → Rat) (j M : Nat) :
    row A (fun i => u i + v i) j M = row A u j M + row A v j M := by
  induction M with
  | zero => exact (Rat.add_zero _).symm
  | succ n ih =>
    simp only [row,ih,Rat.mul_add,Rat.add_assoc]
    rw [Rat.add_left_comm (row A v j n)]

theorem row_scale (A : Nat → Nat → Rat) (a : Rat) (u : Nat → Rat) (j M : Nat) :
    row A (fun i => a * u i) j M = a * row A u j M := by
  induction M with
  | zero => exact (Rat.mul_zero _).symm
  | succ n ih =>
    simp only [row,ih,Rat.mul_add,← Rat.mul_assoc]
    rw [Rat.mul_comm (A j n) a]

theorem matrixKernel {M N : Nat} (A : Nat → Nat → Rat) (lt : N < M) :
    ∃ v : Nat → Rat, (∀ i, M ≤ i → v i = 0) ∧ (∃ i, v i ≠ 0) ∧
      ∀ j, j < N → row A v j M = 0 :=
  kernel (fun v j => row A v j M) (fun u v j => row_add A u v j M)
    (fun a u j => row_scale A a u j M) lt

/-! ## The diagonal obstruction

A block may have any finite dimension, including zero. We track the rational
point spectrum. Extension by zero gives an exact union when each block
preserves zero. The direction needed for a lower bound needs no such assumption.
-/

variable {ι : Type} {dim : ι → Nat}
abbrev Block (n : Nat) := (Fin n → Rat) → Fin n → Rat
abbrev Family (dim : ι → Nat) := (i : ι) → Block (dim i)
abbrev Section (dim : ι → Nat) := (i : ι) → Fin (dim i) → Rat

def diagonal (A : Family dim) (x : Section dim) : Section dim := fun i => A i (x i)

def eigen {n : Nat} (T : Block n) (a : Rat) : Prop :=
  ∃ v : Fin n → Rat, (∃ j, v j ≠ 0) ∧ ∀ j, T v j = a * v j

def spectral (A : Family dim) (a : Rat) : Prop :=
  ∃ x : Section dim, (∃ i j, x i j ≠ 0) ∧ ∀ i j, diagonal A x i j = a * x i j

theorem localise {A : Family dim} {a : Rat} (e : spectral A a) :
    ∃ i, eigen (A i) a := by
  obtain ⟨x,⟨i,j,h⟩,hx⟩ := e
  exact ⟨i,x i,⟨j,h⟩,hx i⟩

theorem spectralUnion (A : Family dim) (z : ∀ i j, A i (fun _ => 0) j = 0)
    (a : Rat) : spectral A a ↔ ∃ i, eigen (A i) a := by
  classical
  refine ⟨localise, ?_⟩
  rintro ⟨i,v,⟨j,h⟩,hv⟩
  let x : Section dim := fun k => if e : k = i then e.symm ▸ v else fun _ => 0
  refine ⟨x,⟨i,j,by simpa [x] using h⟩, ?_⟩
  intro k r
  by_cases e : k = i
  · subst k
    simpa [diagonal,x] using hv r
  · simp [diagonal,x,e,z]

theorem spectralFloor {A : Family dim} {c : Rat}
    (floor : ∀ i a, eigen (A i) a → c ≤ a) {a : Rat} (e : spectral A a) :
    c ≤ a := by
  obtain ⟨i,h⟩ := localise e
  exact floor i a h

theorem noDiagonalZero {A : Family dim} {c : Rat} (pos : 0 < c)
    (floor : ∀ i a, eigen (A i) a → c ≤ a) : ¬ spectral A 0 :=
  fun h => Rat.not_le.mpr pos (spectralFloor floor h)

theorem unchangedAway (A B : Family dim) (x y : Section dim) (k : ι)
    (blocks : ∀ i, i ≠ k → A i = B i) (inputs : ∀ i, i ≠ k → x i = y i)
    (i : ι) (h : i ≠ k) : diagonal A x i = diagonal B y i := by
  unfold diagonal
  rw [blocks i h,inputs i h]

/-- Local form bounds add with exactly the same constant. -/
theorem sumFloor (s : List ι) (mass defect : ι → Rat) (c : Rat)
    (floor : ∀ i, i ∈ s → c * mass i ≤ defect i) :
    c * (s.map mass).sum ≤ (s.map defect).sum := by
  induction s with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Rat.mul_zero]
    exact Rat.le_refl
  | cons i t ih =>
    simp only [List.map_cons,List.sum_cons,Rat.mul_add]
    exact Rat.le_trans (Rat.add_le_add_right.mpr (floor i (by simp)))
      (Rat.add_le_add_left.mpr (ih (fun k hk => floor k (by simp [hk]))))

theorem noCancellation (s : List ι) (mass defect : ι → Rat) {c : Rat}
    (pos : 0 < c) (active : 0 < (s.map mass).sum)
    (floor : ∀ i, i ∈ s → c * mass i ≤ defect i) : 0 < (s.map defect).sum := by
  apply Rat.not_le.mp
  intro h
  exact Rat.not_le.mpr (Rat.mul_pos pos active) (Rat.le_trans (sumFloor s _ _ c floor) h)

/-- A signed residual is necessary here. Truncated subtraction would
erase the contradiction when the yield exceeds the budget. -/
theorem defectBudget {mass defect c : Rat} {degree yield : Nat}
    (floor : c * mass ≤ defect) (bound : defect ≤ (degree : Rat) - (yield : Rat)) :
    c * mass + (yield : Rat) ≤ (degree : Rat) :=
  Rat.le_sub_iff.mp (Rat.le_trans floor bound)

theorem trap {defect : Rat} {degree yield : Nat} (nonneg : 0 ≤ defect)
    (bound : defect ≤ (degree : Rat) - (yield : Rat)) (excess : degree < yield) :
    False :=
  Rat.not_le.mpr (Rat.natCast_lt_natCast.mpr excess)
    ((Rat.le_iff_sub_nonneg _ _).mpr (Rat.le_trans nonneg bound))

theorem coerciveTrap (s : List ι) (mass defect : ι → Rat) {c : Rat} {degree yield : Nat}
    (pos : 0 < c) (active : 0 < (s.map mass).sum)
    (floor : ∀ i, i ∈ s → c * mass i ≤ defect i)
    (bound : (s.map defect).sum ≤ (degree : Rat) - (yield : Rat))
    (saturated : degree ≤ yield) : False := by
  have h := defectBudget (sumFloor s mass defect c floor) bound
  have p := Rat.mul_pos pos active
  have le := Rat.natCast_le_natCast.mpr saturated
  have z : c * (s.map mass).sum + (yield : Rat) ≤ 0 + (yield : Rat) := by
    rw [Rat.zero_add]
    exact Rat.le_trans h le
  exact Rat.not_le.mpr p (Rat.add_le_add_right.mp z)

end Linear

namespace RatPoly
namespace Jets

/-! ## Taylor translation and simultaneous multiplicities

Horner substitution is performed in the polynomial ring itself. The ith
coefficient at X + a is the ith Hasse derivative at a. -/

def hor (z : P) (u : Seq) : Nat → P
  | 0 => 0
  | n+1 => K (u 0) + z * hor z (tl u) n

theorem hadd (z : P) (u v : Seq) (n : Nat) :
    hor z (fun i => u i + v i) n = hor z u n + hor z v n := by
  induction n generalizing u v with
  | zero => simp only [hor]; grind
  | succ n ih =>
    rw [hor,hor.eq_2 z u,hor.eq_2 z v,ka]
    change K (u 0) + K (v 0) + z * hor z (fun i => tl u i + tl v i) n = _
    rw [ih]
    grind

theorem hscale (z : P) (a : Rat) (u : Seq) (n : Nat) :
    hor z (fun i => a * u i) n = K a * hor z u n := by
  induction n generalizing u with
  | zero => simp only [hor]; grind
  | succ n ih =>
    rw [hor,hor.eq_2 z u,kk]
    change K a * K (u 0) + z * hor z (fun i => a * tl u i) n = _
    rw [ih]
    grind

theorem hstep (z : P) (u : Seq) (n : Nat) (h : u n = 0) :
    hor z u (n+1) = hor z u n := by
  induction n generalizing u with
  | zero => simp only [hor,h,kz]; grind
  | succ n ih =>
    rw [hor, hor.eq_2 z u,ih (tl u) h]

noncomputable def shift (a : Rat) (f : P) := hor (X + K a) f.c (deg f + 1)

theorem translate (a : Rat) (f : P) (n : Nat) (h : ∀ i, n ≤ i → f.c i = 0) :
    shift a f = hor (X + K a) f.c n := by
  let z := X + K a
  have stable (k d : Nat) (hd : k ≤ d) (hk : ∀ i, k ≤ i → f.c i = 0) :
      hor z f.c k = hor z f.c d := by
    induction d with
    | zero => have : k = 0 := by omega
              rw [this]
    | succ d ih =>
      by_cases e : k = d+1
      · rw [e]
      · rw [hstep z f.c d (hk d (by omega)),ih (by omega)]
  exact (stable _ (deg f + 1 + n) (by omega) (top f)).trans
    (stable n _ (by omega) h).symm

theorem shift_add (a : Rat) (f g : P) :
    shift a (f+g) = shift a f + shift a g := by
  let n := deg f + deg g + 1
  have hf : ∀ i, n ≤ i → f.c i = 0 := fun i h => top f i (by unfold n at h; omega)
  have hg : ∀ i, n ≤ i → g.c i = 0 := fun i h => top g i (by unfold n at h; omega)
  have hs : ∀ i, n ≤ i → (f+g).c i = 0 := by
    intro i h
    rw [ca,hf i h,hg i h,Rat.add_zero]
  rw [translate _ _ _ hs,translate _ _ _ hf,translate _ _ _ hg]
  exact hadd _ _ _ _

theorem shift_scale (a b : Rat) (f : P) :
    shift a (K b * f) = K b * shift a f := by
  rw [translate a (K b * f) (deg f + 1) (by
    intro i hi
    rw [km,top f i hi,Rat.mul_zero])]
  have h : (K b * f).c = fun i => b * f.c i := funext (km b f)
  rw [h,hscale]
  rfl

theorem shift_x (a : Rat) (f : P) :
    shift a (X * f) = (X + K a) * shift a f := by
  rw [translate a (X * f) (deg f + 1 + 1) (by
    intro i hi
    cases i with
    | zero => omega
    | succ i => rw [cx, top f i (by omega)])]
  rw [hor,cx0,kz, show tl (X * f).c = f.c from funext (cx f)]
  unfold shift
  grind

def line (a : Rat) := X - K a

theorem shift_line (a b : Rat) (f : P) :
    shift b (line a * f) = X * shift b f + K (b-a) * shift b f := by
  have e : line a * f = X*f + K (-a)*f := by unfold line; rw [kn]; grind
  rw [e,shift_add,shift_x,shift_scale,Rat.sub_eq_add_neg,ka]
  grind

theorem shift_same (a : Rat) (f : P) :
    shift a (line a * f) = X * shift a f := by
  rw [shift_line, Rat.sub_self, kz]
  grind

theorem hor_id (u : Seq) (n : Nat) (h : ∀ i, n ≤ i → u i = 0) :
    ∀ i, (hor X u n).c i = u i := by
  induction n generalizing u with
  | zero => intro i; rw [hor,cz,h i (by omega)]
  | succ n ih =>
    intro i
    rw [hor,ca]
    cases i with
    | zero => rw [cx0,Rat.add_zero]; rfl
    | succ i =>
      rw [cx,ih (tl u) (fun j hj => h _ (by omega))]
      simp [Rat.zero_add,tl]

theorem remainder (a : Rat) (u : Seq) (n : Nat) :
    ∃ q : P, hor X u n = line a * q + K ((hor (X + K a) u n).c 0) := by
  induction n generalizing u with
  | zero => exact ⟨0,by rw [hor,hor,cz,kz]; grind⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih (tl u)
    let r := (hor (X + K a) (tl u) n).c 0
    refine ⟨X*q + K r, ?_⟩
    rw [hor,hor,hq,ca,show ∀ f g : P, (f*g).c 0 = f.c 0*g.c 0 from fun _ _ => rfl]
    rw [ca,show X.c 0 = 0 from rfl,Rat.zero_add]
    change _ = _ + K (u 0 + a*r)
    rw [ka,kk]
    unfold line r
    grind

def vanishes (f : P) (a : Rat) (m : Nat) := ∀ i, i < m → (shift a f).c i = 0

theorem peel {a : Rat} {f : P} {m : Nat} (h : vanishes f a (m+1)) :
    ∃ q : P, f = line a * q ∧ vanishes q a m := by
  obtain ⟨q,hq⟩ := remainder a f.c (deg f + 1)
  have ef : hor X f.c (deg f + 1) = f := RatPoly.ext (hor_id _ _ (top f))
  rw [ef,show (hor (X + K a) f.c (deg f + 1)).c 0 = 0 from h 0 (by omega),kz] at hq
  have e : f = line a * q := by grind
  refine ⟨q,e,fun i hi => ?_⟩
  have z := h (i+1) (by omega)
  rwa [e,shift_same,cx] at z

theorem keep {a b : Rat} (h : b ≠ a) {q : P} {m : Nat}
    (v : vanishes (line a * q) b m) : vanishes q b m := by
  have nz : b - a ≠ 0 := by
    intro e
    have he := Rat.sub_add_cancel (a := b) (b := a)
    rw [e,Rat.zero_add] at he
    exact h he.symm
  intro i hi
  have eq := v i hi
  rw [shift_line,ca,km] at eq
  have z : (X * shift b q).c i = 0 := by
    clear eq
    induction i with
    | zero => exact cx0 _
    | succ i ih =>
      rw [cx]
      have e := v i (by omega)
      rw [shift_line,ca,km,ih (by omega),Rat.zero_add] at e
      exact (Rat.mul_eq_zero.mp e).resolve_left nz
  rw [z,Rat.zero_add] at eq
  exact (Rat.mul_eq_zero.mp eq).resolve_left nz

theorem strip {f : P} {a : Rat} {m : Nat} (h : vanishes f a m) :
    ∃ q : P, f = line a ^ m * q ∧
      ∀ b, b ≠ a → ∀ n, vanishes f b n → vanishes q b n := by
  induction m generalizing f with
  | zero => exact ⟨f, by rw [pz]; grind, fun _ _ _ v => v⟩
  | succ m ih =>
    obtain ⟨p,rfl,hp⟩ := peel h
    obtain ⟨q,e,hq⟩ := ih hp
    exact ⟨q,by rw [e,ps]; grind,fun b hb n v => hq b hb n (keep hb v)⟩

theorem shift_power (a : Rat) (n : Nat) (q : P) :
    shift a (line a ^ n * q) = X ^ n * shift a q := by
  induction n with
  | zero => rw [pz,pz]; grind
  | succ n ih =>
    rw [ps,ps,show line a ^ n * line a * q = line a * (line a ^ n * q) by grind,
      shift_same,ih]
    grind

theorem low (m : Nat) (q : P) : ∀ i, i < m → (X ^ m * q).c i = 0 := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [ps,show X ^ m * X * q = X * (X ^ m * q) by grind]
    intro i hi
    cases i with
    | zero => exact cx0 _
    | succ i => rw [cx,ih i (by omega)]

theorem taylorDvd (f : P) (a : Rat) (m : Nat) :
    vanishes f a m ↔ X ^ m ∣ shift a f := by
  constructor
  · intro h
    obtain ⟨q,rfl,_⟩ := strip h
    exact ⟨shift a q,shift_power a m q⟩
  · rintro ⟨q,hq⟩ i hi
    rw [hq]
    exact low m q i hi

theorem factorDvd (f : P) (a : Rat) (m : Nat) :
    vanishes f a m ↔ line a ^ m ∣ f := by
  constructor
  · intro h
    obtain ⟨q,hq,_⟩ := strip h
    exact ⟨q,hq⟩
  · rintro ⟨q,rfl⟩
    exact (taylorDvd _ _ _).mpr ⟨shift a q,shift_power a m q⟩

theorem lineLead (a : Rat) : (line a).c 1 ≠ 0 := by
  simp [line,X,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero]

theorem lineDegree (a : Rat) : deg (line a) = 1 := by
  apply exactDeg _ (lineLead a)
  intro i hi
  simp [line,X,show i ≠ 1 by omega,show i ≠ 0 by omega,Rat.sub_self]

theorem ceiling (s : List Rat) (m : Rat → Nat) (hd : s.Nodup)
    {f : P} (nf : f ≠ 0) (hv : ∀ a, a ∈ s → vanishes f a (m a)) :
    (s.map m).sum ≤ deg f := by
  induction s generalizing f with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
    obtain ⟨q,e,v⟩ := strip (hv a (by simp))
    have nq : q ≠ 0 := by
      intro z
      rw [e,z,mc,zm] at nf
      contradiction
    have hq := ih ht nq (by
      intro b hb
      exact v b (fun he => ha (he ▸ hb)) _ (hv b (by simp [hb])))
    have nl := witness (lineLead a)
    rw [List.map_cons,List.sum_cons,e,dm (nzp nl _) nq,dp nl,lineDegree,Nat.mul_one]
    exact Nat.add_le_add_left hq _

theorem uniform (s : List Rat) (hd : s.Nodup) {f : P} {m d : Nat}
    (nf : f ≠ 0) (budget : deg f ≤ d) (hv : ∀ a, a ∈ s → vanishes f a m) :
    s.length * m ≤ d := by
  have count : (s.map (fun _ => m)).sum = s.length * m := by
    clear hd hv
    induction s with
    | nil => simp
    | cons a s ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.succ_mul]
                     omega
  rw [← count]
  exact Nat.le_trans (ceiling s (fun _ => m) hd nf hv) budget

/-- One row for each site and each order strictly below its target. -/
def rows (s : List Rat) (m : Rat → Nat) : List (Rat × Nat) :=
  s.flatMap fun a => (List.range (m a)).map fun i => (a,i)

theorem rowsLength (s : List Rat) (m : Rat → Nat) : (rows s m).length = (s.map m).sum := by
  induction s with
  | nil => rfl
  | cons a t ih => simp [rows] at ih ⊢

theorem rowMem {s : List Rat} {m : Rat → Nat} {a : Rat} {i : Nat}
    (ha : a ∈ s) (hi : i < m a) : (a,i) ∈ rows s m := by
  apply List.mem_flatMap.mpr
  exact ⟨a,ha,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩

/-- Every row reads a translate of the same coefficient vector u. -/
def Ev (rs : List (Rat × Nat)) (M : Nat) (u : Seq) (j : Nat) : Rat :=
  let r := (rs[j]?).getD (0,0)
  (hor (X + K r.1) u M).c r.2

theorem evAdd (rs : List (Rat × Nat)) (M : Nat) (u v : Seq) (j : Nat) :
    Ev rs M (fun i => u i + v i) j = Ev rs M u j + Ev rs M v j := by
  simp only [Ev,hadd,ca]

theorem evScale (rs : List (Rat × Nat)) (M : Nat) (b : Rat) (u : Seq) (j : Nat) :
    Ev rs M (fun i => b * u i) j = b * Ev rs M u j := by
  simp only [Ev,hscale,km]

theorem globalSection (s : List Rat) (m : Rat → Nat) (d : Nat)
    (room : (s.map m).sum < d+1) :
    ∃ f : P, f ≠ 0 ∧ deg f ≤ d ∧ ∀ a, a ∈ s → vanishes f a (m a) := by
  let rs := rows s m
  have lt : rs.length < d+1 := by rw [show rs.length = _ from rowsLength s m]; exact room
  obtain ⟨v,sup,⟨k,nk⟩,hv⟩ :=
    Linear.kernel (Ev rs (d+1)) (evAdd rs _) (evScale rs _) lt
  let f : P := ⟨v,d,sup⟩
  refine ⟨f,witness (i := k) nk,dle sup,?_⟩
  intro a ha i hi
  have mem : (a,i) ∈ rs := rowMem ha hi
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp mem
  have eq := hv j hj
  simp only [Ev,List.getElem?_eq_getElem hj,e,Option.getD_some] at eq
  rw [translate a f (d+1) sup]
  exact eq

theorem coupledCriterion (s : List Rat) (m : Rat → Nat) (hd : s.Nodup) (d : Nat) :
    (∃ f : P, f ≠ 0 ∧ deg f ≤ d ∧ ∀ a, a ∈ s → vanishes f a (m a)) ↔
      (s.map m).sum < d+1 := by
  refine ⟨?_,globalSection s m d⟩
  rintro ⟨f,nf,df,hv⟩
  exact Nat.lt_succ_of_le (Nat.le_trans (ceiling s m hd nf hv) df)

theorem sharp (s : List Rat) (m : Rat → Nat) (hd : s.Nodup) :
    ∃ f : P, f ≠ 0 ∧ deg f = (s.map m).sum ∧ ∀ a, a ∈ s → vanishes f a (m a) := by
  obtain ⟨f,nf,df,hv⟩ := globalSection s m _ (Nat.lt_succ_self _)
  exact ⟨f,nf,Nat.le_antisymm df (ceiling s m hd nf hv),hv⟩

/-- The unused degree is a concrete nonnegative defect, with both
subtractions taken in the ordered field. -/
theorem residual (s : List Rat) (m : Rat → Nat) (hd : s.Nodup) {d : Nat} {f : P}
    (nf : f ≠ 0) (budget : deg f ≤ d) (hv : ∀ a, a ∈ s → vanishes f a (m a)) :
    0 ≤ (d : Rat) - (deg f : Rat) ∧
    (d : Rat) - (deg f : Rat) ≤ (d : Rat) - ((s.map m).sum : Rat) := by
  refine ⟨(Rat.le_iff_sub_nonneg _ _).mp (Rat.natCast_le_natCast.mpr budget),?_⟩
  rw [Rat.sub_eq_add_neg,Rat.sub_eq_add_neg,Rat.add_le_add_left,Rat.neg_le_neg_iff]
  exact Rat.natCast_le_natCast.mpr (ceiling s m hd nf hv)

theorem separation {ι : Type} {dim : ι → Nat} {A : Linear.Family dim} {c : Rat}
    (pos : 0 < c) (floor : ∀ i a, Linear.eigen (A i) a → c ≤ a)
    (s : List Rat) (m : Rat → Nat) (hd : s.Nodup) (d : Nat)
    (room : (s.map m).sum < d+1) :
    ¬ Linear.spectral A 0 ∧
    ∃ f : P, f ≠ 0 ∧ (s.map m).sum ≤ deg f ∧ deg f ≤ d ∧
      ∀ a, a ∈ s → X ^ m a ∣ shift a f := by
  obtain ⟨f,nf,df,hv⟩ := globalSection s m d room
  exact ⟨Linear.noDiagonalZero pos floor, f,nf,ceiling s m hd nf hv,df,
    fun a ha => (taylorDvd f a _).mp (hv a ha)⟩

end Jets
end RatPoly

/-! ## Taylor divisibility and multiplicities over prime residue fields

The generic argument uses ascending natural coefficients and exact
division by monic linear factors before passing to residues. -/
namespace Curves

/-- Ascending coefficients. We delay reduction to the final residue. -/
def value (x : Nat) : List Nat → Nat
  | [] => 0
  | c::q => c + x * value x q

/-- Quotient on dividing by X-x. -/
def lower (x : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | _::c::q => value x (c::q) :: lower x (c::q)

theorem lower_length (x : Nat) (q : List Nat) :
    (lower x q).length = q.length - 1 := by
  induction q with
  | nil => rfl
  | cons c q ih =>
    cases q with
    | nil => rfl
    | cons d q => simp [lower, ih]

theorem lower_lead (x : Nat) (q : List Nat) (h : 1 < q.length) :
    (lower x q).getLast? = q.getLast? := by
  induction q with
  | nil => simp at h
  | cons c q ih =>
    cases q with
    | nil => simp at h
    | cons d q =>
      cases q with
      | nil => simp [lower, value]
      | cons e q =>
        have h' := ih (by simp)
        simpa [lower] using h'

theorem difference (a b : Nat) (q : List Nat) :
    value b q + a * value b (lower a q) = value a q + b * value b (lower a q) := by
  induction q with
  | nil => simp [lower, value]
  | cons c q ih =>
    cases q with
    | nil => simp [lower, value]
    | cons d q =>
      change c + b * value b (d::q) + a * (value a (d::q) + b * value b (lower a (d::q))) =
        c + a * value a (d::q) + b * (value a (d::q) + b * value b (lower a (d::q)))
      have ht := congrArg (fun z => b*z) ih
      grind

theorem interchangeable (a b : Nat) (q : List Nat) :
    value b (lower a q) = value a (lower b q) := by
  induction q with
  | nil => rfl
  | cons c q ih =>
    cases q with
    | nil => rfl
    | cons d q =>
      change value a (d::q) + b * value b (lower a (d::q)) =
        value b (d::q) + a * value a (lower b (d::q))
      rw [← ih]
      exact (difference a b _).symm

theorem commute (a b : Nat) (q : List Nat) :
    lower b (lower a q) = lower a (lower b q) := by
  induction q with
  | nil => rfl
  | cons c q ih =>
    cases q with
    | nil => rfl
    | cons d q =>
      cases q with
      | nil => rfl
      | cons e q =>
        change value b (lower a (d::e::q)) :: lower b (lower a (d::e::q)) =
          value a (lower b (d::e::q)) :: lower a (lower b (d::e::q))
        rw [interchangeable, ih]

def Trial (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, 1 < d → d < p → ¬ d ∣ p

theorem coprime_small {p d : Nat} (hp : Trial p) (hd : 0 < d) (hlt : d < p) :
    p.Coprime d := by
  have hpos := Nat.gcd_pos_of_pos_left d (show 0 < p by omega)
  have hle := Nat.le_of_dvd hd (Nat.gcd_dvd_right p d)
  have h := Nat.gcd_dvd_left p d
  unfold Nat.Coprime
  by_cases h1 : 1 < p.gcd d
  · exact False.elim (hp.2 _ h1 (by omega) h)
  omega

theorem preserve_root {p a b : Nat} (hp : Trial p) (ha : a < p) (hb : b < p)
    (hne : a ≠ b) (q : List Nat) (za : p ∣ value a q) (zb : p ∣ value b q) :
    p ∣ value b (lower a q) := by
  have h := difference a b q
  rcases Nat.lt_or_gt_of_ne hne with hlt|hlt
  · apply (coprime_small (d := b-a) hp (by omega) (by omega)).dvd_of_dvd_mul_left
    rw [Nat.sub_mul, show b * value b (lower a q) - a * value b (lower a q) =
      value b q - value a q by omega]
    exact Nat.dvd_sub zb za
  · apply (coprime_small (d := a-b) hp (by omega) (by omega)).dvd_of_dvd_mul_left
    rw [Nat.sub_mul, show a * value b (lower a q) - b * value b (lower a q) =
      value a q - value b q by omega]
    exact Nat.dvd_sub za zb

/-- Successive remainders give the coefficients of F(a+T). -/
def vanish (p a : Nat) : Nat → List Nat → Prop
  | 0, _ => True
  | m+1, q => p ∣ value a q ∧ vanish p a m (lower a q)

theorem preserve_order {p a b : Nat} (hp : Trial p) (ha : a < p) (hb : b < p)
    (hne : a ≠ b) (m : Nat) (q : List Nat) (za : p ∣ value a q)
    (zb : vanish p b m q) : vanish p b m (lower a q) := by
  induction m generalizing q with
  | zero => trivial
  | succ m ih =>
    obtain ⟨hbq,hb'⟩ := zb
    change p ∣ value b (lower a q) ∧ vanish p b m (lower b (lower a q))
    rw [commute]
    exact ⟨preserve_root hp ha hb hne _ za hbq,
        ih _ (preserve_root hp hb ha (Ne.symm hne) _ hbq za) hb'⟩

def nonzeroLead (p : Nat) (q : List Nat) : Prop :=
  ∃ u, q.getLast? = some u ∧ ¬ p ∣ u

theorem root_length {p a : Nat} {q : List Nat}
    (hn : nonzeroLead p q) (hr : p ∣ value a q) : 1 < q.length := by
  obtain ⟨u,hu,hp⟩ := hn
  cases q with
  | nil => simp at hu
  | cons c q =>
    cases q with
    | nil =>
      simp at hu
      subst c
      exact False.elim (hp (by simpa [value] using hr))
    | cons d q => simp

def vanishesOn (p : Nat) (s : List (Nat × Nat)) (q : List Nat) : Prop :=
  ∀ z ∈ s, z.1 < p ∧ vanish p z.1 z.2 q

theorem remove_site {p a : Nat} (hp : Trial p) (ha : a < p)
    {s : List (Nat × Nat)} (hf : a ∉ s.map Prod.fst)
    (m : Nat) (q : List Nat) (hn : nonzeroLead p q) (hz : vanish p a m q)
    (hs : vanishesOn p s q) :
    ∃ r, nonzeroLead p r ∧ vanishesOn p s r ∧ r.length + m = q.length := by
  induction m generalizing q with
  | zero => exact ⟨q,hn,hs,rfl⟩
  | succ m ih =>
    obtain ⟨hz,hz'⟩ := hz
    have hlen := root_length hn hz
    have hn' : nonzeroLead p (lower a q) := by
      unfold nonzeroLead
      rw [lower_lead _ _ hlen]
      exact hn
    have hs' : vanishesOn p s (lower a q) := by
      intro z hmem
      obtain ⟨hb,hb'⟩ := hs z hmem
      have hne : a ≠ z.1 := fun e => hf (List.mem_map.mpr ⟨z,hmem,e.symm⟩)
      exact ⟨hb,preserve_order hp ha hb hne _ _ hz hb'⟩
    obtain ⟨r,hr,hr',he⟩ := ih _ hn' hz' hs'
    rw [lower_length] at he
    exact ⟨r,hr,hr',by omega⟩

theorem order_ceiling {p : Nat} (hp : Trial p) (s : List (Nat × Nat))
    (hd : (s.map Prod.fst).Nodup) (q : List Nat) (hn : nonzeroLead p q)
    (hs : vanishesOn p s q) : (s.map Prod.snd).sum < q.length := by
  induction s generalizing q with
  | nil =>
    cases q with
    | nil => simp [nonzeroLead] at hn
    | cons => simp
  | cons z s ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    obtain ⟨ha,hz⟩ := hs z (by simp)
    obtain ⟨r,hr,hr',he⟩ := remove_site hp ha hd.1 _ _ hn hz
      (fun t ht => hs t (by simp [ht]))
    have hb := ih hd.2 r hr hr'
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The first n Taylor coefficients at a, computed without factorials.
Extra coefficients beyond the degree are zero. -/
def expansion (a : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | n+1, q => value a q :: expansion a n (lower a q)

theorem taylor_identity (a t n : Nat) (q : List Nat) (hl : q.length ≤ n) :
    value t (expansion a n q) = value (a+t) q := by
  induction n generalizing q with
  | zero =>
    cases q with
    | nil => rfl
    | cons => simp at hl
  | succ n ih =>
    have h := difference a (a+t) q
    rw [Nat.add_mul] at h
    rw [expansion, value, ih (lower a q) (by rw [lower_length]; omega)]
    omega

/-- In ascending order multiplication by T^m prefixes exactly m zeroes. -/
def shiftDivides (p a m : Nat) (q : List Nat) : Prop :=
  ∃ r : List Nat, (expansion a (m+q.length) q).map (· % p) =
    List.replicate m 0 ++ r

theorem expansion_iff (p a m n : Nat) (q : List Nat) (h : m ≤ n) :
    (∃ r : List Nat, (expansion a n q).map (· % p) = List.replicate m 0 ++ r) ↔
      vanish p a m q := by
  induction m generalizing n q with
  | zero => simp [vanish]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [expansion, List.map_cons, List.replicate_succ, List.cons_append,
        List.cons.injEq, vanish, Nat.dvd_iff_mod_eq_zero]
      rw [← ih n (lower a q) (by omega)]
      simp only [exists_and_left]

theorem shift_iff (p a m : Nat) (q : List Nat) :
    shiftDivides p a m q ↔ vanish p a m q :=
  expansion_iff _ _ _ _ _ (by omega)

theorem multiplicity_ceiling {p d : Nat} (hp : Trial p) (s : List (Nat × Nat))
    (hd : (s.map Prod.fst).Nodup) (q : List Nat) (hn : nonzeroLead p q)
    (hb : q.length ≤ d+1)
    (hs : ∀ z ∈ s, z.1 < p ∧ shiftDivides p z.1 z.2 q) :
    (s.map Prod.snd).sum ≤ d := by
  have h := order_ceiling hp s hd q hn (fun z hz =>
    ⟨(hs z hz).1,(shift_iff ..).mp (hs z hz).2⟩)
  omega

theorem uniform_ceiling {p d m : Nat} (hp : Trial p) (s : List Nat)
    (hd : s.Nodup) (q : List Nat) (hn : nonzeroLead p q) (hb : q.length ≤ d+1)
    (hs : ∀ a ∈ s, a < p ∧ shiftDivides p a m q) : s.length * m ≤ d := by
  let t := s.map fun a => (a,m)
  have ht : (t.map Prod.fst).Nodup := by simpa [t,List.map_map, Function.comp_def] using hd
  have he : (t.map Prod.snd).sum = s.length * m := by
    unfold t
    clear ht hd hs
    induction s with
    | nil => simp
    | cons a s ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul, ih]
      omega
  rw [← he]
  apply multiplicity_ceiling hp t ht q hn hb
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact hs a ha

end Curves

/-! ## Two-sided polynomial certificates for odd-degree double covers

Coefficients are stored in descending order. All computations take place
on canonical residues. Each twist has its own polynomial and its own
division trace. The two upper bounds combine by the fibre identity. -/
namespace Curves

/-- The disjoint Frobenius blocks indexed by (i,j) have exponents i + pj. -/
def block (p : Nat) (q : List Nat) (i j : Nat) : Nat :=
  (q.reverse[i + p*j]?).getD 0

theorem block_unique {p i j k l : Nat} (hi : i < p) (hk : k < p)
    (e : i + p*j = k + p*l) : i = k ∧ j = l := by
  have u := congrArg (fun z => z % p) e
  have v := congrArg (fun z => z / p) e
  have hp : 0 < p := by omega
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at u
  simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hk,
    Nat.zero_add] at v
  exact ⟨u,v⟩

/-- Flatten a family of coefficient blocks of width p. The j-th column
represents the coefficients of g_j in the sum of g_j(X) X^(pj). -/
def flatten (p : Nat) (c : Nat → Nat → Nat) (n : Nat) :=
  c (n % p) (n / p) % p

theorem block_recovery {p i : Nat} (hi : i < p) (j : Nat) (c : Nat → Nat → Nat) :
    flatten p c (i+p*j) = c i j % p := by
  have hp : 0 < p := by omega
  simp only [flatten, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi, Nat.zero_add]

theorem frobenius_separation {p i j : Nat} (hi : i < p) (c : Nat → Nat → Nat)
    (hn : c i j % p ≠ 0)
    (ht : ∀ k l, k < p → i + p*j < k + p*l → c k l % p = 0) :
    flatten p c (i + p*j) ≠ 0 ∧ ∀ n, i + p*j < n → flatten p c n = 0 := by
  rw [block_recovery hi]
  refine ⟨hn,fun n h => ht _ _ (Nat.mod_lt n (by omega)) ?_⟩
  rwa [Nat.mod_add_div]

/-- The leading monomial survives regrouping, and no higher block contributes. -/
theorem block_leading {p : Nat} (hp : 1 < p) (q : List Nat) (h : q.head? = some 1) :
    let d := q.length - 1
    d % p < p ∧ block p q (d%p) (d/p) = 1 ∧
      ∀ i j, d < i + p*j → block p q i j = 0 := by
  cases q with
  | nil => simp at h
  | cons a q =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst a
    simp only [List.length_cons, Nat.add_sub_cancel]
    refine ⟨Nat.mod_lt _ (by omega), ?_, ?_⟩
    · unfold block
      rw [Nat.mod_add_div, List.getElem?_reverse' (j := 0) (by simp)]
      rfl
    · intro i j hlt
      unfold block
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

/-- Multiplication by X - a. The carry is the previous coefficient. -/
def linear (p a : Nat) : Nat → List Nat → List Nat
  | c, [] => [(p-a)*c % p]
  | c, b::bs => (b + (p-a)*c) % p :: linear p a b bs

def product (p : Nat) : List Nat → List Nat
  | [] => [1]
  | a::s => linear p a 0 (product p s)

def triples (s : List Nat) := s.flatMap fun x => [x,x,x]

def auxiliary (p : Nat) (s : List Nat) := product p (triples s)

/-- Horner evaluation in F_p[T]/(T^3) with X mapped to a + T. -/
def jet (p a : Nat) (q : List Nat) : Nat × Nat × Nat :=
  q.foldl (fun (u,v,w) b => ((u*a+b)%p, (v*a+u)%p, (w*a+v)%p)) (0,0,0)

/-- Synthetic division by X - a, appending the remainder to the quotient. -/
def horner (p a : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | u, b::bs => let v := (u*a+b)%p; v :: horner p a v bs

theorem horner_length (p a : Nat) (q : List Nat) (u : Nat) :
    (horner p a u q).length = q.length := by
  induction q generalizing u with
  | nil => rfl
  | cons b bs ih => simp [horner, ih]

/-- Check that each required linear factor divides in sequence and that
the residual polynomial has a non-zero leading coefficient. -/
def dividesAll (p : Nat) : List Nat → List Nat → Bool
  | [], q => q.head? == some 1
  | a::s, q =>
    let r := horner p a 0 q
    r.getLast? == some 0 && dividesAll p s r.dropLast

theorem division_bound (p : Nat) (s q : List Nat) (h : dividesAll p s q = true) :
    s.length < q.length := by
  induction s generalizing q with
  | nil => cases q <;> simp_all [dividesAll]
  | cons a s ih =>
    simp only [dividesAll, Bool.and_eq_true] at h
    have hq := ih _ h.2
    rw [List.length_dropLast, horner_length] at hq
    rw [List.length_cons]
    omega

theorem triples_length (s : List Nat) : (triples s).length = 3*s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    unfold triples at *
    simp [ih, Nat.mul_add]

theorem triple_ceiling (p : Nat) (s q : List Nat)
    (h : dividesAll p (triples s) q = true) : 3*s.length ≤ q.length - 1 := by
  have b := division_bound _ _ _ h
  rw [triples_length] at b
  omega

/-- y^2 = u (x^e - bx), where u is 1 or a quadratic non-residue. -/
def rhs (p e b u x : Nat) := (u * (x^e + (p - b%p)*x)) % p

def fibre (p e b u x : Nat) :=
  ((List.range p).filter fun y => y*y % p == rhs p e b u x).length

def count (p e b u : Nat) := 1 + ((List.range p).map (fibre p e b u)).sum

def splitAt (p e b u x : Nat) := decide ((rhs p e b u x)^((p-1)/2) % p = 1)
def branchAt (p e b u x : Nat) := decide (rhs p e b u x = 0)
def sites (p e b u : Nat) := (List.range p).filter (splitAt p e b u)

def fibreTest (p e b u : Nat) : Bool :=
  ((List.range p).filter (branchAt p e b u)).length == 3 &&
    (List.range p).all fun x =>
      fibre p e b u x == (if branchAt p e b u x then 1 else 0) +
        (if splitAt p e b u x then 2 else 0)

theorem fibre_count {p e b u : Nat} (h : fibreTest p e b u = true) :
    count p e b u = 4 + 2*(sites p e b u).length := by
  simp only [fibreTest, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have aux (s : List Nat) (sub : ∀ x ∈ s, x ∈ List.range p) :
      (s.map (fibre p e b u)).sum = (s.filter (branchAt p e b u)).length +
        2*(s.filter (splitAt p e b u)).length := by
    induction s with
    | nil => rfl
    | cons x t ih =>
      rw [List.map_cons,List.sum_cons,h.2 x (sub x (by simp)),
        ih (fun y hy => sub y (by simp [hy])),List.filter_cons,List.filter_cons]
      split <;> split <;> (try simp only [List.length_cons]) <;> omega
  unfold count sites
  rw [aux _ (fun _ hx => hx),h.1]
  omega

def complements (p e b v : Nat) := (List.range p).all fun x =>
  fibre p e b 1 x + fibre p e b v x == 2

theorem twist_total {p e b v : Nat} (h : complements p e b v = true) :
    count p e b 1 + count p e b v = 2*(p+1) := by
  simp only [complements, List.all_eq_true, beq_iff_eq] at h
  have aux (s : List Nat) (sub : ∀ x ∈ s, x ∈ List.range p) :
      (s.map (fibre p e b 1)).sum + (s.map (fibre p e b v)).sum = 2*s.length := by
    induction s with
    | nil => rfl
    | cons x t ih =>
      have a := h x (sub x (by simp))
      have bnd := ih (fun y hy => sub y (by simp [hy]))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have z := aux (List.range p) (fun _ hx => hx)
  rw [List.length_range] at z
  unfold count
  omega

def primeTest (p : Nat) := 2 < p ∧
  ((List.range p).all fun a => a < 2 || p % a != 0) = true

instance (p : Nat) : Decidable (primeTest p) := by unfold primeTest; infer_instance

theorem no_proper_factor {p : Nat} (h : primeTest p) {a : Nat} (ha : 1 < a)
    (hb : a < p) : ¬ a ∣ p := by
  have hx := List.all_eq_true.mp h.2 a (List.mem_range.mpr hb)
  simp [show ¬a < 2 by omega] at hx
  exact fun hd => hx (Nat.mod_eq_zero_of_dvd hd)

theorem trial_of_primeTest {p : Nat} (h : primeTest p) : Trial p :=
  ⟨Nat.le_of_lt h.1,fun _ ha hb => no_proper_factor h ha hb⟩

def tripleTest (p a : Nat) (q : List Nat) : Bool :=
  value a q % p == 0 && value a (lower a q) % p == 0 &&
    value a (lower a (lower a q)) % p == 0

theorem triple_sound {p a : Nat} {q : List Nat} (h : tripleTest p a q = true) :
    shiftDivides p a 3 q := by
  simp only [tripleTest, Bool.and_eq_true, beq_iff_eq] at h
  rw [shift_iff]
  exact ⟨Nat.dvd_of_mod_eq_zero h.1.1, Nat.dvd_of_mod_eq_zero h.1.2,
    Nat.dvd_of_mod_eq_zero h.2, trivial⟩

/-! ### Construction without a list of points

Form the character equation f^((p-1)/2) - 1 in ascending order. Run
bounded Euclidean reduction in descending order against X^p - X, then
cube the monic output. Fuel exhaustion returns the empty polynomial,
which cannot pass the leading coefficient check. Soundness of the
certificates is independent of correctness of this search procedure. -/

def plusMod (p : Nat) : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)%p :: plusMod p xs ys

def scaleMod (p a : Nat) (f : List Nat) := f.map fun x => a*x%p

def mulMod (p : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | x::xs, g => plusMod p (scaleMod p x g) (0 :: mulMod p xs g)

def powMod (p : Nat) (f : List Nat) : Nat → List Nat
  | 0 => [1]
  | n+1 => mulMod p f (powMod p f n)

def trim (f : List Nat) := f.dropWhile (· == 0)

def unitLead (p : Nat) (f : List Nat) :=
  scaleMod p ((f.headD 0)^(p-2)%p) f

def reduceMod (p : Nat) (g : List Nat) : Nat → List Nat → List Nat
  | 0, f => f
  | n+1, f =>
    if f.length < g.length then f
    else reduceMod p g n (trim (plusMod p f (scaleMod p (p-f.headD 0) g)))

def euclid (p : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | n+1, f, g =>
    if g.isEmpty then unitLead p f
    else euclid p n g (reduceMod p (unitLead p g) f.length f)

def sectionPoly (p e b u : Nat) : List Nat :=
  let f := scaleMod p u (plusMod p [0,p-b%p] (List.replicate e 0 ++ [1]))
  let h := plusMod p (powMod p f ((p-1)/2)) [p-1]
  let field := [1] ++ List.replicate (p-2) 0 ++ [p-1,0]
  let g := euclid p (p+3) (trim h.reverse) field
  (powMod p g.reverse 3).reverse

/-- Each side verifies the number of exceptional points (three ramification
points and infinity), the Hasse jets and an independent division trace. -/
def side (p e b u H : Nat) : Prop :=
  let s := sites p e b u
  let q := sectionPoly p e b u
  fibreTest p e b u = true ∧ q.head? = some 1 ∧
    (s.all fun a => jet p a q == (0,0,0)) = true ∧
    q = auxiliary p s ∧ dividesAll p (triples s) q = true ∧
    (s.all fun a => tripleTest p a q.reverse) = true ∧
    2*(q.length-1) + 9 ≤ 3*(p+H)

instance (p e b u H : Nat) : Decidable (side p e b u H) := by
  unfold side
  dsimp only
  infer_instance

theorem side_upper {p e b u H : Nat} (hp : primeTest p) (h : side p e b u H) :
    count p e b u ≤ p+1+H := by
  obtain ⟨hf,hn,_,_,_,hd,hb⟩ := h
  have hc := fibre_count hf
  have hs : (sites p e b u).Nodup := List.Pairwise.filter _ List.nodup_range
  have hz : nonzeroLead p (sectionPoly p e b u).reverse := by
    refine ⟨1,by simpa using hn,?_⟩
    intro h1
    have h2 := Nat.le_of_dvd (show 0 < 1 by decide) h1
    have := hp.1
    omega
  have ht := uniform_ceiling (m := 3) (trial_of_primeTest hp) _ hs _ hz
    (d := (sectionPoly p e b u).length - 1)
    (by rw [List.length_reverse]; omega)
    (fun a ha => ⟨List.mem_range.mp (List.mem_filter.mp ha).1,
      triple_sound (List.all_eq_true.mp hd a ha)⟩)
  omega

def checked (p e b v H : Nat) : Prop :=
  primeTest p ∧ ((e-1)*b % p ≠ 0 ∧ v^((p-1)/2) % p = p-1) ∧ H^2 ≤ 4*p ∧
  complements p e b v = true ∧
  side p e b 1 H ∧ side p e b v H

instance (p e b v H : Nat) : Decidable (checked p e b v H) := by
  unfold checked
  infer_instance

theorem nonzero_sections {p e b v H : Nat} (h : checked p e b v H)
    {u : Nat} (hu : u = 1 ∨ u = v) :
    let q := sectionPoly p e b u
    let d := q.length - 1
    d % p < p ∧ block p q (d%p) (d/p) = 1 ∧
      ∀ i j, d < i + p*j → block p q i j = 0 := by
  obtain ⟨⟨hp,_⟩,_,_,_,h₁,h₂⟩ := h
  apply block_leading (by omega)
  rcases hu with rfl|rfl
  · exact h₁.2.1
  · exact h₂.2.1

def bracket (p e b : Nat) : Prop :=
  ((count p e b 1 : Int) - (p+1 : Nat)).natAbs ^ 2 ≤ 4*p

theorem twist_bracket {p e b v H : Nat} (h : checked p e b v H) :
    bracket p e b := by
  obtain ⟨hp,_,hs,ht,h₁,h₂⟩ := h
  have total := twist_total ht
  have hU := side_upper hp h₁
  have hT := side_upper hp h₂
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) 2) hs

section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem certificate5 : checked 5 3 1 2 4 := by decide +kernel
theorem certificate7 : checked 7 3 25 3 5 := by decide +kernel
theorem certificate11 : checked 11 3 25 2 6 := by decide +kernel
theorem certificate13 : checked 13 3 25 2 7 := by decide +kernel
theorem certificate17 : checked 17 3 25 3 8 := by decide +kernel
theorem certificate19 : checked 19 3 25 2 8 := by decide +kernel
theorem certificate23 : checked 23 3 25 5 9 := by decide +kernel
theorem quintic7 : checked 7 5 1 3 5 := by decide +kernel
theorem quintic11 : checked 11 5 1 2 6 := by decide +kernel

theorem exact_counts :
    count 5 3 1 1 = 8 ∧ count 7 3 25 1 = 8 ∧ count 11 3 25 1 = 12 ∧
    count 13 3 25 1 = 20 ∧ count 17 3 25 1 = 20 ∧ count 19 3 25 1 = 20 ∧
    count 23 3 25 1 = 24 ∧ count 7 5 1 1 = 8 ∧ count 11 5 1 1 = 12 := by
  decide +kernel
end

theorem elliptic_bounds :
    bracket 5 3 1 ∧ bracket 7 3 25 ∧ bracket 11 3 25 ∧ bracket 13 3 25 ∧
    bracket 17 3 25 ∧ bracket 19 3 25 ∧ bracket 23 3 25 :=
  ⟨twist_bracket certificate5, twist_bracket certificate7, twist_bracket certificate11,
    twist_bracket certificate13, twist_bracket certificate17, twist_bracket certificate19,
    twist_bracket certificate23⟩

theorem quintic_bounds : bracket 7 5 1 ∧ bracket 11 5 1 :=
  ⟨twist_bracket quintic7, twist_bracket quintic11⟩

end Curves

/-! ## Axiom inventory -/
#print axioms RatPoly.dm
#print axioms RatPoly.bezout
#print axioms RatPoly.greatest
#print axioms RatPoly.dmul
#print axioms RatPoly.derivative_zero
#print axioms RatPoly.repeated
#print axioms RatPoly.radicalMul
#print axioms RatPoly.wronskian
#print axioms RatPoly.wronskian_ne
#print axioms RatPoly.wronskian_dvd
#print axioms RatPoly.mason
#print axioms RatPoly.polynomialFermat
#print axioms RatPoly.sharpMason
#print axioms RatPoly.copIff
#print axioms RatPoly.exponentTwo
#print axioms Linear.kernel
#print axioms Linear.matrixKernel
#print axioms Linear.spectralUnion
#print axioms Linear.spectralFloor
#print axioms Linear.noDiagonalZero
#print axioms Linear.unchangedAway
#print axioms Linear.noCancellation
#print axioms Linear.defectBudget
#print axioms Linear.trap
#print axioms Linear.coerciveTrap
#print axioms RatPoly.Jets.taylorDvd
#print axioms RatPoly.Jets.factorDvd
#print axioms RatPoly.Jets.ceiling
#print axioms RatPoly.Jets.uniform
#print axioms RatPoly.Jets.globalSection
#print axioms RatPoly.Jets.coupledCriterion
#print axioms RatPoly.Jets.sharp
#print axioms RatPoly.Jets.residual
#print axioms RatPoly.Jets.separation
#print axioms Curves.taylor_identity
#print axioms Curves.shift_iff
#print axioms Curves.multiplicity_ceiling
#print axioms Curves.uniform_ceiling
#print axioms Curves.fibre_count
#print axioms Curves.twist_total
#print axioms Curves.side_upper
#print axioms Curves.twist_bracket
#print axioms Curves.block_unique
#print axioms Curves.frobenius_separation
#print axioms Curves.elliptic_bounds
#print axioms Curves.quintic_bounds
#print axioms Curves.nonzero_sections
#print axioms Curves.exact_counts
#print axioms RatPoly.Jets.evAdd
#print axioms RatPoly.Jets.evScale
#print axioms Curves.certificate5
#print axioms Curves.certificate7
#print axioms Curves.certificate11
#print axioms Curves.certificate13
#print axioms Curves.certificate17
#print axioms Curves.certificate19
#print axioms Curves.certificate23
#print axioms Curves.quintic7
#print axioms Curves.quintic11
