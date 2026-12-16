import Init

namespace TropicalBridge

/- Integer arithmetic from differences of naturals. -/
namespace Z
abbrev N := Int.ofNat
abbrev D := Int.subNatNat

theorem strip (a b : Nat) : D (a+1) (b+1) = D a b := by
  unfold D Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem right (a : Nat) : D a 0 = N a := by
  unfold D Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem left (a : Nat) : D 0 a = -N a := by cases a <;> rfl

theorem rep (x : Int) : ∃ a b, x = D a b := by
  cases x with
  | ofNat a => exact ⟨a,0,(right a).symm⟩
  | negSucc b => exact ⟨0,b+1,rfl⟩

theorem comm (x y : Int) : x+y = y+x := by
  cases x <;> cases y
  · exact congrArg N (Nat.add_comm ..)
  · rfl
  · rfl
  · exact congrArg (fun t => Int.negSucc (t+1)) (Nat.add_comm ..)

theorem mix (a b : Nat) : N a + -N b = D a b := by
  cases b
  · exact (right a).symm
  · rfl

theorem nn (a b : Nat) : -N a + -N b = -N (a+b) := by
  cases a with
  | zero => rw [Nat.zero_add, comm]; exact Int.add_zero _
  | succ a =>
    cases b with
    | zero => rfl
    | succ b => rw [Nat.add_succ, Nat.succ_add]; rfl

theorem addD (a b c d : Nat) : D a b + D c d = D (a+c) (b+d) := by
  induction a generalizing b with
  | succ a ih =>
    cases b with
    | succ b => rw [strip, Nat.succ_add, Nat.succ_add b, strip, ih]
    | zero =>
      clear ih
      induction c generalizing d with
      | zero => rw [right, left, Nat.zero_add, mix]
      | succ c hc =>
        cases d with
        | zero => rw [right, right, right]; rfl
        | succ d => rw [strip c, Nat.zero_add, Nat.add_succ (a+1) c, strip, hc, Nat.zero_add]
  | zero =>
    induction c generalizing d with
    | zero => rw [left, left, nn, left]
    | succ c hc =>
      cases d with
      | zero => rw [left, right, Nat.zero_add, comm, mix]; rfl
      | succ d => rw [strip c, Nat.zero_add, Nat.add_succ b d, strip, hc, Nat.zero_add]

theorem assoc (x y z : Int) : x+y+z = x+(y+z) := by
  obtain ⟨a,b,rfl⟩ := rep x
  obtain ⟨c,d,rfl⟩ := rep y
  obtain ⟨e,f,rfl⟩ := rep z
  rw [addD, addD, addD, addD, Nat.add_assoc, Nat.add_assoc b]

theorem inv (x : Int) : x + -x = 0 := by
  have h (a : Nat) : N a + -N a = 0 := by
    rw [mix]; unfold D Int.subNatNat; rw [Nat.sub_self]; rfl
  cases x with
  | ofNat a => exact h a
  | negSucc b => rw [comm]; exact h (b+1)

theorem undo (x y : Int) : x+y-y = x := by
  rw [Int.sub_eq_add_neg, assoc, inv, Int.add_zero]

theorem cancel {x y z : Int} (h : x+z = y+z) : x = y :=
  (undo x z).symm.trans ((congrArg (· - z) h).trans (undo y z))

theorem shuffle (a b c d : Int) : a+b+(c+d) = a+c+(b+d) := by
  rw [← assoc, assoc a b, comm b c, ← assoc, assoc (a+c)]

theorem negD (a b : Nat) : -D a b = D b a := by
  apply cancel (z := D a b)
  rw [comm, inv, addD, Nat.add_comm b, ← mix, inv]

theorem diff (x y : Int) : x-y+y = x := by
  rw [Int.sub_eq_add_neg, assoc, comm (-y), inv, Int.add_zero]

theorem gap {x y : Int} : x ≤ y ↔ ∃ n, x + N n = y := by
  constructor
  · intro h
    have e : ∃ n, y-x = N n := by
      change Int.NonNeg (y-x) at h
      generalize y-x = t at *
      cases h with | mk n => exact ⟨n,rfl⟩
    obtain ⟨n,hn⟩ := e
    exact ⟨n, by rw [← hn, comm, diff]⟩
  · rintro ⟨n,rfl⟩
    change Int.NonNeg (x + N n - x)
    rw [comm, undo]
    exact .mk n

theorem refl (x : Int) : x ≤ x := gap.mpr ⟨0,Int.add_zero x⟩

theorem trans {x y z : Int} (h : x ≤ y) (g : y ≤ z) : x ≤ z := by
  obtain ⟨a,rfl⟩ := gap.mp h
  obtain ⟨b,rfl⟩ := gap.mp g
  exact gap.mpr ⟨a+b,(assoc x (N a) (N b)).symm⟩

theorem mono (z : Int) {x y : Int} (h : x ≤ y) : z+x ≤ z+y := by
  obtain ⟨a,rfl⟩ := gap.mp h
  exact gap.mpr ⟨a,assoc ..⟩

theorem natLe {a b : Nat} : N a ≤ N b ↔ a ≤ b := by
  constructor
  · intro h
    obtain ⟨n,e⟩ := gap.mp h
    exact Nat.le.intro (Int.ofNat_inj.mp e)
  · intro h
    obtain ⟨n,e⟩ := Nat.le.dest h
    exact gap.mpr ⟨n,congrArg N e⟩

theorem anti {x y : Int} (h : x ≤ y) (g : y ≤ x) : x = y := by
  obtain ⟨a,rfl⟩ := gap.mp h
  obtain ⟨b,e⟩ := gap.mp g
  rw [assoc, comm] at e
  have u : N (a+b) = N 0 := cancel (z:=x) (e.trans ((Int.add_zero x).symm.trans (comm x 0)))
  have t : a+b = 0 := Int.ofNat_inj.mp u
  have z := Nat.le_antisymm (Nat.le_trans (Nat.le.intro (rfl : a+b = a+b)) (Nat.le_of_eq t)) (Nat.zero_le a)
  rw [z]; exact (Int.add_zero x).symm

theorem split (x y : Int) : x ≤ y ∨ y < x := by
  have e := diff y x
  generalize y-x = t at e
  cases t with
  | ofNat a => exact .inl (gap.mpr ⟨a,(comm ..).trans e⟩)
  | negSucc a =>
    subst y
    apply Or.inr
    apply gap.mpr
    refine ⟨a,?_⟩
    rw [assoc, comm (Int.negSucc a), assoc]
    change x + (-N (a+1) + N (1+a)) = x
    rw [Nat.add_comm 1, comm (-N _), inv, Int.add_zero]

theorem weak {x y : Int} (h : x < y) : x ≤ y := trans (gap.mpr ⟨1,rfl⟩) h

theorem irrefl (x : Int) (h : x < x) : False := by
  have e := anti (gap.mpr ⟨1,rfl⟩ : x ≤ x+1) h
  have f : N 0 = N 1 := cancel (z:=x) ((comm 0 x).trans ((Int.add_zero x).trans (e.trans (comm x 1))))
  cases f

theorem not_ge {x y : Int} (h : x < y) (g : y ≤ x) : False :=
  irrefl x (trans h g)
end Z

/- Min-plus arithmetic with a greatest element. -/
inductive TropVal where
  | fin (z : Int)
  | inf

namespace TropVal

def le : TropVal → TropVal → Prop
  | _, inf => True
  | inf, fin _ => False
  | fin x, fin y => x ≤ y

instance : LE TropVal := ⟨le⟩
instance : LT TropVal := ⟨fun x y => ¬ y ≤ x⟩
instance (x y : TropVal) : Decidable (x ≤ y) := by
  cases x <;> cases y
  · exact Zdec _ _
  · exact isTrue trivial
  · exact isFalse id
  · exact isTrue trivial
where Zdec (x y : Int) : Decidable (x ≤ y) := inferInstance

def tropAdd (x y : TropVal) := if x ≤ y then x else y
def tropMul : TropVal → TropVal → TropVal
  | fin x, fin y => fin (x+y)
  | fin _, inf => inf
  | inf, _ => inf

instance : Add TropVal := ⟨tropAdd⟩
instance : Mul TropVal := ⟨tropMul⟩
variable {a b c d : TropVal}

theorem top (x : TropVal) : x ≤ inf := by cases x <;> exact trivial
theorem refl (x : TropVal) : x ≤ x := by
  cases x with
  | fin i => exact Z.refl i
  | inf => exact trivial

theorem trans (h : a ≤ b) (g : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> first | exact trivial | exact False.elim h | exact False.elim g | exact Z.trans h g

theorem anti (h : a ≤ b) (g : b ≤ a) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim h | exact False.elim g | exact congrArg fin (Z.anti h g)

theorem total (a b : TropVal) : a ≤ b ∨ b ≤ a := by
  cases a with
  | inf => exact .inr (top b)
  | fin x =>
    cases b with
    | inf => exact .inl trivial
    | fin y => exact (Z.split x y).elim Or.inl (fun h => .inr (Z.weak h))

theorem weak (h : a < b) : a ≤ b := (total a b).elim id (fun g => False.elim (h g))
theorem fin_lt {x y : Int} (h : x < y) : fin x < fin y := Z.not_ge h

theorem min_left (h : a ≤ b) : a + b = a := ite_eq_left h
theorem min_right (h : b ≤ a) : a + b = b := by
  by_cases g : a ≤ b
  · exact (min_left g).trans (anti g h)
  · exact ite_eq_right g

theorem add_comm (a b : TropVal) : a + b = b + a := by
  cases total a b with
  | inl h => rw [min_left h, min_right h]
  | inr h => rw [min_right h, min_left h]

theorem lower (a b : TropVal) : a + b ≤ a := by
  cases total a b with
  | inl h => rw [min_left h]; exact refl _
  | inr h => rw [min_right h]; exact h

theorem lowerR (a b : TropVal) : a + b ≤ b := by rw [add_comm]; exact lower ..
theorem glb (h : a ≤ b) (g : a ≤ c) : a ≤ b + c := by
  cases total b c with
  | inl e => rw [min_left e]; exact h
  | inr e => rw [min_right e]; exact g

theorem strict_glb (h : a < b) (g : a < c) : a < b + c := by
  cases total b c with
  | inl e => rw [min_left e]; exact h
  | inr e => rw [min_right e]; exact g

theorem add_mono (h : a ≤ b) (g : c ≤ d) : a + c ≤ b + d :=
  glb (trans (lower ..) h) (trans (lowerR ..) g)

theorem add_assoc (a b c : TropVal) : a + b + c = a + (b + c) := by
  apply anti
  · exact glb (trans (lower ..) (lower ..)) (glb (trans (lower ..) (lowerR ..)) (lowerR ..))
  · exact glb (glb (lower ..) (trans (lowerR ..) (lower ..))) (trans (lowerR ..) (lowerR ..))

theorem idempotent (a : TropVal) : a + a = a := min_left (refl a)
theorem add_inf (a : TropVal) : a + inf = a := min_left (top a)
theorem inf_add (a : TropVal) : inf + a = a := min_right (top a)
theorem mul_comm (a b : TropVal) : a * b = b * a := by
  cases a <;> cases b <;> first | rfl | exact congrArg fin (Z.comm ..)
theorem mul_assoc (a b c : TropVal) : a * b * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg fin (Z.assoc ..)
theorem mul_one (a : TropVal) : a * fin 0 = a := by
  cases a <;> first | rfl | exact congrArg fin (Int.add_zero _)
theorem one_mul (a : TropVal) : fin 0 * a = a := (mul_comm ..).trans (mul_one a)
theorem absorb (a : TropVal) : a * inf = inf := by cases a <;> rfl
theorem inf_mul (a : TropVal) : inf * a = inf := (mul_comm ..).trans (absorb a)

theorem scale (a : TropVal) (h : b ≤ c) : a * b ≤ a * c := by
  cases a <;> cases b <;> cases c <;> first | exact trivial | exact False.elim h | exact Z.mono _ h

theorem mul_mono (h : a ≤ b) (g : c ≤ d) : a * c ≤ b * d := by
  apply trans (scale a g)
  rw [mul_comm, mul_comm b]; exact scale d h

theorem distrib (a b c : TropVal) : a * (b + c) = a * b + a * c := by
  cases total b c with
  | inl h => rw [min_left h, min_left (scale a h)]
  | inr h => rw [min_right h, min_right (scale a h)]

theorem distrib_right (a b c : TropVal) : (b + c) * a = b * a + c * a := by
  rw [mul_comm, distrib, mul_comm a b, mul_comm a c]
end TropVal

open TropVal
section Bridge
variable {R : Type u} [Zero R] [Add R] [Neg R] [Mul R]

structure ValuatedRing (R : Type u) [Zero R] [Add R] [Neg R] [Mul R] where
  v : R → TropVal
  swap : ∀ x y : R, x+y = y+x
  recover : ∀ x y : R, x+y + -y = x
  zero : v 0 = inf
  neg : ∀ x, v (-x) = v x
  triangle : ∀ x y, v x + v y ≤ v (x+y)
  product : ∀ x y, v (x*y) = v x * v y

variable (V : ValuatedRing R) {x y : R}

theorem strict_dominance_eq (h : V.v x < V.v y) : V.v (x+y) = V.v x := by
  have lo := V.triangle x y
  rw [min_left (weak h)] at lo
  have hi := V.triangle (x+y) (-y)
  rw [V.recover, V.neg] at hi
  cases total (V.v (x+y)) (V.v y) with
  | inl g => rw [min_left g] at hi; exact anti hi lo
  | inr g => rw [min_right g] at hi; exact False.elim (h hi)

theorem strict_right (h : V.v y < V.v x) : V.v (x+y) = V.v y := by
  rw [V.swap]; exact strict_dominance_eq V h

theorem cancellation_forces_tropical_hypersurface
    (h : V.v x + V.v y < V.v (x+y)) : V.v x = V.v y := by
  by_cases a : V.v x ≤ V.v y
  · by_cases b : V.v y ≤ V.v x
    · exact anti a b
    · rw [min_left a, strict_dominance_eq V b] at h
      exact False.elim (h (refl _))
  · rw [min_right (weak a), strict_right V a] at h
    exact False.elim (h (refl _))

def sum : List R → R
  | [] => 0
  | a::xs => a + sum xs

inductive StrictDominanceCert (m : TropVal) : List R → Prop where
  | here {a xs} : V.v a = m → (∀ b ∈ xs, m < V.v b) → StrictDominanceCert m (a::xs)
  | later {a xs} : m < V.v a → StrictDominanceCert m xs → StrictDominanceCert m (a::xs)

theorem sum_above {m : TropVal} (f : m < inf) (xs : List R)
    (h : ∀ a ∈ xs, m < V.v a) : m < V.v (sum xs) := by
  induction xs with
  | nil => rw [sum, V.zero]; exact f
  | cons a xs ih =>
    have t := strict_glb (h a (.head _)) (ih (fun b e => h b (.tail _ e)))
    exact fun g => t (trans (V.triangle a (sum xs)) g)

theorem sum_strict_dominance {m : TropVal} {xs : List R}
    (h : StrictDominanceCert V m xs) : V.v (sum xs) = m := by
  induction h with
  | @here a xs e g =>
    cases xs with
    | nil =>
      rw [sum, sum]
      have t := V.triangle a 0
      rw [V.zero, add_inf] at t
      have u := V.triangle (a+0) (-0)
      rw [V.recover, V.neg, V.zero, add_inf] at u
      exact (anti u t).trans e
    | cons b bs =>
      have f : m < inf := fun u => g b (.head _) (trans (top _) u)
      subst m
      exact strict_dominance_eq V (sum_above V f _ g)
  | later h _ ih =>
    rw [sum, strict_right V (by rw [ih]; exact h), ih]
end Bridge

namespace Z
theorem shift (x y t : Nat) : D (x+t) (y+t) = D x y := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ x, Nat.add_succ y, strip, ih]

theorem timesD (a x y : Nat) : N a * D x y = D (a*x) (a*y) := by
  induction x generalizing y with
  | zero =>
    rw [left, Nat.mul_zero, left]
    cases y with
    | zero => rfl
    | succ y => exact Int.negOfNat_eq
  | succ x ih =>
    cases y with
    | zero => rw [right, Nat.mul_zero, right]; rfl
    | succ y => rw [strip, Nat.mul_succ a x, Nat.mul_succ a y, shift, ih]

theorem dist (a : Nat) (x y : Int) : N a * (x+y) = N a*x + N a*y := by
  obtain ⟨b,c,rfl⟩ := rep x
  obtain ⟨d,e,rfl⟩ := rep y
  rw [addD, timesD, timesD, timesD, addD, Nat.mul_add, Nat.mul_add a c]

theorem ma (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ (a*b), Nat.mul_succ b, Nat.mul_add, ih]

theorem times (a b : Nat) (x : Int) : N (a*b)*x = N a*(N b*x) := by
  obtain ⟨c,d,rfl⟩ := rep x
  rw [timesD, timesD, timesD, ma, ma a b d]

theorem timesStrict {a : Nat} (h : 0 < a) {x y : Int} (g : x < y) : N a*x < N a*y := by
  obtain ⟨b,rfl⟩ := gap.mp g
  rw [assoc, dist]
  have u : 1 ≤ a*(1+b) := Nat.mul_pos h (Nat.le.intro (rfl : 1+b = 1+b))
  exact mono _ (natLe.mpr u)

theorem unscale {a : Nat} (h : 0 < a) {x y : Int} (e : N a*x = N a*y) : x = y := by
  apply anti
  · exact (split x y).elim id (fun g => False.elim (not_ge (timesStrict h g) (e ▸ refl _)))
  · exact (split y x).elim id (fun g => False.elim (not_ge (timesStrict h g) (e ▸ refl _)))

theorem power {p : Nat} (h : 0 < p) (m : Nat) : 0 < p^m := by
  induction m with
  | zero => exact Nat.zero_lt_succ 0
  | succ m ih => exact Nat.mul_pos ih h

theorem small {p n : Nat} (hn : 0 < n) (hp : n < p) : ¬ N p ∣ N n := by
  rintro ⟨q,e⟩
  cases q with
  | ofNat q =>
    cases q with
    | zero => have z : n = 0 := Int.ofNat_inj.mp e; exact Nat.lt_irrefl 0 (z ▸ hn)
    | succ q =>
      have g : n = p*(q+1) := Int.ofNat_inj.mp e
      rw [Nat.mul_succ, Nat.add_comm] at g
      exact Nat.lt_irrefl n (Nat.lt_of_lt_of_le hp (Nat.le.intro g.symm))
  | negSucc q =>
    have t := Nat.mul_pos (Nat.lt_trans hn hp) (Nat.zero_lt_succ q)
    change N n = Int.negOfNat (p*(q+1)) at e
    generalize p*(q+1) = z at *
    cases z with
    | zero => exact Nat.lt_irrefl 0 t
    | succ z => cases e

theorem one (x : Int) : x*1 = x := by
  cases x with
  | ofNat a => exact congrArg N (Nat.mul_one a)
  | negSucc a =>
    change Int.negOfNat ((a+1)*1) = _
    rw [Nat.mul_one]; rfl

theorem factor {p : Nat} (hp : 0 < p) (m : Nat) (u : Int) :
    N p^(m+1) ∣ N p^m*u ↔ N p ∣ u := by
  constructor
  · rintro ⟨q,e⟩
    exact ⟨q,unscale (power hp m) (e.trans (times (p^m) p q))⟩
  · rintro ⟨q,rfl⟩
    exact ⟨q,(times (p^m) p q).symm⟩
end Z

open Z (N)

/-- The exact order predicate uses ordinary integer divisibility. -/
def ExactOrder (p : Nat) (m : Nat) (x : Int) :=
  N p^m ∣ x ∧ ¬ N p^(m+1) ∣ x

structure AngularComponentLift (p m : Nat) (x : Int) where
  unit : Int
  expansion : x = N p^m * unit
  primitive : ¬ N p ∣ unit

variable {p m k : Nat} {x y : Int}

theorem order_of_unit (hp : 0 < p) (m : Nat) {u : Int} (hu : ¬ N p ∣ u) :
    ExactOrder p m (N p^m*u) :=
  ⟨⟨u,rfl⟩,fun g => hu ((Z.factor hp m u).mp g)⟩

theorem angular_sum (a : AngularComponentLift p m x) (b : AngularComponentLift p m y) :
    x+y = N p^m*(a.unit+b.unit) :=
  ((congrArg (· + y) a.expansion).trans
    (congrArg (N p^m*a.unit + ·) b.expansion)).trans (Z.dist (p^m) _ _).symm

theorem angular_component_iff (hp : 0 < p)
    (a : AngularComponentLift p m x) (b : AngularComponentLift p m y) :
    N p^(m+1) ∣ x+y ↔ N p ∣ a.unit+b.unit := by
  have e := angular_sum a b
  exact Iff.intro (fun h => (Z.factor hp m _).mp (e ▸ h))
    (fun h => e.symm ▸ (Z.factor hp m _).mpr h)

theorem angular_separation (hp : 0 < p)
    (a : AngularComponentLift p m x) (b : AngularComponentLift p m y)
    (h : ¬ N p ∣ a.unit+b.unit) : ExactOrder p m (x+y) :=
  ⟨⟨a.unit+b.unit,angular_sum a b⟩, fun g => h ((angular_component_iff hp a b).mp g)⟩

theorem positive (hp : 2 ≤ p) : 0 < p := Nat.le_trans (by decide : 1 ≤ 2) hp

theorem exact_power (hp : 2 ≤ p) (m : Nat) : ExactOrder p m (N p^m) := by
  have h := order_of_unit (positive hp) m (Z.small (n:=1) (Nat.zero_lt_succ 0) hp)
  change ExactOrder p m (N p^m*1) at h
  rw [Z.one] at h
  exact h

theorem sub_dvd (p : Nat) {a b : Int} (ha : N p ∣ a) (hb : N p ∣ b) :
    N p ∣ a-b := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  refine ⟨u-v,Z.cancel (z:=N p*v) ?_⟩
  rw [Z.diff, ← Z.dist, Z.diff]

theorem power_add (p m k : Nat) : N p^(m+k) = N p^m * N p^k := by
  change N (p^(m+k)) = N (p^m*p^k)
  apply congrArg N
  induction k with
  | zero => exact (Nat.mul_one _).symm
  | succ k ih => rw [Nat.add_succ, Nat.pow_succ p (m+k), ih, Z.ma, Nat.pow_succ]

def twin (p m k : Nat) := N p^(m+k) - N p^m

theorem twin_sum (p m k : Nat) : N p^m + twin p m k = N p^(m+k) :=
  (Z.comm ..).trans (Z.diff ..)

theorem twin_order (hp : 2 ≤ p) (m : Nat) (hk : 1 ≤ k) :
    ExactOrder p m (twin p m k) := by
  have d : N p ∣ N p^k := by
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl 0 hk)
    | succ k =>
      exact ⟨N p^k,congrArg N (Nat.mul_comm (p^k) p)⟩
  have unit : ¬ N p ∣ N p^k - 1 := by
    intro h
    have e := sub_dvd p d h
    have t : N p^k - (N p^k - 1) = 1 := by
      apply Z.cancel (z:=N p^k - 1)
      rw [Z.diff, Z.comm 1, Z.diff]
    rw [t] at e
    exact Z.small (n:=1) (Nat.zero_lt_succ 0) hp e
  have eq : twin p m k = N p^m * (N p^k - 1) := by
    apply Z.cancel (z:=N p^m)
    rw [Z.comm, twin_sum, power_add]
    have f := Z.dist (p^m) (N p^k - 1) 1
    rw [Z.diff, Z.one] at f
    exact f
  rw [eq]
  exact order_of_unit (positive hp) m unit

structure ResidueLiftObstruction (p m k : Nat) (a b c : Int) : Prop where
  first : ExactOrder p m a
  shallow : ExactOrder p m b
  deep : ExactOrder p m c
  agree : N p^(m+(k-1)) ∣ (a+c)-(a+b)
  misses : ¬ N p^(m+k) ∣ a+b
  reaches : ExactOrder p (m+k) (a+c)

theorem ResidueLiftObstruction.same_digits {a b c : Int}
    (h : ResidueLiftObstruction p m k a b c) : N p^(m+(k-1)) ∣ c-b := by
  have e : (a+c)-(a+b) = c-b := by
    apply Z.cancel (z:=a+b)
    rw [Z.diff, Z.comm (c-b), Z.assoc, Z.comm b, Z.diff]
  exact e ▸ h.agree

theorem trop_blind_to_cancellation_depth (hp : 3 ≤ p) (m : Nat) (hk : 1 ≤ k) :
    ExactOrder p m (N p^m) ∧ ExactOrder p m (twin p m k) ∧
    ExactOrder p m (N p^m + N p^m) ∧
    ExactOrder p (m+k) (N p^m + twin p m k) := by
  have h : 2 ≤ p := Nat.le_trans (by decide : 2 ≤ 3) hp
  refine ⟨exact_power h m,twin_order h m hk,?_,?_⟩
  · have t := order_of_unit (positive h) m (Z.small (n:=2) (by decide) hp)
    change ExactOrder p m (N p^m*(1+1)) at t
    have e := Z.dist (p^m) 1 1
    rw [Z.one] at e
    change ExactOrder p m (N (p^m) + N (p^m))
    rw [← e]
    exact t
  · rw [twin_sum]; exact exact_power h _

theorem level_blindness (hp : 2 ≤ p) (m : Nat) (hk : 1 ≤ k) :
    ResidueLiftObstruction p m (k+1) (N p^m) (twin p m k) (twin p m (k+1)) := by
  refine ⟨exact_power hp m,twin_order hp m hk,twin_order hp m (Nat.le.step hk),?_,?_,?_⟩
  · rw [twin_sum, twin_sum]
    change N (p^(m+k)) ∣ N (p^(m+k))*N p - N (p^(m+k))
    exact sub_dvd _ ⟨N p,rfl⟩ ⟨1,(Z.one _).symm⟩
  · rw [twin_sum]; exact (exact_power hp (m+k)).2
  · rw [twin_sum]; exact exact_power hp _

/-- At every base, including two, adjacent positive depths are indistinguishable
    through the digits preceding their first difference. -/
theorem adjacent_depths (hp : 2 ≤ p) (m : Nat) (hk : 1 ≤ k) :
    ResidueLiftObstruction p m (k+1) (N p^m) (twin p m k) (twin p m (k+1)) ∧
    ExactOrder p (m+k) (N p^m + twin p m k) := by
  refine ⟨level_blindness hp m hk,?_⟩
  rw [twin_sum]
  exact exact_power hp _

theorem first_level_blindness (hp : 3 ≤ p) (m : Nat) :
    ResidueLiftObstruction p m 1 (N p^m) (N p^m) (twin p m 1) := by
  obtain ⟨a,b,c,d⟩ := trop_blind_to_cancellation_depth hp m (Nat.le_refl 1)
  refine ⟨a,a,b,?_,c.2,d⟩
  rw [twin_sum]
  exact sub_dvd (p^m) ⟨N p,rfl⟩ c.1

namespace Z
def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n+2 => half n + 1

theorem go_half (fuel n : Nat) (h : n < fuel) :
    Nat.div.go 2 (by decide) fuel n h = half n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    rw [Nat.div.go.eq_1]
    cases n with
    | zero => rw [dite_eq_right (by decide : ¬ 2 ≤ 0)]; rfl
    | succ n =>
      cases n with
      | zero => rw [dite_eq_right (by decide : ¬ 2 ≤ 1)]; rfl
      | succ n =>
        rw [dite_eq_left (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))), ih]
        rfl

theorem half_eq (n : Nat) : n / 2 = half n := by
  change n.div 2 = _
  rw [Nat.div.eq_1, dite_eq_left (by decide : 0 < 2), go_half]

theorem half_shift (n : Nat) : (n+10)/2 = n/2 + 5 := by
  rw [half_eq, half_eq]
  rfl

theorem shift_sub (x y z : Int) : x+y-z = x-z+y := by
  rw [Int.sub_eq_add_neg, assoc, comm y, ← assoc]; rfl

theorem lt_shift {x y : Int} (h : x < y) (z : Int) : x+z < y+z := by
  change x+z+1 ≤ y+z
  rw [comm x z, assoc, comm y z]
  exact mono _ h

theorem from_bound {x : Int} {a : Nat} (h : N a ≤ x) : ∃ n, x = N (a+n) := by
  obtain ⟨n,e⟩ := gap.mp h
  exact ⟨n,e.symm⟩
end Z

def stair (r : Int) := (5*r)/2 - 2
def errorLine (r : Int) := 3*r - 4

theorem stair_step (n : Nat) : stair (N (n+2)) = stair (N n) + 5 := by
  change N ((5*(n+2))/2) - 2 = N ((5*n)/2) - 2 + 5
  rw [Nat.mul_add, Z.half_shift]
  exact Z.shift_sub (N ((5*n)/2)) 5 2

theorem error_step (n : Nat) : errorLine (N (n+2)) = errorLine (N n) + 6 := by
  change N (3*(n+2)) - 4 = N (3*n) - 4 + 6
  rw [Nat.mul_add]
  exact Z.shift_sub (N (3*n)) 6 4

theorem twoStep {P : Nat → Prop} (zero : P 0) (one : P 1)
    (more : ∀ n, P n → P (n+2)) (n : Nat) : P n := by
  have h : P n ∧ P (n+1) := by
    induction n with
    | zero => exact ⟨zero,one⟩
    | succ n ih => exact ⟨ih.2,more n ih.1⟩
  exact h.1

theorem stair_nat (n : Nat) : stair (N (5+n)) < errorLine (N (5+n)) := by
  induction n using twoStep with
  | zero => exact Int.NonNeg.mk 0
  | one => exact Int.NonNeg.mk 0
  | more n ih =>
    rw [← Nat.add_assoc, stair_step, error_step]
    exact Z.trans (Z.lt_shift ih 5) (Z.mono _ (Z.natLe.mpr (by decide : 5 ≤ 6)))

theorem inert_staircase_strict_dominance {r : Int} (hr : 5 ≤ r) :
    (5*r)/2 - 2 < 3*r - 4 := by
  obtain ⟨n,rfl⟩ := Z.from_bound (a:=5) hr
  exact stair_nat n

theorem staircase_vertex : stair 4 = 8 ∧ errorLine 4 = 8 := ⟨rfl,rfl⟩

theorem staircase_unique {r : Int} (hr : 4 ≤ r) (e : stair r = errorLine r) : r = 4 := by
  obtain ⟨n,rfl⟩ := Z.from_bound (a:=4) hr
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.add_succ, ← Nat.succ_add] at e
    exact False.elim (Z.not_ge (stair_nat n) (by rw [e]; exact Z.refl _))

structure InertStaircaseCone {R : Type u} [Zero R] [Add R] [Neg R] [Mul R]
    (V : ValuatedRing R) (F E : Int → R) (q : R) (r : Int) : Prop where
  range : 5 ≤ r
  recurrence : F r = -(q * F (r-2)) + E r
  weight : V.v q = fin 5
  previous : V.v (F (r-2)) = fin (stair (r-2))
  error : V.v (E r) = fin (errorLine r)

theorem inert_recurrence {R : Type u} [Zero R] [Add R] [Neg R] [Mul R]
    {V : ValuatedRing R} {F E : Int → R} {q : R} {r : Int}
    (h : InertStaircaseCone V F E q r) : V.v (F r) = fin (stair r) := by
  have step : 5 + stair (r-2) = stair r := by
    obtain ⟨n,e⟩ := Z.from_bound (a:=5) h.range
    rw [e, Nat.add_comm 5]
    change 5 + stair (N (n+3) + 2 - 2) = stair (N ((n+3)+2))
    rw [Z.undo, Z.comm, stair_step (n+3)]
  have a : V.v (-(q * F (r-2))) = fin (stair r) := by
    rw [V.neg, V.product, h.weight, h.previous]
    exact congrArg fin step
  rw [h.recurrence]
  apply Eq.trans _ a
  apply strict_dominance_eq
  rw [a, h.error]
  exact fin_lt (inert_staircase_strict_dominance h.range)

/-- Normal to the chord of slope (p-4)/(p-3). -/
def dual (p x y : Int) := (p-3)*y - (p-4)*x

theorem diagonal (t n : Nat) : dual (N (t+4)) (N n) (N n) = N n := by
  change (N (t+1)+3-3)*N n - (N t+4-4)*N n = N n
  rw [Z.undo, Z.undo]
  change N ((t+1)*n) - N (t*n) = N n
  rw [Nat.mul_comm _ n, Nat.mul_succ, Nat.mul_comm n t, Nat.add_comm]
  exact Z.undo (N n) (N (t*n))

theorem endpoint (t : Nat) : dual (N (t+4)) (N (t+4)) (N (t+4)-1) = 3 := by
  have d := diagonal t (t+3)
  unfold dual at *
  change (N (t+1)+3-3)*(N (t+3)+1-1) - (N t+4-4)*(N (t+3)+1) = 3
  rw [Z.undo, Z.undo, Z.undo, Z.dist, Z.one]
  change (N (t+1)+3-3)*N (t+3) - (N t+4-4)*N (t+3) = N (t+3) at d
  rw [Z.undo, Z.undo] at d
  apply Z.cancel (z:=N t*N (t+3)+N t)
  rw [Z.diff, Z.comm (N t*N (t+3)), ← Z.assoc, Z.comm 3]
  have e := Z.diff (N (t+1)*N (t+3)) (N t*N (t+3))
  rw [d] at e
  exact e.symm

theorem faulhaber_newton_polygon_slope (p : Int) (hp : 5 ≤ p) :
    (p-1)-3 = p-4 ∧ p-4 < p-3 ∧
    dual p 3 3 = 3 ∧ dual p p (p-1) = 3 ∧
    ∀ d : Int, 3 < d → d < p → 3 < dual p d d := by
  obtain ⟨n,rfl⟩ := Z.from_bound (a:=5) hp
  rw [Nat.add_comm 5]
  let t := n+1
  have a : N (t+4)-1 = N (t+3) := Z.undo (N (t+3)) 1
  have b : N (t+4)-4 = N t := Z.undo (N t) 4
  have c : N (t+4)-3 = N (t+1) := Z.undo (N (t+1)) 3
  refine ⟨(congrArg (· - 3) a).trans ((Z.undo (N t) 3).trans b.symm),?_,
    diagonal t 3,endpoint t,?_⟩
  · change N (t+4)-4 < N (t+4)-3
    rw [b,c]
    exact Z.refl _
  · intro d hd _
    obtain ⟨s,rfl⟩ := Z.from_bound (a:=4) hd
    exact (diagonal t (4+s)).symm ▸ hd

/- Concrete leading residues and depths. -/
theorem unit_sum {u w : Nat} (hp : 0 < p) (m : Nat)
    (hu : 0 < u) (hw : 0 < w) (hs : u+w < p) :
    ExactOrder p m (N p^m*N u + N p^m*N w) := by
  have a : u < p := Nat.lt_of_le_of_lt (Nat.le.intro rfl) hs
  have b : w < p := Nat.lt_of_le_of_lt (Nat.le.intro (Nat.add_comm w u)) hs
  exact angular_separation hp ⟨N u,rfl,Z.small hu a⟩ ⟨N w,rfl,Z.small hw b⟩
    (Z.small (Nat.lt_of_lt_of_le hu (Nat.le.intro rfl)) hs)

theorem five_units : ExactOrder 5 11 (5^11*2 + 5^11*2) :=
  unit_sum (p:=5) (u:=2) (w:=2) (by decide) 11 (by decide) (by decide) (by decide)

theorem seven_units : ExactOrder 7 24 (7^24*2 + 7^24*1) :=
  unit_sum (p:=7) (u:=2) (w:=1) (by decide) 24 (by decide) (by decide) (by decide)

theorem five_tie_jump : ExactOrder 5 9 (5^8*2 + 5^8*3) :=
  exact_power (p:=5) (by decide) 9

theorem binary_twins : ResidueLiftObstruction 2 0 2 1 1 3 :=
  level_blindness (p:=2) (k:=1) (by decide) 0 (by decide)

/- Dependency audit -/
#print axioms Z.strip
#print axioms Z.right
#print axioms Z.left
#print axioms Z.rep
#print axioms Z.comm
#print axioms Z.mix
#print axioms Z.nn
#print axioms Z.addD
#print axioms Z.assoc
#print axioms Z.inv
#print axioms Z.undo
#print axioms Z.cancel
#print axioms Z.shuffle
#print axioms Z.negD
#print axioms Z.diff
#print axioms Z.gap
#print axioms Z.refl
#print axioms Z.trans
#print axioms Z.mono
#print axioms Z.natLe
#print axioms Z.anti
#print axioms Z.split
#print axioms Z.weak
#print axioms Z.irrefl
#print axioms Z.not_ge
#print axioms TropVal.top
#print axioms TropVal.refl
#print axioms TropVal.trans
#print axioms TropVal.anti
#print axioms TropVal.total
#print axioms TropVal.weak
#print axioms TropVal.fin_lt
#print axioms TropVal.min_left
#print axioms TropVal.min_right
#print axioms TropVal.add_comm
#print axioms TropVal.lower
#print axioms TropVal.lowerR
#print axioms TropVal.glb
#print axioms TropVal.strict_glb
#print axioms TropVal.add_mono
#print axioms TropVal.add_assoc
#print axioms TropVal.idempotent
#print axioms TropVal.add_inf
#print axioms TropVal.inf_add
#print axioms TropVal.mul_comm
#print axioms TropVal.mul_assoc
#print axioms TropVal.mul_one
#print axioms TropVal.one_mul
#print axioms TropVal.absorb
#print axioms TropVal.inf_mul
#print axioms TropVal.scale
#print axioms TropVal.mul_mono
#print axioms TropVal.distrib
#print axioms TropVal.distrib_right
#print axioms strict_dominance_eq
#print axioms strict_right
#print axioms cancellation_forces_tropical_hypersurface
#print axioms sum_above
#print axioms sum_strict_dominance
#print axioms Z.shift
#print axioms Z.timesD
#print axioms Z.dist
#print axioms Z.ma
#print axioms Z.times
#print axioms Z.timesStrict
#print axioms Z.unscale
#print axioms Z.power
#print axioms Z.small
#print axioms Z.one
#print axioms Z.factor
#print axioms order_of_unit
#print axioms angular_sum
#print axioms angular_component_iff
#print axioms angular_separation
#print axioms positive
#print axioms exact_power
#print axioms sub_dvd
#print axioms power_add
#print axioms twin_sum
#print axioms twin_order
#print axioms ResidueLiftObstruction.same_digits
#print axioms trop_blind_to_cancellation_depth
#print axioms level_blindness
#print axioms adjacent_depths
#print axioms first_level_blindness
#print axioms Z.go_half
#print axioms Z.half_eq
#print axioms Z.half_shift
#print axioms Z.shift_sub
#print axioms Z.lt_shift
#print axioms Z.from_bound
#print axioms stair_step
#print axioms error_step
#print axioms twoStep
#print axioms stair_nat
#print axioms inert_staircase_strict_dominance
#print axioms staircase_vertex
#print axioms staircase_unique
#print axioms inert_recurrence
#print axioms diagonal
#print axioms endpoint
#print axioms faulhaber_newton_polygon_slope
#print axioms unit_sum
#print axioms five_units
#print axioms seven_units
#print axioms five_tie_jump
#print axioms binary_twins

end TropicalBridge
