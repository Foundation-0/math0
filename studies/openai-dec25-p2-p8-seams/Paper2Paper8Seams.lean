import Init

/- Algebraic part of the triangle and integral Walsh arguments.
   The analytic, geometric and arithmetic inputs are in the report. -/
namespace Paper2Paper8Seams
open Lean.Grind
set_option maxHeartbeats 2000000

section Triangle
variable {R : Type} [CommRing R]

def matching (x y z A B C : R) := x*y*z - A*z - B*y - C*x

def determinant (x y z a b c : R) :=
  x*(y*z-c*c) - a*(a*z-b*c) + b*(a*c-y*b)

theorem determinant_formula (x y z a b c : R) :
    determinant x y z a b c = matching x y z (a*a) (b*b) (c*c) + 2*a*b*c := by
  unfold determinant matching
  grind

def alt (abc ab ac bc a b c base : R) := abc - ab - ac - bc + a + b + c - base

-- i,j,k are inclusion indicators. A,B,C are energies.
def corner (x y z u v w r s t A B C i j k : R) :=
  matching (x+i*u+j*w) (y+i*v+k*s) (z+j*r+k*t) (i*A) (j*B) (k*C)

theorem third_difference (x y z u v w r s t A B C : R) :
    let f := corner x y z u v w r s t A B C
    alt (f 1 1 1) (f 1 1 0) (f 1 0 1) (f 0 1 1)
      (f 1 0 0) (f 0 1 0) (f 0 0 1) (f 0 0 0) = u*s*r + w*v*t := by
  dsimp only [corner, matching, alt]
  grind

theorem defect (x y z u v w r s t a b c L top : R) :
    let f := corner x y z u v w r s t (a*a) (b*b) (c*c)
    let slot := alt top (L*f 1 1 0) (L*f 1 0 1) (L*f 0 1 1)
      (L*f 1 0 0) (L*f 0 1 0) (L*f 0 0 1) (L*f 0 0 0)
    top - L*determinant (x+u+w) (y+v+s) (z+r+t) a b c =
      slot - L*(u*s*r + w*v*t + 2*a*b*c) := by
  dsimp only [corner, matching, alt, determinant]
  grind

theorem trace_closure (top det slot L M a b c T : R)
    (h : top - L*det = slot - L*(M+2*a*b*c)) (hs : slot = L*(M-T)) :
    top - L*det = -L*(T+2*a*b*c) := by grind

-- A pin on vertex 3 after the two edges. Energy terms use at most two cuts.
theorem pin_mass (x y u v w A dA p L : R) :
    L*p*((x+u+w)*(y+v)-(A+dA)) - L*p*((x+u)*(y+v)-(A+dA)) -
      L*p*((x+w)*y-A) + L*p*(x*y-A) = L*v*w*p := by grind

variable [LE R] [LT R] [Std.IsLinearOrder R] [OrderedRing R] [Std.LawfulOrderLT R]

theorem allowance_squeeze (F L A B u v : R)
    (h : L*(0-A*v-B*u)+F ≤ 0) (g : 0 ≤ L*(0-A*(-v)-B*(-u))+F) :
    -(L*(A*v+B*u)) ≤ F ∧ F ≤ L*(A*v+B*u) := by grind

-- Supply arbitrarily small positive errors.
def Small (R : Type) [CommRing R] [LE R] [LT R] :=
  ∀ a : R, 0 < a → ∃ e : R, 0 < e ∧ e+e+e+e < a

def Near (x e : R) := -e ≤ x ∧ x ≤ e

-- A mixed difference h dominates the same difference at near-null corners.
theorem cancel_third (small : Small R) (h : R)
    (far : ∀ e : R, 0 < e → ∃ a b c d : R,
      Near a e ∧ Near b e ∧ Near c e ∧ Near d e ∧ a-b-c+d ≤ h) :
    0 ≤ h := by
  apply Classical.byContradiction
  intro hh
  obtain ⟨e, he, he'⟩ := small (-h) (by grind)
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hle⟩ := far e he
  unfold Near at *
  grind

-- Two oppositely oriented rectangles put x at opposite signs.
theorem cancel_first_two (small : Small R) (x : R)
    (lo : ∀ e : R, 0 < e → ∃ a b c : R, Near a e ∧ Near b e ∧ Near c e ∧ 0 ≤ a-b-c+x)
    (hi : ∀ e : R, 0 < e → ∃ a b c : R, Near a e ∧ Near b e ∧ Near c e ∧ 0 ≤ a-x-b+c) :
    x = 0 := by
  have lower := cancel_third small x (by
    intro e he
    obtain ⟨a,b,c,ha,hb,hc,h⟩ := lo e he
    exact ⟨b,a,0,c,hb,ha,by unfold Near; grind,hc,by grind⟩)
  have upper := cancel_third small (-x) (by
    intro e he
    obtain ⟨a,b,c,ha,hb,hc,h⟩ := hi e he
    exact ⟨b,a,c,0,hb,ha,hc,by unfold Near; grind,by grind⟩)
  grind
end Triangle

section Signs
def PairLift (x y : Int) := ∃ a b : Int, x = a+b ∧ y = a-b

theorem pair_iff (x y : Int) : PairLift x y ↔ x % 2 = y % 2 := by
  constructor
  · rintro ⟨a,b,h,g⟩
    omega
  · intro h
    exact ⟨(x+y)/2,(x-y)/2,by omega,by omega⟩

theorem pair_unique (a b c d : Int) (h : a+b = c+d) (g : a-b = c-d) :
    a = c ∧ b = d := by omega

def Lift4 (x y z w : Int) := ∃ a b c d : Int,
  x = a+b+c+d ∧ y = a-b+c-d ∧ z = a+b-c-d ∧ w = a-b-c+d

theorem square_iff (x y z w : Int) :
    Lift4 x y z w ↔ PairLift x y ∧ PairLift x z ∧ PairLift x w ∧
      (w-z-y+x)%4 = 0 := by
  simp only [pair_iff]
  constructor
  · rintro ⟨a,b,c,d,h1,h2,h3,h4⟩
    omega
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨(x+y+z+w)/4,(x-y+z-w)/4,(x+y-z-w)/4,(x-y-z+w)/4,
      by omega,by omega,by omega,by omega⟩

def sign (x : Bool) : Int := if x then -1 else 1

theorem sign_square (x y z w : Bool) :
    Lift4 (sign x) (sign y) (sign z) (sign w) ↔ (x ^^ y ^^ z ^^ w) = false := by
  simp only [square_iff, pair_iff]
  cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem fourth_bit (x y z : Bool) :
    ∀ w, Lift4 (sign x) (sign y) (sign z) (sign w) ↔ w = (x ^^ y ^^ z) := by
  intro w
  rw [sign_square]
  cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem first_failure : PairLift 1 1 ∧ PairLift 1 (-1) ∧ ¬ Lift4 1 1 1 (-1) := by
  simp only [square_iff, pair_iff]
  decide

-- The normalized coboundary of a sign exponent on an XOR group.
theorem cocycle {G : Type} (add : G → G → G)
    (assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (f : G → Bool) (o x y z : G) :
    let d := fun a b => f o ^^ f a ^^ f b ^^ f (add a b)
    (d x y ^^ d (add x y) z) = (d y z ^^ d x (add y z)) := by
  dsimp only
  rw [assoc]
  have cancel (p q : Bool) : (p ^^ (p ^^ q)) = q := by cases p <;> cases q <;> decide
  simp only [Bool.xor_left_comm, Bool.xor_comm, cancel]

theorem zero_syndrome {G : Type} (add : G → G → G) (f : G → Bool) (o : G) :
    (∀ a b, (f o ^^ f a ^^ f b ^^ f (add a b)) = false) ↔
      ∀ a b, (f (add a b) ^^ f o) = ((f a ^^ f o) ^^ (f b ^^ f o)) := by
  have bit (x y z w : Bool) :
      (x ^^ y ^^ z ^^ w) = false ↔ (w ^^ x) = ((y ^^ x) ^^ (z ^^ x)) := by
    cases x <;> cases y <;> cases z <;> cases w <;> decide
  simp only [bit]
theorem mod_four_kernel (a b : Int) :
    ((a+b)%4 = 0 ∧ (a-b)%4 = 0) ↔
    (a%4 = 0 ∧ b%4 = 0) ∨ (a%4 = 2 ∧ b%4 = 2) := by omega

end Signs

section Walsh
def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

abbrev Block (n : Nat) := Cube n → Int

def W : (n : Nat) → Block n → Block n
  | 0, f => f
  | n+1, f => fun (b,x) =>
    W n (fun y => f (false,y)) x + sign b * W n (fun y => f (true,y)) x

theorem linear (n : Nat) (f g : Block n) (a b : Int) (x : Cube n) :
    W n (fun y => a * f y + b * g y) x = a * W n f x + b * W n g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨s,y⟩ := x
    simp only [W]
    rw [ih (fun i => f (false,i)) (fun i => g (false,i)),
        ih (fun i => f (true,i)) (fun i => g (true,i))]
    grind

theorem twice (n : Nat) (f : Block n) (x : Cube n) :
    W n (W n f) x = 2^n * f x := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    obtain ⟨s,y⟩ := x
    let u := W n (fun i => f (false,i))
    let v := W n (fun i => f (true,i))
    have h (b : Bool) : W n (fun i => u i + sign b * v i) y =
        2^n * f (false,y) + sign b * (2^n * f (true,y)) := by
      simpa only [u,v,Int.one_mul,ih] using linear n u v 1 (sign b) y
    change W n (fun i => u i + sign false * v i) y +
        sign s * W n (fun i => u i + sign true * v i) y = _
    rw [h,h,Int.pow_succ]
    cases s <;> simp only [sign, ite_true, Bool.false_eq_true, ite_false] <;> grind

theorem injective (n : Nat) (f g : Block n) (h : W n f = W n g) : f = g := by
  funext x
  apply Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (m:=n) (by decide : (2:Int) ≠ 0))
  rw [← twice, ← twice, h]

theorem lift_iff (n : Nat) (f : Block n) :
    (∃ g, W n g = f) ↔ (∀ x, 2^n ∣ W n f x) := by
  constructor
  · rintro ⟨g,rfl⟩ x
    exact ⟨g x,twice n g x⟩
  · intro h
    let g : Block n := fun x => Classical.choose (h x)
    have hg : W n f = fun x => 2^n * g x := funext (fun x => Classical.choose_spec (h x))
    refine ⟨g,injective n (W n g) f ?_⟩
    funext x
    rw [twice, hg]

theorem common_parity (n : Nat) (f : Block n) (x y : Cube n) :
    (W n f x) % 2 = (W n f y) % 2 := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    have h := ih (fun i => f (false,i)) x y
    have j := ih (fun i => f (true,i)) x y
    cases a <;> cases b <;> simp [W,sign] <;> omega

-- An affine exponent restricts to an affine lower half, and its upper
-- half differs by one global bit. Bool with xor represents F_2.
def Affine : (n : Nat) → (Cube n → Bool) → Prop
  | 0, _ => True
  | n+1, f => Affine n (fun i => f (false,i)) ∧
      ∃ b, ∀ i, f (true,i) = (f (false,i) ^^ b)

def origin : (n : Nat) → Cube n
  | 0 => ()
  | n+1 => (false,origin n)

theorem split_bit (a b : Int) (l r : Bool) (h : a+b = sign l) (j : a-b = sign r) :
    r = (l ^^ decide (a % 2 = 0)) := by
  cases l <;> cases r <;> simp [sign] at * <;> omega

theorem sign_iff_affine (n : Nat) (f : Cube n → Bool) :
    (∃ g, W n g = fun i => sign (f i)) ↔ Affine n f := by
  induction n with
  | zero =>
    exact ⟨fun _ => trivial,fun _ => ⟨fun i => sign (f i),rfl⟩⟩
  | succ n ih =>
    let l := fun i : Cube n => f (false,i)
    let r := fun i : Cube n => f (true,i)
    change _ ↔ Affine n l ∧ ∃ b, ∀ i, r i = (l i ^^ b)
    constructor
    · rintro ⟨g,hg⟩
      let u := fun i : Cube n => g (false,i)
      let v := fun i : Cube n => g (true,i)
      have h (i : Cube n) : W n u i + W n v i = sign (l i) := by
        simpa [W,sign,u,v,l] using congrFun hg (false,i)
      have j (i : Cube n) : W n u i - W n v i = sign (r i) := by
        simpa [W,sign,u,v,r,Int.sub_eq_add_neg] using congrFun hg (true,i)
      constructor
      · apply (ih l).mp
        refine ⟨fun i => 1*u i+1*v i, ?_⟩
        funext i
        rw [linear,Int.one_mul,Int.one_mul,h]
      · refine ⟨decide (W n u (origin n) % 2 = 0), ?_⟩
        intro i
        rw [common_parity n u (origin n) i]
        exact split_bit _ _ _ _ (h i) (j i)
    · rintro ⟨hl,b,hb⟩
      obtain ⟨u,hu⟩ := (ih l).mpr hl
      have zero (i : Cube n) : W n (fun _ => 0) i = 0 := by
        simpa using linear n u u 0 0 i
      refine ⟨fun (s,i) => if s = b then u i else 0, ?_⟩
      funext p
      obtain ⟨s,i⟩ := p
      have hh : f (true,i) = (f (false,i) ^^ b) := hb i
      cases b <;> cases s <;> simp [W,hu,zero,l,hh,sign] <;>
        split <;> split <;> grind
end Walsh
end Paper2Paper8Seams
#print axioms Paper2Paper8Seams.determinant_formula
#print axioms Paper2Paper8Seams.third_difference
#print axioms Paper2Paper8Seams.defect
#print axioms Paper2Paper8Seams.trace_closure
#print axioms Paper2Paper8Seams.pin_mass
#print axioms Paper2Paper8Seams.allowance_squeeze
#print axioms Paper2Paper8Seams.cancel_third
#print axioms Paper2Paper8Seams.cancel_first_two
#print axioms Paper2Paper8Seams.pair_iff
#print axioms Paper2Paper8Seams.pair_unique
#print axioms Paper2Paper8Seams.square_iff
#print axioms Paper2Paper8Seams.sign_square
#print axioms Paper2Paper8Seams.fourth_bit
#print axioms Paper2Paper8Seams.first_failure
#print axioms Paper2Paper8Seams.cocycle
#print axioms Paper2Paper8Seams.zero_syndrome
#print axioms Paper2Paper8Seams.mod_four_kernel
#print axioms Paper2Paper8Seams.linear
#print axioms Paper2Paper8Seams.twice
#print axioms Paper2Paper8Seams.injective
#print axioms Paper2Paper8Seams.lift_iff
#print axioms Paper2Paper8Seams.common_parity
#print axioms Paper2Paper8Seams.split_bit
#print axioms Paper2Paper8Seams.sign_iff_affine
