import Init

/-!
Finite separation certificates. Objects and observations are kept separate.
No analytic, asymptotic or empirical hypothesis is inferred from a control.
-/
namespace Inversion

/-- A nonempty restricted class persists, and the new class attains a target
which is impossible throughout the restricted class. -/
def Escape {α : Type} (small large goal : α → Prop) : Prop :=
  (∃ x, small x) ∧ (∀ x, small x → large x) ∧
  (∀ x, small x → ¬goal x) ∧ (∃ x, large x ∧ goal x)

theorem strict {α : Type} {A B T : α → Prop} (h : Escape A B T) :
    (∀ x, A x → B x) ∧ ∃ x, B x ∧ ¬A x := by
  obtain ⟨_, sub, wall, x, hx, tx⟩ := h
  exact ⟨sub, x, hx, fun ha => wall x ha tx⟩

/-- Any deterministic readout of a quotient is constant on each fibre. -/
theorem lost {α β γ : Type} (q : α → β) (t : α → γ) (a b : α)
    (same : q a = q b) (diff : t a ≠ t b) :
    ¬∃ f : β → γ, ∀ x, f (q x) = t x := by
  rintro ⟨f,h⟩
  exact diff ((h a).symm.trans ((congrArg f same).trans (h b)))

/- One undetected hook has cost one. The same logical action by two
singletons has cost two. A flag is read on the hook alone. -/
def bad (flag : Bool) (w : Nat) : Prop := (w = 1 ∧ flag = false) ∨ w = 2
def protects (flag : Bool) : Prop := ∀ w, bad flag w → 2 ≤ w

theorem hook : Escape (fun f => f = false) (fun _ => True) protects := by
  refine ⟨⟨false,rfl⟩, fun _ _ => trivial, ?_, true, trivial, ?_⟩
  · intro f hf h
    have := h 1 (.inl ⟨rfl,hf⟩)
    omega
  · intro w hw
    rcases hw with ⟨_,h⟩ | h
    · contradiction
    · omega

theorem surviving_fault : bad true 2 := .inr rfl

/- Squared heights u are stored as 5u. Uniform samples have moments
E[5u]=5/3 and E[(5u)^2]=5. The pole pair has mass 1/6. -/
def heightTarget (p : Nat × Nat) : Prop :=
  5*p.1 + p.2 = 10 ∧ 5*p.1^2 + p.2^2 = 30

theorem pole : Escape (fun p : Nat × Nat => p.1 = p.2 ∧ p.1 ≤ 5)
    (fun p => p.1 ≤ 5 ∧ p.2 ≤ 5) heightTarget := by
  refine ⟨⟨(0,0),by decide⟩, ?_, ?_, (1,5), by decide, ?_⟩
  · intro p h
    omega
  · intro p h ht
    unfold heightTarget at ht
    omega
  · unfold heightTarget
    decide

/- A singleton-support product covers at most one ordered coefficient.
For any list, the union of its supports has size bounded by total support. -/
theorem singleton_budget (l : List (List Nat)) (h : ∀ a ∈ l, a.length ≤ 1) :
    l.flatten.length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have tail := ih (fun x hx => h x (by simp [hx]))
    have hd := h a (by simp)
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

abbrev Row := List Int
abbrev Term := Row × Row × Row
def seven : List Term := [
  ([1,0,0,1],[1,0,0,1],[1,0,0,1]),
  ([0,0,1,1],[1,0,0,0],[0,0,1,-1]),
  ([1,0,0,0],[0,1,0,-1],[0,1,0,1]),
  ([0,0,0,1],[-1,0,1,0],[1,0,1,0]),
  ([1,1,0,0],[0,0,0,1],[-1,1,0,0]),
  ([-1,0,1,0],[1,1,0,0],[0,0,0,1]),
  ([0,1,0,-1],[0,0,1,1],[1,0,0,0])]

def hit (i j k : Nat) : Int :=
  if i%2 = j/2 ∧ k = 2*(i/2)+j%2 then 1 else 0

def checkMM (l : List Term) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun j => (List.range 4).all fun k =>
  (l.map fun t => t.1[i]! * t.2.1[j]! * t.2.2[k]!).sum == hit i j k

def volume (t : Term) : Nat :=
  (t.1.filter (· != 0)).length * (t.2.1.filter (· != 0)).length *
    (t.2.2.filter (· != 0)).length

def viable (p : List Term) := checkMM p = true ∧ 8 ≤ (p.map volume).sum

def unitRow (i : Nat) : Row := (List.range 4).map fun j => if j=i then 1 else 0

def eight : List Term := (List.range 8).map fun n =>
  (unitRow (n/2), unitRow (n%4), unitRow (2*(n/4)+n%2))

set_option maxHeartbeats 3000000 in
theorem multiplication : Escape
    (fun p => viable p ∧ (p.map volume).sum ≤ p.length) viable (fun p => p.length ≤ 7) := by
  refine ⟨⟨eight, ?_⟩, fun _ h => h.1, ?_, seven, ?_, by decide⟩
  · unfold viable
    decide
  · intro p h he
    have ha := h.1.2
    omega
  · unfold viable
    decide

/- At degree one evaluation at pi forces b ≤ a. The polynomial
6+8 cos(t)+2 cos(2t) is the squared modulus of (1+z)^2. -/
def nonneg (p : Int × Int × Int) : Prop :=
  ∀ x y : Int, 0 < y → -y ≤ x → x ≤ y →
    0 ≤ p.1*y*y + p.2.1*x*y + p.2.2*(2*x*x-y*y)

theorem harmonic : Escape (fun p => nonneg p ∧ p.2.2 = 0)
    nonneg (fun p => p.1 < p.2.1) := by
  refine ⟨⟨(1,0,0), ?_, rfl⟩, fun _ h => h.1, ?_, (6,8,2), ?_, by decide⟩
  · intro x y hy _ _
    simp
    exact Int.mul_nonneg (by omega) (by omega)
  · intro p h ht
    have z := h.1 (-1) 1 (by decide) (by decide) (by decide)
    simp [h.2] at z
    omega
  · intro x y _ h _
    change 0 ≤ 6*y*y + 8*x*y + 2*(2*x*x-y*y)
    have hq : 0 ≤ (x+y)*(x+y) := Int.mul_nonneg (by omega) (by omega)
    have he : 6*y*y + 8*x*y + 2*(2*x*x-y*y) = 4*((x+y)*(x+y)) := by grind
    omega

/- Dropping a fixed choice of dual line, in a rational two-site example.
The pair stores the chosen index at each site. -/
def gain (p : Bool × Bool) : Prop := p.1 = false ∧ p.2 = true
theorem dual_choice : Escape (fun p : Bool × Bool => p.1=p.2)
    (fun _ => True) gain := by
  refine ⟨⟨(true,true),rfl⟩, fun _ _ => trivial, ?_, (false,true), trivial, rfl, rfl⟩
  intro p h t
  exact Bool.false_ne_true (t.1.symm.trans (h.trans t.2))

/- Truth tables are four bits, with inputs 0011 and 0101. -/
def step (s : List Nat) : List Nat :=
  s ++ (s.map (fun x => 15 ^^^ x)) ++
  (s.flatMap (fun x => s.flatMap (fun y => [x &&& y, x ||| y])))

def occurs : Nat → List Nat → Nat → Bool
  | 0, s, x => s.contains x
  | n+1, s, x => (step s).any fun z => occurs n (z::s) x

set_option maxHeartbeats 3000000 in
theorem budget3 : occurs 3 [3,5] 6 = false := by decide

theorem budget4 : 7 ∈ step [3,5] ∧ 1 ∈ step [7,3,5] ∧
    14 ∈ step [1,7,3,5] ∧ 6 ∈ step [14,1,7,3,5] := by decide

theorem hard_selection : (occurs 3 [3,5] 6 = false ∧ occurs 3 [3,5] 9 = false) ∧
    (6 : Nat) < 9 ∧ occurs 3 [3,5] 3 = true := by
  set_option maxHeartbeats 3000000 in
    decide

/- Independent evenness of both length-three words can be dropped while
keeping the sum even and the skew cancellation. Entries are at +1,-1. -/
def evenBoth (t : (Int × Int) × (Int × Int)) :=
  t.1.1 = t.1.2 ∧ t.2.1 = t.2.2
def cancel (t : (Int × Int) × (Int × Int)) :=
  t.1.1 + t.2.1 = t.1.2 + t.2.2
theorem paired : Escape evenBoth cancel (fun t => t.1.1 = 0 ∧ t.1.2 = 1) := by
  refine ⟨⟨((1,1),(1,1)),rfl,rfl⟩, ?_, ?_, ((0,1),(1,0)), ?_, rfl,rfl⟩
  · intro t h
    unfold evenBoth at h
    unfold cancel
    omega
  · intro t h t'
    unfold evenBoth at h
    omega
  · unfold cancel
    decide

/- A pair cut discards a forged triangle with an antipodal edge. -/
def det (x y z : Int) := 8+2*x*y*z-2*(x*x+y*y+z*z)
def pairs (t : Int × Int × Int) :=
  -2 ≤ t.1 ∧ t.1 ≤ 1 ∧ -2 ≤ t.2.1 ∧ t.2.1 ≤ 1 ∧ -2 ≤ t.2.2 ∧ t.2.2 ≤ 1

theorem gram : Escape (fun t => pairs t ∧ 0 ≤ det t.1 t.2.1 t.2.2)
    pairs (fun t => det t.1 t.2.1 t.2.2 < 0) := by
  refine ⟨⟨(0,0,0),?_⟩, fun _ h => h.1, fun _ h => Int.not_lt.mpr h.2, (-2,1,1),?_⟩
  · unfold pairs det
    decide
  · unfold pairs det
    decide

/- Every triangle-free colouring of K5 has degree two at every vertex
by the usual three-neighbour argument. The cycle witnesses both bounds. -/
def red (i j : Nat) : Bool := ((i+1)%5 == j%5) || ((j+1)%5 == i%5)
def safe (a b c : Bool) := !(a==b && b==c)
def cycle : Bool := (List.range 5).all fun i => (List.range 5).all fun j =>
  (List.range 5).all fun k => i==j || i==k || j==k || safe (red i j) (red j k) (red k i)

theorem cycle_safe : cycle = true := by decide

theorem cannot_attach : ∀ a b c d e : Bool,
    ¬(safe a b true ∧ safe b c true ∧ safe c d true ∧ safe d e true ∧ safe e a true ∧
      safe a c false ∧ safe b d false ∧ safe c e false ∧ safe d a false ∧ safe e b false) := by
  decide

theorem defect_sum (old survivors deleted : Nat)
    (h : old = 16 ∨ old = 18 ∨ old = 19 ∨ old = 20 ∨ old = 22)
    (cap : old ≤ if old=22 then 4*deleted else 3*deleted)
    (balance : survivors + deleted = 304) : survivors ≤ 298 := by
  split at cap <;> omega

theorem six_possible : 16 ≤ 3*6 ∧ 298+6=304 := by decide

/- Intrinsic coordinates versus reductions in the ambient module. -/
def ambient (p : Nat × Nat) := ((p.1+p.2)%2,(p.2+2-p.1)%2)
def intrinsic (p : Nat × Nat) := ((p.1+p.2)%2,p.1%2)

theorem collision :
    (¬∃ f : Nat × Nat → Nat × Nat, ∀ p, f (ambient p) = intrinsic p) ∧
    intrinsic (0,0) ≠ intrinsic (1,1) :=
  ⟨lost ambient intrinsic (0,0) (1,1) (by decide) (by decide),by decide⟩

def cell (b : Bool) : Nat → Bool := fun n => b && n%2==0
theorem discarded : (∀ n, cell true (2*n+1) = cell false (2*n+1)) ∧
    (∀ n, cell true (2*n) ≠ cell false (2*n)) := by
  constructor <;> intro n <;> simp [cell] <;> omega

/- A streaming summary which forgets order. -/
def swap (a : Bool) (i : Nat) : Nat :=
  if a then (if i=1 then 2 else if i=2 then 1 else i)
  else (if i=0 then 1 else if i=1 then 0 else i)
def readPair (p : Bool × Bool) := swap p.2 (swap p.1 0)
def counts (p : Bool × Bool) := p.1.toNat + p.2.toNat

theorem chronology :
    (¬∃ f : Nat → Nat, ∀ p, f (counts p) = readPair p) ∧
    readPair (false,true) = 2 ∧ readPair (true,false) = 1 :=
  ⟨lost counts readPair (false,true) (true,false) (by decide) (by decide), rfl, rfl⟩

/- Integral section counts versus the continuous midpoint. -/
theorem integral_cut (b n : Int) : 0 ≤ (n-b)*(n-b-1) := by
  by_cases h : n ≤ b
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

theorem midpoint : (0:Int)*(0-2)=0 ∧ (1:Int)*(1-2)<0 ∧ (2:Int)*(2-2)=0 := by decide

/- A nonempty family of monochromatic edge tables and an explicit escape. -/
def good (r : Nat → Nat → Bool) : Bool :=
  (List.range 5).all fun i => (List.range 5).all fun j =>
  (List.range 5).all fun k => i==j || i==k || j==k || safe (r i j) (r j k) (r k i)
def admissible (r : Nat → Nat → Bool) : Prop :=
  ∀ i j, r i j = r j i

theorem colour_symmetry : Escape (fun r => ∃ b : Bool, r = fun _ _ => b)
    admissible (fun r => good r = true) := by
  refine ⟨⟨(fun _ _ => false),false,rfl⟩,?_,?_,red,?_,cycle_safe⟩
  · rintro _ ⟨b,rfl⟩ i j
    rfl
  · rintro _ ⟨b,rfl⟩
    cases b <;> decide
  · intro i j
    unfold red
    exact Bool.or_comm _ _

/- Two hypotheses with the same retained statistic demand different answers.
The full observation admits the identity readout. -/
def Factors {α β γ : Type} (q : α → β) (f : α → γ) : Prop :=
  ∃ g : β → γ, ∀ a, g (q a) = f a

theorem reveal {α β γ : Type} (q : α → β) (f : α → γ) (x y : α)
    (h : q x = q y) (k : f x ≠ f y) :
    Escape (Factors q) (Factors (fun a : α => a)) (fun g => g = f) := by
  refine ⟨⟨(fun _ => f x),(fun _ => f x),fun _ => rfl⟩,?_,?_,f,⟨f,fun _ => rfl⟩,rfl⟩
  · exact fun g _ => ⟨g,fun _ => rfl⟩
  · intro g hg he
    subst g
    exact lost q f x y h k hg

theorem recover_order : Escape (Factors counts) (Factors (fun p => p))
    (fun g => g = readPair) :=
  reveal counts readPair (false,true) (true,false) (by decide) (by decide)

theorem recover_lattice : Escape (Factors ambient) (Factors (fun p => p))
    (fun g => g = intrinsic) :=
  reveal ambient intrinsic (0,0) (1,1) (by decide) (by decide)

/- At budget three the hard subset can be thinned to the least hole.
Pin every earlier table, not just one earlier comparison. -/
set_option maxHeartbeats 3000000 in
theorem earlier : ((List.range 6).all (occurs 3 [3,5])) = true := by decide

def largeChoice (s : Nat → Bool) := s 6 = true ∧ s 9 = true
def thinChoice (s : Nat → Bool) := s 6 = true ∧ s 9 = false

theorem canonical : Escape largeChoice (fun s => s 6 = true) thinChoice := by
  refine ⟨⟨(fun _ => true),rfl,rfl⟩, fun _ h => h.1, ?_,
    (fun i => i == 6),rfl,rfl,rfl⟩
  intro s h k
  exact Bool.false_ne_true (k.2.symm.trans h.2)

/- A sharp local-vs-joint obstruction to reconstructing an integral law.
Here 0,1,2 denote the moments scaled by two. -/
theorem parity_escape : Escape (fun v : Nat => v ≤ 2 ∧ v % 2 = 0)
    (fun v => v ≤ 2) (fun v => v = 1) := by
  refine ⟨⟨0,by decide⟩, fun _ h => h.1,?_, 1,by decide⟩
  intro v h he
  omega

end Inversion
