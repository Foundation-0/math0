import Init

/-! Ranked filtrations, admissible changes of representatives, and separation
    by multilinear observations. The tests and levels may have different types.
    Natural costs are in units chosen after clearing denominators. -/
namespace Bedrock

structure Window (X V I J : Type) where
  cut : X → Nat → V → Prop
  nested : ∀ x a b, a ≤ b → ∀ v, cut x a v → cut x b v
  rank : X → Nat → Nat
  strict : ∀ x y a b, (∀ v, cut x a v → cut y b v) →
    (∃ v, cut y b v ∧ ¬ cut x a v) → rank x a < rank y b
  invariant : ∀ x y a b, (∀ v, cut x a v ↔ cut y b v) → rank x a = rank y b
  level : I → Nat
  height : I → X → Nat
  cap : I → Nat
  localTest : J → X → Prop

namespace Window
variable {X V I J : Type} (W : Window X V I J)

def Same (x y : X) : Prop := ∀ n v, W.cut x n v ↔ W.cut y n v

def Light (i : I) (x : X) : Prop :=
  ∃ z, (∀ v, W.cut x (W.level i) v ↔ W.cut z (W.level i) v) ∧
    W.height i z ≤ W.cap i

def HeightBound (x : X) : Prop := ∀ i, W.Light i x
def TransportShortness (x : X) : Prop := ∀ j, W.localTest j x
def Good (x : X) : Prop := W.HeightBound x ∧ W.TransportShortness x
def GenericUniqueness : Prop := ∀ x y, W.Good x → W.Good y → W.Same x y

theorem height_congr {x y} (h : W.Same x y) (hx : W.HeightBound x) :
    W.HeightBound y := by
  intro i
  obtain ⟨z, hz, le⟩ := hx i
  exact ⟨z, fun v => (h _ v).symm.trans (hz v), le⟩

theorem rank_rigidity (u : W.GenericUniqueness) {x y} (a : W.Good x)
    (b : W.Good y) (n : Nat) : W.rank x n = W.rank y n :=
  W.invariant x y n n (u x y a b n)

theorem rank_gap {x y a b} (h : ∀ v, W.cut x a v → W.cut y b v)
    (le : W.rank y b ≤ W.rank x a) : ∀ v, W.cut y b v → W.cut x a v := by
  intro v hv
  apply Classical.byContradiction
  intro hn
  exact Nat.not_lt_of_ge le (W.strict x y a b h ⟨v, hv, hn⟩)

def Pass (x : X) : Sum I J → Prop
  | .inl i => W.Light i x
  | .inr j => W.localTest j x

theorem pass_iff (x : X) : (∀ t, W.Pass x t) ↔ W.Good x := by
  constructor
  · intro h
    exact ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
  · intro h t
    cases t with
    | inl i => exact h.1 i
    | inr j => exact h.2 j

/-- A retained test set isolates exactly when it hits every rival's failures. -/
theorem hitting {x} (keep : Sum I J → Prop) :
    (∀ y, (∀ t, keep t → W.Pass y t) → W.Same x y) ↔
    (∀ y, ¬ W.Same x y → ∃ t, keep t ∧ ¬ W.Pass y t) := by
  constructor
  · intro h y bad
    apply Classical.byContradiction
    intro empty
    apply bad
    apply h y
    intro t ht
    exact Classical.byContradiction fun miss => empty ⟨t, ht, miss⟩
  · intro h y ok
    apply Classical.byContradiction
    intro bad
    obtain ⟨t, ht, miss⟩ := h y bad
    exact miss (ok t ht)

/-- A list of possible raw rivals admits a certificate with at most one
    retained test per entry. Different representatives can fail different tests. -/
theorem finite_core (u : W.GenericUniqueness) {x} (a : W.Good x) (xs : List X) :
    ∃ ts : List (Sum I J), ts.length ≤ xs.length ∧
      ∀ y ∈ xs, (∀ t ∈ ts, W.Pass y t) → W.Same x y := by
  induction xs with
  | nil => exact ⟨[], Nat.le_refl _, by simp⟩
  | cons z zs ih =>
    obtain ⟨ts, size, core⟩ := ih
    by_cases e : W.Same x z
    · refine ⟨ts, Nat.le.step size, ?_⟩
      intro y mem ok
      rcases List.mem_cons.mp mem with rfl | h
      · exact e
      · exact core y h ok
    · have isolate : ∀ y, (∀ t, True → W.Pass y t) → W.Same x y :=
        fun y h => u x y a ((W.pass_iff y).mp fun t => h t trivial)
      obtain ⟨t, _, miss⟩ := (W.hitting (x := x) (fun _ => True)).mp isolate z e
      refine ⟨t :: ts, Nat.succ_le_succ size, ?_⟩
      intro y mem ok
      rcases List.mem_cons.mp mem with rfl | h
      · exact (miss (ok t List.mem_cons_self)).elim
      · exact core y h fun s hs => ok s (List.mem_cons_of_mem _ hs)

/-- Joining two allowed lists of tests by weakening to a common unique regime. -/
theorem common_regime {x y} (A B C : Sum I J → Prop)
    (ca : ∀ t, C t → A t) (cb : ∀ t, C t → B t)
    (unique : ∀ v w, (∀ t, C t → W.Pass v t) → (∀ t, C t → W.Pass w t) → W.Same v w)
    (a : ∀ t, A t → W.Pass x t) (b : ∀ t, B t → W.Pass y t) : W.Same x y :=
  unique x y (fun t h => a t (ca t h)) (fun t h => b t (cb t h))

/-- Local certificates for constructing a competing filtration.
    No relation between the old and new generic cuts is assumed. -/
structure Change (f : X → X) : Prop where
  lift : ∀ x, W.TransportShortness x → ∀ i z, (∀ v, W.cut x (W.level i) v ↔ W.cut z (W.level i) v) →
    W.height i z ≤ W.cap i → W.Light i (f x)
  push : ∀ x, W.HeightBound x → W.TransportShortness x → W.TransportShortness (f x)

variable {W} {x : X} {f g : X → X}

theorem Change.good (c : W.Change f) (a : W.Good x) : W.Good (f x) := by
  refine ⟨?_, c.push x a.1 a.2⟩
  intro i
  obtain ⟨z, e, l⟩ := a.1 i
  exact c.lift x a.2 i z e l

theorem confluence (u : W.GenericUniqueness) (a : W.Good x)
    (c : W.Change f) (d : W.Change g) : W.Same (f x) (g x) :=
  u _ _ (c.good a) (d.good a)

theorem transport (u : W.GenericUniqueness) (a : W.Good x) (c : W.Change f)
    (op : V → V) (move : ∀ n v, W.cut x n v ↔ W.cut (f x) n (op v)) :
    ∀ n v, W.cut x n v ↔ W.cut x n (op v) :=
  fun n v => (move n v).trans (u _ _ (c.good a) a n (op v))

theorem closure (u : W.GenericUniqueness) (a : W.Good x) (c : W.Change f)
    (one : V) (mul : V → V → V) (unit : W.cut (f x) 0 one)
    (cover : ∀ i j v w, W.cut x i v → W.cut x j w → W.cut (f x) (i+j) (mul v w)) :
    W.cut x 0 one ∧
    ∀ i j v w, W.cut x i v → W.cut x j w → W.cut x (i+j) (mul v w) :=
  ⟨(u _ _ (c.good a) a _ _).mp unit,
    fun i j v w hv hw => (u _ _ (c.good a) a _ _).mp (cover i j v w hv hw)⟩

/-- A map bound is relative to an explicit scalar filtration. -/
def TraceBound (W : Window X V I J) {S : Type} (x : X) (scalar : Nat → S → Prop)
    (trace : V → S) (mul : V → V → V) (i : Nat) (v : V) : Prop :=
  ∀ j w, W.cut x j w → scalar (i+j) (trace (mul w v))

theorem duality {S : Type} (u : W.GenericUniqueness) (a : W.Good x) (c : W.Change f)
    (scalar : Nat → S → Prop) (trace : V → S) (mul : V → V → V)
    (polar : ∀ i v, W.cut (f x) i v ↔ W.TraceBound x scalar trace mul i v) :
    ∀ i v, W.cut x i v ↔ W.TraceBound x scalar trace mul i v :=
  fun i v => (u _ _ a (c.good a) i v).trans (polar i v)

/-- The opposition squeeze after clearing denominators. -/
theorem opposition {energy base pair defect : Nat}
    (identity : defect + 2 * pair = energy + base)
    (lower : base ≤ pair) (upper : energy ≤ base) :
    defect = 0 ∧ pair = base ∧ energy = base := by omega

end Window

namespace Tensor
open Lean.Grind
variable {K B C : Type} [Field K] {n m r : Nat}
abbrev Vec (K : Type) (n : Nat) := Fin n → K
abbrev Table (K B C : Type) (n : Nat) := Vec K n → B → C → K

def shear (x y : Vec K n) (a : K) : Vec K n := fun i => x i - a * y i

def Linear (f : Vec K n → K) : Prop :=
  ∀ x y a, f (shear x y a) = f x - a * f y

/-- Evaluated first input, basis labels on the second input and output. -/
inductive CP {K B C : Type} [Field K] {n : Nat} : Nat → Table K B C n → Prop where
  | zero : CP 0 (fun _ _ _ => 0)
  | term {r : Nat} {T : Table K B C n} (f : Vec K n → K) (hf : Linear f)
      (b : B → K) (c : C → K) (tail : CP r T) :
      CP (r+1) (fun x i j => f x * b i * c j + T x i j)

structure Section (K : Type) [Field K] (n : Nat) where
  run : Vec K n → Vec K (n+1)
  linear : ∀ x y a, run (shear x y a) = shear (run x) (run y) a
  tail : ∀ x (i : Fin n), run x i.succ = x i

def headVec (K : Type) [Field K] (n : Nat) : Vec K (n+1) :=
  fun i => if i = 0 then 1 else 0

def pad (x : Vec K n) : Vec K (n+1) := Fin.cases 0 x

theorem pad_shear (x y : Vec K n) (a : K) :
    pad (shear x y a) = shear (pad x) (pad y) a := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (0 : K) = 0 - a * 0
    rw [Semiring.mul_zero, AddCommGroup.sub_self]
  · rfl

theorem eliminate (f : Vec K (n+1) → K) (hf : Linear f)
    (nz : f (headVec K n) ≠ 0) : ∃ s : Section K n, ∀ x, f (s.run x) = 0 := by
  let e := headVec K n
  let p := fun x : Vec K n => shear (pad x) e (f (pad x) / f e)
  have lin : ∀ x y a, p (shear x y a) = shear (p x) (p y) a := by
    intro x y a
    unfold p
    rw [pad_shear, hf]
    funext i
    simp only [shear, Field.div_eq_mul_inv]
    grind
  have back : ∀ x (i : Fin n), p x i.succ = x i := by
    intro x i
    change x i - (f (pad x) / f e) * e i.succ = x i
    have he : e i.succ = 0 := ite_eq_right_iff.mpr fun h => (Fin.succ_ne_zero i h).elim
    rw [he, Semiring.mul_zero, Ring.sub_eq_add_neg, AddCommGroup.neg_zero, Semiring.add_zero]
  refine ⟨⟨p, lin, back⟩, fun x => ?_⟩
  change f (shear (pad x) e (f (pad x) / f e)) = 0
  rw [hf, Field.div_mul_cancel (show f e ≠ 0 from nz), AddCommGroup.sub_self]

theorem restrict {T : Table K B C (n+1)} (h : CP r T) (s : Section K n) :
    CP r (fun x => T (s.run x)) := by
  induction h with
  | zero => exact CP.zero
  | term f hf b c _ ih =>
    exact CP.term (fun x => f (s.run x))
      (fun x y a => by dsimp only; rw [s.linear, hf]) b c ih

theorem pivot {T : Table K B C (n+1)} (h : CP r T)
    (nz : ¬ ∀ i j, T (headVec K n) i j = 0) :
    ∃ (s : Section K n) (k : Nat), r = k+1 ∧ CP k (fun x => T (s.run x)) := by
  induction h with
  | zero => exact (nz fun _ _ => rfl).elim
  | @term k T f hf b c rest ih =>
    by_cases z : f (headVec K n) = 0
    · have tn : ¬ ∀ i j, T (headVec K n) i j = 0 := by
        intro eq
        apply nz
        intro i j
        dsimp only
        rw [z, Semiring.zero_mul, Semiring.zero_mul, eq, Semiring.add_zero]
      obtain ⟨s, l, e, cp⟩ := ih tn
      exact ⟨s, l+1, congrArg Nat.succ e,
        CP.term (fun x => f (s.run x)) (fun x y a => by dsimp only; rw [s.linear, hf]) b c cp⟩
    · obtain ⟨s, kill⟩ := eliminate f hf z
      refine ⟨s, k, rfl, ?_⟩
      have eq : (fun x i j => f (s.run x) * b i * c j + T (s.run x) i j) =
          (fun x => T (s.run x)) := by
        funext x i j
        rw [kill, Semiring.zero_mul, Semiring.zero_mul, AddCommMonoid.zero_add]
      rw [eq]
      exact restrict rest s

theorem slice_lower {T : Table K B C n} (h : CP r T)
    (sep : ∀ x, (∀ i j, T x i j = 0) → ∀ t, x t = 0) : n ≤ r := by
  induction n generalizing r with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have nz : ¬ ∀ i j, T (headVec K m) i j = 0 := by
      intro e
      have hz := sep _ e 0
      exact Field.zero_ne_one (α := K) (by simpa [headVec] using hz.symm)
    obtain ⟨s, k, eq, cp⟩ := pivot h nz
    rw [eq]
    apply Nat.succ_le_succ
    apply ih cp
    intro x zero t
    exact (s.tail x t).symm.trans (sep _ zero t.succ)

/-- The marked tests need only accept invisible perturbations of the base.
    The coefficient algorithm is arbitrary and may contain zero terms. -/
theorem rank_obstruction {X V I J : Type} {W : Window X V I J} {x : X}
    (u : W.GenericUniqueness) (a : W.Good x) (perturb : Vec K n → X)
    (height : ∀ v, W.HeightBound (perturb v))
    (visible : ∀ v, W.Same x (perturb v) → ∀ t, v t = 0)
    {T : Table K B C n}
    (silent : ∀ v, (∀ i j, T v i j = 0) → W.TransportShortness (perturb v))
    (cp : CP r T) : n ≤ r :=
  slice_lower cp fun v zero => visible v (u _ _ a ⟨height v, silent v zero⟩)

end Tensor

/-! The split binary algebra with all five subspaces and a presentation tag. -/
namespace Split
abbrev Point := Bool × Bool
local instance allPoints (p : Point → Prop) [DecidablePred p] : Decidable (∀ v, p v) :=
  decidable_of_iff (p (false,false) ∧ p (false,true) ∧ p (true,false) ∧ p (true,true))
    ⟨fun h ⟨a,b⟩ => by cases a <;> cases b <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2,
     fun h => ⟨h _, h _, h _, h _⟩⟩

local instance somePoint (p : Point → Prop) [DecidablePred p] : Decidable (∃ v, p v) :=
  decidable_of_iff (p (false,false) ∨ p (false,true) ∨ p (true,false) ∨ p (true,true)) (by
    constructor
    · rintro (h|h|h|h) <;> exact ⟨_, h⟩
    · rintro ⟨⟨a,b⟩, h⟩
      cases a <;> cases b <;> simp [h])

inductive Sub where
  | bot | left | right | diag | top
  deriving DecidableEq
open Bedrock.Split.Sub
abbrev Raw := Sub × Bool

def inside (s : Sub) (v : Point) : Bool :=
  match s with
  | bot => !v.1 && !v.2
  | left => !v.2
  | right => !v.1
  | diag => v.1 == v.2
  | top => true

def dim : Sub → Nat
  | bot => 0
  | top => 2
  | _ => 1

def piece (s : Sub) : Nat → Sub
  | 0 => s
  | _+1 => top

def unit : Point := (true, true)
def mul (v w : Point) : Point := (v.1 && w.1, v.2 && w.2)
def plus (v w : Point) : Point := (v.1 ^^ w.1, v.2 ^^ w.2)
def tr (v : Point) : Bool := v.1 ^^ v.2
def scal : Nat → Bool → Prop
  | 0, v => v = false
  | _+1, _ => True

theorem algebra (a b c : Point) :
    mul unit a = a ∧ mul a b = mul b a ∧ mul (mul a b) c = mul a (mul b c) ∧
    mul a (plus b c) = plus (mul a b) (mul a c) ∧ tr (plus a b) = (tr a ^^ tr b) := by
  revert a b c
  decide

theorem subspaces (s : Sub) : inside s (false, false) = true ∧
    ∀ a b : Point, inside s a = true → inside s b = true → inside s (plus a b) = true := by
  cases s <;> decide

theorem order (s t : Sub) :
    (∀ v : Point, inside s v = true → inside t v = true) →
    (∃ v : Point, inside t v = true ∧ ¬ inside s v = true) → dim s < dim t := by
  cases s <;> cases t <;> decide

theorem separate (s t : Sub) :
    (∀ v : Point, inside s v = true ↔ inside t v = true) → s = t := by
  cases s <;> cases t <;> decide

def model : Window Raw Point Bool Unit where
  cut x n v := inside (piece x.1 n) v = true
  nested x a b hab v hv := by
    cases b with
    | zero => exact (Nat.eq_zero_of_le_zero hab) ▸ hv
    | succ => rfl
  rank x n := dim (piece x.1 n)
  strict _ _ _ _ := order _ _
  invariant _ _ _ _ h := congrArg dim (separate _ _ h)
  level _ := 0
  height i x := dim x.1 + if i = x.2 then 0 else 2
  cap _ := 1
  localTest _ x := inside x.1 unit = true

theorem low_iff (x) : model.HeightBound x ↔ dim x.1 ≤ 1 := by
  constructor
  · intro h
    obtain ⟨z, eq, le⟩ := h true
    have e : x.1 = z.1 := separate _ _ eq
    rw [e]
    exact Nat.le_trans (Nat.le_add_right _ _) le
  · intro h i
    refine ⟨(x.1, i), fun _ => Iff.rfl, ?_⟩
    change dim x.1 + (if i = i then 0 else 2) ≤ 1
    simp only [ite_true, Nat.add_zero, h, eq_self]

theorem selected (x) : model.Good x ↔ x.1 = diag := by
  constructor
  · intro h
    have le := (low_iff x).mp h.1
    have ok : inside x.1 unit = true := h.2 ()
    revert le ok
    cases x.1 <;> decide
  · intro h
    refine ⟨(low_iff x).mpr ?_, fun _ => ?_⟩
    · rw [h]
      decide
    · change inside x.1 unit = true
      rw [h]
      rfl

theorem unique : model.GenericUniqueness := by
  intro x y hx hy n v
  change inside (piece x.1 n) v = true ↔ inside (piece y.1 n) v = true
  rw [(selected _).mp hx, (selected _).mp hy]

theorem no_common_witness : ¬ ∃ z, ∀ i, model.height i z ≤ model.cap i := by
  rintro ⟨⟨s,b⟩, h⟩
  have bad := h (!b)
  change dim s + (if (!b) = b then 0 else 2) ≤ 1 at bad
  cases b <;> simp at bad

theorem nonvacuous : ∃ x y : Raw, x ≠ y ∧ model.Good x ∧ model.Good y ∧
    model.GenericUniqueness ∧
    (∃ a, model.HeightBound a ∧ ¬ model.TransportShortness a) ∧
    (∃ b, model.TransportShortness b ∧ ¬ model.HeightBound b) := by
  exact ⟨(diag,false), (diag,true), by decide, (selected _).mpr rfl,
    (selected _).mpr rfl, unique,
    ⟨(left,false), (low_iff _).mpr (by decide), fun h => by
      have e : false = true := h ()
      contradiction⟩,
    ⟨(top,true), fun _ => rfl, fun h => Nat.not_succ_le_self 1 ((low_iff _).mp h)⟩⟩

def swap : Sub → Sub
  | left => right
  | right => left
  | s => s

def hull : Sub → Sub
  | bot | diag => diag
  | _ => top

def polar : Sub → Sub
  | bot => top
  | top => bot
  | s => swap s

def act (f : Sub → Sub) (x : Raw) : Raw := (f x.1, !x.2)

theorem change (f : Sub → Sub)
    (size : ∀ s, inside s unit = true → dim s ≤ 1 → dim (f s) ≤ 1)
    (mark : ∀ s, dim s ≤ 1 → inside s unit = true → inside (f s) unit = true) :
    model.Change (act f) := by
  constructor
  · intro x ok i z e le
    have eq : x.1 = z.1 := separate _ _ e
    have sm : dim x.1 ≤ 1 := by
      rw [eq]
      exact Nat.le_trans (Nat.le_add_right _ _) le
    exact (low_iff _).mpr (size _ (ok ()) sm) i
  · intro x low short _
    exact mark x.1 ((low_iff _).mp low) (short ())

theorem swap_ok : model.Change (act swap) := by
  apply change <;> intro s <;> cases s <;> decide

theorem hull_ok : model.Change (act hull) := by
  apply change <;> intro s <;> cases s <;> decide

theorem polar_ok : model.Change (act polar) := by
  apply change <;> intro s <;> cases s <;> decide

theorem moved (x : Raw) (i : Nat) (v : Point) :
    model.cut x i v ↔ model.cut (act swap x) i (v.2, v.1) := by
  obtain ⟨s,b⟩ := x
  cases i with
  | succ => exact Iff.rfl
  | zero =>
    change inside s v = true ↔ inside (swap s) (v.2,v.1) = true
    revert v
    cases s <;> decide

theorem covered (x : Raw) (i j : Nat) (v w : Point) :
    model.cut x i v → model.cut x j w → model.cut (act hull x) (i+j) (mul v w) := by
  obtain ⟨s,b⟩ := x
  cases i with
  | succ a => rw [Nat.succ_add]; exact fun _ _ => rfl
  | zero =>
    cases j with
    | succ => exact fun _ _ => rfl
    | zero =>
      change inside s v = true → inside s w = true → inside (hull s) (mul v w) = true
      revert v w
      cases s <;> decide

theorem represented (x : Raw) (i : Nat) (v : Point) :
    model.cut (act polar x) i v ↔ model.TraceBound x scal tr mul i v := by
  cases i with
  | succ a =>
    constructor
    · intro _ j _ _
      rw [Nat.succ_add]
      exact True.intro
    · exact fun _ => rfl
  | zero =>
    have test : inside (polar x.1) v = true ↔
        (∀ w, inside x.1 w = true → tr (mul w v) = false) := by
      revert v
      cases x.1 <;> decide
    constructor
    · intro hv j w hw
      cases j with
      | zero => exact test.mp hv w hw
      | succ => exact True.intro
    · intro h
      exact test.mpr (h 0)

theorem laws (x) (hx : model.Good x) :
    (∀ i v, model.cut x i v ↔ model.cut x i (v.2, v.1)) ∧
    (model.cut x 0 unit ∧ ∀ i j v w, model.cut x i v → model.cut x j w →
      model.cut x (i+j) (mul v w)) ∧
    (∀ i v, model.cut x i v ↔ model.TraceBound x scal tr mul i v) := by
  have hu : model.cut (act hull x) 0 unit := by
    change inside (hull x.1) unit = true
    cases x.1 <;> rfl
  exact ⟨Window.transport unique hx swap_ok (fun v => (v.2,v.1)) (moved x),
    Window.closure unique hx hull_ok unit mul hu (covered x),
    Window.duality unique hx polar_ok scal tr mul (represented x)⟩

end Split

/-! A fully instantiated rank obstruction. The two measured coordinates are
    the slices of evaluation against the two standard basis vectors. -/
namespace Evaluation
open Lean.Grind Split Tensor
variable {K : Type} [Field K] [DecidableEq K]

def observe (v : Vec K 2) (i : Bool) (_ : Unit) : K := if i then v 1 else v 0

def trial (v : Vec K 2) : Raw :=
  (if v 0 = 0 then (if v 1 = 0 then .diag else .right) else .left, false)

theorem trials_low (v : Vec K 2) : model.HeightBound (trial v) := by
  apply (low_iff _).mpr
  unfold trial
  split
  · split <;> exact Nat.le_refl 1
  · exact Nat.le_refl 1

theorem seen (v : Vec K 2) (eq : model.Same (.diag,false) (trial v)) :
    ∀ i, v i = 0 := by
  have h : inside (trial v).1 unit = true := (eq 0 unit).mp rfl
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · intro i
      have e : i = 0 ∨ i = 1 := by omega
      rcases e with rfl | rfl
      · exact h0
      · exact h1
    · simp [trial, h0, h1, inside, unit] at h
  · simp [trial, h0, inside, unit] at h

theorem accepted (v : Vec K 2) (h : ∀ i j, observe v i j = 0) :
    model.TransportShortness (trial v) := by
  have h0 : v 0 = 0 := h false ()
  have h1 : v 1 = 0 := h true ()
  intro _
  change inside (trial v).1 unit = true
  simp [trial, h0, h1, inside, unit]

theorem lower {r : Nat} (cp : CP r (observe (K := K))) : 2 ≤ r :=
  rank_obstruction unique ((selected (.diag,false)).mpr rfl) trial trials_low seen accepted cp

omit [DecidableEq K] in
theorem upper : CP 2 (observe (K := K)) := by
  let b : Bool → K := fun i => if i then 0 else 1
  let c : Bool → K := fun i => if i then 1 else 0
  have e : (observe (K := K)) =
      (fun (v : Vec K 2) i (_ : Unit) => v 0 * b i * 1 + (v 1 * c i * 1 + 0)) := by
    funext v i j
    cases i <;> simp [observe, b, c, Semiring.mul_one, Semiring.mul_zero,
      AddCommMonoid.zero_add, Semiring.add_zero]
  rw [e]
  exact CP.term (fun v => v 0) (fun _ _ _ => rfl) b (fun _ => 1)
    (CP.term (fun v => v 1) (fun _ _ _ => rfl) c (fun _ => 1) CP.zero)

theorem rational_rank : CP 2 (observe (K := Rat)) ∧
    ∀ r, CP r (observe (K := Rat)) → 2 ≤ r := ⟨upper, fun _ => lower⟩

end Evaluation
end Bedrock
