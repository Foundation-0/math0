import Init

namespace Causal

def gap {α : Type} [DecidableEq α] (x y : α) : Nat :=
  if x = y then 0 else 1

def readout (mag s t : Bool) : Int :=
  if s = t then 0 else if mag || s then 1 else -1

def time (a : Int) (s : Bool) := if s then a else -a

/-- Directed causal comparison of events at times `x`, `y` whose squared spatial
separation is `D`.  The condition is stated in the squared form
`D ≤ (x - y)^2`, so `D` may be any (rational, after scaling) squared distance and
the spatial distance `√D` itself is never required to be rational. -/
def cone (x y D : Int) : Int :=
  if y < x ∧ D ≤ (x - y) * (x - y) then 1
  else if x < y ∧ D ≤ (y - x) * (y - x) then -1 else 0

theorem geometry (a b D : Int) (ha : 0 < a) (hb : 0 < b) (s t : Bool) :
    cone (time a s) (time b t) D =
      if b < a ∧ D ≤ (a - b) * (a - b) then time 1 s
      else if a < b ∧ D ≤ (b - a) * (b - a) then -time 1 t
      else if D ≤ (a + b) * (a + b) then readout false s t else 0 := by
  have hab : 0 < a * b := Int.mul_pos ha hb
  cases s <;> cases t <;> simp only [cone, time, readout] <;> grind

def sq (x : Int) := x * x

theorem intervals (a b D : Int) (ha : 0 < a) (hb : 0 < b) (s t p q : Bool) :
    sq (time a s - time b t) - D = sq (time a p - time b q) - D ↔
    readout true s t = readout true p q := by
  rw [Int.sub_left_inj]
  simp only [sq, ← Int.natAbs_mul_self, Int.ofNat_inj, Nat.mul_self_inj]
  cases s <;> cases t <;> cases p <;> cases q <;> simp [time, readout] <;> omega

abbrev C := Option Bool
def col (s t : Bool) : C := if s = t then none else some s
def liftBit (x : Bool) : C := if x then some true else none
def w (m : Bool) (x y : C) :=
  if m then gap x.isSome y.isSome else gap x y

def pw (m s t x y : Bool) :=
  if m = true ∨ s = t then 2 * gap x y
  else gap x y + gap x false + gap y false

theorem localColour : ∀ m a b c d : Bool,
    gap (readout m a b) (readout m c d) = w m (col a c) (col b d) := by decide

theorem localFixed : ∀ m a b x y : Bool,
    2 * gap (readout m a b) (readout m (a ^^ x) (b ^^ y)) = pw m a b x y := by decide

theorem changed : ∀ a b c d : Bool,
    readout false a b ≠ readout false c d ↔ col a c ≠ col b d := by decide

theorem fixedChange : ∀ a b x y : Bool,
    readout false a b ≠ readout false (a ^^ x) (b ^^ y) ↔
      (if a = b then x ≠ y else x = true ∨ y = true) := by decide

structure Edge (V : Type) where
  i : V
  j : V
  mag : Bool

variable {V : Type}
abbrev Sign (V : Type) := V → Bool
abbrev Graph (V : Type) := List (Edge V)
def obs (s : Sign V) (e : Edge V) := readout e.mag (s e.i) (s e.j)
def normal (r i j : V) (a b D : Int) : Edge V :=
  if b < a ∧ D ≤ (a - b) * (a - b) then ⟨r,i,false⟩
  else if a < b ∧ D ≤ (b - a) * (b - a) then ⟨r,j,false⟩
  else if D ≤ (a + b) * (a + b) then ⟨i,j,false⟩ else ⟨r,r,false⟩

theorem normalise (r i j : V) (a b D : Int) (ha : 0 < a) (hb : 0 < b)
    (s t : Sign V) (hs : s r = true) (ht : t r = true) :
    cone (time a (s i)) (time b (s j)) D = cone (time a (t i)) (time b (t j)) D ↔
    obs s (normal r i j a b D) = obs t (normal r i j a b D) := by
  rw [geometry a b D ha hb, geometry a b D ha hb]
  unfold normal
  split
  · simp only [obs, hs, ht]
    cases s i <;> cases t i <;> decide
  split
  · simp only [obs, hs, ht]
    cases s j <;> cases t j <;> decide
  split
  · rfl
  · simp [obs, hs, ht]

def total (g : Graph V) (f : Edge V → Nat) := (g.map f).sum
def dist (g : Graph V) (s t : Sign V) := total g fun e => gap (obs s e) (obs t e)
def tri (g : Graph V) (c : V → C) := total g fun e => w e.mag (c e.i) (c e.j)
def cut (g : Graph V) (x : Sign V) := total g fun e => gap (x e.i) (x e.j)
def fixed (g : Graph V) (s x : Sign V) :=
  total g fun e => pw e.mag (s e.i) (s e.j) (x e.i) (x e.j)
def flip (s x : Sign V) : Sign V := fun i => s i ^^ x i
def colour (s t : Sign V) : V → C := fun i => col (s i) (t i)

theorem cost (g : Graph V) (s t : Sign V) :
    dist g s t = tri g (colour s t) := by
  simp only [dist, tri, total, obs, colour, localColour]

theorem doubled (g : Graph V) (s x : Sign V) :
    2 * dist g s (flip s x) = fixed g s x := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    change 2 * (gap (obs s e) (obs (flip s x) e) + dist g s (flip s x)) =
      pw e.mag (s e.i) (s e.j) (x e.i) (x e.j) + fixed g s x
    rw [Nat.mul_add, ih, ← localFixed]
    rfl

theorem project (g : Graph V) (c : V → C) :
    cut g (fun i => (c i).isSome) ≤ tri g c := by
  have one (m : Bool) (a b : C) : gap a.isSome b.isSome ≤ w m a b := by
    cases a with
    | none => cases b <;> cases m <;> simp [w, gap]
    | some a => cases b <;> cases m <;> simp [w, gap]
  induction g with
  | nil => exact Nat.le_refl _
  | cons e g ih => exact Nat.add_le_add (one e.mag (c e.i) (c e.j)) ih

theorem liftCost (g : Graph V) (x : Sign V) :
    tri g (fun i => liftBit (x i)) = cut g x := by
  have h : ∀ m a b : Bool, w m (liftBit a) (liftBit b) = gap a b := by decide
  simp only [tri, cut, total, h]

def common (s t : Sign V) (g : Graph V) : Nat → Nat → Nat → Prop :=
  g.foldr (fun e next a b d =>
    (∃ (z : Int) (i j : Nat), gap z (obs s e) + i ≤ a ∧
      gap z (obs t e) + j ≤ b ∧ next i j d) ∨
    (∃ k, 1 + k ≤ d ∧ next a b k)) (fun _ _ _ => True)

theorem channel (g : Graph V) (s t : Sign V) (a b d : Nat) :
    common s t g a b d ↔ dist g s t ≤ a + b + d := by
  induction g generalizing a b d with
  | nil => exact iff_of_true trivial (Nat.zero_le _)
  | cons e g ih =>
    unfold common at ih ⊢
    rw [List.foldr_cons]
    change _ ↔ gap (obs s e) (obs t e) + dist g s t ≤ _
    constructor
    · intro h
      rcases h with ⟨z,i,j,hi,hj,h⟩ | ⟨k,hk,h⟩
      · rw [ih] at h
        unfold gap at hi hj ⊢
        split at hi <;> split at hj <;> split <;> omega
      · rw [ih] at h
        unfold gap
        split <;> omega
    · intro h
      by_cases he : obs s e = obs t e
      · left
        refine ⟨obs s e,a,b,?_,?_,(ih a b d).mpr ?_⟩ <;> simp [gap, he] at * <;> omega
      · simp [gap, he] at h
        by_cases ha : 0 < a
        · left
          refine ⟨obs t e,a-1,b,?_,?_,(ih _ _ _).mpr ?_⟩ <;>
            (try simp [gap, Ne.symm he]) <;> omega
        by_cases hb : 0 < b
        · left
          refine ⟨obs s e,a,b-1,?_,?_,(ih _ _ _).mpr ?_⟩ <;>
            (try simp [gap, he]) <;> omega
        · exact .inr ⟨d-1,by omega,(ih _ _ _).mpr (by omega)⟩

def answer (u v : V) (s : Sign V) := readout false (s u) (s v)

theorem pointwise (g : Graph V) (r u v : V) (s : Sign V) (hr : s r = true)
    (a b d : Nat) :
    (∃ t : Sign V, t r = true ∧ answer u v s ≠ answer u v t ∧ common s t g a b d) ↔
    ∃ x : Sign V, x r = false ∧
      (if s u = s v then x u ≠ x v else x u = true ∨ x v = true) ∧
      fixed g s x ≤ 2 * (a+b+d) := by
  have eqv (x : Sign V) :
      (flip s x r = true ∧ answer u v s ≠ answer u v (flip s x) ∧
        common s (flip s x) g a b d) ↔
      x r = false ∧ (if s u = s v then x u ≠ x v else x u = true ∨ x v = true) ∧
        fixed g s x ≤ 2 * (a+b+d) := by
    rw [channel, ← doubled]
    have h : flip s x r = true ↔ x r = false := by
      unfold flip
      rw [hr]
      cases x r <;> decide
    rw [h, show (answer u v s ≠ answer u v (flip s x)) ↔ _ from
      fixedChange (s u) (s v) (x u) (x v)]
    rw [Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  constructor
  · rintro ⟨t,h⟩
    have e : flip s (flip s t) = t := by
      funext i
      exact (show ∀ p q : Bool, (p ^^ (p ^^ q)) = q by decide) (s i) (t i)
    exact ⟨flip s t,(eqv _).mp (by rw [e]; exact h)⟩
  · rintro ⟨x,h⟩
    exact ⟨flip s x,(eqv _).mpr h⟩

def extra (g : Graph V) (u v : V) (k : Nat) : Graph V :=
  List.replicate k ⟨u,v,true⟩ ++ g

theorem copies (g : Graph V) (u v : V) (k : Nat) (c : V → C) :
    tri (extra g u v k) c =
      tri g c + (if (c u).isSome = (c v).isSome then 0 else k) := by
  induction k with
  | zero => simp [extra]
  | succ k ih =>
    unfold extra
    rw [List.replicate_succ, List.cons_append]
    change gap (c u).isSome (c v).isSome + tri (extra g u v k) c = _
    rw [ih]
    unfold gap
    split <;> omega

def clash (g : Graph V) (r u v : V) (trust : Bool) (a b d : Nat) :=
  ∃ s t : Sign V, s r = true ∧ t r = true ∧ answer u v s ≠ answer u v t ∧
    (trust = true → s u ≠ s v ∧ t u ≠ t v) ∧ common s t g a b d

def three (r u v : V) (c : V → C) :=
  c r = none ∧ c u ≠ c v ∧ (c u).isSome = (c v).isSome

theorem uniform (g : Graph V) (r u v : V) (k : Nat) (trust : Bool) (a b d : Nat) :
    clash (extra g u v k) r u v trust a b d ↔
    (trust = false ∧ ∃ x : Sign V, x r = false ∧ x u ≠ x v ∧ cut g x + k ≤ a+b+d) ∨
    (∃ c : V → C, three r u v c ∧ tri g c ≤ a+b+d) := by
  constructor
  · rintro ⟨s,t,hs,ht,hd,hp,h⟩
    let c := colour s t
    have hr : c r = none := by simp [c, colour, col, hs, ht]
    have hn : c u ≠ c v := (changed _ _ _ _).mp hd
    rw [channel, cost, copies] at h
    change tri g c + (if (c u).isSome = (c v).isSome then 0 else k) ≤ _ at h
    by_cases he : (c u).isSome = (c v).isSome
    · exact .inr ⟨c,⟨hr,hn,he⟩,by simpa [he] using h⟩
    · have q : ∀ i j l m : Bool, i ≠ j → l ≠ m →
          (col i l).isSome = (col j m).isSome := by decide
      have hf : trust = false := by
        apply Bool.eq_false_iff.mpr
        intro h1
        exact he (q _ _ _ _ (hp h1).1 (hp h1).2)
      rw [ite_eq_right he] at h
      exact .inl ⟨hf,fun i => (c i).isSome,by simp [hr],he,
        Nat.le_trans (Nat.add_le_add_right (project g c) k) h⟩
  · have realise (c : V → C) (hr : c r = none) (hn : c u ≠ c v)
        (hp : trust = true → (c u).isSome = (c v).isSome)
        (h : tri (extra g u v k) c ≤ a+b+d) :
        clash (extra g u v k) r u v trust a b d := by
      let s := fun i => (c i).getD true
      let t := fun i => !((c i).getD false)
      have eq : colour s t = c := by
        funext i
        change col ((c i).getD true) (!((c i).getD false)) = c i
        cases c i with
        | none => rfl
        | some b => cases b <;> rfl
      refine ⟨s,t,by simp [s,hr],by simp [t,hr],?_,?_,?_⟩
      · apply (changed _ _ _ _).mpr
        change colour s t u ≠ colour s t v
        rwa [eq]
      · intro ht
        have he := hp ht
        simp only [s,t]
        cases hu : c u <;> cases hv : c v <;>
          simp [hu,hv] at he hn ⊢ <;> exact hn
      · rwa [channel,cost,eq]
    rintro (⟨hf,x,hr,hn,h⟩ | ⟨c,⟨hr,hn,he⟩,h⟩)
    · have inj : ∀ i j : Bool, i ≠ j → liftBit i ≠ liftBit j := by decide
      apply realise (fun i => liftBit (x i)) (by rw [hr]; rfl)
        (inj _ _ hn) (by simp [hf])
      rw [copies,liftCost]
      have act : ∀ i : Bool, (liftBit i).isSome = i := by decide
      simpa only [act, ite_eq_right hn] using h
    · apply realise c hr hn (fun _ => he)
      simpa [copies,he] using h

def least {W : Type} (P : W → Prop) (f : W → Nat) (n : Nat) :=
  (∀ x, P x → n ≤ f x) ∧ ∃ x, P x ∧ f x = n

theorem minimumCopies (g : Graph V) (r u v : V) (A B k e z : Nat)
    (ha : least (fun x : Sign V => x r = false ∧ x u ≠ x v) (cut g) A)
    (hb : least (three r u v) (tri g) B) :
    ¬ clash (extra g u v k) r u v false e e z ↔
      2*e+z < B ∧ 2*e+z+1-A ≤ k := by
  rw [uniform]
  constructor
  · intro h
    obtain ⟨x,⟨hr,hn⟩,hx⟩ := ha.2
    obtain ⟨c,hc,ht⟩ := hb.2
    have p : ¬ cut g x + k ≤ e+e+z := fun w => h (.inl ⟨rfl,x,hr,hn,w⟩)
    have q : ¬ tri g c ≤ e+e+z := fun w => h (.inr ⟨c,hc,w⟩)
    constructor <;> omega
  · rintro ⟨h1,h2⟩ (⟨_,x,hr,hn,h⟩ | ⟨c,hc,h⟩)
    · have := ha.1 x ⟨hr,hn⟩
      omega
    · have := hb.1 c hc
      omega

end Causal
