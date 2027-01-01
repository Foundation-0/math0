import Init

/-! Finite orbits of two sign rules. A spin is true for plus and false for minus. -/

namespace Dynamics

def run {α : Type} (f : α → α) (s : α) : Nat → α
  | 0 => s
  | t+1 => f (run f s t)

variable {α : Type} {f : α → α} {s : α}

theorem later (f : α → α) (s : α) (i j : Nat) :
    run f s (i+j) = run f (run f s i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

theorem first (f : α → α) (s : α) (t : Nat) :
    run f s (t+1) = run f (f s) t := by
  rw [Nat.add_comm, later]; rfl

theorem collision (c : List α) (h : ∀ i, run f s i ∈ c) :
    ∃ i p, 0 < p ∧ p ≤ c.length ∧ run f s (i+p) = run f s i := by
  apply Classical.byContradiction
  intro bad
  have nd : ((List.range (c.length+1)).map (run f s)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt e
    apply bad
    have := List.mem_range.mp hj
    exact ⟨i, j-i, by omega, by omega, by rw [show i+(j-i) = j by omega, e]⟩
  have le := nd.length_le_of_subset (l₂ := c) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact h i)
  simp at le
  omega

def Least (f : α → α) (s : α) (p : Nat) : Prop :=
  0 < p ∧ run f s p = s ∧ ∀ k, 0 < k → run f s k = s → p ≤ k

theorem minimise {p : Nat} (hp : 0 < p) (e : run f s p = s) :
    ∃ q, q ≤ p ∧ Least f s q := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases b : ∀ k, 0 < k → run f s k = s → p ≤ k
    · exact ⟨p, Nat.le_refl _, hp, e, b⟩
    · apply Classical.byContradiction
      intro no
      apply b
      intro k hk ek
      apply Nat.le_of_not_gt
      intro lt
      obtain ⟨q, le, hq⟩ := ih k lt hk ek
      exact no ⟨q, by omega, hq⟩

end Dynamics

open Dynamics

namespace Skew

abbrev Spins (n : Nat) := Fin n → Bool
abbrev Matrix (R : Type) (n : Nat) := Fin n → Fin n → R
abbrev State (R : Type) (n : Nat) := Matrix R n × Spins n

open Lean.Grind Std

variable {R : Type} [CommRing R]

attribute [local simp] AddCommGroup.neg_neg AddCommGroup.neg_zero

/-- Multiplication by the spin, represented by a Boolean. -/
def act (x : Bool) (v : R) := if x then v else -v
def total {α : Type} (l : List α) (f : α → R) := (l.map f).sum

section Sums
variable {α β : Type}

@[simp] theorem total_nil (f : α → R) : total [] f = 0 := rfl
@[simp] theorem total_cons (a : α) (l : List α) (f : α → R) :
    total (a::l) f = f a + total l f := by simp [total]

theorem distribute (l : List α) (f g : α → R) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => simp only [total_nil]; grind only
  | cons _ _ ih => simp only [total_cons, ih]; grind only

theorem exchange (l : List α) (m : List β) (f : α → β → R) :
    total l (fun i => total m (f i)) = total m (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil =>
    induction m with
    | nil => rfl
    | cons _ _ ih => simp only [total_nil, total_cons] at *; grind only
  | cons a l ih => simp only [total_cons, ih, distribute]

theorem pull (l : List α) (x : Bool) (f : α → R) :
    act x (total l f) = total l (fun i => act x (f i)) := by
  cases x
  · induction l with
    | nil => simp [act]
    | cons a l ih => simp only [total_cons, act, Bool.false_eq_true, ite_false] at *; grind only
  · rfl

end Sums

variable {n : Nat}

def ones : Spins n := fun _ => true
def row (B : Matrix R n) (x : Spins n) (i : Fin n) :=
  total (List.finRange n) fun j => act (x j) (B i j)
def flip (B : Matrix R n) (y : Spins n) : Matrix R n :=
  fun i j => if y i || y j then B i j else -B i j
def SkewSym (B : Matrix R n) := ∀ i j, B i j = -B j i
def Free (B : Matrix R n) := ∀ x i, row B x i ≠ 0
def Good (s : State R n) := SkewSym s.1 ∧ Free s.1

theorem swap (B : Matrix R n) (y : Spins n) (i : Fin n) :
    (row (flip B y) ones i, row (flip B y) y i) =
    if y i then (row B ones i, row B y i) else (row B y i, row B ones i) := by
  cases hi : y i <;> simp only [row, ite_true, Bool.false_eq_true, ite_false] <;>
    apply Prod.ext <;> apply congrArg (total _) <;> funext j <;>
    cases hj : y j <;> simp [flip, hi, hj, ones, act]

def form (B : Matrix R n) (x y : Spins n) :=
  total (List.finRange n) fun i => act (x i) (row B y i)

theorem skewForm {B : Matrix R n} (h : SkewSym B) (x y : Spins n) :
    form B x y = -form B y x := by
  simp only [form, row, pull]
  rw [exchange]
  change _ = act false _
  rw [pull]
  apply congrArg (total _)
  funext i
  rw [pull]
  apply congrArg (total _)
  funext j
  rw [h j i]
  cases x j <;> cases y i <;> simp [act]

variable [LT R] [DecidableLT R]

def sign (v : R) := decide (0 < v)
def mag (v : R) := if 0 < v then v else -v

def response (B : Matrix R n) (x : Spins n) : Spins n := fun i => sign (row B x i)
def step (s : State R n) : State R n :=
  let y := response s.1 s.2
  (flip s.1 y, y)

theorem preserved {s : State R n} (h : Good s) : Good (step s) := by
  let y := response s.1 s.2
  change SkewSym (flip s.1 y) ∧ Free (flip s.1 y)
  constructor
  · intro i j
    unfold flip
    rw [Bool.or_comm (y j), h.1 i j]
    split <;> grind only
  · intro x i
    let w : Spins n := fun j => if y i || y j then x j else !(x j)
    have eq : row (flip s.1 y) x i = row s.1 w i := by
      unfold row
      apply congrArg (total _)
      funext j
      by_cases h : (y i || y j) = true <;> by_cases hx : x j = true <;> simp [flip, w, h, hx, act]
    rw [eq]
    exact h.2 w i

def norm (B : Matrix R n) (x : Spins n) := total (List.finRange n) fun i => mag (row B x i)
def energy (s : State R n) := norm s.1 s.2 + norm s.1 ones

theorem gain {B : Matrix R n} (h : SkewSym B) (x : Spins n) :
    let y := response B x
    energy (step (B,x)) - energy (B,x) = norm B y + form B x y := by
  intro y
  have dual : form B y x = norm B x := by
    apply congrArg (total _)
    funext i
    simp [y, response, sign, act, mag]
  have e : energy (step (B,x)) = norm B y + norm B ones := by
    change norm (flip B y) y + norm (flip B y) ones = _
    unfold norm
    rw [← distribute, ← distribute]
    apply congrArg (total _)
    funext i
    have a := swap B y i
    split at a <;> simp only [Prod.mk.injEq] at a <;> rw [a.1, a.2] <;> grind only
  rw [e, skewForm h x y, dual]
  change _ - (norm B x + norm B ones) = _
  grind only

/-- Enumerate tables over a finite domain, allowing repetitions. -/
def tables {α : Type} (values : List α) : (k : Nat) → List (Fin k → α)
  | 0 => [fun i => Fin.elim0 i]
  | k+1 => values.flatMap fun a => (tables values k).map fun f => Fin.cases a f

theorem listed {α : Type} {v : List α} {k : Nat} (f : Fin k → α)
    (h : ∀ i, f i ∈ v) : f ∈ tables v k := by
  induction k with
  | zero =>
    rw [tables, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    rw [tables, List.mem_flatMap]
    refine ⟨f 0, h _, List.mem_map.mpr ⟨fun i => f i.succ, ih _ (fun _ => h _), ?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

theorem finiteOrbit (s : State R n) :
    ∃ c : List (State R n), ∀ t, run step s t ∈ c := by
  let bits := tables [true,false] n
  let masks := tables bits n
  have allBits (x : Spins n) : x ∈ bits := listed x (by intro i; cases x i <;> simp)
  refine ⟨masks.flatMap fun m => bits.map fun x =>
    ((fun i j => act (m i j) (s.1 i j)), x), ?_⟩
  intro t
  have mask : ∃ m : Fin n → Spins n, ∀ i j, (run step s t).1 i j = act (m i j) (s.1 i j) := by
    induction t with
    | zero => exact ⟨fun _ _ => true, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      let r := run step s k
      let y := response r.1 r.2
      refine ⟨fun i j => if y i || y j then m i j else !(m i j), ?_⟩
      intro i j
      change flip r.1 y i j = _
      have e : r.1 i j = _ := hm i j
      unfold flip
      rw [e]
      by_cases b : (y i || y j) = true <;> simp only [b, ite_true] <;> cases m i j <;> simp [act]
  obtain ⟨m, hm⟩ := mask
  exact List.mem_flatMap.mpr ⟨m, listed m (fun _ => allBits _),
    List.mem_map.mpr ⟨_, allBits _, Prod.ext (funext fun i => funext fun j => (hm i j).symm) rfl⟩⟩

theorem staysGood {s : State R n} (h : Good s) (t : Nat) : Good (run step s t) := by
  induction t with
  | zero => exact h
  | succ _ ih => exact preserved ih

def Stable (s : State R n) := Good s ∧ ∀ t, energy (run step s t) = energy s

theorem stableStep {s : State R n} (h : Stable s) : Stable (step s) := by
  refine ⟨preserved h.1, fun t => ?_⟩
  rw [← first, h.2]
  exact (h.2 1).symm

theorem stableRun {s : State R n} (h : Stable s) (t : Nat) : Stable (run step s t) := by
  induction t with
  | zero => exact h
  | succ _ ih => exact stableStep ih

variable [LE R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

omit [DecidableLT R] in
theorem positiveSum {α : Type} (l : List α) (f : α → R) (h : ∀ i, 0 ≤ f i) :
    0 ≤ total l f ∧ (total l f = 0 → ∀ i ∈ l, f i = 0) := by
  induction l with
  | nil => simp [Std.le_refl]
  | cons a l ih =>
    have := h a
    rw [total_cons]
    refine ⟨by grind only, ?_⟩
    intro e i hi
    rcases List.mem_cons.mp hi with rfl | hm
    · grind only
    · exact ih.2 (by grind only) i hm

omit [DecidableLT R] in
theorem diagonal {B : Matrix R n} (h : SkewSym B) (i : Fin n) : B i i = 0 := by
  have := h i i
  grind only

omit [DecidableLT R] in
theorem selfZero {B : Matrix R n} (h : SkewSym B) (x : Spins n) : form B x x = 0 := by
  have := skewForm h x x
  grind only

theorem monotone {s : State R n} (h : Good s) :
    energy s ≤ energy (step s) ∧
    (energy (step s) = energy s → ∀ i, response s.1 (response s.1 s.2) i = !(s.2 i)) := by
  let y := response s.1 s.2
  let g := fun i => mag (row s.1 y i) + act (s.2 i) (row s.1 y i)
  have e : energy (step s) - energy s = total (List.finRange n) g := by
    rw [gain h.1 s.2]
    exact (distribute _ _ _).symm
  have pos := positiveSum (List.finRange n) g (by
    intro i
    simp only [g, mag, act]
    split <;> split <;> grind only)
  refine ⟨by grind only, ?_⟩
  intro eq i
  have z := pos.2 (by grind only) i (List.mem_finRange i)
  have nz := h.2 y i
  change sign (row s.1 y i) = _
  cases hx : s.2 i <;> simp [g, hx, act, mag, sign] at z ⊢ <;> split at z <;> grind only

/-- A repeated full state bounds every later energy by the same value. -/
theorem settles {s : State R n} (h : Good s) : ∃ i, Stable (run step s i) := by
  obtain ⟨c, hc⟩ := finiteOrbit s
  obtain ⟨i, p, hp, _, eq⟩ := collision c hc
  rw [later] at eq
  let r := run step s i
  have hr := staysGood h i
  refine ⟨i, hr, ?_⟩
  have inc (a b : Nat) (le : a ≤ b) : energy (run step r a) ≤ energy (run step r b) := by
    induction le with
    | refl => exact Std.le_refl _
    | step _ ih => exact Std.le_trans ih (monotone (staysGood hr _)).1
  intro t
  change energy (run step r t) = energy r
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t < p
    · have lo := inc 0 t (Nat.zero_le _)
      have hi := inc t p (by omega)
      change run step r p = r at eq
      rw [eq] at hi
      exact Std.le_antisymm hi lo
    · rw [show t = p + (t-p) by omega, later, show run step r p = r from eq]
      exact ih _ (by omega)

abbrev Triple := Bool × Bool × Bool

def observe (s : State R n) (i : Fin n) : Triple :=
  (s.2 i, response s.1 s.2 i, response s.1 ones i)

def tick (v : Triple) : Triple :=
  let (x,y,u) := v
  if y then (y,!x,u) else (y,u,!x)

theorem localLaw {s : State R n} (h : Stable s) (i : Fin n) :
    observe (step s) i = tick (observe s i) := by
  let y := response s.1 s.2
  have e : sign (row s.1 y i) = !(s.2 i) := (monotone h.1).2 (h.2 1) i
  have a := swap s.1 y i
  change (y i, sign (row (flip s.1 y) y i), sign (row (flip s.1 y) ones i)) =
    if y i then (y i, !(s.2 i), sign (row s.1 ones i))
    else (y i, sign (row s.1 ones i), !(s.2 i))
  split at a <;> simp only [Prod.mk.injEq] at a <;> rw [a.1, a.2, e] <;> simp_all

def phase : Triple → Fin 8
  | (true,true,true) => 0
  | (true,false,true) => 1
  | (false,true,false) => 2
  | (true,true,false) => 3
  | (true,false,false) => 4
  | (false,false,false) => 5
  | (false,false,true) => 6
  | (false,true,true) => 7

def wave (k : Nat) : Bool := [true,true,false,true,true,false,false,false][k%8]!

theorem clockLaw (v : Triple) :
    (phase (tick v)).val = ((phase v).val + 1) % 8 ∧
    v.1 = wave (phase v).val ∧ run tick v 8 = v := by
  obtain ⟨a,b,c⟩ := v
  cases a <;> cases b <;> cases c <;> decide

theorem localPeriod (v : Triple) : Least tick v 8 := by
  have early : ∀ k : Fin 8, 0 < k.val → run tick v k.val ≠ v := by
    obtain ⟨a,b,c⟩ := v
    cases a <;> cases b <;> cases c <;> decide +kernel
  exact ⟨by decide, (clockLaw v).2.2, fun k hk eq =>
    Nat.le_of_not_gt fun lt => early ⟨k,lt⟩ hk eq⟩

def offset (s : State R n) (i : Fin n) := phase (observe s i)

theorem phases {s : State R n} (h : Stable s) (i : Fin n) (t : Nat) :
    (offset (run step s t) i).val = ((offset s i).val + t) % 8 := by
  induction t with
  | zero => exact (Nat.mod_eq_of_lt (offset s i).isLt).symm
  | succ t ih =>
    rw [run, offset, localLaw (stableRun h t), (clockLaw _).1]
    unfold offset at ih ⊢
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

theorem waveform {s : State R n} (h : Stable s) (i : Fin n) (t : Nat) :
    (run step s t).2 i = wave ((offset s i).val + t) := by
  have e : (run step s t).2 i = wave (offset (run step s t) i).val :=
    (clockLaw (observe (run step s t) i)).2.1
  rw [e, phases h]
  simp [wave]

def count (p q : Fin 8) : Nat → Nat
  | 0 => 0
  | t+1 => count p q t + if wave (p.val+(t+1)) || wave (q.val+(t+1)) then 0 else 1

def gap (p q : Fin 8) := (q.val + 8 - p.val) % 8
def doubles (p q : Fin 8) := gap p q = 2 ∨ gap p q = 6

set_option maxHeartbeats 1000000 in
theorem joint : ∀ p q : Fin 8,
    count p q 8 = [4,2,1,2,2,2,1,2][gap p q]! ∧
    (count p q 8 % 2 = 1 ↔ doubles p q) := by
  unfold doubles
  decide +kernel

theorem edgeTrace {s : State R n} (h : Stable s) (i j : Fin n) (t : Nat) :
    (run step s t).1 i j =
      if count (offset s i) (offset s j) t % 2 = 1 then -s.1 i j else s.1 i j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (if (run step s (t+1)).2 i || (run step s (t+1)).2 j then
      (run step s t).1 i j else -(run step s t).1 i j) = _
    rw [waveform h, waveform h, ih, count]
    split
    · rfl
    · split <;> split <;> first | rfl | exact AddCommGroup.neg_neg _ | omega

theorem eight {s : State R n} (h : Stable s) (i j : Fin n) :
    (run step s 8).1 i j =
    if gap (offset s i) (offset s j) = 2 ∨ gap (offset s i) (offset s j) = 6
    then -s.1 i j else s.1 i j := by
  rw [edgeTrace h]
  have eq := (joint (offset s i) (offset s j)).2
  unfold doubles at eq
  simp only [eq]

theorem phaseEight {s : State R n} (h : Stable s) (i : Fin n) :
    offset (run step s 8) i = offset s i := by
  apply Fin.ext
  rw [phases h]
  omega

theorem spinEight {s : State R n} (h : Stable s) : (run step s 8).2 = s.2 := by
  funext i
  rw [waveform h, show s.2 i = wave (offset s i).val from (clockLaw (observe s i)).2.1]
  simp [wave]

theorem sixteen {s : State R n} (h : Stable s) : run step s 16 = s := by
  rw [show 16 = 8+8 by rfl, later]
  apply Prod.ext
  · funext i j
    rw [eight (stableRun h 8), phaseEight h, phaseEight h, eight h]
    split <;> grind only
  · rw [spinEight (stableRun h 8), spinEight h]

def Special (s : State R n) := ∃ i j, s.1 i j ≠ 0 ∧ doubles (offset s i) (offset s j)

theorem fullPeriod {s : State R n} (hn : 0 < n) (h : Stable s) :
    (Least step s 16 ↔ Special s) ∧ (Least step s 8 ↔ ¬Special s) := by
  have criterion : run step s 8 = s ↔ ¬Special s := by
    constructor
    · intro eq sp
      obtain ⟨i,j,nz,d⟩ := sp
      have e := eight h i j
      unfold doubles at d
      rw [ite_eq_left d, eq] at e
      grind only
    · intro no
      refine Prod.ext ?_ (spinEight h)
      funext i j
      rw [eight h]
      split
      · next d => have z : s.1 i j = 0 := Classical.byContradiction fun nz => no ⟨i,j,nz,d⟩
                  grind only
      · rfl
  have short (k : Nat) (pos : 0 < k) (e : run step s k = s) : k = 8 ∨ 16 ≤ k := by
    have a := phases h ⟨0,hn⟩ k
    rw [e] at a
    omega
  constructor
  · constructor
    · intro hp
      exact Classical.byContradiction fun no => absurd (hp.2.2 8 (by decide) (criterion.mpr no)) (by decide)
    · intro sp
      refine ⟨by decide, sixteen h, ?_⟩
      intro k hk ek
      rcases short k hk ek with rfl | ge
      · exact False.elim (criterion.mp ek sp)
      · exact ge
  · exact ⟨fun hp => criterion.mp hp.2.1,
      fun no => ⟨by decide, criterion.mpr no, fun k hk ek => by have := short k hk ek; omega⟩⟩

theorem universal {s : State R n} (hn : 0 < n) (h : Good s) :
    ∃ t, let r := run step s t
         (∀ i k, (run step r k).2 i = wave ((offset r i).val+k)) ∧
         (Least step r 16 ↔ Special r) ∧ (Least step r 8 ↔ ¬Special r) := by
  obtain ⟨t, ht⟩ := settles h
  exact ⟨t, waveform ht, fullPeriod hn ht⟩

def directed : Matrix Int 3 := fun i j => [0,2,-1][(j.val+3-i.val)%3]!

theorem directedFree : Free directed := by
  intro x i
  let v := fun a b c => (Fin.cases a (Fin.cases b (fun _ : Fin 1 => c)) : Spins 3)
  have eq : x = v (x 0) (x 1) (x 2) := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
    | ⟨_+3,h⟩ => omega
  have all : ∀ a b c j, row directed (v a b c) j ≠ 0 := by unfold v; decide +kernel
  rw [eq]
  exact all _ _ _ _

theorem directedFixed : step (directed, ones) = (directed, ones) ∧ ¬SkewSym directed := by
  have eq : response directed ones = ones := by
    have a : ∀ i, response directed ones i = ones i := by decide +kernel
    exact funext a
  constructor
  · simp only [step, eq]; rfl
  · intro h
    exact absurd (h 0 1) (by decide)

end Skew

namespace Signed

open Lean.Grind Std

abbrev Vec (R : Type) := List R

variable {R : Type} [CommRing R]

attribute [local simp] AddCommGroup.neg_neg AddCommGroup.neg_zero
  AddCommGroup.sub_add_cancel AddCommGroup.add_sub_cancel AddCommMonoid.add_zero

def rotate {α : Type} : List α → List α
  | [] => []
  | a::t => t ++ [a]

theorem sizeRotate {α : Type} (r : List α) : (rotate r).length = r.length := by
  cases r <;> simp [rotate]

theorem sweep {α : Type} (r s : List α) : run rotate (r ++ s) r.length = s ++ r := by
  induction r generalizing s with
  | nil => simp [run]
  | cons a r ih =>
    rw [List.length_cons, first, List.cons_append, rotate, List.append_assoc, ih]
    simp

theorem rotationPeriod {α : Type} (r : List α) : run rotate r r.length = r := by
  simpa using sweep r []

theorem wrapped {α : Type} (r : List α) (h : 0 < r.length) (t : Nat) :
    run rotate r (t % r.length) = run rotate r t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t < r.length
    · rw [Nat.mod_eq_of_lt lt]
    · have e : run rotate r t = run rotate r (t-r.length) := by
        conv => lhs; arg 3; rw [show t = r.length + (t-r.length) by omega]
        rw [later, rotationPeriod]
      rw [Nat.mod_eq_sub_mod (by omega), ih _ (by omega), ← e]

def choices : Vec R → List (Vec R)
  | [] => [[]]
  | a::r => (choices r).map (a :: ·) ++ (choices r).map (-a :: ·)

theorem sizeChoices (r : Vec R) : (choices r).length = 2 ^ r.length := by
  induction r with
  | nil => rfl
  | cons _ _ ih => simp [choices, ih, Nat.pow_succ, Nat.mul_two]

def catalogue (m : Vec R) := (List.range m.length).flatMap fun t => choices (run rotate m t)

theorem sizeCatalogue (m : Vec R) : (catalogue m).length = m.length * 2 ^ m.length := by
  have size (t : Nat) : (run rotate m t).length = m.length := by
    induction t with
    | zero => rfl
    | succ _ ih => rw [run, sizeRotate, ih]
  have aux (l : List Nat) : (l.flatMap fun t => choices (run rotate m t)).length =
      l.length * 2 ^ m.length := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.flatMap_cons, List.length_append, sizeChoices, size, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
  simpa [catalogue] using aux (List.range m.length)

def alt : Vec R → R
  | [] => 0
  | a::r => a - alt r

def last (r : Vec R) := r.getLastD 0
def prepend (r : Vec R) := alt r :: r

theorem balanced (r : Vec R) : alt (prepend r) = 0 := by simp only [prepend, alt]; grind only

theorem endAppend (r : Vec R) (a : R) : last (r ++ [a]) = a := by
  simp [last, List.getLastD_eq_getLast?, List.getLast?_append]

theorem lastDefault (p : R) {r : Vec R} (ne : r ≠ []) : r.getLastD p = last r := by
  simp [last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]

theorem endCons {r : Vec R} (h : r ≠ []) (a : R) : last (a::r) = last r := by
  cases r with
  | nil => contradiction
  | cons => simp [last]

theorem altAppend (r : Vec R) (a : R) :
    alt (r ++ [a]) = alt r + if r.length % 2 = 0 then a else -a := by
  induction r with
  | nil => simp [alt] <;> grind only
  | cons b r ih =>
    simp only [List.cons_append, alt, ih, List.length_cons]
    split <;> split <;> first | omega | grind only

theorem altReverse (r : Vec R) :
    alt r.reverse = if r.length % 2 = 1 then alt r else -alt r := by
  induction r with
  | nil => simp [alt] <;> grind only
  | cons a r ih =>
    rw [List.reverse_cons, altAppend, ih, List.length_reverse, List.length_cons, alt]
    split <;> split <;> split <;> first | omega | grind only

variable [LT R] [DecidableLT R]

def branch (b a : R) := if 0 < b then a else -a
/-- Histories run from oldest to newest. -/
def advance (r : Vec R) := r.tail ++ [branch (last r) (alt r)]

theorem newestFirst (r : Vec R) (odd : r.length % 2 = 1) :
    (advance r).reverse = branch (last r) (alt r.reverse) :: r.reverse.dropLast := by
  rw [altReverse, ite_eq_left odd]
  cases r <;> simp [advance]

def retreat (r : Vec R) :=
  let t := r.dropLast
  (branch (last t) (last r) + alt t) :: t

theorem involution (a b : R) : branch a (branch a b) = b := by
  unfold branch
  split <;> grind only

theorem backwards (r : Vec R) (h : 2 ≤ r.length) : retreat (advance r) = r := by
  match r with
  | [] => simp at h
  | a::t =>
    have ne : t ≠ [] := by intro e; simp [e] at h
    simp only [advance, retreat, List.tail_cons, List.dropLast_concat,
      endAppend, endCons ne, involution, alt, AddCommGroup.sub_add_cancel]

theorem forwards (r : Vec R) (h : 2 ≤ r.length) : advance (retreat r) = r := by
  have ne : r ≠ [] := by intro e; simp [e] at h
  have hd : r.dropLast ≠ [] := by
    intro e
    have := congrArg List.length e
    simp at this
    omega
  simp only [advance, retreat, List.tail_cons, endCons hd, alt, AddCommGroup.add_sub_cancel,
    involution]
  simp [last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]
  exact List.dropLast_concat_getLast ne

theorem sizeRetreat (r : Vec R) (h : 0 < r.length) : (retreat r).length = r.length := by
  simp [retreat]; omega

theorem sizeAdvance (r : Vec R) (h : 0 < r.length) : (advance r).length = r.length := by
  simp [advance]; omega

/-- Apply the two corrections before moving the leading slot to the end. -/
def turn : Vec R → Vec R
  | a::b::r =>
    if 0 < last r then (b::r) ++ [a] else ((b-2*a)::r) ++ [-a]
  | r => rotate r

theorem intertwine (r : Vec R) (h : 3 ≤ r.length) (odd : r.length % 2 = 1) :
    prepend (advance r) = turn (prepend r) := by
  match r with
  | [] => simp at h
  | b::r =>
    have ne : r ≠ [] := by intro e; simp [e] at h
    rw [List.length_cons] at odd
    have even : r.length % 2 = 0 := by omega
    simp only [prepend, advance, List.tail_cons, endCons ne, altAppend, even, ite_true,
      turn, branch, alt, List.cons_append]
    split <;> simp only [List.cons.injEq, and_true] <;> grind only

/-! The argument p records the previous coordinate. A nonpositive slot
    makes the next correction independent of the incoming coordinate. -/

/-- Twice the positive part, including a zero correction at equality. -/
def correction (p : R) := if 0 < p then 2 * p else 0

def solve (p : R) : Vec R → Vec R
  | [] => []
  | a::r => (a-correction p) :: solve (a-correction p) r

def build (p : R) : Vec R → Vec R
  | [] => []
  | a::r => (a+correction p) :: build a r

def cyclic (a z : Vec R) := solve (last z) a = z
def slots (z : Vec R) := build (last z) z

theorem buildSolve (p : R) (r : Vec R) : build p (solve p r) = r := by
  induction r generalizing p <;> simp [solve, build, *]

theorem solveBuild (p : R) (r : Vec R) : solve p (build p r) = r := by
  induction r generalizing p <;> simp [solve, build, *]

theorem coordinates (a z : Vec R) : cyclic a z ↔ slots z = a := by
  unfold cyclic slots
  constructor
  · intro e
    exact (congrArg (build (last z)) e).symm.trans (buildSolve _ _)
  · intro e
    rw [← e, solveBuild]

theorem sizeBuild (p : R) (z : Vec R) : (build p z).length = z.length := by
  induction z generalizing p <;> simp [build, *]

theorem sameInput {p q : R} (e : correction p = correction q) (a : Vec R) :
    solve p a = solve q a := by cases a <;> simp [solve, e]

theorem buildAppend (p a : R) (r : Vec R) :
    build p (r ++ [a]) = build p r ++ [a + correction (r.getLastD p)] := by
  induction r generalizing p with
  | nil => rfl
  | cons b r ih =>
    rw [List.cons_append, build, ih, build, List.getLastD_cons, List.cons_append]

theorem sizeTurn (a : Vec R) : (turn a).length = a.length := by
  match a with
  | [] | [_] => rfl
  | x::y::r => rw [turn]; split <;> simp

theorem sizeRun (a : Vec R) (t : Nat) : (run turn a t).length = a.length := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [run, sizeTurn, ih]

def magnitude (x : R) := if 0 < x then x else -x

theorem signedChoice (z : Vec R) : z ∈ choices (z.map magnitude) := by
  induction z with
  | nil => simp [choices]
  | cons a z ih =>
    rw [List.map_cons, choices, List.mem_append]
    by_cases h : 0 < a
    · exact Or.inl (List.mem_map.mpr ⟨z, ih, by simp [magnitude,h]⟩)
    · exact Or.inr (List.mem_map.mpr ⟨z, ih, by simp [magnitude,h]⟩)

theorem historyRun (r : Vec R) (h : 3 ≤ r.length) (odd : r.length % 2 = 1) (t : Nat) :
    (run advance r t).length = r.length ∧
    prepend (run advance r t) = run turn (prepend r) t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [run, run.eq_2 turn _ t, ← ih.2]
    exact ⟨(sizeAdvance _ (by omega)).trans ih.1, intertwine _ (by omega) (by omega)⟩

theorem cancelSteps (r : Vec R) (h : 2 ≤ r.length) (i p : Nat)
    (e : run advance r (i+p) = run advance r i) : run advance r p = r := by
  have sz (t : Nat) : (run advance r t).length = r.length := by
    induction t with
    | zero => rfl
    | succ _ ih => rw [run, sizeAdvance _ (by omega), ih]
  induction i with
  | zero => simpa [run] using e
  | succ i ih =>
    rw [Nat.succ_add, run, run.eq_2 advance r i] at e
    have eq := congrArg retreat e
    rw [backwards _ (by rw [sz]; exact h), backwards _ (by rw [sz]; exact h)] at eq
    exact ih eq

variable [LE R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem endBuild (p : R) (z : Vec R) : last z ≤ last (build p z) := by
  induction z generalizing p with
  | nil => exact Std.le_refl _
  | cons a z ih =>
    rw [build]
    cases z with
    | nil => simp [last, correction, build]; grind only
    | cons b r =>
      rw [endCons (by simp) a, endCons (by simp [build]) (a+correction p)]
      exact ih a

def anchor (a : Vec R) := ∃ v ∈ a, v ≤ 0

/-- Only the final correction must agree. The last coordinates can differ. -/
theorem reset {a : Vec R} (h : anchor a) (p q : R) :
    correction (last (solve p a)) = correction (last (solve q a)) := by
  induction a generalizing p q with
  | nil => simp [anchor] at h
  | cons b a ih =>
    have aux (x : R) (hb : b ≤ 0) : correction (b - correction x) = 0 := by
      unfold correction; grind only
    cases a with
    | nil =>
      simp [anchor] at h
      simp [solve, last, aux _ h]
    | cons c r =>
      rw [solve.eq_2 p b (c::r), solve.eq_2 q b (c::r), endCons (by simp [solve]) (b-correction p),
        endCons (by simp [solve]) (b-correction q)]
      by_cases hb : b ≤ 0
      · simp only [solve, aux _ hb]
      · apply ih
        obtain ⟨v,hv,le⟩ := h
        exact ⟨v, (List.mem_cons.mp hv).resolve_left (by grind only), le⟩

theorem uniqueCoordinates {a : Vec R} (h : anchor a) :
    ∃ z, cyclic a z ∧ ∀ w, cyclic a w → w = z := by
  let p := last (solve 0 a)
  refine ⟨solve p a, sameInput (reset h p 0) a, ?_⟩
  intro w hw
  unfold cyclic at hw
  have e := reset h (last w) 0
  rw [hw] at e
  exact hw.symm.trans (sameInput e a)

/-- At zero the same cancellation keeps the second coordinate unchanged. -/
theorem keepSecond (a b : R) : b + correction a - 2*a = b + correction (-a) := by
  unfold correction
  grind only

def move (a z : Vec R) := z.tail ++ [branch (last a) (z.headD 0)]

theorem transport (z : Vec R) (h : 3 ≤ z.length) :
    turn (slots z) = slots (move (slots z) z) := by
  match z with
  | [] | [_] => simp at h
  | a::b::r =>
    have ne : r ≠ [] := by intro e; simp [e] at h
    have nb : build b r ≠ [] := by
      intro e
      have := sizeBuild b r
      rw [e] at this
      simp at this
      exact ne (List.length_eq_zero_iff.mp this.symm)
    have ez : last (a::b::r) = last r := by rw [endCons (by simp) a, endCons ne]
    have es : slots (a::b::r) =
        (a+correction (last r)) :: (b+correction a) :: build b r := by
      rw [slots, ez, build, build]
    rw [es, turn, move, endCons (by simp) (a+_), endCons nb]
    have ends (x : R) : last (b :: (r ++ [x])) = x := endAppend (b::r) x
    simp only [List.tail_cons, List.headD_cons, slots, ends, List.cons_append,
      build.eq_2, buildAppend, lastDefault b ne, branch]
    split
    · rfl
    · next no =>
      have le := endBuild b r
      have zero : correction (last r) = 0 := by unfold correction; grind only
      simp [zero, keepSecond]

theorem magnitudeBranch (b x : R) : magnitude (branch b x) = magnitude x := by
  unfold magnitude branch
  split
  · rfl
  · split <;> split <;> grind only

theorem magnitudeRotation {a z : Vec R} (h : cyclic a z) (len : 3 ≤ a.length) :
    cyclic (turn a) (move a z) ∧
    (move a z).map magnitude = rotate (z.map magnitude) := by
  rw [coordinates] at h ⊢
  subst a
  change 3 ≤ (build (last z) z).length at len
  rw [sizeBuild] at len
  refine ⟨(transport z len).symm, ?_⟩
  cases z with
  | nil => simp at len
  | cons a r => simp [move, rotate, magnitudeBranch]

/-! A list of possible signs may count a zero twice. This only enlarges
    the upper bound. The all-positive case uses the slots directly. -/

theorem positiveTurn {a : Vec R} (len : 3 ≤ a.length) (h : ¬anchor a) :
    turn a = rotate a ∧ ¬anchor (rotate a) := by
  have pos (v : R) (hv : v ∈ a) : 0 < v := by
    have no : ¬v ≤ 0 := fun le => h ⟨v,hv,le⟩
    grind only
  constructor
  · match a with
    | [] | [_] => rfl
    | x::y::r =>
      cases r with
      | nil => simp at len
      | cons b r =>
        have hp : 0 < last (b::r) := by
          apply pos
          simp only [last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast
            (List.cons_ne_nil b r), Option.getD_some]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getLast_mem _))
        rw [turn, ite_eq_left hp]; rfl
  · intro ha
    obtain ⟨v,hv,le⟩ := ha
    apply h
    refine ⟨v, ?_, le⟩
    cases a with
    | nil => exact hv
    | cons x r => simpa [rotate, or_comm] using hv

/-- Use one fixed decoding map for the entire orbit. -/
theorem representation (a : Vec R) (len : 3 ≤ a.length) :
    ∃ (read : Vec R → Vec R) (m : Vec R), m.length = a.length ∧
      ∀ t, ∃ z, read z = run turn a t ∧ z.map magnitude = run rotate m t := by
  by_cases ha : anchor a
  · obtain ⟨z,hz,_⟩ := uniqueCoordinates ha
    have e := (coordinates _ _).mp hz
    have sz : z.length = a.length := (sizeBuild _ _).symm.trans (congrArg List.length e)
    refine ⟨slots, z.map magnitude, by simp [sz], ?_⟩
    intro t
    induction t with
    | zero => exact ⟨z,e,rfl⟩
    | succ t ih =>
      obtain ⟨w,hw,hm⟩ := ih
      have pair := magnitudeRotation ((coordinates _ _).mpr hw) (by rw [sizeRun]; exact len)
      exact ⟨_, (coordinates _ _).mp pair.1, pair.2.trans (congrArg rotate hm)⟩
  · refine ⟨id, a.map magnitude, by simp, ?_⟩
    intro t
    have aux : ¬anchor (run turn a t) ∧
        (run turn a t).map magnitude = run rotate (a.map magnitude) t := by
      induction t with
      | zero => exact ⟨ha,rfl⟩
      | succ t ih =>
        obtain ⟨e,q⟩ := positiveTurn (by rw [sizeRun]; exact len) ih.1
        rw [run, e, run.eq_2 rotate _ t, ← ih.2]
        refine ⟨q, ?_⟩
        cases run turn a t <;> simp [rotate]
    exact ⟨_,rfl,aux.2⟩

/-- Every history returns to itself, including histories on a branch boundary. -/
theorem periodic (r : Vec R) (h : 3 ≤ r.length) (odd : r.length % 2 = 1) :
    let n := r.length + 1
    ∃ p, p ≤ n * 2 ^ n ∧ Least advance r p := by
  intro n
  obtain ⟨read,m,sm,rep⟩ := representation (prepend r) (by simp [prepend]; omega)
  change m.length = n at sm
  let c := (catalogue m).map fun z => (read z).tail
  have cover (t : Nat) : run advance r t ∈ c := by
    obtain ⟨z,hz,ez⟩ := rep t
    apply List.mem_map.mpr
    refine ⟨z, List.mem_flatMap.mpr ⟨t % m.length,
      List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩, ?_⟩
    · rw [wrapped m (by omega), ← ez]
      exact signedChoice _
    · rw [hz, ← (historyRun _ h odd t).2]
      rfl
  obtain ⟨i,p,hp,le,e⟩ := collision c cover
  obtain ⟨q,lq,hq⟩ := minimise hp (cancelSteps r (by omega) i p e)
  simp only [c, List.length_map, sizeCatalogue, sm] at le
  exact ⟨q, Nat.le_trans lq le, hq⟩

/-! Exact returns and products. Each column follows the branch of the
    history, even if the column itself has a different sign. -/

def productAlong (r v : Vec Int) : Nat → Vec Int
  | 0 => v
  | t+1 =>
    let w := productAlong r v t
    w.tail ++ [branch (last (run advance r t)) (alt w)]

def columns (newest : Vec Int) (t : Nat) : List (Vec Int) :=
  [[1,0,0],[0,1,0],[0,0,1]].map fun v => (productAlong newest.reverse v.reverse t).reverse

theorem certify (v : Vec Int) (p : Nat) (hp : 0 < p) (e : run advance v p = v)
    (early : ∀ k : Fin p, 0 < k.val → run advance v k.val ≠ v) :
    Least advance v p := by
  refine ⟨hp,e,?_⟩
  intro k hk eq
  exact Nat.le_of_not_gt fun lt => early ⟨k,lt⟩ hk eq

theorem nine : Least advance ([-1,-1,-1] : Vec Int).reverse 9 ∧ ¬4 ∣ (9 : Nat) ∧
    columns [-1,-1,-1] 9 = [[1,1,0],[-1,0,1],[1,0,0]] := by
  refine ⟨certify _ _ ?_ ?_ ?_, ?_, ?_⟩ <;> decide +kernel

theorem wall : Least advance ([0,-1,-1] : Vec Int).reverse 16 ∧
    columns [0,-1,-1] 16 = [[-1,-4,-4],[0,5,4],[0,-4,-3]] ∧
    columns [0,-1,-1] 16 ≠ [[1,0,0],[0,1,0],[0,0,1]] := by
  refine ⟨certify _ _ ?_ ?_ ?_, ?_, ?_⟩ <;> decide +kernel

end Signed
