/-
Signed transport. A site copies its neighbour along E if the value at
its controller C passes the sign test p. The proof works for any test.
-/

namespace SignedTransport

variable {V A : Type}

/-- Iteration starts at the input, at time zero. -/
def iter (f : V → V) : Nat → V → V
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_add (f : V → V) (m n : Nat) (x : V) :
    iter f (m + n) x = iter f n (iter f m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem iter_succ (f : V → V) (n : Nat) (x : V) :
    iter f (n + 1) x = iter f n (f x) := by
  rw [Nat.add_comm, iter_add]
  rfl

/-- The transport operator G in the moving frame. -/
def step (E C : V → V) (p : A → Bool) (y : V → A) (v : V) : A :=
  if p (y (C v)) then y (E v) else y v

def move (E : V → V) (d : Bool) (v : V) : V := if d then E v else v

/-- Read the selectors backwards in time. The site stays put for speed
zero and advances one place at each backwards step for speed one. -/
def Trail (E : V → V) (s : Nat → V → Bool) (d : Bool) : Nat → V → Prop
  | 0, v => s 0 v = d
  | t + 1, v => s (t + 1) v = d ∧ Trail E s d t (move E d v)

theorem Trail.head {E : V → V} {s : Nat → V → Bool} {d : Bool} {t : Nat} {v : V}
    (h : Trail E s d t v) : s t v = d := by
  cases t with
  | zero => exact h
  | succ _ => exact h.1

/-- Opposite trails cannot pass through the same site at the same time. -/
theorem no_crossing {E : V → V} {s : Nat → V → Bool} {t k : Nat} {u v : V}
    (stop : Trail E s false t v) (go : Trail E s true t u)
    (dist : iter E k u = v) (time : k ≤ t) : False := by
  induction k generalizing t u with
  | zero =>
    change u = v at dist
    subst u
    exact Bool.false_ne_true (stop.head.symm.trans go.head)
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [iter_succ] at dist
      exact ih (u := E u) stop.2 go.2 dist (by omega)

section Dynamics

variable (E C : V → V) (p : A → Bool) (y : V → A)

def orbit (t : Nat) : V → A := iter (step E C p) t y
def speed (t : Nat) (v : V) : Bool := p (orbit E C p y t (C v))

local notation "X" => orbit E C p y
local notation "S" => speed E C p y

theorem update (t : Nat) (v : V) :
    X (t + 1) v = X t (move E (S t v) v) := by
  change (if S t v then X t (E v) else X t v) = _
  unfold move
  split <;> rfl

variable (comm : ∀ v, E (C v) = C (E v))
include comm

theorem speed_update (t : Nat) (v : V) :
    S (t + 1) v = S t (move E (S t (C v)) v) := by
  change p (X (t + 1) (C v)) = _
  rw [update]
  cases S t (C v) <;> simp [move, comm, speed]

/-- Follow the controlling trail from the site selected by d.
At each earlier time the next control bit is supplied by its tail. -/
theorem follow_controller (d : Bool) (t : Nat) (v : V)
    (ctrl : Trail E S d t (C v)) (bit : S t (move E d v) = d) :
    Trail E S d t (move E d v) := by
  induction t generalizing v with
  | zero => exact bit
  | succ t ih =>
    have tail : Trail E S d t (C (move E d v)) := by
      have eq : C (move E d v) = move E d (C v) := by
        cases d <;> simp [move, comm]
      rw [eq]
      exact ctrl.2
    refine ⟨bit, ih (move E d v) tail ?_⟩
    rw [speed_update E C p y comm, tail.head] at bit
    exact bit

/-- At a wall, the two adjacent values differ. With old selectors 01
the induction switches rows because the old controller is itself a wall. -/
theorem wall_trail (t : Nat) (v : V) (wall : X t v ≠ X t (E v)) :
    Trail E S (S t v) t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [update, update] at wall
    have next := speed_update E C p y comm t v
    cases left : S t v <;> cases right : S t (E v)
    · have eq : S (t + 1) v = false := by
        rw [next]
        cases S t (C v) <;> assumption
      rw [eq]
      have old := ih v (by simpa [left, right, move] using wall)
      rw [left] at old
      exact ⟨eq, old⟩
    · have diff : X t (C v) ≠ X t (E (C v)) := by
        rw [comm]
        intro he
        exact Bool.false_ne_true (left.symm.trans ((congrArg p he).trans right))
      have eq : S (t + 1) v = S t (C v) := by
        rw [next]
        cases S t (C v) <;> assumption
      rw [eq]
      refine ⟨eq, follow_controller E C p y comm _ t v (ih (C v) diff) ?_⟩
      cases S t (C v) <;> assumption
    · simp [left, right, move] at wall
    · have eq : S (t + 1) v = true := by
        rw [next]
        cases S t (C v) <;> assumption
      rw [eq]
      have old := ih (E v) (by simpa [left, right, move] using wall)
      rw [right] at old
      exact ⟨eq, old⟩

end Dynamics

section Rows

variable (E : V → V) (L : Nat) (pos : 0 < L) (period : ∀ v, iter E L v = v)
include period

theorem iter_mod (n : Nat) (v : V) : iter E (n % L) v = iter E n v := by
  have cycles (k : Nat) (x : V) : iter E (L * k) x = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, iter_add, period, ih]
  calc
    iter E (n % L) v = iter E (n % L + L * (n / L)) v := by rw [iter_add, cycles]
    _ = iter E n v := by rw [Nat.mod_add_div]

include pos

/-- Any two sites in one row are separated by at most L - 1 forward steps. -/
theorem row_distance (v : V) (i j : Nat) :
    ∃ k < L, iter E k (iter E i v) = iter E j v := by
  refine ⟨(L - i % L + j) % L, Nat.mod_lt _ pos, ?_⟩
  rw [iter_mod E L period, ← iter_mod E L period i, iter_add, ← iter_add E (i % L),
    Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt i pos)), period]

variable (C : V → V) (p : A → Bool) (y : V → A)
variable (comm : ∀ v, E (C v) = C (E v))

local notation "X" => orbit E C p y
local notation "S" => speed E C p y

/-- Only walls constrain a row's speed. -/
def Uniform (v : V) (t : Nat) (d : Bool) : Prop :=
  ∀ i, X t (iter E i v) ≠ X t (E (iter E i v)) → S t (iter E i v) = d

include comm

theorem one_speed (v : V) : ∃ d, Uniform E C p y v (L - 1) d := by
  let t := L - 1
  by_cases h : ∃ i, X t (iter E i v) ≠ X t (E (iter E i v)) ∧ S t (iter E i v) = true
  · obtain ⟨i, hw, hb⟩ := h
    refine ⟨true, ?_⟩
    intro j hj
    have go := wall_trail E C p y comm t _ hw
    rw [hb] at go
    have stop := wall_trail E C p y comm t _ hj
    cases bit : S t (iter E j v) with
    | true => rfl
    | false =>
      rw [bit] at stop
      obtain ⟨k, hk, dist⟩ := row_distance E L pos period v i j
      exact False.elim (no_crossing stop go dist (by dsimp [t]; omega))
  · refine ⟨false, ?_⟩
    intro j hj
    exact Bool.eq_false_iff.mpr (fun bit => h ⟨j, hj, bit⟩)

omit comm pos period in
theorem row_step (v : V) (t : Nat) (d : Bool) (h : Uniform E C p y v t d) (i : Nat) :
    X (t + 1) (iter E i v) = X t (move E d (iter E i v)) := by
  rw [update]
  by_cases w : X t (iter E i v) = X t (E (iter E i v))
  · cases S t (iter E i v) <;> cases d <;> simp [move, w]
  · rw [h i w]

/-- A change of speed would give opposite trails at neighbours one time
step earlier. Those trails meet after L - 1 backwards steps. -/
theorem keep_speed (v : V) (t : Nat) (d : Bool) (ht : L - 1 ≤ t)
    (h : Uniform E C p y v t d) : Uniform E C p y v (t + 1) d := by
  intro i wall
  have newer := wall_trail E C p y comm (t + 1) _ wall
  have old := row_step E C p y v t d h
  change X (t + 1) (iter E i v) ≠ X (t + 1) (iter E (i + 1) v) at wall
  rw [old, old] at wall
  have dist : iter E (L - 1) (E (iter E i v)) = iter E i v := by
    rw [← iter_succ, Nat.sub_add_cancel pos, period]
  cases d with
  | false =>
    have older := wall_trail E C p y comm t (iter E i v) wall
    rw [h i wall] at older
    cases bit : S (t + 1) (iter E i v) with
    | false => rfl
    | true =>
      rw [bit] at newer
      exact False.elim (no_crossing older newer.2 dist ht)
  | true =>
    have older := wall_trail E C p y comm t (iter E (i + 1) v) wall
    rw [h (i + 1) wall] at older
    cases bit : S (t + 1) (iter E i v) with
    | true => rfl
    | false =>
      rw [bit] at newer
      exact False.elim (no_crossing newer.2 older dist ht)

/-- From time L - 1, each row has one fixed choice of stasis or translation. -/
theorem row_law (v : V) :
    ∃ d : Bool, ∀ n i : Nat, X (L - 1 + n) (iter E i v) =
      X (L - 1) (iter E (i + if d then n else 0) v) := by
  obtain ⟨d, first⟩ := one_speed E L pos period C p y comm v
  have all_times (n : Nat) : Uniform E C p y v (L - 1 + n) d := by
    induction n with
    | zero => exact first
    | succ n ih =>
      exact keep_speed E L pos period C p y comm v (L - 1 + n) d (Nat.le_add_right _ _) ih
  refine ⟨d, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro i
    rw [← Nat.add_assoc, row_step E C p y v _ d (all_times n)]
    cases d with
    | false => exact ih i
    | true =>
      change X _ (iter E (i + 1) v) = X _ (iter E (i + (n + 1)) v)
      rw [ih]
      simp [Nat.add_assoc, Nat.add_comm 1]

/-- Equality of operators for arbitrary labels and a Boolean sign test. -/
theorem stabilise :
    iter (step E C p) (2 * L - 1) = iter (step E C p) (L - 1) := by
  funext x v
  obtain ⟨d, law⟩ := row_law E L pos period C p x comm v
  rw [show 2 * L - 1 = L - 1 + L by omega]
  have h := law L 0
  cases d <;> simpa [orbit, iter, period] using h

end Rows

/-- A finite abelian group with its elements numbered from 0 to n - 1. -/
structure Abelian (n : Nat) where
  add : Fin n → Fin n → Fin n
  zero : Fin n
  neg : Fin n → Fin n
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add : ∀ a, add (neg a) a = zero

/-- Translation by e returns every point when it returns the identity. -/
theorem Abelian.period {n : Nat} (H : Abelian n) (e : Fin n) (L : Nat)
    (order : iter (H.add e) L H.zero = H.zero) (v : Fin n) :
    iter (H.add e) L v = v := by
  have translate (k : Nat) :
      iter (H.add e) k v = H.add (iter (H.add e) k H.zero) v := by
    induction k with
    | zero => exact (H.zero_add v).symm
    | succ k ih => rw [iter, iter, ih, H.assoc]
  rw [translate, order, H.zero_add]

/-- Signed transport with a strict positivity test, including zero ties. -/
def G {n : Nat} (H : Abelian n) (e c : Fin n) [OfNat A 0] [LT A] [DecidableLT A] :
    (Fin n → A) → (Fin n → A) :=
  step (H.add e) (H.add c) (fun a => decide (0 < a))

theorem abelian_stabilisation {n : Nat} (H : Abelian n) (e c : Fin n) (L : Nat)
    (pos : 0 < L) (order : iter (H.add e) L H.zero = H.zero)
    [OfNat A 0] [LT A] [DecidableLT A] :
    iter (G (A := A) H e c) (2 * L - 1) = iter (G H e c) (L - 1) := by
  apply stabilise (H.add e) L pos (H.period e L order) (H.add c)
  intro v
  rw [← H.assoc, H.comm e c, H.assoc]

namespace Sharp

variable {L : Nat}

/-- Two rows, indexed by the distance to column zero. -/
def E (v : Fin L × Bool) : Fin L × Bool :=
  (⟨if v.1.val = 0 then L - 1 else v.1.val - 1, by
    have := v.1.isLt
    split <;> omega⟩, v.2)

def C (v : Fin L × Bool) : Fin L × Bool := (v.1, !v.2)

theorem commute (v : Fin L × Bool) : E (C v) = C (E v) := rfl

theorem position (v : Fin L × Bool) (k : Nat) (hk : k ≤ L) :
    (iter E k v).1.val = (if k ≤ v.1.val then v.1.val - k else v.1.val + L - k) ∧
    (iter E k v).2 = v.2 := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    obtain ⟨h, hb⟩ := ih (by omega)
    simp only [iter, E, h, hb, and_true]
    split <;> split <;> split <;> omega

theorem order (L : Nat) (hL : 0 < L) :
    (∀ v : Fin L × Bool, iter E L v = v) ∧
    (∀ k, 0 < k → k < L → ∃ v : Fin L × Bool, iter E k v ≠ v) := by
  constructor
  · intro v
    obtain ⟨h, hb⟩ := position v L (by omega)
    refine Prod.ext (Fin.ext ?_) hb
    split at h <;> omega
  · intro k hk h
    let v : Fin L × Bool := (⟨0, hL⟩, false)
    refine ⟨v, fun heq => ?_⟩
    have he := (position v k (by omega)).1
    rw [heq] at he
    simp [v] at he
    omega

def positive (x : Int) : Bool := decide (0 < x)

/-- The controlling row stays still. In the other row zero spreads one site each step. -/
def pattern (t : Nat) (v : Fin L × Bool) : Int :=
  if v.2 then (if v.1.val = 0 then 0 else 1) else (if v.1.val ≤ t then 0 else -1)

theorem orbit (L t : Nat) :
    iter (step (@E L) C positive) t (pattern 0) = pattern t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter, ih]
    funext ⟨i, b⟩
    cases b
    · by_cases hi : i.val = 0
      · simp [step, C, positive, pattern, hi]
      · simp [step, E, C, positive, pattern, hi]
    · simp [step, C, positive, pattern]
      split <;> simp

theorem sharpness (L : Nat) (hL : 2 ≤ L) :
    iter (step (@E L) C positive) (2 * L - 2) (pattern 0) ≠
    iter (step (@E L) C positive) (L - 2) (pattern 0) := by
  rw [orbit, orbit]
  intro h
  have heq := congrFun h (⟨L - 1, by omega⟩, false)
  simp [pattern, show L - 1 ≤ 2 * L - 2 by omega, show ¬ L - 1 ≤ L - 2 by omega] at heq

end Sharp

/-- The original rule reads its own sign and chooses between two shifts. -/
def original (a b : V → V) (p : A → Bool) (x : V → A) (v : V) : A :=
  if p (x v) then x (b v) else x (a v)

def frame (a b C : V → V) (p : A → Bool) (x : V → A) (t : Nat) (v : V) : A :=
  iter (original a b p) t x (iter C t v)

/-- C undoes the first shift. Its commutation with E makes the same
transport rule valid in the moving frame at every time. -/
theorem change_frame (a b E C : V → V) (p : A → Bool) (x : V → A)
    (undo : ∀ v, a (C v) = v) (rel : ∀ v, b (C v) = E v)
    (comm : ∀ v, E (C v) = C (E v)) (t : Nat) :
    frame a b C p x t = iter (step E C p) t x := by
  have slide (n : Nat) (v : V) : E (iter C n v) = iter C n (E v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iter, iter, comm, ih]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter, ← ih]
    funext v
    unfold step frame
    rw [iter, original, iter, undo, rel, slide]
    rw [← iter_succ C, iter]

namespace A4

/-- Code 4*j + u represents x |-> (r^j x) XOR u, where r cycles 1,2,3.
The four XOR translations form the Klein four group. -/
def rotate (x : Fin 4) : Fin 4 := if x = 0 then 0 else Fin.ofNat 4 (x.val % 3 + 1)

def perm (i : Fin 12) (x : Fin 4) : Fin 4 :=
  iter rotate (i.val / 4) x ^^^ Fin.ofNat 4 i.val

/-- Right multiplication by r and by the permutation swapping 0,1 and 2,3. -/
def a (i : Fin 12) := Fin.ofNat 12 (i.val + 4)
def b (i : Fin 12) := Fin.ofNat 12 (i.val ^^^ (1 + i.val / 4))

def c (i : Fin 12) := a (a i)
def e (i : Fin 12) := b (c i)

theorem representation :
    (∀ x, perm 0 x = x) ∧
    (∀ i j, (∀ x, perm i x = perm j x) → i = j) ∧
    (∀ i x, perm (a i) x = perm i (rotate x)) ∧
    (∀ i x, perm (b i) x = perm i (x ^^^ 1)) := by decide

theorem generators :
    (∀ i, c (c (c i)) = i ∧ c i ≠ i ∧ e (e (e i)) = i ∧ e i ≠ i) ∧
    (∀ i, a (c i) = i ∧ c (a i) = i ∧ a i = c (c i) ∧ b i = e (a i) ∧ b (b i) = i) ∧
    e (c 0) ≠ c (e 0) := by decide

/-- The two involutions b and a b c toggle independent bits in the
Klein four subgroup. Both are words in e and c by the preceding identities. -/
theorem generate : ∀ i : Fin 12, ∃ j : Fin 3, ∃ k l : Fin 2,
    iter c j.val (iter (fun x => a (b (c x))) k.val (iter b l.val 0)) = i := by decide

abbrev State := Fin 12 → Bool
def mask (m : Nat) : State := fun i => m.testBit i.val
def F : State → State := original a b id
def transport : State → State := step e c id

/-- The first n states are distinct and the next state repeats state r. -/
def FirstRepeat (f : State → State) (m n r : Nat) : Prop :=
  r < n ∧ iter f n (mask m) = iter f r (mask m) ∧
  ∀ i j : Nat, i < j → j < n → iter f i (mask m) ≠ iter f j (mask m)

def label (ms : List Nat) (i : Nat) : Nat := ms[i]?.getD 0

/-- Check adjacent states pointwise, then link them to actual function
iterates. A differing coordinate separates each pair before the return. -/
theorem certify (f : State → State) (m n r : Nat) (ms : List Nat)
    (bounds : r < n) (start : label ms 0 = m) (last : label ms n = label ms r)
    (links : ∀ i : Fin n, ∀ v, f (mask (label ms i.val)) v = mask (label ms (i.val + 1)) v)
    (diff : ∀ i j : Fin n, i < j → ∃ v, mask (label ms i.val) v ≠ mask (label ms j.val) v) :
    FirstRepeat f m n r := by
  have trace (t : Nat) (ht : t ≤ n) : iter f t (mask m) = mask (label ms t) := by
    induction t with
    | zero => rw [start]; rfl
    | succ t ih =>
      rw [iter, ih (by omega)]
      exact funext (links ⟨t, ht⟩)
  refine ⟨bounds, ?_, ?_⟩
  · rw [trace n (by omega), trace r (by omega), last]
  · intro i j hij hj
    rw [trace i (by omega), trace j (by omega)]
    obtain ⟨v, hv⟩ := diff ⟨i, by omega⟩ ⟨j, hj⟩ hij
    exact fun eq => hv (congrFun eq v)

theorem original_orbit : FirstRepeat F 330 10 9 := by
  apply certify F 330 10 9 [330, 2580, 1185, 490, 2740, 1195, 3043, 2495, 4015, 4095, 4095]
  all_goals decide

theorem transport_orbit : FirstRepeat transport 431 9 6 := by
  apply certify transport 431 9 6 [431, 3070, 4061, 1999, 1022, 4060, 2015, 2046, 4062, 2015]
  all_goals decide

theorem fails_at_five :
    iter F 5 (mask 330) ≠ iter F 2 (mask 330) ∧
    iter (step e c id) 5 (mask 431) ≠ iter (step e c id) 2 (mask 431) :=
  ⟨Ne.symm (original_orbit.2.2 2 5 (by decide) (by decide)),
   Ne.symm (transport_orbit.2.2 2 5 (by decide) (by decide))⟩

/-- Reindexing the original orbit by a different permutation at each time. -/
def moving (t : Nat) : State := frame a b c id (mask 330) t

theorem frame_three (t : Nat) :
    moving (t + 3) = moving t ↔ iter F (t + 3) (mask 330) = iter F t (mask 330) := by
  have cancel (k : Nat) (v : Fin 12) : iter c k (iter a k v) = v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iter_succ c, iter, (generators.2.1 _).2.1, ih]
  have eq (v : Fin 12) : iter c (t + 3) v = iter c t v := by
    rw [iter_add]
    exact (generators.1 _).1
  constructor
  · intro h
    funext v
    have h' := congrFun h (iter a t v)
    unfold moving frame at h'
    rw [eq, cancel] at h'
    exact h'
  · intro h
    funext v
    unfold moving frame
    unfold F at h
    rw [eq, h]

/-- In the moving frame of the original rule, the three-step equality
first holds at time 9. In particular it fails between times 2 and 5. -/
theorem frame_onset :
    moving 5 ≠ moving 2 ∧ moving 12 = moving 9 ∧
    ∀ t, t < 9 → moving (t + 3) ≠ moving t := by
  have fixed (k : Nat) : iter F (9 + k) (mask 330) = iter F 9 (mask 330) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, iter, ih]
      exact original_orbit.2.1
  refine ⟨fun h => fails_at_five.1 ((frame_three 2).mp h), (frame_three 9).mpr (fixed 3), ?_⟩
  intro t ht h
  have hit := (frame_three t).mp h
  by_cases early : t + 3 < 10
  · exact original_orbit.2.2 t (t + 3) (by omega) early hit.symm
  · have stable := fixed (t + 3 - 9)
    rw [show 9 + (t + 3 - 9) = t + 3 by omega] at stable
    exact original_orbit.2.2 t 9 ht (by decide) (hit.symm.trans stable)

end A4

#print axioms iter_add
#print axioms iter_succ
#print axioms Trail.head
#print axioms no_crossing
#print axioms update
#print axioms speed_update
#print axioms follow_controller
#print axioms wall_trail
#print axioms iter_mod
#print axioms row_distance
#print axioms one_speed
#print axioms row_step
#print axioms keep_speed
#print axioms row_law
#print axioms stabilise
#print axioms Abelian.period
#print axioms abelian_stabilisation
#print axioms Sharp.commute
#print axioms Sharp.position
#print axioms Sharp.order
#print axioms Sharp.orbit
#print axioms Sharp.sharpness
#print axioms change_frame
#print axioms A4.representation
#print axioms A4.generators
#print axioms A4.generate
#print axioms A4.certify
#print axioms A4.original_orbit
#print axioms A4.transport_orbit
#print axioms A4.fails_at_five
#print axioms A4.frame_three
#print axioms A4.frame_onset

end SignedTransport
