import A380592Congruence.Main

/-!
# Four teams, and why the modulus must be prime

The score of a team is also the sum of its gains over all fixtures. Using this, a verified merge of
score distributions evaluates `a 4 = 1083` from the definition without visiting all 531441 tables.
The remainder of `a 4` modulo four differs from that of `a 1`, so the congruence fails for the
composite modulus `p = 4` with `k = 1`.
-/

namespace A380592

/-! ## Scores as sums over fixtures -/

theorem lsum_subs {α : Type} (P : α → Prop) [DecidablePred P] (f : α → Nat) : ∀ l : List α,
    lsum (fun e : {x // P x} => f e.1) (subs P l) = lsum (fun x => if P x then f x else 0) l
  | [] => rfl
  | x :: l => by
    by_cases h : P x
    · simp only [subs, h, ↓reduceDIte, lsum, ↓reduceIte, lsum_subs P f l]
    · simp only [subs, h, ↓reduceDIte, lsum, ↓reduceIte, lsum_subs P f l, Nat.zero_add]

theorem sum_subtype {α : Type} [Finite α] (P : α → Prop) [DecidablePred P] (f : α → Nat) :
    (sum fun e : {x // P x} => f e.1) = sum fun x => if P x then f x else 0 := lsum_subs P f _

theorem sum_pick {α : Type} [Finite α] [DecidableEq α] (v : α) (f : α → Nat) :
    (sum fun x => if x = v then f x else 0) = f v := by
  rw [← sum_single v (f v)]
  refine sum_congr fun x => ?_
  by_cases h : x = v
  · subst h; rfl
  · have h' : ¬ v = x := fun e => h e.symm
    simp only [h, h', ↓reduceIte]

section
variable {V : Type} [DecidableEq V]

/-- The points that a team `v` takes from the fixture `e` when its result is `o`. -/
def gain (e : Fixture V) (o : Outcome) (v : V) : Nat :=
  (if e.1.1 = v then o.home else 0) + if e.1.2 = v then o.away else 0

/-- The score of a team is the sum of its gains over all fixtures. -/
theorem score_eq_sum_gain [Finite V] (T : Table V) (v : V) :
    score T v = sum fun e => gain e (T e) v := by
  let H : V → V → Nat := fun x y => if x = y then 0 else (look T x y).home
  let A : V → V → Nat := fun x y => if x = y then 0 else (look T x y).away
  let f : V × V → Nat := fun e =>
    (if e.1 = v then (look T e.1 e.2).home else 0) + if e.2 = v then (look T e.1 e.2).away else 0
  have h1 : ∀ e : Fixture V, gain e (T e) v = f e.1 := fun e => by
    show gain e (T e) v = (if e.1.1 = v then _ else 0) + if e.1.2 = v then _ else 0
    rw [look_fixture]; rfl
  have h2 : ∀ e : V × V, (if e.1 ≠ e.2 then f e else 0) =
      (if e.1 = v then H e.1 e.2 else 0) + if e.2 = v then A e.1 e.2 else 0 := fun e => by
    by_cases h : e.1 = e.2
    · simp only [H, A, h, ne_eq, not_true_eq_false, ↓reduceIte, ite_self]
    · simp only [H, A, f, h, ne_eq, not_false_eq_true, ↓reduceIte]
  have h3 : (sum fun x => sum fun y => if x = v then H x y else 0) = sum fun y => H v y := by
    rw [← sum_pick v fun x => sum fun y => H x y]
    refine sum_congr fun x => ?_
    by_cases h : x = v
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, sum_const, Nat.mul_zero]
  have h4 : ∀ w, points T v w = H v w + A w v := fun w => by
    rw [points_eq]
    by_cases h : v = w
    · simp only [H, A, h, ↓reduceIte]
    · have h' : ¬ w = v := fun e => h e.symm
      simp only [H, A, h, h', ↓reduceIte]
  rw [sum_congr h1, sum_subtype _ f, sum_congr h2, sum_add, sum_prod, sum_prod, h3,
    sum_congr fun x => sum_pick v (A x), ← sum_add]
  exact sum_congr h4

end

/-! ## Distributions -/

/-- The weighted sum of `F` over a list of pairs of a code and a multiplicity. -/
def dsum (F : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | x :: l => x.2 * F x.1 + dsum F l

/-- Add `g` to every code. -/
def shift (g : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: l => (x.1 + g, x.2) :: shift g l

/-- Merge two lists by code and add multiplicities of equal codes. The first argument bounds the
number of steps. -/
def merge : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, l, m => l ++ m
  | _ + 1, [], m => m
  | _ + 1, x :: l, [] => x :: l
  | n + 1, x :: l, y :: m =>
    if x.1 = y.1 then (x.1, x.2 + y.2) :: merge n l m
    else if x.1 < y.1 then x :: merge n l (y :: m) else y :: merge n (x :: l) m

theorem dsum_shift (F : Nat → Nat) (g : Nat) : ∀ l, dsum F (shift g l) = dsum (fun c => F (c + g)) l
  | [] => rfl
  | x :: l => by simp only [shift, dsum, dsum_shift F g l]

theorem dsum_append (F : Nat → Nat) (m : List (Nat × Nat)) : ∀ l, dsum F (l ++ m) = dsum F l + dsum F m
  | [] => by simp only [List.nil_append, dsum, Nat.zero_add]
  | x :: l => by simp only [List.cons_append, dsum, dsum_append F m l, Nat.add_assoc]

theorem dsum_merge (F : Nat → Nat) : ∀ n l m, dsum F (merge n l m) = dsum F l + dsum F m
  | 0, l, m => dsum_append F m l
  | _ + 1, [], m => by simp only [merge, dsum, Nat.zero_add]
  | _ + 1, x :: l, [] => by simp only [merge, dsum, Nat.add_zero]
  | n + 1, x :: l, y :: m => by
    by_cases h : x.1 = y.1
    · simp only [merge, h, ↓reduceIte, dsum, dsum_merge F n l m, Nat.add_mul, Nat.add_assoc,
        Nat.add_left_comm]
    · by_cases h' : x.1 < y.1
      · simp only [merge, h, h', ↓reduceIte, dsum, dsum_merge F n l (y :: m), Nat.add_assoc]
      · simp only [merge, h, h', ↓reduceIte, dsum, dsum_merge F n (x :: l) m, Nat.add_assoc,
          Nat.add_left_comm]

/-- The distribution of a sum of independent contributions `g i o`. -/
def dist (fuel : Nat) : (m : Nat) → (Fin m → Outcome → Nat) → List (Nat × Nat)
  | 0, _ => [(0, 1)]
  | m + 1, g =>
    (fun D => merge fuel (shift (g 0 .win) D)
      (merge fuel (shift (g 0 .draw) D) (shift (g 0 .loss) D))) (dist fuel m fun i => g i.succ)

/-- A sum over all assignments of results equals the weighted sum over the distribution. -/
theorem sum_dist (fuel : Nat) : ∀ (m : Nat) (g : Fin m → Outcome → Nat) (F : Nat → Nat),
    (sum fun T : Fin m → Outcome => F (sum fun i => g i (T i))) = dsum F (dist fuel m g)
  | 0, _, F => by
    show F 0 + 0 = 1 * F 0 + 0
    rw [Nat.one_mul]
  | m + 1, g, F => by
    let G : (Fin (m + 1) → Outcome) → Nat := fun T => F (sum fun i => g i (T i))
    have h1 := sum_reindex (fun x : Outcome × (Fin m → Outcome) => (Fin.cases x.1 x.2 :
        Fin (m + 1) → Outcome)) (fun T => (T 0, fun i => T i.succ)) (fun _ => rfl)
      (fun T => funext fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> rfl) G
    have h2 : ∀ o, (sum fun T : Fin m → Outcome => G (Fin.cases o T)) =
        dsum F (shift (g 0 o) (dist fuel m fun i => g i.succ)) := fun o => by
      rw [dsum_shift, ← sum_dist fuel m (fun i => g i.succ) fun c => F (c + g 0 o)]
      refine sum_congr fun T => ?_
      show F (sum _) = _
      rw [sum_fin_succ, Nat.add_comm]
      rfl
    show sum G = dsum F (merge fuel _ (merge fuel _ _))
    rw [← h1, sum_prod, dsum_merge, dsum_merge, ← h2, ← h2, ← h2]
    rfl

/-! ## The value for four teams -/

theorem card_eq_sum {α : Type} [Finite α] (P : α → Prop) [DecidablePred P] :
    card {x // P x} = sum fun x => if P x then 1 else 0 := by
  rw [← sum_subtype P fun _ => 1, sum_const, Nat.mul_one]

/-- The twelve fixtures of four teams in lexicographic order. -/
def fixture4 : Fin 12 → Fixture (Fin 4) := fun i =>
  ⟨(⟨i.val / 3, div_lt i.isLt⟩, if i.val % 3 < i.val / 3 then ⟨i.val % 3, Nat.lt_trans
    (Nat.mod_lt _ (by decide)) (by decide)⟩ else ⟨i.val % 3 + 1, Nat.succ_lt_succ (Nat.mod_lt _
    (by decide))⟩), by revert i; decide⟩

/-- The position of a fixture in the list. -/
def index4 (e : Fixture (Fin 4)) : Fin 12 :=
  Fin.ofNat 12 (3 * e.1.1.val + if e.1.2.val < e.1.1.val then e.1.2.val else e.1.2.val - 1)

theorem index4_fixture4 : ∀ i, index4 (fixture4 i) = i := by decide +kernel

theorem fixture4_index4 : ∀ e, fixture4 (index4 e) = e := by decide +kernel

/-- Four scores written as digits in base 32. -/
def code (s : Fin 4 → Nat) : Nat := s 0 + 32 * (s 1 + 32 * (s 2 + 32 * s 3))

/-- All four digits agree. -/
def flat (c : Nat) : Bool :=
  Nat.beq (c % 32) (c / 32 % 32) && (Nat.beq (c % 32) (c / 32 / 32 % 32) &&
    Nat.beq (c % 32) (c / 32 / 32 / 32))

theorem digit {x r : Nat} (h : x < 32) : (x + 32 * r) % 32 = x ∧ (x + 32 * r) / 32 = r := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt h, Nat.zero_add]
  exact ⟨rfl, rfl⟩

theorem flat_code {s : Fin 4 → Nat} (h : ∀ v, s v < 32) :
    flat (code s) = true ↔ ∀ v w, s v = s w := by
  simp only [flat, code, digit (h 0), digit (h 1), digit (h 2), Bool.and_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have : ∀ v, s v = s 0 := fun v => by
      match v with
      | 0 => rfl
      | 1 => exact h1.symm
      | 2 => exact h2.symm
      | 3 => exact h3.symm
    intro v w; rw [this v, this w]
  · intro h; exact ⟨h _ _, h _ _, h _ _⟩

theorem points_le {V : Type} [DecidableEq V] (T : Table V) (v w : V) : points T v w ≤ 6 := by
  have h : ∀ o : Outcome, o.home ≤ 3 ∧ o.away ≤ 3 := fun o => by cases o <;> decide
  unfold points
  split
  · exact Nat.zero_le _
  · exact Nat.add_le_add (h _).1 (h _).2

theorem score_lt (T : Table (Fin 4)) (v : Fin 4) : score T v < 32 := by
  refine Nat.lt_of_le_of_lt (sum_le fun w => points_le T v w) ?_
  rw [sum_const, card_fin]; decide

theorem code_sum {α : Type} [Finite α] (f : α → Fin 4 → Nat) :
    code (fun v => sum fun x => f x v) = sum fun x => code (f x) := by
  simp only [code, sum_add, sum_mul]

/-- The distribution of the encoded scores of four teams. -/
def dist4 : List (Nat × Nat) := dist 20000 12 fun i o => code (gain (fixture4 i) o)

theorem a_four_eq : a 4 = dsum (fun c => if flat c = true then 1 else 0) dist4 := by
  rw [dist4, ← sum_dist, a, card_eq_sum]
  rw [← sum_reindex (fun f : Fin 12 → Outcome => (fun e => f (index4 e) : Table (Fin 4)))
    (fun T i => T (fixture4 i)) (fun f => funext fun i => congrArg f (index4_fixture4 i))
    (fun T => funext fun e => congrArg T (fixture4_index4 e))]
  refine sum_congr fun f => ?_
  have h : (sum fun i => code (gain (fixture4 i) (f i))) =
      code (score fun e => f (index4 e)) := by
    rw [← code_sum]
    refine congrArg code (funext fun v => ?_)
    rw [score_eq_sum_gain,
      ← sum_reindex fixture4 index4 index4_fixture4 fixture4_index4]
    exact sum_congr fun i => by rw [index4_fixture4]
  rw [h]
  have hl := flat_code (score_lt fun e => f (index4 e))
  by_cases hf : flat (code (score fun e => f (index4 e))) = true
  · have : Level (V := Fin 4) fun e => f (index4 e) := hl.mp hf
    simp only [hf, this, ↓reduceIte]
  · have : ¬ Level (V := Fin 4) fun e => f (index4 e) := fun g => hf (hl.mpr g)
    simp only [hf, this, Bool.false_eq_true, ↓reduceIte]

/-- The value for four teams, evaluated by the kernel. -/
theorem a_four : a 4 = 1083 := by
  rw [a_four_eq]; decide +kernel

/-- The congruence fails for the composite modulus four with `k = 1`: here `4` does not divide
`(-2) ^ 1 - 1 = -3`, yet `a 4` and `a 1` have different remainders. -/
theorem fails_for_four :
    ¬ a (4 * 1) % 4 = if ((4 : Nat) : Int) ∣ (-2) ^ 1 - 1 then 0 else a 1 % 4 := by
  rw [Nat.mul_one, a_four, a_one]; decide

end A380592
