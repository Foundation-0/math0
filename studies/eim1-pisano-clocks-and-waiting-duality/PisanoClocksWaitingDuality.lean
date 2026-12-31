/-
  PisanoClocksWaitingDuality.lean: standalone Lean 4, nothing imported beyond the default `Init` prelude.
  Kernel-checked parts of the results in PROOFS.md. No `sorry`, no declared axioms, no `native_decide`.
-/
namespace PisanoWaiting

/-! ## Waiting and beating -/

/-- Two parties arrive at `x` and `y` and leave together at `max x y`.
    Their two waits add up to the beat `|x - y|`. -/
theorem wait_beat (x y : Int) :
    (max x y - x) + (max x y - y) = (x - y).natAbs := by omega

/-- Swapping the parties keeps the beat and swaps the waits. -/
theorem beat_blind_to_order (x y : Int) :
    (x - y).natAbs = (y - x).natAbs ∧ max x y - x = max y x - x := by omega

/-- The beat together with one's own wait determines the signed offset. -/
theorem own_wait_resolves (x y x' y' : Int)
    (hb : (x - y).natAbs = (x' - y').natAbs)
    (hw : max x y - x = max x' y' - x') : x - y = x' - y' := by omega

/-- One use of `max` cannot carry two nontrivial messages without error. -/
theorem one_talker (a₁ a₂ b₁ b₂ : Int) (ha : a₁ < a₂) (hb : b₁ < b₂) :
    max a₂ b₁ = max a₂ b₂ ∨ max a₁ b₂ = max a₂ b₂ := by omega

/-- Relays `x ↦ max a (x + b)` in series are again a relay. -/
theorem relay_serial (a b a' b' x : Int) :
    max a' (max a (x + b) + b') = max (max a' (a + b')) (x + (b + b')) := by omega

/-- Relays in parallel, merged by `max`, are again a relay. -/
theorem relay_parallel (a b a' b' x : Int) :
    max (max a (x + b)) (max a' (x + b')) = max (max a a') (x + max b b') := by omega

/-- A relay merges exactly the inputs at or below `a - b`, and passes the rest unchanged. -/
theorem relay_kernel (a b x y : Int) :
    max a (x + b) = max a (y + b) ↔ x = y ∨ (x ≤ a - b ∧ y ≤ a - b) := by omega

/-- Two singers who apply the same rule to the same beat never change their offset. -/
theorem symmetric_singers (f : Nat → Nat → Int) (x y : Nat → Int)
    (hx : ∀ n, x (n+1) = x n + f n (x n - y n).natAbs)
    (hy : ∀ n, y (n+1) = y n + f n (y n - x n).natAbs) :
    ∀ n, x n - y n = x 0 - y 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    have h : (x k - y k).natAbs = (y k - x k).natAbs := by omega
    rw [hx, hy, h]; omega

/-! ## The golden clock -/

/-- `(F n, F (n+1))`. -/
def fib : Nat → Nat × Nat
  | 0 => (0, 1)
  | n+1 => let p := fib n; (p.2, p.1 + p.2)

/-- The denominators `q` that divide `φ^24 - 1 = F 24 · φ + (F 23 - 1)` are the divisors of 144. -/
theorem ten_minute_core (q : Nat) :
    (q ∣ (fib 24).1 ∧ q ∣ (fib 23).1 - 1) ↔ q ∣ 144 := by
  rw [← Nat.dvd_gcd_iff]
  have : Nat.gcd (fib 24).1 ((fib 23).1 - 1) = 144 := by decide +kernel
  rw [this]

/-- `0 ≤ u + v√5`, decided over the integers. -/
def nonneg (u v : Int) : Bool :=
  if 0 ≤ u then (0 ≤ v || 5*v*v ≤ u*u) else (0 ≤ v && u*u ≤ 5*v*v)

/-- One letter of the clock at the point `(a + bφ)/q`: `false` is 早 (one year), `true` is 晚 (two). -/
def letter (q : Int) (s : Int × Int) : Bool × (Int × Int) :=
  let a := s.1 + q; let b := s.2 - q
  if nonneg (2*a + b) b then (true, (s.1 + s.2, s.1 + 2*s.2 - q)) else (false, (s.2, s.1 + s.2))

/-- The first `n` letters from a point, and the point they lead to. -/
def run (q : Int) : Nat → Int × Int → List Bool × (Int × Int)
  | 0, s => ([], s)
  | n+1, s => let r := letter q s; let t := run q n r.2; (r.1 :: t.1, t.2)

/-- Total age of a word in years. -/
def age (w : List Bool) : Nat := w.foldl (fun n b => n + if b then 2 else 1) 0

/-- Age at the first return to `home`, looking at most `fuel` letters ahead. -/
def firstReturn (q : Int) (home : Int × Int) : Nat → Nat → Int × Int → Option Nat
  | 0, _, _ => none
  | fuel+1, years, s =>
    let r := letter q s
    let years := years + if r.1 then 2 else 1
    if r.2 = home then some years else firstReturn q home fuel years r.2

/-- The Pisano period of `q`, looking at most `fuel` steps ahead. -/
def pisanoFrom (q : Nat) : Nat → Nat → Nat × Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, n, p =>
    let p := (p.2, (p.1 + p.2) % q)
    if p = (0, 1 % q) then some (n+1) else pisanoFrom q fuel (n+1) p
def pisano (q : Nat) : Option Nat := pisanoFrom q 200 0 (0, 1 % q)

/-- 19:30 is 13/16 of a day. Its letters come home for the first time after 24 years. -/
theorem half_past_seven_returns :
    (run 16 16 (13,0)).2 = (13,0) ∧ firstReturn 16 (13,0) 200 0 (13,0) = some 24 := by decide +kernel

/-- 22:50 is 137/144 of a day. Its letters come home for the first time after 24 years. -/
theorem ten_to_eleven_returns :
    (run 144 16 (137,0)).2 = (137,0) ∧ firstReturn 144 (137,0) 200 0 (137,0) = some 24 := by
  decide +kernel

/-- Every ten-minute mark `p/144` has a first-return time that divides 24. -/
theorem ten_minute_marks_return : ∀ p : Fin 144,
    ((firstReturn 144 (p.val, 0) 200 0 (p.val, 0)).any (24 % · == 0)) = true := by decide +kernel

/-- Returning *within* 24 years is weaker. 04:48 is 1/5 of a day, off the ten-minute grid, and its
    first return is at 20 years. -/
theorem early_return_off_the_grid :
    firstReturn 5 (1,0) 200 0 (1,0) = some 20 ∧ ¬ (5 ∣ 144) := by decide +kernel

/-- Finite instance of the period theorem: for `q ≤ 40` the first return is the Pisano period. -/
theorem period_is_pisano_upto_40 : ∀ q : Fin 41, ∀ p : Fin 41, p.val < q.val →
    Nat.gcd p.val q.val = 1 →
    firstReturn q.val (p.val, 0) 200 0 (p.val, 0) = pisano q.val := by decide +kernel

/-! ## Bronze dials -/

/-- All ways to cut a word of buffer names into beats so that no beat uses a buffer twice. -/
def rhythms : List Nat → List (List (List Nat))
  | [] => [[]]
  | a :: w => (rhythms w).flatMap fun r => match r with
    | [] => [[[a]]]
    | b :: bs => if a ∈ b then [[a] :: b :: bs] else [[a] :: b :: bs, (a :: b) :: bs]

/-- The five programs, as the buffer used by each of the eight transfers. -/
def programs : List (List Nat) :=
  [[0,0,0,0,0,0,0,0], [0,0,1,1,0,0,1,1], [0,0,1,1,2,2,3,3], [0,1,0,1,0,1,0,1], [0,1,2,3,0,1,2,3]]

theorem dial_counts : programs.map (fun w => (rhythms w).length) = [1, 8, 8, 34, 108] ∧
    (programs.map (fun w => (rhythms w).length)).sum = 159 := by decide +kernel

/-- Number of rhythms of a program with exactly `k` beats. -/
def withBeats (w : List Nat) (k : Nat) : Nat := ((rhythms w).filter (·.length == k)).length

/-- The fewest beats are 8, 5, 5, 4, 2, and each is reached by one rhythm only. -/
theorem fastest_is_unique :
    (programs.zip [8, 5, 5, 4, 2]).all (fun (w, k) =>
      withBeats w k == 1 && (rhythms w).all (fun r => k ≤ r.length)) = true := by decide +kernel

/-- One beat slower there are 0, 3, 3, 10 and 12 rhythms. -/
theorem one_beat_slower :
    (programs.zip [9, 6, 6, 5, 3]).map (fun (w, k) => withBeats w k) = [0, 3, 3, 10, 12] := by
  decide +kernel

/-! ## Log entry 31 -/

/-- The Fibonacci substitution a ↦ ab, b ↦ a, with `false` for a and `true` for b. -/
def substitute (w : List Bool) : List Bool := w.flatMap fun b => if b then [false] else [false, true]

/-- `y I y y I y I y y I y y I`, with y = a and I = b, is the Fibonacci word of length 13. -/
theorem entry31_is_fibonacci :
    substitute (substitute (substitute (substitute (substitute [false])))) =
      [false, true, false, false, true, false, true, false, false, true, false, false, true] := by
  decide +kernel

/-! ## Codes -/

/-- One empty row and seven full rows of twenty cells: 1,268 bits against 1,280, although only
    `1/8` of the cells are empty, below the all-rows-active threshold `21/160`. -/
theorem crossover_counterexample :
    8 + 7 * 20 + 8 * (8 * 20 - 20) = 1268 ∧ 1268 < 8 * (8 * 20) ∧ 20 * 160 < 21 * (8 * 20) := by
  decide

/-- Parity of the low seven bits. -/
def par (n : Nat) : Bool := (List.range 7).foldl (fun b i => b != n.testBit i) false
/-- Three parity checks as bit masks over seven-bit words (bit `i` is position `i`). -/
def syn (x : Nat) : Bool × Bool × Bool := (par (x &&& 29), par (x &&& 58), par (x &&& 116))
/-- The position of the single error, or `none` for a codeword. -/
def err (x : Nat) : Option Nat := (List.range 7).find? (fun i => syn (2^i) == syn x)
/-- The nearest codeword. -/
def cw (x : Nat) : Nat := match err x with | none => x | some i => x ^^^ 2^i

/-- With the second message aboard, one misread letter is either noticed or spoils both messages. -/
theorem vow_fragile : ∀ x : Fin 128, ∀ j : Fin 7, err x.val ≠ none →
    err (x.val ^^^ 2^j.val) = none ∨
    ((cw (x.val ^^^ 2^j.val)) % 16 ≠ cw x.val % 16 ∧ err (x.val ^^^ 2^j.val) ≠ err x.val) := by
  decide +kernel

/-- For each of the 112 words in use, exactly one of the seven misreadings is noticed. -/
theorem vow_catches_one_in_seven : ∀ x : Fin 128, err x.val ≠ none →
    ((List.range 7).filter (fun j => err (x.val ^^^ 2^j) == none)).length = 1 := by
  decide +kernel

end PisanoWaiting

#print axioms PisanoWaiting.wait_beat
#print axioms PisanoWaiting.beat_blind_to_order
#print axioms PisanoWaiting.own_wait_resolves
#print axioms PisanoWaiting.one_talker
#print axioms PisanoWaiting.relay_serial
#print axioms PisanoWaiting.relay_parallel
#print axioms PisanoWaiting.relay_kernel
#print axioms PisanoWaiting.symmetric_singers
#print axioms PisanoWaiting.ten_minute_core
#print axioms PisanoWaiting.half_past_seven_returns
#print axioms PisanoWaiting.ten_to_eleven_returns
#print axioms PisanoWaiting.ten_minute_marks_return
#print axioms PisanoWaiting.early_return_off_the_grid
#print axioms PisanoWaiting.period_is_pisano_upto_40
#print axioms PisanoWaiting.dial_counts
#print axioms PisanoWaiting.fastest_is_unique
#print axioms PisanoWaiting.one_beat_slower
#print axioms PisanoWaiting.entry31_is_fibonacci
#print axioms PisanoWaiting.crossover_counterexample
#print axioms PisanoWaiting.vow_fragile
#print axioms PisanoWaiting.vow_catches_one_in_seven
