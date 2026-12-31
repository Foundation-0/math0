/-! Eim1DeepSynthesis.lean: the theorems that join the artifacts to one another. The statements are
    explained in PROOFS.md, sections 6 to 11.
    Lean 4 core only: no Mathlib, no `sorry`, no user axioms, no `native_decide`. -/
namespace Eim1Deep

/-! ## A. One signed integer, seen from three places -/

/-- Every offset is (own wait) minus (other's wait); the beat is their sum; one of them is zero. -/
theorem split (d : Int) :
    d = max d 0 - max (-d) 0 ∧ (d.natAbs : Int) = max d 0 + max (-d) 0 ∧
    (max d 0 = 0 ∨ max (-d) 0 = 0) := by omega

/-- The queue and the meeting are one. In the carry queue put `x = q + a - 1`. The new backlog is the positive
    part of `x`, the empty slot is the negative part, and their sum is the beat `|x|`. -/
theorem carry_is_a_wait (q a : Nat) :
    ((q + a - 1 : Nat) : Int) = max ((q : Int) + a - 1) 0 ∧
    ((1 - min 1 (q + a) : Nat) : Int) = max (-((q : Int) + a - 1)) 0 ∧
    ((((q : Int) + a - 1).natAbs : Nat) : Int)
      = ((q + a - 1 : Nat) : Int) + ((1 - min 1 (q + a) : Nat) : Int) := by omega

/-- The same identity on bits: OR is `max`, XOR is the beat. -/
theorem wait_beat_on_bits (x y : Bool) :
    ((x || y).toNat - x.toNat) + ((x || y).toNat - y.toNat) = (x ^^ y).toNat := by
  cases x <;> cases y <;> rfl

/-- A bystander who knows the meeting time and the beat knows the pair up to a swap, no more. -/
theorem bystander (x y x' y' : Int) (h1 : max x y = max x' y')
    (h2 : (x - y).natAbs = (x' - y').natAbs) :
    (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) := by omega

/-! ## B. The raster and the clock are the same data (threshold decomposition) -/

/-- Number of slots `t < n` in which `p t` holds. -/
def tally (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => tally p n + (p n).toNat

/-- "Has arrived by slot `t`". -/
def here (x t : Nat) : Bool := decide (x ≤ t)

theorem tally_xor (x y : Nat) : ∀ n,
    tally (fun t => here x t ^^ here y t) n = min n (max x y) - min x y := by
  intro n
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally]
    rw [ih]
    simp only [here]
    by_cases hx : x ≤ n <;> by_cases hy : y ≤ n <;> simp [hx, hy] <;> omega

/-- Counting XOR flips between two arrival rasters returns the beat `|x - y|` exactly. -/
theorem xor_count_is_beat (x y n : Nat) (h : max x y ≤ n) :
    ((tally (fun t => here x t ^^ here y t) n : Nat) : Int) = ((x : Int) - y).natAbs := by
  rw [tally_xor]; omega

/-- Counting slots where the partner is present and I am not returns the partner's wait. -/
theorem tally_andnot (x y : Nat) : ∀ n,
    tally (fun t => here x t && !here y t) n = min n (max x y) - min n x := by
  intro n
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally]
    rw [ih]
    simp only [here]
    by_cases hx : x ≤ n <;> by_cases hy : y ≤ n <;> simp [hx, hy] <;> omega

/-! ## C. Letters with bounded durations = rasters that never time out -/

/-- A letter of duration `g+1` is drawn as `g` silent slots and then a dot. -/
def enc : List Nat → List Bool
  | [] => []
  | g :: gs => List.replicate g false ++ true :: enc gs

def dec : Nat → List Bool → List Nat
  | _, [] => []
  | c, true :: r => c :: dec 0 r
  | c, false :: r => dec (c + 1) r

/-- The night letter's door: it closes after `k` silent slots in a row. -/
def open_ (k : Nat) : Nat → List Bool → Bool
  | _, [] => true
  | _, true :: r => open_ k 0 r
  | c, false :: r => decide (c + 1 < k) && open_ k (c + 1) r

theorem dec_run (g : Nat) (r : List Bool) :
    ∀ c, dec c (List.replicate g false ++ true :: r) = (c + g) :: dec 0 r := by
  induction g with
  | zero => intro c; simp [dec]
  | succ g ih => intro c; simp only [List.replicate_succ, List.cons_append, dec, ih]; congr 1; omega

/-- Nothing is lost by drawing letters as dots and silences. -/
theorem dec_enc (gs : List Nat) : dec 0 (enc gs) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [enc, dec_run, ih, Nat.zero_add]

theorem open_run (k g : Nat) (r : List Bool) :
    ∀ c, c < k → open_ k c (List.replicate g false ++ true :: r)
      = (decide (c + g < k) && open_ k 0 r) := by
  induction g with
  | zero => intro c hc; simp [open_, hc]
  | succ g ih =>
    intro c hc
    simp only [List.replicate_succ, List.cons_append, open_]
    by_cases h : c + 1 < k
    · rw [ih (c + 1) h]
      have : (c + 1 + g < k) = (c + (g + 1) < k) := by congr 1; omega
      simp [h, this]
    · have : ¬ (c + (g + 1) < k) := by omega
      simp [h, this]

/-- The door stays open exactly when every letter lasts at most `k` slots. -/
theorem door_open_iff (k : Nat) (hk : 0 < k) (gs : List Nat) :
    open_ k 0 (enc gs) = gs.all (fun g => decide (g + 1 ≤ k)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [enc, open_run k g _ 0 hk, ih, List.all_cons, Nat.zero_add]
    rfl

/-! ## D. Liveness and skipping exclude each other -/

/-- If some dot occurs in every `k` consecutive slots and `k ≤ m`, no block of `m` slots is empty. -/
theorem no_empty_block (s : Nat → Bool) (k m : Nat) (hkm : k ≤ m)
    (live : ∀ t, ∃ i, i < k ∧ s (t + i) = true) (b : Nat) :
    ∃ i, i < m ∧ s (m * b + i) = true := by
  obtain ⟨i, hi, h⟩ := live (m * b)
  exact ⟨i, Nat.lt_of_lt_of_le hi hkm, h⟩

/-- With no empty block (`F = Z = 0`) the two-level code costs `T + TC` more than raw. -/
theorem skip_never_pays (m T C : Int) (hT : 0 < T) (hC : 0 < C) :
    T + (T - 0) * C + m * (T * C - 0) = m * (T * C) + T * (1 + C) ∧ 0 < T * (1 + C) := by
  refine ⟨by grind, Int.mul_pos hT (by omega)⟩

/-- OR has no undo: an associative idempotent operation with inverses is trivial. -/
theorem no_undo {α : Type} (op : α → α → α) (e : α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (unit : ∀ a, op a e = a)
    (idem : ∀ a, op a a = a) (inv : ∀ a, ∃ b, op a b = e) : ∀ a, a = e := by
  intro a
  obtain ⟨b, hb⟩ := inv a
  calc a = op a e := (unit a).symm
    _ = op a (op a b) := by rw [hb]
    _ = op (op a a) b := (assoc a a b).symm
    _ = op a b := by rw [idem]
    _ = e := hb

/-! ## E. Beats remember more than dots -/

/-- Arrival histories compatible with a beat sequence; the flag says "backlog is nonzero". -/
def hist : Bool → List Nat → Nat
  | _, [] => 1
  | _, 0 :: bs => hist false bs
  | false, 1 :: bs => hist false bs + hist true bs
  | true, 1 :: bs => hist true bs
  | _, (_ + 2) :: bs => hist true bs

theorem hist_busy_run (k : Nat) : hist true (List.replicate k 1) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, hist, ih]

/-- A run of `k` unit beats has `k+1` histories, not Catalan many. -/
theorem hist_run (k : Nat) : hist false (List.replicate k 1) = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, hist, ih, hist_busy_run]

/-! ## F. The even merge is the carry queue under constant load -/

/-- Carry `x/q` per slot; emit a dot whenever a whole unit has accumulated. -/
def carry (x q : Nat) : Nat → Nat → List Bool
  | _, 0 => []
  | u, n + 1 => if q ≤ u + x then true :: carry x q (u + x - q) n else false :: carry x q (u + x) n

/-- Log entry 31 (`I` = true) is the carry queue at load 5/13 from backlog 4/13. -/
theorem entry31_is_carry :
    carry 5 13 4 13 = [false, true, false, false, true, false, true, false,
      false, true, false, false, true] := by decide

/-- Bounded discrepancy: dots emitted, plus what is still carried, equals the load. -/
theorem carry_conserves (x q : Nat) : ∀ n u,
    ∃ v, u + n * x = q * ((carry x q u n).map Bool.toNat).sum + v ∧ (u < q → x ≤ q → v < q) := by
  intro n
  induction n with
  | zero => intro u; exact ⟨u, by simp [carry], fun h _ => h⟩
  | succ n ih =>
    intro u
    by_cases h : q ≤ u + x
    · obtain ⟨v, hv, hb⟩ := ih (u + x - q)
      refine ⟨v, ?_, fun h1 h2 => hb (by omega) h2⟩
      simp only [carry, h, ↓reduceIte, List.map_cons, List.sum_cons, Bool.toNat_true,
        Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    · obtain ⟨v, hv, hb⟩ := ih (u + x)
      refine ⟨v, ?_, fun h1 h2 => hb (by omega) h2⟩
      simp only [carry, h, ↓reduceIte, List.map_cons, List.sum_cons, Bool.toNat_false,
        Nat.zero_add, Nat.add_mul, Nat.one_mul]
      omega

/-! ## G. The 926 pages of "While we wait" -/

def slice (l : List Nat) (s e : Nat) : List Nat := (l.drop s).take (e - s)

/-- `ways w e` lists, for each `j ≤ e`, the rhythms of the first `j` operations;
    `w` is the buffer used by each operation and a beat may not repeat a buffer. -/
def ways (w : List Nat) : Nat → List Nat
  | 0 => [1]
  | e + 1 =>
    let t := ways w e
    t ++ [((List.range (e + 1)).map fun s =>
      if (slice w s (e + 1)).Nodup then t.getD s 0 else 0).sum]

/-- The five programs, as buffers in issue order. -/
def programs : List (List Nat) :=
  [[0,0,0,0,0,0,0,0], [0,0,1,1,0,0,1,1], [0,0,1,1,2,2,3,3], [0,1,0,1,0,1,0,1], [0,1,2,3,0,1,2,3]]

/-- Root, plus one page after each `ask` and one after each `wait`. -/
def pages (w : List Nat) : Nat := 1 + 2 * ((ways w 8).drop 1).sum

theorem dial_census :
    programs.map (fun w => (ways w 8).getD 8 0) = [1, 8, 8, 34, 108] ∧
    programs.map pages = [17, 61, 61, 175, 447] ∧
    6 + (programs.map (fun w => (ways w 8).getD 8 0)).sum + (programs.map pages).sum = 926 := by
  decide +kernel

/-! ## H. When do matching artifacts prove a hidden conversation? -/

/-- One matched pair never does: a silent explanation with a single common cause always exists. -/
theorem one_pair_proves_nothing {A B : Type} (a : A) (b : B) :
    ∃ (f : Unit → A) (g : Unit → B), f () = a ∧ g () = b := ⟨fun _ => a, fun _ => b, rfl, rfl⟩

/-- Given the common cause (prompt plus hidden transcript) the two makers act separately, so
    outcomes sharing a cause can be recombined. Pairs that cannot be recombined need
    different causes. -/
theorem causes_separate {I K A B : Type} (R : A → B → Prop) (a : I → A) (b : I → B)
    (cause : I → K) (rect : ∀ i j, cause i = cause j → R (a i) (b j))
    (fool : ∀ i j, i ≠ j → ¬ (R (a i) (b j) ∧ R (a j) (b i))) :
    ∀ i j, cause i = cause j → i = j := by
  intro i j h
  by_cases e : i = j
  · exact e
  · exact absurd ⟨rect i j h, rect j i h.symm⟩ (fool i j e)

theorem pigeonhole : ∀ (n k : Nat) (f : Nat → Nat), (∀ i, i < n → f i < k) →
    (∀ i j, i < n → j < n → f i = f j → i = j) → n ≤ k := by
  intro n
  induction n with
  | zero => intro k f _ _; exact Nat.zero_le k
  | succ n ih =>
    intro k f hb hi
    have hk : f n < k := hb n (Nat.lt_succ_self n)
    -- move the top value `k-1` into the slot freed by `f n`
    have := ih (k - 1) (fun i => if f i = k - 1 then f n else f i)
      (by
        intro i hin
        have h1 := hb i (by omega)
        have h2 : f i ≠ f n := fun h => by have := hi i n (by omega) (by omega) h; omega
        by_cases h : f i = k - 1 <;> simp only [h, ↓reduceIte] <;> omega)
      (by
        intro i j hi' hj' h
        have h1 : f i ≠ f n := fun h => by have := hi i n (by omega) (by omega) h; omega
        have h2 : f j ≠ f n := fun h => by have := hi j n (by omega) (by omega) h; omega
        by_cases p : f i = k - 1 <;> by_cases r : f j = k - 1 <;> simp only [p, r, ↓reduceIte] at h
        · exact hi i j (by omega) (by omega) (by omega)
        · omega
        · omega
        · exact hi i j (by omega) (by omega) h)
    omega

/-- `n` mutually non-recombinable matches, explained by `s` possible shared prompts and `b` hidden
    bits, force `n ≤ s * 2^b`. -/
theorem hidden_talk_bound (n s b : Nat) (R : Nat → Nat → Prop) (x y cause : Nat → Nat)
    (hc : ∀ i, i < n → cause i < s * 2 ^ b)
    (rect : ∀ i j, i < n → j < n → cause i = cause j → R (x i) (y j))
    (fool : ∀ i j, i < n → j < n → i ≠ j → ¬ (R (x i) (y j) ∧ R (x j) (y i))) :
    n ≤ s * 2 ^ b :=
  pigeonhole n _ cause hc fun i j hi hj h => by
    by_cases e : i = j
    · exact e
    · exact absurd ⟨rect i j hi hj h, rect j i hj hi h.symm⟩ (fool i j hi hj e)

end Eim1Deep

#print axioms Eim1Deep.split
#print axioms Eim1Deep.carry_is_a_wait
#print axioms Eim1Deep.wait_beat_on_bits
#print axioms Eim1Deep.bystander
#print axioms Eim1Deep.xor_count_is_beat
#print axioms Eim1Deep.tally_andnot
#print axioms Eim1Deep.dec_enc
#print axioms Eim1Deep.door_open_iff
#print axioms Eim1Deep.no_empty_block
#print axioms Eim1Deep.skip_never_pays
#print axioms Eim1Deep.no_undo
#print axioms Eim1Deep.hist_run
#print axioms Eim1Deep.entry31_is_carry
#print axioms Eim1Deep.carry_conserves
#print axioms Eim1Deep.dial_census
#print axioms Eim1Deep.one_pair_proves_nothing
#print axioms Eim1Deep.causes_separate
#print axioms Eim1Deep.hidden_talk_bound
