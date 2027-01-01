import Init

/-!
# The carry-word horizon

Words are lists in increasing order of significance. The arithmetic proof
keeps the overflow of the first addition until after the carry shift.
-/

namespace CarryWordTransducerHorizon

abbrev Word := List Bool

def val : Word → Nat
  | [] => 0
  | b :: w => b.toNat + 2 * val w

def rot (n x : Nat) := x / 2 + 2 ^ (n - 1) * (x % 2)

def carry (n x : Nat) :=
  (x ^^^ rot n x ^^^ (x + rot n x + 1)) >>> 1

def F (n x : Nat) := (x + (rot n x ^^^ carry n x)) % 2 ^ n

theorem bit_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem val_lt (w : Word) : val w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [val, List.length_cons, Nat.pow_succ]
    have := bit_le b
    omega

theorem val_inj {v w : Word} (hl : v.length = w.length) (hv : val v = val w) : v = w := by
  induction v generalizing w with
  | nil => simpa using hl.symm
  | cons b v ih =>
    cases w with
    | nil => simp at hl
    | cons c w =>
      rw [val, val] at hv
      simp only [List.length_cons] at hl
      cases b <;> cases c <;> simp at hv <;>
        first | omega | exact congrArg _ (ih (by omega) (by omega))

theorem represent (n x : Nat) (hx : x < 2 ^ n) :
    ∃ w : Word, w.length = n ∧ val w = x := by
  induction n generalizing x with
  | zero => exact ⟨[], rfl, by simp at hx; simp [val, hx]⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hx
    obtain ⟨w, hl, hv⟩ := ih (x / 2) (by omega)
    refine ⟨decide (x % 2 = 1) :: w, by simp [hl], ?_⟩
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [val, h, hv] <;> omega

theorem val_last (w : Word) (b : Bool) :
    val (w ++ [b]) = val w + 2 ^ w.length * b.toNat := by
  induction w with
  | nil => simp [val]
  | cons c w ih =>
    rw [List.cons_append, val, val, ih, List.length_cons, Nat.pow_succ,
      Nat.mul_comm _ 2, Nat.mul_assoc]
    omega

theorem rotation (b : Bool) (w : Word) :
    rot (b :: w).length (val (b :: w)) = val (w ++ [b]) := by
  rw [rot, val_last, val, List.length_cons, Nat.add_sub_cancel]
  have := bit_le b
  rw [show (b.toNat + 2 * val w) % 2 = b.toNat by omega]
  omega

/- The two carries enter a column as h and g. -/

def raw (x r h g : Nat) := x + (r ^^^ ((x ^^^ r ^^^ (x+r+h)) / 2)) + g
def nextH (b y : Bool) (h : Nat) := (b.toNat + y.toNat + h) / 2
def total (b y : Bool) (h g : Nat) := b.toNat + (y.toNat ^^^ nextH b y h) + g

theorem xor_low (a b : Nat) : (a ^^^ b) % 2 = a % 2 ^^^ b % 2 :=
  Nat.xor_mod_two_pow (n := 1)

theorem incoming (x r h : Nat) (hh : h ≤ 1) :
    (x ^^^ r ^^^ (x+r+h)) % 2 = h := by
  rw [xor_low, xor_low, show (x+r+h) % 2 = (x%2+r%2+h)%2 by omega]
  rcases Nat.mod_two_eq_zero_or_one x with e | e <;>
    rcases Nat.mod_two_eq_zero_or_one r with f | f <;>
    rcases (show h = 0 ∨ h = 1 by omega) with i | i <;> rw [e, f, i] <;> decide

theorem column (b y : Bool) (x r h g : Nat) (hh : nextH b y h ≤ 1) :
    raw (b.toNat + 2*x) (y.toNat + 2*r) h g =
    total b y h g % 2 + 2 * raw x r (nextH b y h) (total b y h g / 2) := by
  have hb := bit_le b
  have hy := bit_le y
  have hs : (b.toNat + 2*x + (y.toNat + 2*r) + h) / 2 = x+r+nextH b y h := by
    unfold nextH
    omega
  unfold raw
  rw [Nat.xor_div_two, Nat.xor_div_two, hs,
    show (b.toNat + 2*x)/2 = x by omega, show (y.toNat + 2*r)/2 = r by omega]
  let u := x ^^^ r ^^^ (x+r+nextH b y h)
  have lo : ((y.toNat + 2*r) ^^^ u) % 2 = y.toNat ^^^ nextH b y h := by
    rw [xor_low, show (y.toNat + 2*r)%2 = y.toNat by omega, incoming _ _ _ hh]
  have hi : ((y.toNat + 2*r) ^^^ u) / 2 = r ^^^ (u / 2) := by
    rw [Nat.xor_div_two, show (y.toNat + 2*r)/2 = r by omega]
  unfold u at lo hi
  unfold total
  omega

inductive State where
  | low | mid | high
  deriving DecidableEq

open State

def start (b : Bool) := if b then high else low

def move : State → Bool → State
  | low, false => low
  | high, true => high
  | mid, b => start b
  | _, _ => mid

def emit (s : State) (y : Bool) := y || decide (s = mid)

def scan : State → Word → Word
  | _, [] => []
  | s, y :: ys => emit s y :: scan (move s y) ys

def tailStep : Word → Word
  | [] => []
  | b :: w => scan (start b) (w ++ [false])

def step : Word → Word
  | [] => []
  | false :: w => false :: tailStep w
  | true :: w => scan high (w ++ [true])

@[simp] theorem scan_length (s : State) (w : Word) : (scan s w).length = w.length := by
  induction w generalizing s <;> simp_all [scan]

@[simp] theorem step_length (w : Word) : (step w).length = w.length := by
  match w with
  | [] | [false] => rfl
  | false :: b :: ws | true :: ws => simp [step, tailStep]

inductive Represents : Bool → Nat → Nat → State → Prop where
  | zero : Represents false 0 0 low
  | left : Represents false 1 1 mid
  | right : Represents true 0 0 mid
  | two : Represents true 1 0 high

theorem transition {b h g s} (hs : Represents b h g s) (y : Bool) :
    nextH b y h ≤ 1 ∧ total b y h g % 2 = (emit s y).toNat ∧
      Represents y (nextH b y h) (total b y h g / 2) (move s y) := by
  cases hs <;> cases y <;> exact ⟨by decide, rfl, by constructor⟩

theorem reduce_col (d q k : Nat) (hd : d ≤ 1) :
    (d + 2*q) % 2^(k+1) = d + 2*(q % 2^k) := by
  rw [Nat.pow_succ]
  have hi := Nat.mod_mul_left_div_self (d + 2*q) 2 (2^k)
  rw [show (d + 2*q)/2 = q by omega] at hi
  have lo := Nat.mod_mul_right_mod (d + 2*q) 2 (2^k)
  rw [Nat.mul_comm 2 (2^k)] at lo
  omega

theorem val_cons (b : Bool) (w : Word) : val (b :: w) = b.toNat + 2 * val w := rfl

theorem scan_eq {b h g s} (hs : Represents b h g s) (w : Word) (u : Bool) :
    raw (val (b :: w)) (val (w ++ [u])) h g % 2^(w.length + 1) =
    val (scan s (w ++ [u])) := by
  induction w generalizing b h g s with
  | nil =>
    obtain ⟨hh, he, _⟩ := transition hs u
    rw [List.nil_append, val_cons b, val_cons u, val, List.length_nil,
      column b u 0 0 h g hh, reduce_col _ _ 0 (by omega), he]
    simp [scan, val, Nat.mod_one]
  | cons y w ih =>
    obtain ⟨hh, he, ht⟩ := transition hs y
    rw [List.cons_append, val_cons b, val_cons y (w ++ [u]), List.length_cons,
      column _ _ _ _ _ _ hh,
      reduce_col _ _ _ (by omega), he, ih ht, scan, val]

theorem arithmetic_step (w : Word) : F w.length (val w) = val (step w) := by
  cases w with
  | nil => rfl
  | cons b w =>
    unfold F carry
    rw [rotation, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    change raw (val (b :: w)) (val (w ++ [b])) 1 0 % 2^(w.length + 1) = _
    cases b with
    | true => exact scan_eq .two w true
    | false =>
      cases w with
      | nil => rfl
      | cons y w =>
        rw [List.cons_append, val_cons false, val_cons y (w ++ [false]), List.length_cons,
          column false y _ _ 1 0 (by cases y <;> decide),
          reduce_col _ _ _ (by omega)]
        cases y
        · exact congrArg (fun z => 0 + 2*z) (scan_eq .zero w false)
        · exact congrArg (fun z => 0 + 2*z) (scan_eq .two w false)

/- Suffixes of the form 1^a (01)^b 0^c. -/

def ones (a : Nat) (w : Word) := List.replicate a true ++ w
def zeros (c : Nat) := List.replicate c false
def pairs : Nat → Word → Word
  | 0, w => w
  | b+1, w => false :: true :: pairs b w

def block (a b c : Nat) := ones a (pairs b (zeros c))
def evenWord (a b c : Nat) := false :: block a b c

@[simp] theorem ones_zero (w : Word) : ones 0 w = w := rfl
theorem ones_succ (a : Nat) (w : Word) : ones (a+1) w = true :: ones a w := by
  simp [ones, List.replicate_succ]

@[simp] theorem pairs_length (b : Nat) (w : Word) :
    (pairs b w).length = 2*b + w.length := by
  induction b <;> simp [pairs, *] <;> omega

@[simp] theorem block_length (a b c : Nat) : (block a b c).length = a+2*b+c := by
  simp [block, ones, zeros, Nat.add_assoc]

@[simp] theorem even_length (a b c : Nat) : (evenWord a b c).length = a+2*b+c+1 := by
  simp [evenWord]

theorem pairs_append (b : Nat) (u v : Word) :
    pairs b u ++ v = pairs b (u ++ v) := by
  induction b <;> simp [pairs, *]

theorem pairs_extra (b : Nat) (w : Word) :
    pairs b (false :: true :: w) = pairs (b+1) w := by
  induction b <;> simp [pairs, *]

theorem block_last (a b c : Nat) : block a b c ++ [false] = block a b (c+1) := by
  have hz : zeros c ++ [false] = zeros (c+1) := by
    induction c with
    | zero => rfl
    | succ c ih => exact congrArg (List.cons false) ih
  simp only [block, ones, List.append_assoc, pairs_append, hz]

theorem scan_low (c : Nat) : scan low (zeros c) = zeros c := by
  induction c with
  | zero => rfl
  | succ c ih => exact congrArg (List.cons false) ih

theorem scan_mid (b c : Nat) :
    scan mid (pairs b (zeros (c+1))) = ones (2*b+1) (zeros c) := by
  induction b with
  | zero => exact congrArg (List.cons true) (scan_low c)
  | succ b ih =>
    rw [show 2*(b+1)+1 = 2*b+1+1+1 by omega, ones_succ, ones_succ]
    exact congrArg (fun w => true :: true :: w) ih

theorem scan_high (a b : Nat) (w : Word) :
    scan high (ones a (pairs b w)) = ones a (pairs b (scan high w)) := by
  induction a with
  | zero =>
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg (fun l => false :: true :: l) ih
  | succ a ih =>
    rw [ones_succ, ones_succ]
    exact congrArg (List.cons true) ih

theorem high_end (a b c : Nat) :
    scan high (block a b (c+1)) =
      block a (b + min 1 c) (if c = 0 then 1 else c-1) := by
  unfold block
  rw [scan_high]
  cases c with
  | zero => rfl
  | succ c =>
    have hz : scan high (zeros (c+1+1)) = false :: true :: zeros c :=
      congrArg (fun l => false :: true :: l) (scan_low c)
    rw [hz, pairs_extra]
    rfl

theorem advance (a b c : Nat) :
    step (evenWord (a+1) b (c+1)) = evenWord a (b+1) c := by
  change step (false :: true :: block a b (c+1)) = _
  rw [step, tailStep, block_last]
  exact congrArg (List.cons false) (high_end a b (c+1))

theorem bounce (a b : Nat) :
    step (evenWord (a+1) b 0) = evenWord a b 1 := by
  change step (false :: true :: block a b 0) = _
  rw [step, tailStep, block_last]
  exact congrArg (List.cons false) (high_end a b 0)

theorem fill (b c : Nat) :
    step (evenWord 0 (b+1) c) = evenWord (2*(b+1)) 0 c := by
  change step (false :: false :: true :: block 0 b c) = _
  rw [step, tailStep, List.cons_append, scan, block_last,
    show 2*(b+1) = 2*b+1+1 by omega]
  exact congrArg (fun l => false :: true :: l) (scan_mid b c)

/- The cycle, indexed by the initial run of ones in the tail. -/

def limit (m : Nat) := 2 * (m / 2)
def W (m a : Nat) := evenWord a ((m-a)/2) ((m-a)%2)

def Cycle (w : Word) : Prop :=
  ∃ m a, 2 ≤ m ∧ a ≤ limit m ∧ w = W m a

theorem canonical (a b c : Nat) (hc : c ≤ 1) :
    evenWord a b c = W (a+2*b+c) a := by
  unfold W
  rw [show (a+2*b+c-a)/2 = b by omega, show (a+2*b+c-a)%2 = c by omega]

theorem on_cycle {a b c : Nat} (hm : 2 ≤ a+2*b+c) (hc : c ≤ 1)
    (ha : a ≤ limit (a+2*b+c)) : Cycle (evenWord a b c) :=
  ⟨_, _, hm, ha, canonical a b c hc⟩

theorem W_length {m a : Nat} (ha : a ≤ limit m) : (W m a).length = m+1 := by
  unfold limit at ha
  rw [W, even_length]
  omega

def run : Word → Nat
  | true :: w => run w + 1
  | _ => 0

theorem run_block (a b c : Nat) : run (block a b c) = a := by
  induction a with
  | zero => cases b <;> cases c <;> rfl
  | succ a ih =>
    change run (true :: block a b c) = _
    rw [run, ih]

theorem W_inj {m a d : Nat} (h : W m a = W m d) : a = d := by
  have e := congrArg (fun w => run w.tail) h
  simpa [W, evenWord, run_block] using e

theorem cycle_down {m a : Nat} (ha : a+1 ≤ limit m) :
    step (W m (a+1)) = W m a := by
  unfold limit at ha
  unfold W
  by_cases h : (m-(a+1))%2 = 0
  · rw [h, bounce, show (m-a)/2 = (m-(a+1))/2 by omega, show (m-a)%2 = 1 by omega]
  · rw [show (m-(a+1))%2 = 0+1 by omega, advance,
      show (m-a)/2 = (m-(a+1))/2+1 by omega, show (m-a)%2 = 0 by omega]

theorem cycle_wrap {m : Nat} (hm : 2 ≤ m) : step (W m 0) = W m (limit m) := by
  unfold W limit
  rw [Nat.sub_zero, show (m-2*(m/2))/2 = 0 by omega, show (m-2*(m/2))%2 = m%2 by omega]
  generalize he : m/2 = b
  cases b with
  | zero => omega
  | succ b => exact fill b _

theorem Cycle.closed {w : Word} (hw : Cycle w) : Cycle (step w) := by
  obtain ⟨m, a, hm, ha, rfl⟩ := hw
  cases a with
  | zero => exact ⟨m, _, hm, Nat.le_refl _, cycle_wrap hm⟩
  | succ a => exact ⟨m, a, hm, by omega, cycle_down ha⟩

def trailing (w : Word) (d : Nat) := w.foldl (fun k b => if b then 0 else k+1) d

theorem trailing_block {a b : Nat} (c d : Nat) (h : 0 < a+b) :
    trailing (block a b c) d = c := by
  have hz (i j : Nat) : trailing (zeros i) j = j+i := by
    induction i generalizing j with
    | zero => rfl
    | succ i ih =>
      change trailing (zeros i) (j+1) = _
      rw [ih]
      omega
  have hp (i : Nat) : trailing (pairs i (zeros c)) 0 = c := by
    induction i with
    | zero => exact (hz c 0).trans (Nat.zero_add _)
    | succ i ih => exact ih
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b => exact hp b
  | succ a =>
    change trailing (block a b c) 0 = c
    clear h
    induction a with
    | zero => exact hp b
    | succ a ih => exact ih

theorem Cycle.end_bound {w : Word} (hw : Cycle w) : trailing w 0 ≤ 1 := by
  obtain ⟨m,a,hm,ha,rfl⟩ := hw
  change trailing (block a ((m-a)/2) ((m-a)%2)) 1 ≤ 1
  rw [trailing_block _ _ (by omega)]
  omega

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | t+1, x => iter f t (f x)

theorem iter_add {α : Type} (f : α → α) (s t : Nat) (x : α) :
    iter f (s+t) x = iter f t (iter f s x) := by
  induction s generalizing x with
  | zero => simp [iter]
  | succ s ih => rw [Nat.succ_add, iter, iter, ih]

theorem Cycle.later {w : Word} (hw : Cycle w) (t : Nat) : Cycle (iter step t w) := by
  induction t generalizing w with
  | zero => exact hw
  | succ t ih => exact ih hw.closed

def First (w : Word) (t : Nat) : Prop :=
  Cycle (iter step t w) ∧ ∀ i, i < t → ¬ Cycle (iter step i w)

theorem first_succ {w : Word} {t : Nat} (hn : ¬ Cycle w) (ht : First (step w) t) :
    First w (t+1) := by
  refine ⟨ht.1, ?_⟩
  intro i hi
  cases i with
  | zero => exact hn
  | succ i => exact ht.2 i (by omega)

theorem cycle_pad {w : Word} {s t : Nat} (h : Cycle (iter step s w)) (ht : s ≤ t) :
    Cycle (iter step t w) := by
  rw [← Nat.add_sub_of_le ht, iter_add]
  exact h.later _

/- Until c = 1, each advance uses one zero and preserves d = a+b.
A fill doubles d. The interval below therefore counts the remaining fills. -/

theorem block_first (t m a b c k : Nat)
    (hm : m = a+2*b+c) (hd : 0 < a+b) (hc : 1 ≤ c)
    (lo : 2^k * (a+b) ≤ m-2) (hi : m-2 < 2^(k+1) * (a+b))
    (ht : t = c-1+k) : First (evenWord a b c) t := by
  induction t generalizing a b c k with
  | zero =>
    have e : c = 1 := by omega
    subst c
    exact ⟨on_cycle (by omega) (by omega) (by unfold limit; omega), by intro i h; omega⟩
  | succ t ih =>
    have hc' : 2 ≤ c := by
      apply Classical.byContradiction
      intro h
      have hk : 1 ≤ k := by omega
      have p : 2^1 * (a+b) ≤ 2^k * (a+b) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)
      rw [Nat.pow_one] at p
      omega
    apply first_succ
    · intro hw
      have hz := hw.end_bound
      change trailing (block a b c) 1 ≤ 1 at hz
      rw [trailing_block _ _ hd] at hz
      omega
    cases a with
    | succ a =>
      obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
      rw [advance]
      rw [show a+1+b = a+(b+1) by omega] at lo hi
      exact ih a (b+1) c k (by omega) (by omega) (by omega) lo hi (by omega)
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        rw [fill]
        simp only [Nat.zero_add] at lo hi
        cases k with
        | zero => simp at hi; omega
        | succ k =>
          rw [Nat.pow_succ _ k, Nat.mul_assoc] at lo
          rw [Nat.pow_succ _ (k+1), Nat.mul_assoc] at hi
          exact ih _ 0 c k (by omega) (by omega) hc lo hi (by omega)

def slow (m : Nat) := m-2 + (m-2).log2
def oddBound (m : Nat) := m + m%2
def H (n : Nat) := max (2*(n/2)) (n + (n-3).log2 - 3)

theorem horizon_eq {m : Nat} (hm : 2 ≤ m) :
    H (m+1) = max (oddBound m) (slow m) := by
  unfold H oddBound slow
  rw [show m+1-3 = m-2 by omega]
  omega

theorem seed_two {m : Nat} (hm : 2 ≤ m) : First (evenWord 1 0 (m-1)) (slow m) := by
  by_cases h : m = 2
  · subst m
    exact ⟨on_cycle (by decide) (by decide) (by decide), by intro i hi; change i < 0 at hi; omega⟩
  apply block_first _ m _ _ _ (m-2).log2 (by omega) (by decide) (by omega)
  · rw [Nat.mul_one]
    exact Nat.log2_self_le (by omega)
  · rw [Nat.mul_one]
    exact Nat.lt_log2_self
  · unfold slow
    omega

theorem block_bound {m a b c : Nat} (hm : m = a+2*b+c) (hd : 0 < a+b)
    (hc : 2 ≤ c) :
    Cycle (iter step (c-1 + (m-2).log2) (evenWord a b c)) := by
  let q := (m-2)/(a+b)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hd).2 (by omega)
  have hlow := (Nat.le_div_iff_mul_le hd).1 (Nat.log2_self_le (show q ≠ 0 by omega))
  have hhigh := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_log2_self (n := q))
  have hlog : q.log2 ≤ (m-2).log2 := by
    apply (Nat.le_log2 (by omega)).2
    exact Nat.le_trans (Nat.log2_self_le (by omega : q ≠ 0)) (Nat.div_le_self _ _)
  exact cycle_pad (block_first _ m a b c q.log2 hm hd (by omega) hlow hhigh rfl).1 (by omega)

/- Follow a marked one while the arbitrary prefix shrinks. -/

theorem scan_split (s : State) (p : Word) :
    ∃ q : Word, ∃ r, q.length = p.length ∧ ∀ v, scan s (p ++ v) = q ++ scan r v := by
  induction p generalizing s with
  | nil => exact ⟨[], s, rfl, fun _ => rfl⟩
  | cons y p ih =>
    obtain ⟨q,r,hl,he⟩ := ih (move s y)
    refine ⟨emit s y :: q, r, by simp [hl], ?_⟩
    intro v
    rw [List.cons_append, scan, he, List.cons_append]

theorem suffix_step (s : State) (a b c : Nat) :
    ∃ i j k, k ≤ max c 1 ∧ scan s (block (a+1) b (c+1)) = block (i+1) j k := by
  have copy (r : State) (hr : move r true = high) :
      ∃ i j k, k ≤ max c 1 ∧ scan r (block (a+1) b (c+1)) = block (i+1) j k := by
    refine ⟨a, b + min 1 c, if c = 0 then 1 else c-1, by split <;> omega, ?_⟩
    change scan r (true :: block a b (c+1)) = true :: _
    rw [scan, hr, high_end]
    cases r <;> rfl
  cases s with
  | mid => exact copy mid rfl
  | high => exact copy high rfl
  | low =>
    cases a with
    | zero =>
      refine ⟨2*b+1, 0, c, by omega, ?_⟩
      exact congrArg (List.cons true) (scan_mid b c)
    | succ a =>
      refine ⟨a+1, b + min 1 c, if c = 0 then 1 else c-1, by split <;> omega, ?_⟩
      exact congrArg (fun l => true :: true :: l) (high_end a b c)

theorem track (p : Word) (a b c : Nat) :
    ∃ i j k, k ≤ max c 1 ∧ p.length + (a+1) + 2*b + c = (i+1) + 2*j + k ∧
      iter step p.length (false :: (p ++ block (a+1) b c)) = evenWord (i+1) j k := by
  generalize hp : p.length = n
  induction n generalizing p a b c with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero hp
    subst p
    exact ⟨a,b,c,by omega, by simp, rfl⟩
  | succ n ih =>
    cases p with
    | nil => simp at hp
    | cons y p =>
      simp only [List.length_cons, Nat.succ.injEq] at hp
      obtain ⟨q,s,hl,he⟩ := scan_split (start y) p
      obtain ⟨i,j,k,hk,hs⟩ := suffix_step s a b c
      have len := congrArg List.length hs
      simp only [scan_length, block_length] at len
      obtain ⟨x,z,t,ht,hm,hw⟩ := ih q i j k (hl.trans hp)
      refine ⟨x,z,t,by omega, by omega, ?_⟩
      rw [iter, List.cons_append, step, tailStep,
        List.append_assoc, block_last, he, hs]
      exact hw

theorem near {m a b c : Nat} (hm : m = a+1+2*b+c) (hm' : 2 ≤ m) (hc : c ≤ 1) :
    Cycle (iter step (m%2) (evenWord (a+1) b c)) := by
  by_cases ha : a+1 ≤ limit (a+1+2*b+c)
  · exact (on_cycle (by omega) hc ha).later _
  unfold limit at ha
  have hz : c = 0 := by omega
  rw [show m%2 = 1 by omega, hz, iter, iter, bounce]
  exact on_cycle (by omega) (by decide) (by unfold limit; omega)

theorem split_one (w : Word) (h : w ≠ zeros w.length) :
    ∃ p : Word, ∃ c, w = p ++ block 1 0 c := by
  induction w with
  | nil => exact False.elim (h rfl)
  | cons x w ih =>
    by_cases hz : w = zeros w.length
    · cases x with
      | false => exact False.elim (h (congrArg (List.cons false) hz))
      | true => exact ⟨[], w.length, congrArg (List.cons true) hz⟩
    obtain ⟨p,c,hp⟩ := ih hz
    exact ⟨x :: p,c,congrArg (List.cons x) hp⟩

theorem even_upper (w : Word) (hm : 2 ≤ w.length) (h : w ≠ zeros w.length) :
    Cycle (iter step (H (w.length+1)) (false :: w)) := by
  obtain ⟨p,c,rfl⟩ := split_one w h
  rw [horizon_eq hm]
  simp only [List.length_append, block_length] at hm ⊢
  obtain ⟨i,j,k,hk,hl,he⟩ := track p 0 0 c
  by_cases hb : k ≤ 1
  · have hn := near (m := p.length+(1+2*0+c)) (a := i) (b := j) (by omega) hm hb
    rw [← he, ← iter_add] at hn
    exact cycle_pad hn (by unfold oddBound; omega)
  · have hn := block_bound (m := p.length+(1+2*0+c)) (a := i+1) (b := j) (c := k)
      (by omega) (by omega) (by omega)
    rw [← he, ← iter_add] at hn
    exact cycle_pad hn (by unfold slow; omega)

/- Odd words lose one leading one per step and gain one at the far end. -/

theorem ones_last (k : Nat) : ones k [] ++ [true] = ones (k+1) [] := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (List.cons true) ih

theorem scan_ones (s : State) (k : Nat) : scan s (ones k []) = ones k [] := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [ones_succ, scan, ih]
    cases s <;> rfl

theorem high_ones (k : Nat) (v : Word) :
    scan high (ones k v) = ones k (scan high v) :=
  scan_high k 0 v

theorem odd_reduce (d k : Nat) (p : Word) :
    ∃ q : Word, q.length = p.length ∧
      iter step d (ones d (false :: (p ++ ones k []))) =
        false :: (q ++ ones (k+d) []) := by
  induction d generalizing k p with
  | zero => exact ⟨p, rfl, rfl⟩
  | succ d ih =>
    obtain ⟨r,s,hr,hs⟩ := scan_split mid p
    obtain ⟨q,hq,he⟩ := ih (k+1) r
    refine ⟨q,hq.trans hr,?_⟩
    rw [iter, ones_succ, step]
    have app (l : Word) : ones d l ++ [true] = ones d (l ++ [true]) := List.append_assoc ..
    rw [app, high_ones, List.cons_append, List.append_assoc, ones_last, scan]
    change iter step d (ones d (false :: scan mid (p ++ ones (k+1) []))) = _
    rw [hs, scan_ones, he, show k+1+d = k+d.succ by omega]

theorem split_zero (w : Word) (h : w ≠ ones w.length []) :
    ∃ d p, w = ones d (false :: p) := by
  induction w with
  | nil => exact False.elim (h rfl)
  | cons x w ih =>
    cases x with
    | false => exact ⟨0, w, rfl⟩
    | true =>
      obtain ⟨d,p,hp⟩ := ih (fun e => h (congrArg (List.cons true) e))
      exact ⟨d+1,p,congrArg (List.cons true) hp⟩

theorem odd_upper (d : Nat) (p : Word) (hm : 2 ≤ d+1+p.length) :
    Cycle (iter step (H (d+1+p.length+1)) (ones (d+1) (false :: p))) := by
  obtain ⟨q,hl,he⟩ := odd_reduce (d+1) 0 p
  rw [Nat.zero_add, show p ++ ones 0 [] = p by simp] at he
  obtain ⟨i,j,k,hk,ht,hw⟩ := track q d 0 0
  have hn := near (m := d+1+p.length) (a := i) (b := j) (by omega) hm (by omega : k ≤ 1)
  rw [← hw, ← iter_add] at hn
  change Cycle (iter step _ (false :: (q ++ ones (d+1) []))) at hn
  rw [← he, ← iter_add] at hn
  rw [horizon_eq hm]
  exact cycle_pad hn (by unfold oddBound; omega)

theorem word_upper (w : Word) (hn : 3 ≤ w.length)
    (hz : w ≠ zeros w.length) (ho : w ≠ ones w.length []) :
    Cycle (iter step (H w.length) w) := by
  obtain ⟨d,p,rfl⟩ := split_zero w ho
  cases d with
  | zero =>
    change 3 ≤ p.length+1 at hn
    exact even_upper p (by omega) (fun e => hz (congrArg (List.cons false) e))
  | succ d =>
    have hl : (ones (d+1) (false :: p)).length = d+1+p.length+1 := by
      simp [ones, Nat.add_assoc]
    rw [hl] at hn ⊢
    exact odd_upper d p (by omega)

theorem odd_delay (d i : Nat) (w : Word) (hi : i < d) :
    ¬ Cycle (iter step i (ones d w)) := by
  induction i generalizing d w with
  | zero =>
    cases d with
    | zero => omega
    | succ d =>
      rintro ⟨m,a,_,_,he⟩
      change true :: ones d w = false :: _ at he
      cases he
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [iter, ones_succ, step,
        show ones d w ++ [true] = ones d (w ++ [true]) from List.append_assoc .., high_ones]
      exact ih d _ (by omega)

theorem seed_odd {m : Nat} (hm : 2 ≤ m) : First (ones m [false]) (oddBound m) := by
  obtain ⟨q,hl,he⟩ := odd_reduce m 0 []
  have hq := List.eq_nil_of_length_eq_zero hl
  rw [hq, Nat.zero_add, List.nil_append] at he
  change iter step m (ones m [false]) = evenWord m 0 0 at he
  constructor
  · rw [oddBound, iter_add, he]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    exact near (by omega) hm (by decide)
  · intro i hi
    unfold oddBound at hi
    by_cases h : i < m
    · exact odd_delay m i _ h
    rw [show i = m by omega, he]
    rintro ⟨k,a,hk,ha,hw⟩
    have len := congrArg List.length hw
    rw [even_length, W_length ha] at len
    have hr := congrArg (fun w => run w.tail) hw
    simp only [W, evenWord, List.tail_cons, run_block] at hr
    unfold limit at ha
    omega

/- Back to the arithmetic map. -/

@[simp] theorem val_zeros (n : Nat) : val (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + 2 * val (zeros n) = 0
    omega

theorem val_ones (n : Nat) (v : Word) (hv : val v = 0) : val (ones n v) + 1 = 2^n := by
  induction n with
  | zero => simp [hv]
  | succ n ih =>
    rw [ones_succ, val, Nat.pow_succ]
    change 1 + 2 * val (ones n v) + 1 = _
    omega

theorem iter_bridge (t : Nat) (w : Word) :
    iter (F w.length) t (val w) = val (iter step t w) := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    rw [iter, arithmetic_step, iter]
    simpa using ih (step w)

@[simp] theorem iter_length (t : Nat) (w : Word) : (iter step t w).length = w.length := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih => rw [iter, ih, step_length]

def OnCycle (n x : Nat) : Prop :=
  ∃ a, a ≤ limit (n-1) ∧ x = val (W (n-1) a)

def Seed (n x : Nat) : Prop := 0 < x ∧ x < 2^n - 1

def Enters (n x t : Nat) : Prop :=
  OnCycle n (iter (F n) t x) ∧ ∀ i, i < t → ¬ OnCycle n (iter (F n) i x)

theorem cycle_iff (w : Word) (hn : 3 ≤ w.length) (t : Nat) :
    OnCycle w.length (iter (F w.length) t (val w)) ↔ Cycle (iter step t w) := by
  rw [iter_bridge]
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨w.length-1,a,by omega,ha,val_inj ?_ he⟩
    rw [iter_length, W_length ha]
    omega
  · rintro ⟨m,a,hm,ha,he⟩
    have hl := congrArg List.length he
    rw [iter_length, W_length ha] at hl
    unfold OnCycle
    rw [show w.length-1 = m by omega]
    exact ⟨a,ha,congrArg val he⟩

theorem transfer {w : Word} {n x t : Nat} (hn : 3 ≤ n) (hl : w.length = n)
    (hv : val w = x) (hf : First w t) : Enters n x t := by
  subst n x
  exact ⟨(cycle_iff _ hn _).2 hf.1, fun i hi h => hf.2 i hi ((cycle_iff _ hn i).1 h)⟩

theorem absorption {n x : Nat} (hn : 3 ≤ n) (hx : Seed n x) :
    OnCycle n (iter (F n) (H n) x) := by
  obtain ⟨w,hl,hv⟩ := represent n x (by have := hx.2; omega)
  subst n x
  apply (cycle_iff _ hn _).2
  apply word_upper w hn
  · intro he
    have h := congrArg val he
    rw [val_zeros] at h
    exact (Nat.ne_of_gt hx.1) h
  · intro he
    have h := congrArg val he
    have hv := val_ones w.length [] rfl
    have := hx.2
    omega

theorem sharp_two {m : Nat} (hm : 2 ≤ m) : Enters (m+1) 2 (slow m) := by
  apply transfer (by omega) _ _ (seed_two hm)
  · rw [even_length]
    omega
  · change 0 + 2 * (1 + 2 * val (zeros (m-1))) = 2
    rw [val_zeros]

theorem sharp_odd {m : Nat} (hm : 2 ≤ m) : Enters (m+1) (2^m-1) (oddBound m) := by
  apply transfer (by omega) _ _ (seed_odd hm)
  · simp [ones]
  · have := val_ones m [false] rfl
    omega

def witness (n : Nat) := if 2*(n/2) < n + (n-3).log2 - 3 then 2 else 2^(n-1)-1

theorem sharpness {n : Nat} (hn : 3 ≤ n) : Seed n (witness n) ∧ Enters n (witness n) (H n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hm : 2 ≤ m := by omega
  have hp := Nat.lt_two_pow_self (n := m)
  rw [horizon_eq hm]
  unfold witness
  rw [Nat.succ_sub_one, show m.succ-3 = m-2 by omega]
  split
  · constructor
    · unfold Seed
      rw [Nat.pow_succ]
      omega
    · rw [Nat.max_eq_right (by unfold oddBound slow; omega)]
      exact sharp_two hm
  · constructor
    · unfold Seed
      rw [Nat.pow_succ]
      omega
    · rw [Nat.max_eq_left (by unfold oddBound slow; omega)]
      exact sharp_odd hm

theorem exact_horizon {n : Nat} (hn : 3 ≤ n) (t : Nat) :
    (∀ x, Seed n x → OnCycle n (iter (F n) t x)) ↔ H n ≤ t := by
  constructor
  · intro ha
    obtain ⟨hs,_,hd⟩ := sharpness hn
    exact Nat.le_of_not_lt (fun h => hd t h (ha _ hs))
  · intro ht x hx
    obtain ⟨w,hl,hv⟩ := represent n x (by have := hx.2; omega)
    subst n x
    exact (cycle_iff _ hn t).2 (cycle_pad ((cycle_iff _ hn _).1 (absorption hn hx)) ht)

/-- The first strict win is at 11. The even widths catch up until 19. -/
theorem crossover {n : Nat} (hn : 3 ≤ n) :
    2*(n/2) < n + (n-3).log2 - 3 ↔ (11 ≤ n ∧ n%2 = 1) ∨ 19 ≤ n := by
  by_cases he : n = 3
  · subst n; decide
  have ha := Nat.le_log2 (n := n-3) (k := 3) (by omega)
  have hb := Nat.le_log2 (n := n-3) (k := 4) (by omega)
  change 3 ≤ (n-3).log2 ↔ 8 ≤ n-3 at ha
  change 4 ≤ (n-3).log2 ↔ 16 ≤ n-3 at hb
  omega

theorem small_width : H 3 = 2 := by decide

theorem examples :
    H 10 = 10 ∧ H 11 = 11 ∧ H 12 = 12 ∧ H 18 = 18 ∧ H 19 = 20 ∧
    H 34 = 35 ∧ H 35 = 37 ∧ H 66 = 68 ∧ H 67 = 70 ∧
    H 130 = 133 ∧ H 131 = 135 ∧ H 258 = 262 ∧ H 259 = 264 ∧ H 4099 = 4108 := by
  decide

theorem width_131 (t : Nat) :
    (∀ x, Seed 131 x → OnCycle 131 (iter (F 131) t x)) ↔ 135 ≤ t :=
  exact_horizon (by decide) t

theorem witness_131 : Enters 131 2 135 := (sharpness (n := 131) (by decide)).2

/- The run doubles at each fill, so its successive lengths are powers
of two. The final fill also works when no padding remains. -/

theorem advance_many (a b c : Nat) :
    iter step a (evenWord a b (c+a)) = evenWord 0 (b+a) c := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    change iter step a (step (evenWord (a+1) b (c+a+1))) = _
    rw [advance, ih, show b+1+a = b+a.succ by omega]

theorem doubling (d c : Nat) (hd : 0 < d) :
    iter step (d+1) (evenWord d 0 (c+d)) = evenWord (2*d) 0 c := by
  rw [iter_add, advance_many, Nat.zero_add, iter, iter]
  cases d with
  | zero => omega
  | succ d => exact fill d c

theorem checkpoint_word (j m : Nat) (hm : 2^j ≤ m) :
    iter step (2^j+j-1) (evenWord 1 0 (m-1)) = evenWord (2^j) 0 (m-2^j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp : 0 < 2^j := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at hm ⊢
    rw [show 2^j*2+j.succ-1 = 2^j+j-1+(2^j+1) by omega, iter_add, ih (by omega),
      show m-2^j = m-2^j*2+2^j by omega, doubling _ _ hp, Nat.mul_comm 2 (2^j)]

theorem checkpoint (j n : Nat) (hn : 2^j < n) :
    iter (F n) (2^j+j-1) 2 = 2^(2^j+1)-2 := by
  have hv : val (evenWord 1 0 (n-1-1)) = 2 := by
    change 0 + 2 * (1 + 2 * val (zeros (n-1-1))) = 2
    rw [val_zeros]
  have hb := iter_bridge (2^j+j-1) (evenWord 1 0 (n-1-1))
  have hp : 0 < 2^j := Nat.pow_pos (by decide)
  rw [even_length, show 1+2*0+(n-1-1)+1 = n by omega, hv,
    checkpoint_word _ _ (by omega)] at hb
  rw [hb, Nat.pow_succ]
  change 0 + 2 * val (ones (2^j) (zeros (n-1-2^j))) = _
  have := val_ones (2^j) _ (val_zeros (n-1-2^j))
  omega

theorem cycle_walk {m a : Nat} (ha : a ≤ limit m) :
    iter step a (W m a) = W m 0 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [iter, cycle_down ha, ih (by omega)]

theorem cycle_period {m : Nat} (hm : 2 ≤ m) :
    iter step (limit m + 1) (W m 0) = W m 0 := by
  rw [iter, cycle_wrap hm, cycle_walk (Nat.le_refl _)]

theorem cycle_distinct {m a d : Nat} (ha : a ≤ limit m) (hd : d ≤ limit m)
    (he : val (W m a) = val (W m d)) : a = d :=
  W_inj (val_inj ((W_length ha).trans (W_length hd).symm) he)

theorem constants (n : Nat) : F n 0 = 0 ∧ F n (2^n-1) = 2^n-1 := by
  have z : step (zeros n) = zeros n := by
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change false :: scan low (zeros n ++ [false]) = false :: zeros (n+1)
        have he : zeros n ++ [false] = zeros (n+1) := block_last 0 0 n
        rw [he, scan_low]
  have o : step (ones n []) = ones n [] := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [ones_succ, step, ones_last, scan_ones, ones_succ]
  have hz := arithmetic_step (zeros n)
  have ho := arithmetic_step (ones n [])
  have hv : val (ones n []) = 2^n-1 := by have := val_ones n [] rfl; omega
  rw [z, val_zeros, show (zeros n).length = n by simp [zeros]] at hz
  rw [o, hv, show (ones n []).length = n by simp [ones]] at ho
  exact ⟨hz,ho⟩

/-- Each indexed word maps to its predecessor, with wrap at index zero. -/
theorem cycle_action {m a : Nat} (hm : 2 ≤ m) (ha : a ≤ limit m) :
    F (m+1) (val (W m a)) = val (W m (if a = 0 then limit m else a-1)) := by
  have h := arithmetic_step (W m a)
  rw [W_length ha] at h
  rw [h]
  cases a with
  | zero => rw [cycle_wrap hm]; rfl
  | succ a => rw [cycle_down ha]; rfl

theorem word_equivalence {n x : Nat} (hx : x < 2^n) :
    ∃ w : Word, w.length = n ∧ val w = x ∧ F n x = val (step w) := by
  obtain ⟨w,rfl,rfl⟩ := represent n x hx
  exact ⟨w,rfl,rfl,arithmetic_step w⟩

end CarryWordTransducerHorizon
