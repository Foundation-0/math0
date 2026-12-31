import Init
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

noncomputable section

def C : List (List Nat) :=
  [[6,10,30,36,44,71,92,107,108,110,117,139,150,162,167],
   [7,34,46,49,53,55,69,93,98,106,123,124,134,156],
   [9,17,18,43,66,70,80,82,85,102,113,120,126,171],
   [12,13,15,21,89,99,112,119,137,148,152,169,174],
   [14,19,23,37,50,88,103,104,114,138,144,146,163,166],
   [16,20,28,29,61,63,81,84,91,130,135,141,157,172],
   [22,39,51,65,72,74,87,90,121,127,131,132,151,159],
   [24,27,35,42,56,78,79,95,105,136,140,145,164,170],
   [25,40,52,59,60,62,83,100,111,116,125,129,155,161],
   [26,31,54,64,67,75,76,94,101,118,133,147,149,153],
   [2,8,32,41,48,68,96,109,154,158,168,176,179],
   [1,4,5,38,45,47,57,73,122,128,143,160,173],
   [3,11,33,58,77,86,97,115,142,165,175,177,178]]

def col (x : Nat) := C.findIdx (fun s => s.contains x)

def pick : List (List Nat) → Nat → List Nat
  | [], _ => []
  | s::_, 0 => s
  | _::ss, i+1 => pick ss i

def decode (i z : Nat) : Nat × Nat :=
  let s := pick C i
  let pairs := s.flatMap (fun a => s.map (fun b => (a,b)))
  (pairs.find? (fun p => p.1 + p.2 == z)).getD (0,0)

def upto (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => p (i+1) && upto p i

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem readCheck {p : Nat → Bool} {n x : Nat} (e : upto p n = true)
    (l : 1 ≤ x) (u : x ≤ n) : p x = true := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans l u))
  | succ n ih =>
    change (p (n+1) && upto p n) = true at e
    cases Nat.lt_or_eq_of_le u with
    | inl h => exact ih (both e).2 (Nat.le_of_lt_succ h)
    | inr h => exact h.symm ▸ (both e).1

def Recovers (f : Nat → Nat) (g : Nat → Nat → Nat × Nat) (n : Nat) :=
  ∀ a b, 1 ≤ a → a ≤ b → b ≤ n → f a = f b → g (f a) (a+b) = (a,b)

def SidonColor (f : Nat → Nat) (n : Nat) :=
  ∀ a b c d, 1 ≤ a → a ≤ b → b ≤ n → 1 ≤ c → c ≤ d → d ≤ n →
    f a = f b → f c = f d → f a = f c → a+b = c+d → a = c ∧ b = d

theorem sound {f g n} (r : Recovers f g n) : SidonColor f n := by
  intro a b c d ha hab hb hc hcd hd e1 e2 e3 es
  have eq : (a,b) = (c,d) := calc
    (a,b) = g (f a) (a+b) := (r a b ha hab hb e1).symm
    _ = g (f c) (c+d) := congr (congrArg g e3) es
    _ = (c,d) := r c d hc hcd hd e2
  exact Prod.mk.inj eq

def test (a b : Nat) := decide (col a = col b →
    decode (col a) (a+b) = (a,b))

theorem SR13_lower (n : Nat) (h : n < 180) :
    ∃ f : Nat → Nat, (∀ x, 1 ≤ x → x ≤ n → f x < 13) ∧ SidonColor f n := by
  have hc : upto (fun x => decide (col x < 13)) 179 = true := by decide +kernel
  have hr : upto (fun b => upto (fun a => test a b) b) 179 = true := by decide +kernel
  have m := Nat.le_of_lt_succ h
  refine ⟨col, ?_, sound (g := decode) ?_⟩
  · intro x l u
    exact of_decide_eq_true (readCheck hc l (Nat.le_trans u m))
  · intro a b l ab u same
    have ub := Nat.le_trans u m
    have row := readCheck (p := fun j => upto (fun i => test i j) j)
      hr (Nat.le_trans l ab) ub
    have e := readCheck (p := fun i => test i b) row l ab
    exact (of_decide_eq_true e) same
