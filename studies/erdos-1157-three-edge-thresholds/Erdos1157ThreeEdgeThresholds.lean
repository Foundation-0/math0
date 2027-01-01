import Init

namespace ThreeEdges

abbrev L := List Nat

def S : L → (Nat → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + S l f

theorem addS (l : L) (f g : Nat → Nat) :
    S l (fun x => f x + g x) = S l f + S l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [S] at *
    omega

theorem mulS (l : L) (c : Nat) (f : Nat → Nat) :
    S l (fun x => c * f x) = c * S l f := by
  induction l with
  | nil => exact (Nat.mul_zero c).symm
  | cons a l ih =>
    simp only [S, Nat.mul_add] at *
    rw [ih]

theorem constS (l : L) (c : Nat) :
    S l (fun _ => c) = l.length * c := by
  induction l with
  | nil => exact (Nat.zero_mul c).symm
  | cons a l ih =>
    simp only [S, List.length_cons,
      Nat.succ_mul] at *
    omega

theorem monoS (l : L) (f g : Nat → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) : S l f ≤ S l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    exact Nat.add_le_add (h a (by simp))
      (ih (fun y hy => h y (List.mem_cons_of_mem a hy)))

theorem swapS (l m : L) (f : Nat → Nat → Nat) :
    S l (fun x => S m (f x)) = S m (fun y => S l (fun x => f x y)) := by
  induction l with
  | nil =>
    change 0 = S m (fun _ => 0)
    rw [constS, Nat.mul_zero]
  | cons a l ih =>
    change S m (f a) + S l (fun x => S m (f x)) =
      S m (fun y => f a y + S l (fun x => f x y))
    rw [addS, ih]

theorem eraseS (l : L) (a : Nat) (ha : a ∈ l) (f : Nat → Nat) :
    S (l.erase a) f + f a = S l f := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    by_cases e : b = a
    · subst b
      rw [List.erase_cons_head]
      exact Nat.add_comm _ _
    · have h : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm e)
      have t := ih h
      simp only [List.erase_cons, beq_iff_eq, e, ite_false, S] at t ⊢
      omega

def hit (i x : Nat) := x / (2 ^ i) % 2
def deg (r : L) (x : Nat) := S r (fun i => hit i x)
def cost (d : Nat) := (d - 1) * (d - 2)
def fee (d : Nat) := (cost d + 2) / 4

def Good (r xs : L) (k u : Nat) : Prop :=
  ∀ i ∈ r, S xs (hit i) = k ∧
    ∀ j ∈ r.erase i, ∀ h ∈ (r.erase i).erase j,
      S xs (fun x => hit i x * (hit j x * hit h x)) ≤ u

theorem binary (i x : Nat) : hit i x = 0 ∨ hit i x = 1 := by
  unfold hit
  omega

theorem point (d : Nat) : 5 * d ≤ 12 + fee d * d := by
  by_cases h : d < 6
  · have e : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases e with e|e|e|e|e|e <;> subst d <;> decide
  · have t : 5 * 4 ≤ cost d :=
      Nat.mul_le_mul (by omega : 5 ≤ d - 1) (by omega : 4 ≤ d - 2)
    have w : 5 ≤ fee d := by unfold fee; omega
    exact Nat.le_trans (Nat.mul_le_mul_right d w) (Nat.le_add_left _ _)

theorem pairs (l : L) (x : Nat) :
    S l (fun j => hit j x * deg (l.erase j) x) =
      (deg l x - 1) * deg l x := by
  have e : ∀ j ∈ l, hit j x * deg (l.erase j) x =
      (deg l x - 1) * hit j x := by
    intro j hj
    have t : deg (l.erase j) x + hit j x = deg l x :=
      eraseS l j hj (fun i => hit i x)
    rcases binary j x with z|z
    · simp [z]
    · rw [z] at t ⊢
      rw [Nat.one_mul, Nat.mul_one]
      omega
  rw [← show S l (fun j => (deg l x - 1) * hit j x) =
        (deg l x - 1) * deg l x from mulS l _ (fun j => hit j x)]
  exact Nat.le_antisymm (monoS _ _ _ (fun j h => Nat.le_of_eq (e j h)))
    (monoS _ _ _ (fun j h => Nat.le_of_eq (e j h).symm))

theorem link (r xs : L) (i : Nat) (hi : i ∈ r) :
    S xs (fun x => cost (deg r x) * hit i x) =
    S (r.erase i) (fun j => S ((r.erase i).erase j) (fun h =>
      S xs (fun x => hit i x * (hit j x * hit h x)))) := by
  symm
  have flip (j : Nat) := swapS ((r.erase i).erase j) xs
    (fun h x => hit i x * (hit j x * hit h x))
  simp only [flip]
  rw [swapS (r.erase i) xs]
  have e : ∀ x, S (r.erase i) (fun j => S ((r.erase i).erase j)
      (fun h => hit i x * (hit j x * hit h x))) = cost (deg r x) * hit i x := by
    intro x
    simp only [mulS]
    change hit i x * S (r.erase i) (fun j => hit j x * deg ((r.erase i).erase j) x)
      = cost (deg r x) * hit i x
    rw [pairs]
    have t : deg (r.erase i) x + hit i x = deg r x :=
      eraseS r i hi (fun j => hit j x)
    rcases binary i x with z|z
    · simp [z]
    · rw [z] at t ⊢
      have a : deg (r.erase i) x = deg r x - 1 := by omega
      have b : deg (r.erase i) x - 1 = deg r x - 2 := by omega
      rw [Nat.one_mul, Nat.mul_one, b, a, Nat.mul_comm]
      rfl
  exact congrArg (S xs) (funext e)

def budget (b k u : Nat) := (cost b * u + 2 * k) / 4

theorem row {r xs : L} {k u : Nat} (g : Good r xs k u)
    (i : Nat) (hi : i ∈ r) :
    S xs (fun x => fee (deg r x) * hit i x) ≤ budget r.length k u := by
  have cap : S xs (fun x => cost (deg r x) * hit i x) ≤ cost r.length * u := by
    rw [link r xs i hi]
    have e : cost r.length * u =
        S (r.erase i) (fun _ => (r.length - 2) * u) := by
      rw [constS, List.length_erase_of_mem hi, ← Nat.mul_assoc]
      rfl
    rw [e]
    apply monoS
    intro j hj
    have a := monoS ((r.erase i).erase j)
      (fun h => S xs (fun x => hit i x * (hit j x * hit h x)))
      (fun _ => u) ((g i hi).2 j hj)
    rw [constS, List.length_erase_of_mem hj,
        List.length_erase_of_mem hi] at a
    exact a
  have p := monoS xs
    (fun x => 4 * (fee (deg r x) * hit i x))
    (fun x => cost (deg r x) * hit i x + 2 * hit i x)
    (by
      intro x _
      change 4 * (fee (deg r x) * hit i x) ≤ cost (deg r x) * hit i x + 2 * hit i x
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by unfold fee; omega))
  rw [mulS, addS, mulS xs 2 (hit i), (g i hi).1] at p
  unfold budget
  omega

theorem bound {r xs : L} {k u : Nat} (g : Good r xs k u) :
    5 * (r.length * k) ≤ xs.length * 12 + r.length * budget r.length k u := by
  have a := monoS xs (fun x => 5 * deg r x)
    (fun x => 12 + fee (deg r x) * deg r x) (fun x _ => point _)
  rw [mulS, addS, constS] at a
  have h : r.length * k ≤ S xs (deg r) := by
    unfold deg
    rw [swapS, ← constS r k]
    exact monoS _ _ _ (fun i hi => Nat.le_of_eq (g i hi).1.symm)
  have t := monoS r (fun i => S xs (fun x => fee (deg r x) * hit i x))
    (fun _ => budget r.length k u) (row g)
  rw [swapS, constS] at t
  simp only [mulS] at t
  exact Nat.le_trans (Nat.mul_le_mul_left 5 h)
    (Nat.le_trans a (Nat.add_le_add_left t _))

def Realises (v b k u : Nat) (xs : L) : Prop :=
  xs.length = v ∧ Good (List.range b) xs k u ∧
    ∀ i ∈ List.range b, ∀ j ∈ (List.range b).erase i,
      ∃ x ∈ xs, hit i x ≠ hit j x

def Opt (v b k u : Nat) : Prop :=
  (∃ xs, Realises v b k u xs) ∧ ∀ m xs, Realises v m k u xs → m ≤ b

theorem upper {v b k u : Nat}
    (e : v * 12 + (b + 1) * budget (b + 1) k u < 5 * ((b + 1) * k))
    (m : Nat) (xs : L) (p : Realises v m k u xs) : m ≤ b := by
  by_cases h : b + 1 ≤ m
  · have s := List.range_sublist.mpr h
    have a : Good (List.range (b + 1)) xs k u := by
      intro i hi
      have t := p.2.1 i (s.subset hi)
      exact ⟨t.1, fun j hj z hz =>
        t.2 j ((s.erase i).subset hj) z (((s.erase i).erase j).subset hz)⟩
    have t := bound a
    rw [List.length_range, p.1] at t
    exact False.elim ((Nat.not_le_of_gt e) t)
  · omega

theorem appendS (xs ys : L) (f : Nat → Nat) :
    S (xs ++ ys) f = S xs f + S ys f := by
  induction xs with
  | nil => simp [S]
  | cons a l ih => simp [S, ih, Nat.add_assoc]

theorem extend {v b k u w d h : Nat} {xs ys : L}
    (p : Realises v b k u xs) (len : ys.length = w)
    (q : Good (List.range b) ys d h) :
    Realises (v+w) b (k+d) (u+h) (xs ++ ys) := by
  refine ⟨by rw [List.length_append, p.1, len], ?_, ?_⟩
  · intro i hi
    have a := p.2.1 i hi
    have c := q i hi
    refine ⟨by rw [appendS, a.1, c.1], ?_⟩
    intro j hj z hz
    rw [appendS]
    exact Nat.add_le_add (a.2 j hj z hz) (c.2 j hj z hz)
  · intro i hi j hj
    obtain ⟨x, hx, he⟩ := p.2.2 i hi j hj
    exact ⟨x, List.mem_append.mpr (.inl hx), he⟩

theorem build {a b c : Nat} {xs ys : L}
    (p : Realises a b 10 1 xs) (len : ys.length = c)
    (q : Good (List.range b) ys 15 1)
    (t v : Nat) (hv : a + c*t ≤ v) :
    ∃ l, Realises v b (10+15*t) (t+1) l := by
  have base (n : Nat) : ∃ l, Realises (a+c*n) b (10+15*n) (n+1) l := by
    induction n with
    | zero => exact ⟨xs, by simpa using p⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨l ++ ys, by simpa only [Nat.mul_succ, Nat.add_assoc] using extend hl len q⟩
  have pad (n : Nat) : ∃ l, Realises (a+c*t+n) b (10+15*t) (t+1) l := by
    induction n with
    | zero => exact base t
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      have z : Good (List.range b) [0] 0 0 := by
        intro i _
        constructor
        · simp [S, hit]
        · intro j _ w _
          simp [S, hit]
      have step := extend hl (show ([0] : L).length = 1 from rfl) z
      exact ⟨l ++ [0], step⟩
  have g := pad (v - (a+c*t))
  rwa [Nat.add_sub_of_le hv] at g

def A : L := [7,11,19,35,13,21,37,25,41,49,14,22,38,26,42,50,28,44,52,56]
def B : L := [21,37,69,25,41,73,49,81,97,22,38,70,26,42,74,50,82,98,44,76,84,56,15]
def C : L := [23,46,92,113,139,184,197,226,13,26,52,67,104,134,161,208,
  25,35,50,70,100,140,145,200]
def T : L := [7,11,19,35,67,13,21,37,69,25,41,73,49,81,97,14,22,38,70,
  26,42,74,50,82,98,28,44,76,52,84,100,56,88,104,112]
def U : L := [85,170,51,204,15,240,67,131,37,133,25,41,73,137,145,97,161,
  193,22,38,70,134,26,74,82,146,98,194,28,44,52,148,100,164,56,88,152,104]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem six (t v : Nat) (lo : 20+35*t ≤ v) (hi : v ≤ 22+35*t) :
    Opt v 6 (10+15*t) (t+1) := by
  have p : Realises 20 6 10 1 A := by unfold Realises Good; decide +kernel
  have q : Good (List.range 6) T 15 1 := by unfold Good; decide +kernel
  refine ⟨build p (show T.length = 35 from rfl) q t v lo, upper ?_⟩
  unfold budget cost
  omega

theorem seven (t v : Nat) (lo : 23+35*t ≤ v) (hi : v ≤ 23+38*t) :
    Opt v 7 (10+15*t) (t+1) := by
  have p : Realises 23 7 10 1 B := by unfold Realises Good; decide +kernel
  have q : Good (List.range 7) T 15 1 := by unfold Good; decide +kernel
  refine ⟨build p (show T.length = 35 from rfl) q t v lo, upper ?_⟩
  unfold budget cost
  omega

theorem eightLower (t v : Nat) (lo : 24+38*t ≤ v) :
    ∃ l, Realises v 8 (10+15*t) (t+1) l := by
  have p : Realises 24 8 10 1 C := by unfold Realises Good; decide +kernel
  have q : Good (List.range 8) U 15 1 := by unfold Good; decide +kernel
  exact build p (show U.length = 38 from rfl) q t v lo

theorem eight (t v : Nat) (lo : 24+38*t ≤ v) (hi : 24*v < 558+963*t+9*(t%2)) :
    Opt v 8 (10+15*t) (t+1) := by
  refine ⟨eightLower t v lo, upper ?_⟩
  unfold budget cost
  have par : t = 2*(t/2) ∨ t = 2*(t/2)+1 := by omega
  generalize t/2 = z at par
  rcases par with h|h <;> subst t <;> omega

theorem jump : ∃ l, Realises 24 9 10 1 l := by
  refine ⟨[78,432,149,360,291,216,113,390,170,325,284,195,
           393,54,338,45,228,27,7,73,56,146,448,292], ?_⟩
  unfold Realises Good
  decide +kernel

end ThreeEdges

namespace FourEdges

open ThreeEdges

def cost4 (d : Nat) := (d - 1) * (d - 2) * (d - 3)
def fee4 (d : Nat) := (cost4 d + 12) / 18
def budget4 (b k u : Nat) := (cost4 b * u + 12 * k) / 18

def Good4 (r xs : L) (k u : Nat) : Prop :=
  ∀ i ∈ r, S xs (hit i) = k ∧
    ∀ j ∈ r.erase i, ∀ h ∈ (r.erase i).erase j, ∀ m ∈ ((r.erase i).erase j).erase h,
      S xs (fun x => hit i x * (hit j x * (hit h x * hit m x))) ≤ u

theorem point4 (d : Nat) : 6 * d ≤ 20 + fee4 d * d := by
  by_cases h : d < 7
  · have e : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases e with e|e|e|e|e|e|e <;> subst d <;> decide
  · have t1 : 6 * 5 ≤ (d - 1) * (d - 2) :=
      Nat.mul_le_mul (by omega : 6 ≤ d - 1) (by omega : 5 ≤ d - 2)
    have t : 6 * 5 * 4 ≤ cost4 d :=
      Nat.mul_le_mul t1 (by omega : 4 ≤ d - 3)
    have w : 6 ≤ fee4 d := by unfold fee4; omega
    exact Nat.le_trans (Nat.mul_le_mul_right d w) (Nat.le_add_left _ _)

theorem triples (l : L) (x : Nat) :
    S l (fun j => hit j x * ((deg (l.erase j) x - 1) * deg (l.erase j) x)) =
      ((deg l x - 2) * (deg l x - 1)) * deg l x := by
  have e : ∀ j ∈ l, hit j x * ((deg (l.erase j) x - 1) * deg (l.erase j) x) =
      ((deg l x - 2) * (deg l x - 1)) * hit j x := by
    intro j hj
    have t : deg (l.erase j) x + hit j x = deg l x :=
      eraseS l j hj (fun i => hit i x)
    rcases binary j x with z|z
    · simp [z]
    · rw [z] at t ⊢
      have a : deg (l.erase j) x = deg l x - 1 := by omega
      have b : deg (l.erase j) x - 1 = deg l x - 2 := by omega
      rw [b, a, Nat.one_mul, Nat.mul_one]
  rw [← show S l (fun j => ((deg l x - 2) * (deg l x - 1)) * hit j x) =
        ((deg l x - 2) * (deg l x - 1)) * deg l x from mulS l _ (fun j => hit j x)]
  exact Nat.le_antisymm (monoS _ _ _ (fun j h => Nat.le_of_eq (e j h)))
    (monoS _ _ _ (fun j h => Nat.le_of_eq (e j h).symm))

theorem link4 (r xs : L) (i : Nat) (hi : i ∈ r) :
    S xs (fun x => cost4 (deg r x) * hit i x) =
    S (r.erase i) (fun j => S ((r.erase i).erase j) (fun h => S (((r.erase i).erase j).erase h) (fun m =>
      S xs (fun x => hit i x * (hit j x * (hit h x * hit m x)))))) := by
  symm
  have flip3 (j h : Nat) := swapS (((r.erase i).erase j).erase h) xs
    (fun m x => hit i x * (hit j x * (hit h x * hit m x)))
  simp only [flip3]
  have flip2 (j : Nat) := swapS ((r.erase i).erase j) xs
    (fun h x => S (((r.erase i).erase j).erase h)
      (fun m => hit i x * (hit j x * (hit h x * hit m x))))
  simp only [flip2]
  rw [swapS (r.erase i) xs]
  have e : ∀ x, S (r.erase i) (fun j => S ((r.erase i).erase j) (fun h =>
      S (((r.erase i).erase j).erase h) (fun m => hit i x * (hit j x * (hit h x * hit m x))))) =
      cost4 (deg r x) * hit i x := by
    intro x
    simp only [mulS]
    change hit i x * S (r.erase i) (fun j => hit j x *
      S ((r.erase i).erase j) (fun h => hit h x * deg (((r.erase i).erase j).erase h) x)) =
      cost4 (deg r x) * hit i x
    have step1 : ∀ j, S ((r.erase i).erase j) (fun h => hit h x * deg (((r.erase i).erase j).erase h) x) =
        (deg ((r.erase i).erase j) x - 1) * deg ((r.erase i).erase j) x :=
      fun j => pairs ((r.erase i).erase j) x
    simp only [step1]
    rw [triples]
    have t : deg (r.erase i) x + hit i x = deg r x :=
      eraseS r i hi (fun j => hit j x)
    rcases binary i x with z|z
    · simp [z]
    · rw [z] at t ⊢
      have a : deg (r.erase i) x = deg r x - 1 := by omega
      have b : deg (r.erase i) x - 1 = deg r x - 2 := by omega
      have c : deg (r.erase i) x - 2 = deg r x - 3 := by omega
      rw [c, b, a, Nat.one_mul, Nat.mul_one]
      unfold cost4
      rw [Nat.mul_comm (deg r x - 3) (deg r x - 2), Nat.mul_comm _ (deg r x - 1), ← Nat.mul_assoc]
  exact congrArg (S xs) (funext e)

theorem row4 {r xs : L} {k u : Nat} (g : Good4 r xs k u)
    (i : Nat) (hi : i ∈ r) :
    S xs (fun x => fee4 (deg r x) * hit i x) ≤ budget4 r.length k u := by
  have cap : S xs (fun x => cost4 (deg r x) * hit i x) ≤ cost4 r.length * u := by
    rw [link4 r xs i hi]
    have e : cost4 r.length * u =
        S (r.erase i) (fun _ => (r.length - 2) * ((r.length - 3) * u)) := by
      rw [constS, List.length_erase_of_mem hi]
      unfold cost4
      rw [Nat.mul_assoc, Nat.mul_assoc]
    rw [e]
    apply monoS
    intro j hj
    have e2 : (r.length - 2) * ((r.length - 3) * u) =
        S ((r.erase i).erase j) (fun _ => (r.length - 3) * u) := by
      rw [constS, List.length_erase_of_mem hj, List.length_erase_of_mem hi, Nat.sub_sub]
    rw [e2]
    apply monoS
    intro h hh
    have a := monoS (((r.erase i).erase j).erase h)
      (fun m => S xs (fun x => hit i x * (hit j x * (hit h x * hit m x))))
      (fun _ => u) ((g i hi).2 j hj h hh)
    rw [constS, List.length_erase_of_mem hh, List.length_erase_of_mem hj,
        List.length_erase_of_mem hi, Nat.sub_sub, Nat.sub_sub] at a
    exact a
  have p := monoS xs
    (fun x => 18 * (fee4 (deg r x) * hit i x))
    (fun x => cost4 (deg r x) * hit i x + 12 * hit i x)
    (by
      intro x _
      change 18 * (fee4 (deg r x) * hit i x) ≤ cost4 (deg r x) * hit i x + 12 * hit i x
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by unfold fee4; omega))
  rw [mulS, addS, mulS xs 12 (hit i), (g i hi).1] at p
  unfold budget4
  omega

theorem bound4 {r xs : L} {k u : Nat} (g : Good4 r xs k u) :
    6 * (r.length * k) ≤ xs.length * 20 + r.length * budget4 r.length k u := by
  have a := monoS xs (fun x => 6 * deg r x)
    (fun x => 20 + fee4 (deg r x) * deg r x) (fun x _ => point4 _)
  rw [mulS, addS, constS] at a
  have h : r.length * k ≤ S xs (deg r) := by
    unfold deg
    rw [swapS, ← constS r k]
    exact monoS _ _ _ (fun i hi => Nat.le_of_eq (g i hi).1.symm)
  have t := monoS r (fun i => S xs (fun x => fee4 (deg r x) * hit i x))
    (fun _ => budget4 r.length k u) (row4 g)
  rw [swapS, constS] at t
  simp only [mulS] at t
  exact Nat.le_trans (Nat.mul_le_mul_left 6 h)
    (Nat.le_trans a (Nat.add_le_add_left t _))

def Realises4 (v b k u : Nat) (xs : L) : Prop :=
  xs.length = v ∧ Good4 (List.range b) xs k u ∧
    ∀ i ∈ List.range b, ∀ j ∈ (List.range b).erase i,
      ∃ x ∈ xs, hit i x ≠ hit j x

def Opt4 (v b k u : Nat) : Prop :=
  (∃ xs, Realises4 v b k u xs) ∧ ∀ m xs, Realises4 v m k u xs → m ≤ b

theorem upper4 {v b k u : Nat}
    (e : v * 20 + (b + 1) * budget4 (b + 1) k u < 6 * ((b + 1) * k))
    (m : Nat) (xs : L) (p : Realises4 v m k u xs) : m ≤ b := by
  by_cases h : b + 1 ≤ m
  · have s := List.range_sublist.mpr h
    have a : Good4 (List.range (b + 1)) xs k u := by
      intro i hi
      have t := p.2.1 i (s.subset hi)
      exact ⟨t.1, fun j hj z hz w hw =>
        t.2 j ((s.erase i).subset hj) z (((s.erase i).erase j).subset hz)
          w ((((s.erase i).erase j).erase z).subset hw)⟩
    have t := bound4 a
    rw [List.length_range, p.1] at t
    exact False.elim ((Nat.not_le_of_gt e) t)
  · omega

theorem extend4 {v b k u w d h : Nat} {xs ys : L}
    (p : Realises4 v b k u xs) (len : ys.length = w)
    (q : Good4 (List.range b) ys d h) :
    Realises4 (v+w) b (k+d) (u+h) (xs ++ ys) := by
  refine ⟨by rw [List.length_append, p.1, len], ?_, ?_⟩
  · intro i hi
    have a := p.2.1 i hi
    have c := q i hi
    refine ⟨by rw [appendS, a.1, c.1], ?_⟩
    intro j hj z hz m hm
    rw [appendS]
    exact Nat.add_le_add (a.2 j hj z hz m hm) (c.2 j hj z hz m hm)
  · intro i hi j hj
    obtain ⟨x, hx, he⟩ := p.2.2 i hi j hj
    exact ⟨x, List.mem_append.mpr (.inl hx), he⟩

theorem build4 {a b c : Nat} {xs ys : L}
    (p : Realises4 a b 6 1 xs) (len : ys.length = c)
    (q : Good4 (List.range b) ys 20 1)
    (t v : Nat) (hv : a + c*t ≤ v) :
    ∃ l, Realises4 v b (6+20*t) (t+1) l := by
  have base (n : Nat) : ∃ l, Realises4 (a+c*n) b (6+20*n) (n+1) l := by
    induction n with
    | zero => exact ⟨xs, by simpa using p⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨l ++ ys, by simpa only [Nat.mul_succ, Nat.add_assoc] using extend4 hl len q⟩
  have pad (n : Nat) : ∃ l, Realises4 (a+c*t+n) b (6+20*t) (t+1) l := by
    induction n with
    | zero => exact base t
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      have z : Good4 (List.range b) [0] 0 0 := by
        intro i _
        constructor
        · simp [S, hit]
        · intro j _ w _ m _
          simp [S, hit]
      have step := extend4 hl (show ([0] : L).length = 1 from rfl) z
      exact ⟨l ++ [0], step⟩
  have g := pad (v - (a+c*t))
  rwa [Nat.add_sub_of_le hv] at g

private theorem mem_erase_ne : ∀ {l : L}, l.Nodup → ∀ {a b : Nat}, b ∈ l.erase a → b ≠ a
  | [], _, _, _, h => by simp at h
  | c :: l, hn, a, b, h => by
    rw [List.nodup_cons] at hn
    by_cases e : c = a
    · subst c; rw [List.erase_cons_head] at h; intro heq; subst heq; exact hn.1 h
    · simp only [List.erase_cons, beq_iff_eq, e, ite_false, List.mem_cons] at h
      rcases h with rfl | h
      · exact e
      · exact mem_erase_ne hn.2 h

private theorem quad_symm (xs : L) (a b c d : Nat) :
    S xs (fun x => hit a x * (hit b x * (hit c x * hit d x))) =
    S xs (fun x => hit b x * (hit a x * (hit c x * hit d x))) := by
  congr 1; funext x; rw [Nat.mul_left_comm]

private theorem quad_swap34 (xs : L) (a b c d : Nat) :
    S xs (fun x => hit a x * (hit b x * (hit c x * hit d x))) =
    S xs (fun x => hit a x * (hit b x * (hit d x * hit c x))) := by
  congr 1; funext x; rw [Nat.mul_comm (hit c x)]

private theorem quad_swap23 (xs : L) (a b c d : Nat) :
    S xs (fun x => hit a x * (hit b x * (hit c x * hit d x))) =
    S xs (fun x => hit a x * (hit c x * (hit b x * hit d x))) := by
  congr 1; funext x; rw [Nat.mul_left_comm (hit b x)]

theorem good4_of_ordered {b k u : Nat} {xs : L}
    (h1 : ∀ i ∈ List.range b, S xs (hit i) = k)
    (h4 : ∀ i ∈ List.range b, ∀ j ∈ List.range b, i < j →
          ∀ h ∈ List.range b, j < h → ∀ m ∈ List.range b, h < m →
          S xs (fun x => hit i x * (hit j x * (hit h x * hit m x))) ≤ u) :
    Good4 (List.range b) xs k u := by
  have aux2 : ∀ a b' c d, a ∈ List.range b → b' ∈ List.range b → c ∈ List.range b → d ∈ List.range b →
      a ≠ b' → a ≠ c → a ≠ d → b' ≠ c → b' ≠ d → c ≠ d →
      S xs (fun x => hit a x * (hit b' x * (hit c x * hit d x))) ≤ u := by
    intro a b' c d ha hb hc hd hab hac had hbc hbd hcd
    have step_cd : ∀ p q r s, p ∈ List.range b → q ∈ List.range b → r ∈ List.range b → s ∈ List.range b →
        p < q → q < r → r ≠ s → p ≠ s → q ≠ s →
        S xs (fun x => hit p x * (hit q x * (hit r x * hit s x))) ≤ u := by
      intro p q r s hp hq hr hs hpq hqr hrs hps hqs
      by_cases h1 : r < s
      · exact h4 p hp q hq hpq r hr hqr s hs h1
      · by_cases h2 : q < s
        · rw [quad_swap34]; exact h4 p hp q hq hpq s hs h2 r hr (by omega)
        · by_cases h3 : p < s
          · rw [quad_swap34, quad_swap23]; exact h4 p hp s hs h3 q hq (by omega) r hr hqr
          · rw [quad_swap34, quad_swap23, quad_symm]; exact h4 s hs p hp (by omega) q hq hpq r hr hqr
    have step_c : ∀ p q r s, p ∈ List.range b → q ∈ List.range b → r ∈ List.range b → s ∈ List.range b →
        p < q → p ≠ r → q ≠ r → p ≠ s → q ≠ s → r ≠ s →
        S xs (fun x => hit p x * (hit q x * (hit r x * hit s x))) ≤ u := by
      intro p q r s hp hq hr hs hpq hpr hqr hps hqs hrs
      by_cases h1 : q < r
      · exact step_cd p q r s hp hq hr hs hpq h1 hrs hps hqs
      · by_cases h2 : p < r
        · rw [quad_swap23]; exact step_cd p r q s hp hr hq hs h2 (by omega) hqs hps hrs
        · rw [quad_swap23, quad_symm]; exact step_cd r p q s hr hp hq hs (by omega) hpq hqs hrs hps
    by_cases h1 : a < b'
    · exact step_c a b' c d ha hb hc hd h1 hac hbc had hbd hcd
    · rw [quad_symm]; exact step_c b' a c d hb ha hc hd (by omega) hbc hac hbd had hcd
  intro i hi
  refine ⟨h1 i hi, ?_⟩
  have hn0 : (List.range b).Nodup := List.nodup_range
  intro j hj h hh m hm
  have hn1 : ((List.range b).erase i).Nodup := hn0.erase i
  have hn2 : (((List.range b).erase i).erase j).Nodup := hn1.erase j
  have hij : j ≠ i := mem_erase_ne hn0 hj
  have hhj : h ≠ j := mem_erase_ne hn1 hh
  have hh1 : h ∈ (List.range b).erase i := List.mem_of_mem_erase hh
  have hhi : h ≠ i := mem_erase_ne hn0 hh1
  have hmh : m ≠ h := mem_erase_ne hn2 hm
  have hm2 : m ∈ ((List.range b).erase i).erase j := List.mem_of_mem_erase hm
  have hmj : m ≠ j := mem_erase_ne hn1 hm2
  have hm1 : m ∈ (List.range b).erase i := List.mem_of_mem_erase hm2
  have hmi : m ≠ i := mem_erase_ne hn0 hm1
  exact aux2 i j h m hi (List.mem_of_mem_erase hj) (List.mem_of_mem_erase hh1)
    (List.mem_of_mem_erase hm1) (Ne.symm hij) (Ne.symm hhi) (Ne.symm hmi)
    (Ne.symm hhj) (Ne.symm hmj) (Ne.symm hmh)

def X6 : L := [54, 46, 30, 53, 45, 29, 51, 43, 27]
def X7 : L := [31, 103, 43, 75, 51, 45, 86, 92, 116, 120]
def T4 : L := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60,
  71, 75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem six4 (t : Nat) :
    Opt4 (9 + 35 * t) 6 (6 + 20 * t) (t + 1) := by
  have p : Realises4 9 6 6 1 X6 := by
    refine ⟨rfl, good4_of_ordered (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  have q : Good4 (List.range 6) T4 20 1 :=
    good4_of_ordered (by decide +kernel) (by decide +kernel)
  refine ⟨build4 p (show T4.length = 35 from rfl) q t (9 + 35 * t) (Nat.le_refl _), upper4 ?_⟩
  unfold budget4 cost4
  omega

theorem seven4Lower (t v : Nat) (lo : 10 + 35 * t ≤ v) :
    ∃ l, Realises4 v 7 (6 + 20 * t) (t + 1) l := by
  have p : Realises4 10 7 6 1 X7 := by
    refine ⟨rfl, good4_of_ordered (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  have q : Good4 (List.range 7) T4 20 1 :=
    good4_of_ordered (by decide +kernel) (by decide +kernel)
  exact build4 p (show T4.length = 35 from rfl) q t v lo

theorem seven4 (t v : Nat) (lo : 10 + 35 * t ≤ v) (hi : v ≤ 8 + 38 * t) :
    Opt4 v 7 (6 + 20 * t) (t + 1) := by
  refine ⟨seven4Lower t v lo, upper4 ?_⟩
  unfold budget4 cost4
  omega

end FourEdges
