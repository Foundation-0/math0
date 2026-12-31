import Init
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Check

abbrev Graph := Nat → Nat → Bool

def adj (n data : Nat) (x y : Nat) : Bool :=
  Nat.beq ((data >>> (x * n + y)) % 2) 1

def vertices : Nat → List Nat
  | 0 => []
  | n+1 => n :: vertices n

def keep (f : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs => if f x then x :: keep f xs else keep f xs

def short : List Nat → Bool
  | [] => true
  | _ :: [] => true
  | _ :: _ :: _ => false

def sweep (f : Nat → List Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => f x xs && sweep f xs

theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

def all (f : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => f x && all f xs

def skip (cut d : Nat) (xs : List Nat) : Bool :=
  (!(Nat.beq cut 0)) && decide (7 ≤ d) && all (fun y => decide (y < cut)) xs

def search (g : Graph) (near : Bool) (cut : Nat) : Nat → List Nat → List Nat → Bool
  | 0, _, common => near && short common
  | d+1, pool, common =>
    sweep (fun x xs => if skip cut (d+1) (x :: xs) then true else
      search g near cut d (keep (g x) xs) (if near then keep (g x) common else [])) pool

def Clique (g : Graph) (xs : List Nat) :=
  List.Pairwise (fun x y => x ≠ y ∧ g x y = true ∧ g y x = true) xs

def Sub (xs ys : List Nat) := ∀ x, x ∈ xs → x ∈ ys

-- The two tips are the endpoints of the deleted edge. It can have either colour.
def Tips (g : Graph) (near : Bool) (xs common : List Nat) :=
  near = true → ∃ a b : Nat, a ≠ b ∧ a ∈ common ∧ b ∈ common ∧
    ∀ x, x ∈ xs → g x a = true ∧ g x b = true

def Free (g : Graph) (near : Bool) (d n : Nat) :=
  ∀ xs, Clique g xs → xs.length = d → Sub xs (vertices n) →
    Tips g near xs (vertices n) → False

def Cut (g : Graph) (cut : Nat) :=
  ∀ xs, Clique g xs → 7 ≤ xs.length → (∀ x, x ∈ xs → x < cut) → False

theorem below {x n : Nat} (h : x < n) : x ∈ vertices n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero x h)
  | succ n ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl lt => exact .tail n (ih lt)
    | inr e => cases e; exact .head _

theorem noCut (g : Graph) : Cut g 0 := by
  intro xs _ h f
  cases xs with
  | nil => exact Nat.not_succ_le_zero _ h
  | cons x xs => exact Nat.not_lt_zero x (f x (.head _))

theorem makeCut {g : Graph} {n : Nat} (h : Free g false 7 n) : Cut g n := by
  intro xs
  induction xs with
  | nil => intro _ h'; exact False.elim (Nat.not_succ_le_zero _ h')
  | cons x xs ih =>
    intro c l a
    cases Nat.lt_or_eq_of_le l with
    | inr e => exact h _ c e.symm (fun i hi => below (a i hi)) (fun t => by cases t)
    | inl lt =>
      cases c with
      | cons _ tail => exact ih tail (Nat.le_of_lt_succ lt) (fun i hi => a i (.tail x hi))

theorem kept {x : Nat} {xs : List Nat} {f : Nat → Bool}
    (m : x ∈ xs) (ok : f x = true) : x ∈ keep f xs := by
  induction m with
  | head => rw [keep, ite_eq_left ok]; exact .head _
  | tail a _ ih =>
    rw [keep]
    cases e : f a with
    | true => exact .tail _ ih
    | false => exact ih

theorem every {f : Nat → Bool} {xs : List Nat} (h : all f xs = true)
    (x : Nat) (m : x ∈ xs) : f x = true := by
  induction m with
  | head => exact (both h).1
  | tail _ _ ih => exact ih (both h).2

theorem erase {g : Graph} {x : Nat} {xs : List Nat} (h : Clique g xs) (m : x ∈ xs) :
    ∃ ys, Clique g ys ∧ ys.length + 1 = xs.length ∧ Sub ys xs ∧
      ∀ z, z ∈ ys → x ≠ z ∧ g x z = true := by
  induction m with
  | head =>
    cases h with
    | cons edges tail =>
      exact ⟨_, tail, rfl, fun _ z => .tail _ z,
        fun i z => ⟨(edges i z).1, (edges i z).2.1⟩⟩
  | tail a m ih =>
    cases h with
    | cons edges tail =>
      obtain ⟨ys,cy,l,sub,f⟩ := ih tail
      refine ⟨a :: ys, .cons (fun i hi => edges i (sub i hi)) cy, congrArg Nat.succ l, ?_, ?_⟩
      · intro i hi
        cases hi with
        | head => exact .head _
        | tail _ hi => exact .tail _ (sub i hi)
      · intro i hi
        cases hi with
        | head => exact ⟨fun eq => (edges _ m).1 eq.symm, (edges _ m).2.2⟩
        | tail _ hi => exact f i hi

theorem two {a b : Nat} {xs : List Nat} (h : short xs = true)
    (ma : a ∈ xs) (mb : b ∈ xs) : a = b := by
  cases xs with
  | nil => cases ma
  | cons x xs =>
    cases xs with
    | cons => cases h
    | nil =>
      cases ma with
      | tail _ m => cases m
      | head =>
        cases mb with
        | tail _ m => cases m
        | head => rfl

theorem member (x : Nat) (xs : List Nat) : x ∈ xs ∨ ¬ x ∈ xs := by
  induction xs with
  | nil => exact .inr (fun h => by cases h)
  | cons y ys ih =>
    cases Nat.decEq x y with
    | isTrue h => cases h; exact .inl (.head _)
    | isFalse h =>
      cases ih with
      | inl a => exact .inl (.tail _ a)
      | inr a =>
        right
        intro m
        cases m with
        | head => exact h rfl
        | tail _ b => exact a b

theorem sound {g : Graph} {near : Bool} {cut : Nat} (limit : Cut g cut)
    (d : Nat) (pool common : List Nat) (ok : search g near cut d pool common = true)
    (xs : List Nat) (c : Clique g xs) (l : xs.length = d)
    (mem : Sub xs pool) (t : Tips g near xs common) : False := by
  induction d generalizing pool common xs with
  | zero =>
    obtain ⟨_,_,ne,ma,mb,_⟩ := t (both ok).1
    exact ne (two (both ok).2 ma mb)
  | succ d ih =>
    induction pool with
    | nil =>
      cases xs with
      | nil => cases l
      | cons x xs => have m := mem x (.head _); cases m
    | cons x pool rest =>
      rw [search, sweep] at ok
      cases member x xs with
      | inr h =>
        apply rest (both ok).2
        intro y my
        cases mem y my with
        | head => exact False.elim (h my)
        | tail _ m => exact m
      | inl m =>
        have z := (both ok).1
        cases e : skip cut (d+1) (x :: pool) with
        | true =>
          exact limit xs c (l.symm ▸ of_decide_eq_true (both (both e).1).2)
            (fun i mi => of_decide_eq_true (every (both e).2 i (mem i mi)))
        | false =>
          rw [ite_eq_right (by rw [e]; intro a; cases a)] at z
          obtain ⟨ys,cy,ly,sub,edges⟩ := erase c m
          apply ih _ _ z ys cy (Nat.succ.inj (ly.trans l))
          · intro y my
            have ed := edges y my
            apply kept _ ed.2
            cases mem y (sub y my) with
            | head => exact False.elim (ed.1 rfl)
            | tail _ m => exact m
          · intro hn
            obtain ⟨a,b,ne,ma,mb,es⟩ := t hn
            rw [ite_eq_left hn]
            exact ⟨a,b,ne,kept ma (es x m).1,kept mb (es x m).2,
              fun y my => es y (sub y my)⟩

def nonedge (n data : Nat) (x y : Nat) : Bool :=
  (!(Nat.beq x y)) && !(adj n data x y)

def reflected (n data : Nat) : Bool :=
  all (fun x => all (fun y => (adj n data x y == adj n data y x) &&
    (!(Nat.beq x y) || !(adj n data x y))) (vertices n)) (vertices n)

theorem symm {n data : Nat} (h : reflected n data = true) (x y : Nat) (a : x < n) (b : y < n) :
    adj n data x y = adj n data y x := by
  have v := (both (every (every h x (below a)) y (below b))).1
  cases hx : adj n data x y <;> cases hy : adj n data y x <;>
    rw [hx, hy] at v <;> first | rfl | cases v

theorem diag {n data : Nat} (h : reflected n data = true) (x : Nat) (a : x < n) :
    adj n data x x = false := by
  have v := (both (every (every h x (below a)) x (below a))).2
  have r : Nat.beq x x = true := by
    cases h0 : Nat.beq x x with
    | true => rfl
    | false => exact False.elim (Nat.ne_of_beq_eq_false h0 rfl)
  rw [r] at v
  cases e : adj n data x x with
  | false => rfl
  | true => rw [e] at v; cases v

def row (g : Graph) (near : Bool) (cut d n x : Nat) : Bool :=
  if skip cut (d+1) (x :: vertices x) then true else
    search g near cut d (keep (g x) (vertices x))
      (if near then keep (g x) (vertices n) else [])

def batch (g : Graph) (near : Bool) (cut d n : Nat) : Nat → Bool
  | 0 => true
  | x+1 => row g near cut d n x && batch g near cut d n x

theorem gather {g : Graph} {near : Bool} {cut d n u : Nat}
    (h : batch g near cut d n u = true) :
    search g near cut (d+1) (vertices u) (vertices n) = true := by
  induction u with
  | zero => rfl
  | succ x ih =>
    change (row g near cut d n x && batch g near cut d n x) = true at h
    change (row g near cut d n x && search g near cut (d+1) (vertices x) (vertices n)) = true
    rw [(both h).1, ih (both h).2]; rfl

theorem assemble {g : Graph} {near : Bool} {cut d n : Nat} (l : Cut g cut)
    (h : batch g near cut d n n = true) : Free g near (d+1) n :=
  sound l _ _ _ (gather h)

theorem join {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha; exact hb

theorem addRow {g : Graph} {near : Bool} {cut d n i : Nat}
    (h : row g near cut d n i = true) (t : batch g near cut d n i = true) :
    batch g near cut d n (i+1) = true := join h t

end Check

namespace Check

def complement (g : Graph) (x y : Nat) := (!(Nat.beq x y)) && !(g x y)

def Simple (n : Nat) (g : Graph) :=
  (∀ x y, x < n → y < n → g x y = g y x) ∧ (∀ x, x < n → g x x = false)

theorem inside {x n : Nat} (m : x ∈ vertices n) : x < n := by
  induction n with
  | zero => cases m
  | succ n ih =>
    change x ∈ n :: vertices n at m
    cases m with
    | head => exact Nat.lt_succ_self _
    | tail _ h => exact Nat.lt_succ_of_lt (ih h)

theorem simple {n data : Nat} (h : reflected n data = true) : Simple n (adj n data) :=
  ⟨symm h, diag h⟩

theorem weaken {n data d : Nat} (h : reflected n data = true)
    (f : Free (nonedge n data) false (d+1) n) : Free (nonedge n data) true d n := by
  intro xs cl l sub tips
  obtain ⟨a,_,_,ma,_,edges⟩ := tips rfl
  apply f (a :: xs) _ (congrArg Nat.succ l) _ (fun t => by cases t)
  · refine .cons ?_ cl
    intro z mz
    have e := (edges z mz).1
    have ne : a ≠ z := by
      intro eq
      cases eq
      have t := (both e).1
      cases v : Nat.beq a a with
      | true => rw [v] at t; cases t
      | false => exact Nat.ne_of_beq_eq_false v rfl
    have off : Nat.beq a z = false := by
      cases u : Nat.beq a z with
      | true => exact False.elim (ne (Nat.eq_of_beq_eq_true u))
      | false => rfl
    refine ⟨ne, ?_, e⟩
    unfold nonedge
    rw [off, symm h a z (inside ma) (inside (sub z mz))]
    exact (both e).2
  · intro y my
    cases my with
    | head => exact ma
    | tail _ m => exact sub y m

-- Near k is a clique on k-2 vertices joined to two distinct tips.
def Near (g : Graph) (k n : Nat) := Free g true (k-2) n
def Complete (g : Graph) (k n : Nat) := Free g false k n

def JJ (m k n : Nat) := ∃ g : Graph, Simple n g ∧ Near g m n ∧ Near (complement g) k n
def JK (m k n : Nat) := ∃ g : Graph, Simple n g ∧ Near g m n ∧ Complete (complement g) k n

end Check
#print axioms Check.weaken
