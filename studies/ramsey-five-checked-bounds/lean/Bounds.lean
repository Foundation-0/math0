import Init
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Check

abbrev Graph := Nat → Nat → Bool

-- Bit x*n+y represents the ordered pair (x,y).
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

-- The pool is ordered. Common neighbours can occur on either side of the root.
def search (g : Graph) (near : Bool) : Nat → List Nat → List Nat → Bool
  | 0, _, common => near && short common
  | d+1, pool, common =>
    sweep (fun x xs =>
      search g near d (keep (g x) xs) (if near then keep (g x) common else [])) pool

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

theorem below {x n : Nat} (h : x < n) : x ∈ vertices n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero x h)
  | succ n ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl lt => exact .tail n (ih lt)
    | inr e => cases e; exact .head _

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

-- Split a putative clique according to whether it contains the first candidate.
theorem sound {g : Graph} {near : Bool}
    (d : Nat) (pool common : List Nat) (ok : search g near d pool common = true)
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

def row (g : Graph) (near : Bool) (d n x : Nat) : Bool :=
    search g near d (keep (g x) (vertices x))
      (if near then keep (g x) (vertices n) else [])

def batch (g : Graph) (near : Bool) (d n : Nat) : Nat → Bool
  | 0 => true
  | x+1 => row g near d n x && batch g near d n x

theorem gather {g : Graph} {near : Bool} {d n u : Nat}
    (h : batch g near d n u = true) :
    search g near (d+1) (vertices u) (vertices n) = true := by
  induction u with
  | zero => rfl
  | succ x ih =>
    change (row g near d n x && batch g near d n x) = true at h
    change (row g near d n x && search g near (d+1) (vertices x) (vertices n)) = true
    rw [(both h).1, ih (both h).2]; rfl

theorem assemble {g : Graph} {near : Bool} {d n : Nat}
    (h : batch g near d n n = true) : Free g near (d+1) n :=
  sound _ _ _ (gather h)

theorem join {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha; exact hb

theorem addRow {g : Graph} {near : Bool} {d n i : Nat}
    (h : row g near d n i = true) (t : batch g near d n i = true) :
    batch g near d n (i+1) = true := join h t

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

end Check

open Check
namespace Three
def one (x y z : Bool) := (x && !y && !z) || (!x && y && !z) || (!x && !y && z)

def partition (n r s t : Nat) :=
  all (fun i => all (fun j => Nat.beq i j || one (adj n r i j) (adj n s i j) (adj n t i j))
    (vertices n)) (vertices n)

def Paint (n : Nat) (a b c : Graph) :=
  Simple n a ∧ Simple n b ∧ Simple n c ∧
  ∀ i j, i < n → j < n → i ≠ j → one (a i j) (b i j) (c i j) = true

theorem painted {n r s t : Nat} (h : partition n r s t = true)
    (a : reflected n r = true) (b : reflected n s = true) (c : reflected n t = true) :
    Paint n (adj n r) (adj n s) (adj n t) := by
  refine ⟨simple a, simple b, simple c, ?_⟩
  intro i j hi hj ne
  have z := every (every h i (below hi)) j (below hj)
  cases e : Nat.beq i j with
  | true => exact False.elim (ne (Nat.eq_of_beq_eq_true e))
  | false => rw [e] at z; exact z

def squares (n : Nat) (g : Graph) :=
  all (fun i => all (fun j => Nat.beq i j ||
    short (keep (g j) (keep (g i) (vertices n)))) (vertices n)) (vertices n)

def Square (n : Nat) (g : Graph) :=
  ∀ i j a b, i < n → j < n → a < n → b < n → i ≠ j → a ≠ b →
    g i a = true → g j a = true → g i b = true → g j b = true → False

theorem dropEq {x y : Nat} {b : Bool} (ne : x ≠ y) (h : (Nat.beq x y || b) = true) :
    b = true := by
  cases e : Nat.beq x y with
  | true => exact False.elim (ne (Nat.eq_of_beq_eq_true e))
  | false => rw [e] at h; exact h

theorem squareOK {n : Nat} {g : Graph} (h : squares n g = true) : Square n g := by
  intro i j a b hi hj ha hb ne nab ia ja ib jb
  have l := dropEq ne (every (every h i (below hi)) j (below hj))
  exact nab (two l (kept (kept (below ha) ia) ja) (kept (kept (below hb) ib) jb))

end Three

open Check Three
set_option Elab.async false

-- The parameter is the claimed lower bound. The host has one fewer vertex.
def KJLower (m k bound : Nat) := ∃ g : Graph, Simple (bound-1) g ∧
  Complete g m (bound-1) ∧ Near (complement g) k (bound-1)

def ThreeLower (p q r : Nat → Graph → Prop) (bound : Nat) :=
  ∃ a b c : Graph, Paint (bound-1) a b c ∧
    p (bound-1) a ∧ q (bound-1) b ∧ r (bound-1) c

def K (k n : Nat) (g : Graph) := Complete g k n
def J (k n : Nat) (g : Graph) := Near g k n

namespace six
def maska : Nat := 5595675434533694749210331202024654592458527758186620108440547368804949375162645645333909699723741825195113705175209400922093638627782683958604906052601579876214033729032182992477884946927087121717670808551549665190552135621502185950351594754784582579054844189490763291726243491469072070297489005397708500055670579062167395090664309910728069308911421137062389127465286605502251592952702161036156117473659969177352297748772388693670706875092964152046925910349110818909184834492681015320730138959549313872062708973460494012314017187355036329187564599057881865387587698801058781795916670418776947878066258064974608013960403952122504688524251845657151917397804244186047808958092644087861458189427530147555008117102218056683221018138115111873089016093190218742038370589993494626551604423157914589488503151484056399968883806653158244928354300260923038413120569551598749186394634571872293101310776703745658438732636368157304715183190756940444916056984497261689683802541689916763813854373504651766548675697916086985644160
def a := adj 58 maska
def b := nonedge 58 maska
theorem valid : reflected 58 maska = true := by decide +kernel
private theorem left0 : row a false 5 58 0 = true := by decide +kernel
private theorem left1 : row a false 5 58 1 = true := by decide +kernel
private theorem left2 : row a false 5 58 2 = true := by decide +kernel
private theorem left3 : row a false 5 58 3 = true := by decide +kernel
private theorem left4 : row a false 5 58 4 = true := by decide +kernel
private theorem left5 : row a false 5 58 5 = true := by decide +kernel
private theorem left6 : row a false 5 58 6 = true := by decide +kernel
private theorem left7 : row a false 5 58 7 = true := by decide +kernel
private theorem left8 : row a false 5 58 8 = true := by decide +kernel
private theorem left9 : row a false 5 58 9 = true := by decide +kernel
private theorem left10 : row a false 5 58 10 = true := by decide +kernel
private theorem left11 : row a false 5 58 11 = true := by decide +kernel
private theorem left12 : row a false 5 58 12 = true := by decide +kernel
private theorem left13 : row a false 5 58 13 = true := by decide +kernel
private theorem left14 : row a false 5 58 14 = true := by decide +kernel
private theorem left15 : row a false 5 58 15 = true := by decide +kernel
private theorem left16 : row a false 5 58 16 = true := by decide +kernel
private theorem left17 : row a false 5 58 17 = true := by decide +kernel
private theorem left18 : row a false 5 58 18 = true := by decide +kernel
private theorem left19 : row a false 5 58 19 = true := by decide +kernel
private theorem left20 : row a false 5 58 20 = true := by decide +kernel
private theorem left21 : row a false 5 58 21 = true := by decide +kernel
private theorem left22 : row a false 5 58 22 = true := by decide +kernel
private theorem left23 : row a false 5 58 23 = true := by decide +kernel
private theorem left24 : row a false 5 58 24 = true := by decide +kernel
private theorem left25 : row a false 5 58 25 = true := by decide +kernel
private theorem left26 : row a false 5 58 26 = true := by decide +kernel
private theorem left27 : row a false 5 58 27 = true := by decide +kernel
private theorem left28 : row a false 5 58 28 = true := by decide +kernel
private theorem left29 : row a false 5 58 29 = true := by decide +kernel
private theorem left30 : row a false 5 58 30 = true := by decide +kernel
private theorem left31 : row a false 5 58 31 = true := by decide +kernel
private theorem left32 : row a false 5 58 32 = true := by decide +kernel
private theorem left33 : row a false 5 58 33 = true := by decide +kernel
private theorem left34 : row a false 5 58 34 = true := by decide +kernel
private theorem left35 : row a false 5 58 35 = true := by decide +kernel
private theorem left36 : row a false 5 58 36 = true := by decide +kernel
private theorem left37 : row a false 5 58 37 = true := by decide +kernel
private theorem left38 : row a false 5 58 38 = true := by decide +kernel
private theorem left39 : row a false 5 58 39 = true := by decide +kernel
private theorem left40 : row a false 5 58 40 = true := by decide +kernel
private theorem left41 : row a false 5 58 41 = true := by decide +kernel
private theorem left42 : row a false 5 58 42 = true := by decide +kernel
private theorem left43 : row a false 5 58 43 = true := by decide +kernel
private theorem left44 : row a false 5 58 44 = true := by decide +kernel
private theorem left45 : row a false 5 58 45 = true := by decide +kernel
private theorem left46 : row a false 5 58 46 = true := by decide +kernel
private theorem left47 : row a false 5 58 47 = true := by decide +kernel
private theorem left48 : row a false 5 58 48 = true := by decide +kernel
private theorem left49 : row a false 5 58 49 = true := by decide +kernel
private theorem left50 : row a false 5 58 50 = true := by decide +kernel
private theorem left51 : row a false 5 58 51 = true := by decide +kernel
private theorem left52 : row a false 5 58 52 = true := by decide +kernel
private theorem left53 : row a false 5 58 53 = true := by decide +kernel
private theorem left54 : row a false 5 58 54 = true := by decide +kernel
private theorem left55 : row a false 5 58 55 = true := by decide +kernel
private theorem left56 : row a false 5 58 56 = true := by decide +kernel
private theorem left57 : row a false 5 58 57 = true := by decide +kernel
theorem left : Complete a 6 58 :=
  assemble (d := 5) (
  addRow left57 (
  addRow left56 (
  addRow left55 (
  addRow left54 (
  addRow left53 (
  addRow left52 (
  addRow left51 (
  addRow left50 (
  addRow left49 (
  addRow left48 (
  addRow left47 (
  addRow left46 (
  addRow left45 (
  addRow left44 (
  addRow left43 (
  addRow left42 (
  addRow left41 (
  addRow left40 (
  addRow left39 (
  addRow left38 (
  addRow left37 (
  addRow left36 (
  addRow left35 (
  addRow left34 (
  addRow left33 (
  addRow left32 (
  addRow left31 (
  addRow left30 (
  addRow left29 (
  addRow left28 (
  addRow left27 (
  addRow left26 (
  addRow left25 (
  addRow left24 (
  addRow left23 (
  addRow left22 (
  addRow left21 (
  addRow left20 (
  addRow left19 (
  addRow left18 (
  addRow left17 (
  addRow left16 (
  addRow left15 (
  addRow left14 (
  addRow left13 (
  addRow left12 (
  addRow left11 (
  addRow left10 (
  addRow left9 (
  addRow left8 (
  addRow left7 (
  addRow left6 (
  addRow left5 (
  addRow left4 (
  addRow left3 (
  addRow left2 (
  addRow left1 (
  addRow left0 (
  rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem right0 : row b false 4 58 0 = true := by decide +kernel
private theorem right1 : row b false 4 58 1 = true := by decide +kernel
private theorem right2 : row b false 4 58 2 = true := by decide +kernel
private theorem right3 : row b false 4 58 3 = true := by decide +kernel
private theorem right4 : row b false 4 58 4 = true := by decide +kernel
private theorem right5 : row b false 4 58 5 = true := by decide +kernel
private theorem right6 : row b false 4 58 6 = true := by decide +kernel
private theorem right7 : row b false 4 58 7 = true := by decide +kernel
private theorem right8 : row b false 4 58 8 = true := by decide +kernel
private theorem right9 : row b false 4 58 9 = true := by decide +kernel
private theorem right10 : row b false 4 58 10 = true := by decide +kernel
private theorem right11 : row b false 4 58 11 = true := by decide +kernel
private theorem right12 : row b false 4 58 12 = true := by decide +kernel
private theorem right13 : row b false 4 58 13 = true := by decide +kernel
private theorem right14 : row b false 4 58 14 = true := by decide +kernel
private theorem right15 : row b false 4 58 15 = true := by decide +kernel
private theorem right16 : row b false 4 58 16 = true := by decide +kernel
private theorem right17 : row b false 4 58 17 = true := by decide +kernel
private theorem right18 : row b false 4 58 18 = true := by decide +kernel
private theorem right19 : row b false 4 58 19 = true := by decide +kernel
private theorem right20 : row b false 4 58 20 = true := by decide +kernel
private theorem right21 : row b false 4 58 21 = true := by decide +kernel
private theorem right22 : row b false 4 58 22 = true := by decide +kernel
private theorem right23 : row b false 4 58 23 = true := by decide +kernel
private theorem right24 : row b false 4 58 24 = true := by decide +kernel
private theorem right25 : row b false 4 58 25 = true := by decide +kernel
private theorem right26 : row b false 4 58 26 = true := by decide +kernel
private theorem right27 : row b false 4 58 27 = true := by decide +kernel
private theorem right28 : row b false 4 58 28 = true := by decide +kernel
private theorem right29 : row b false 4 58 29 = true := by decide +kernel
private theorem right30 : row b false 4 58 30 = true := by decide +kernel
private theorem right31 : row b false 4 58 31 = true := by decide +kernel
private theorem right32 : row b false 4 58 32 = true := by decide +kernel
private theorem right33 : row b false 4 58 33 = true := by decide +kernel
private theorem right34 : row b false 4 58 34 = true := by decide +kernel
private theorem right35 : row b false 4 58 35 = true := by decide +kernel
private theorem right36 : row b false 4 58 36 = true := by decide +kernel
private theorem right37 : row b false 4 58 37 = true := by decide +kernel
private theorem right38 : row b false 4 58 38 = true := by decide +kernel
private theorem right39 : row b false 4 58 39 = true := by decide +kernel
private theorem right40 : row b false 4 58 40 = true := by decide +kernel
private theorem right41 : row b false 4 58 41 = true := by decide +kernel
private theorem right42 : row b false 4 58 42 = true := by decide +kernel
private theorem right43 : row b false 4 58 43 = true := by decide +kernel
private theorem right44 : row b false 4 58 44 = true := by decide +kernel
private theorem right45 : row b false 4 58 45 = true := by decide +kernel
private theorem right46 : row b false 4 58 46 = true := by decide +kernel
private theorem right47 : row b false 4 58 47 = true := by decide +kernel
private theorem right48 : row b false 4 58 48 = true := by decide +kernel
private theorem right49 : row b false 4 58 49 = true := by decide +kernel
private theorem right50 : row b false 4 58 50 = true := by decide +kernel
private theorem right51 : row b false 4 58 51 = true := by decide +kernel
private theorem right52 : row b false 4 58 52 = true := by decide +kernel
private theorem right53 : row b false 4 58 53 = true := by decide +kernel
private theorem right54 : row b false 4 58 54 = true := by decide +kernel
private theorem right55 : row b false 4 58 55 = true := by decide +kernel
private theorem right56 : row b false 4 58 56 = true := by decide +kernel
private theorem right57 : row b false 4 58 57 = true := by decide +kernel
theorem right : Complete b 5 58 :=
  assemble (d := 4) (
  addRow right57 (
  addRow right56 (
  addRow right55 (
  addRow right54 (
  addRow right53 (
  addRow right52 (
  addRow right51 (
  addRow right50 (
  addRow right49 (
  addRow right48 (
  addRow right47 (
  addRow right46 (
  addRow right45 (
  addRow right44 (
  addRow right43 (
  addRow right42 (
  addRow right41 (
  addRow right40 (
  addRow right39 (
  addRow right38 (
  addRow right37 (
  addRow right36 (
  addRow right35 (
  addRow right34 (
  addRow right33 (
  addRow right32 (
  addRow right31 (
  addRow right30 (
  addRow right29 (
  addRow right28 (
  addRow right27 (
  addRow right26 (
  addRow right25 (
  addRow right24 (
  addRow right23 (
  addRow right22 (
  addRow right21 (
  addRow right20 (
  addRow right19 (
  addRow right18 (
  addRow right17 (
  addRow right16 (
  addRow right15 (
  addRow right14 (
  addRow right13 (
  addRow right12 (
  addRow right11 (
  addRow right10 (
  addRow right9 (
  addRow right8 (
  addRow right7 (
  addRow right6 (
  addRow right5 (
  addRow right4 (
  addRow right3 (
  addRow right2 (
  addRow right1 (
  addRow right0 (
  rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem ramsey_K6_J6 : KJLower 6 6 59 :=
  ⟨a, simple valid, left, weaken valid (d := 4) right⟩
#print axioms ramsey_K6_J6
end six

namespace squareJ
def maska : Nat := 34158812733372248330239799928713194758014885830721121480414792500214021948676094362295459388306003414077866521773251550194855361160553864298570445951178148941079193656778476438558347424
def a := adj 25 maska
def maskb : Nat := 413233728373111014919690017600935011804148644690094753846239243719009881786208811878519647016706962784112730190885669424793291747237002239809786012154973024077326576529832682220654182400
def b := adj 25 maskb
def maskc : Nat := 69169925415993906217793213550190462000048402181696169763038827780001885472162227932920301334712061533440759665610162495974699578455880810832006156816039799041959424484234576799949818933086
def c := adj 25 maskc
theorem valid : Paint 25 a b c :=
  painted (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem oka : Square 25 a := squareOK (by decide +kernel)
theorem okb : Square 25 b := squareOK (by decide +kernel)
private theorem okc0 : row c true 3 25 0 = true := by decide +kernel
private theorem okc1 : row c true 3 25 1 = true := by decide +kernel
private theorem okc2 : row c true 3 25 2 = true := by decide +kernel
private theorem okc3 : row c true 3 25 3 = true := by decide +kernel
private theorem okc4 : row c true 3 25 4 = true := by decide +kernel
private theorem okc5 : row c true 3 25 5 = true := by decide +kernel
private theorem okc6 : row c true 3 25 6 = true := by decide +kernel
private theorem okc7 : row c true 3 25 7 = true := by decide +kernel
private theorem okc8 : row c true 3 25 8 = true := by decide +kernel
private theorem okc9 : row c true 3 25 9 = true := by decide +kernel
private theorem okc10 : row c true 3 25 10 = true := by decide +kernel
private theorem okc11 : row c true 3 25 11 = true := by decide +kernel
private theorem okc12 : row c true 3 25 12 = true := by decide +kernel
private theorem okc13 : row c true 3 25 13 = true := by decide +kernel
private theorem okc14 : row c true 3 25 14 = true := by decide +kernel
private theorem okc15 : row c true 3 25 15 = true := by decide +kernel
private theorem okc16 : row c true 3 25 16 = true := by decide +kernel
private theorem okc17 : row c true 3 25 17 = true := by decide +kernel
private theorem okc18 : row c true 3 25 18 = true := by decide +kernel
private theorem okc19 : row c true 3 25 19 = true := by decide +kernel
private theorem okc20 : row c true 3 25 20 = true := by decide +kernel
private theorem okc21 : row c true 3 25 21 = true := by decide +kernel
private theorem okc22 : row c true 3 25 22 = true := by decide +kernel
private theorem okc23 : row c true 3 25 23 = true := by decide +kernel
private theorem okc24 : row c true 3 25 24 = true := by decide +kernel
theorem okc : Near c 6 25 :=
  assemble (d := 3) (
  addRow okc24 (
  addRow okc23 (
  addRow okc22 (
  addRow okc21 (
  addRow okc20 (
  addRow okc19 (
  addRow okc18 (
  addRow okc17 (
  addRow okc16 (
  addRow okc15 (
  addRow okc14 (
  addRow okc13 (
  addRow okc12 (
  addRow okc11 (
  addRow okc10 (
  addRow okc9 (
  addRow okc8 (
  addRow okc7 (
  addRow okc6 (
  addRow okc5 (
  addRow okc4 (
  addRow okc3 (
  addRow okc2 (
  addRow okc1 (
  addRow okc0 (
  rfl))))))))))))))))))))))))))
theorem ramsey_C4_C4_J6 : ThreeLower Square Square (J 6) 26 :=
  ⟨a,b,c,valid,oka,okb,okc⟩
#print axioms ramsey_C4_C4_J6
end squareJ

namespace triangleJ
def maska : Nat := 529344045476222971557240928438632461328455372870859078496726945845101334955067138195139488675733043686458030827889604815325292266349782293952813162026240657887715145292780913871131550819023565234985757138678993104643521318968055478826431581221894332381915519908642557960
def a := adj 30 maska
def maskb : Nat := 74402510989747447797931601755435709535815143289716759480239956031383190045344565411208998730693009551692570888299435772018500757571158060565892300092281000018100211654144543351323184363386503082287065083763123433944792814685000621522143223909057796704159140989758014016
def b := adj 30 maskb
def maskc : Nat := 3622609690651301058976921486234553835910495386150953052704910283902511196555606172949651055993835375651463415420823278131625905159284937475669982390309940475093773977321130269762848594672974676815932130232606017151373067246139231277622896665484920354516581960640716926390
def c := adj 30 maskc
theorem valid : Paint 30 a b c :=
  painted (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem oka0 : row a false 2 30 0 = true := by decide +kernel
private theorem oka1 : row a false 2 30 1 = true := by decide +kernel
private theorem oka2 : row a false 2 30 2 = true := by decide +kernel
private theorem oka3 : row a false 2 30 3 = true := by decide +kernel
private theorem oka4 : row a false 2 30 4 = true := by decide +kernel
private theorem oka5 : row a false 2 30 5 = true := by decide +kernel
private theorem oka6 : row a false 2 30 6 = true := by decide +kernel
private theorem oka7 : row a false 2 30 7 = true := by decide +kernel
private theorem oka8 : row a false 2 30 8 = true := by decide +kernel
private theorem oka9 : row a false 2 30 9 = true := by decide +kernel
private theorem oka10 : row a false 2 30 10 = true := by decide +kernel
private theorem oka11 : row a false 2 30 11 = true := by decide +kernel
private theorem oka12 : row a false 2 30 12 = true := by decide +kernel
private theorem oka13 : row a false 2 30 13 = true := by decide +kernel
private theorem oka14 : row a false 2 30 14 = true := by decide +kernel
private theorem oka15 : row a false 2 30 15 = true := by decide +kernel
private theorem oka16 : row a false 2 30 16 = true := by decide +kernel
private theorem oka17 : row a false 2 30 17 = true := by decide +kernel
private theorem oka18 : row a false 2 30 18 = true := by decide +kernel
private theorem oka19 : row a false 2 30 19 = true := by decide +kernel
private theorem oka20 : row a false 2 30 20 = true := by decide +kernel
private theorem oka21 : row a false 2 30 21 = true := by decide +kernel
private theorem oka22 : row a false 2 30 22 = true := by decide +kernel
private theorem oka23 : row a false 2 30 23 = true := by decide +kernel
private theorem oka24 : row a false 2 30 24 = true := by decide +kernel
private theorem oka25 : row a false 2 30 25 = true := by decide +kernel
private theorem oka26 : row a false 2 30 26 = true := by decide +kernel
private theorem oka27 : row a false 2 30 27 = true := by decide +kernel
private theorem oka28 : row a false 2 30 28 = true := by decide +kernel
private theorem oka29 : row a false 2 30 29 = true := by decide +kernel
theorem oka : Complete a 3 30 :=
  assemble (d := 2) (
  addRow oka29 (
  addRow oka28 (
  addRow oka27 (
  addRow oka26 (
  addRow oka25 (
  addRow oka24 (
  addRow oka23 (
  addRow oka22 (
  addRow oka21 (
  addRow oka20 (
  addRow oka19 (
  addRow oka18 (
  addRow oka17 (
  addRow oka16 (
  addRow oka15 (
  addRow oka14 (
  addRow oka13 (
  addRow oka12 (
  addRow oka11 (
  addRow oka10 (
  addRow oka9 (
  addRow oka8 (
  addRow oka7 (
  addRow oka6 (
  addRow oka5 (
  addRow oka4 (
  addRow oka3 (
  addRow oka2 (
  addRow oka1 (
  addRow oka0 (
  rfl)))))))))))))))))))))))))))))))
private theorem okb0 : row b false 2 30 0 = true := by decide +kernel
private theorem okb1 : row b false 2 30 1 = true := by decide +kernel
private theorem okb2 : row b false 2 30 2 = true := by decide +kernel
private theorem okb3 : row b false 2 30 3 = true := by decide +kernel
private theorem okb4 : row b false 2 30 4 = true := by decide +kernel
private theorem okb5 : row b false 2 30 5 = true := by decide +kernel
private theorem okb6 : row b false 2 30 6 = true := by decide +kernel
private theorem okb7 : row b false 2 30 7 = true := by decide +kernel
private theorem okb8 : row b false 2 30 8 = true := by decide +kernel
private theorem okb9 : row b false 2 30 9 = true := by decide +kernel
private theorem okb10 : row b false 2 30 10 = true := by decide +kernel
private theorem okb11 : row b false 2 30 11 = true := by decide +kernel
private theorem okb12 : row b false 2 30 12 = true := by decide +kernel
private theorem okb13 : row b false 2 30 13 = true := by decide +kernel
private theorem okb14 : row b false 2 30 14 = true := by decide +kernel
private theorem okb15 : row b false 2 30 15 = true := by decide +kernel
private theorem okb16 : row b false 2 30 16 = true := by decide +kernel
private theorem okb17 : row b false 2 30 17 = true := by decide +kernel
private theorem okb18 : row b false 2 30 18 = true := by decide +kernel
private theorem okb19 : row b false 2 30 19 = true := by decide +kernel
private theorem okb20 : row b false 2 30 20 = true := by decide +kernel
private theorem okb21 : row b false 2 30 21 = true := by decide +kernel
private theorem okb22 : row b false 2 30 22 = true := by decide +kernel
private theorem okb23 : row b false 2 30 23 = true := by decide +kernel
private theorem okb24 : row b false 2 30 24 = true := by decide +kernel
private theorem okb25 : row b false 2 30 25 = true := by decide +kernel
private theorem okb26 : row b false 2 30 26 = true := by decide +kernel
private theorem okb27 : row b false 2 30 27 = true := by decide +kernel
private theorem okb28 : row b false 2 30 28 = true := by decide +kernel
private theorem okb29 : row b false 2 30 29 = true := by decide +kernel
theorem okb : Complete b 3 30 :=
  assemble (d := 2) (
  addRow okb29 (
  addRow okb28 (
  addRow okb27 (
  addRow okb26 (
  addRow okb25 (
  addRow okb24 (
  addRow okb23 (
  addRow okb22 (
  addRow okb21 (
  addRow okb20 (
  addRow okb19 (
  addRow okb18 (
  addRow okb17 (
  addRow okb16 (
  addRow okb15 (
  addRow okb14 (
  addRow okb13 (
  addRow okb12 (
  addRow okb11 (
  addRow okb10 (
  addRow okb9 (
  addRow okb8 (
  addRow okb7 (
  addRow okb6 (
  addRow okb5 (
  addRow okb4 (
  addRow okb3 (
  addRow okb2 (
  addRow okb1 (
  addRow okb0 (
  rfl)))))))))))))))))))))))))))))))
private theorem okc0 : row c true 2 30 0 = true := by decide +kernel
private theorem okc1 : row c true 2 30 1 = true := by decide +kernel
private theorem okc2 : row c true 2 30 2 = true := by decide +kernel
private theorem okc3 : row c true 2 30 3 = true := by decide +kernel
private theorem okc4 : row c true 2 30 4 = true := by decide +kernel
private theorem okc5 : row c true 2 30 5 = true := by decide +kernel
private theorem okc6 : row c true 2 30 6 = true := by decide +kernel
private theorem okc7 : row c true 2 30 7 = true := by decide +kernel
private theorem okc8 : row c true 2 30 8 = true := by decide +kernel
private theorem okc9 : row c true 2 30 9 = true := by decide +kernel
private theorem okc10 : row c true 2 30 10 = true := by decide +kernel
private theorem okc11 : row c true 2 30 11 = true := by decide +kernel
private theorem okc12 : row c true 2 30 12 = true := by decide +kernel
private theorem okc13 : row c true 2 30 13 = true := by decide +kernel
private theorem okc14 : row c true 2 30 14 = true := by decide +kernel
private theorem okc15 : row c true 2 30 15 = true := by decide +kernel
private theorem okc16 : row c true 2 30 16 = true := by decide +kernel
private theorem okc17 : row c true 2 30 17 = true := by decide +kernel
private theorem okc18 : row c true 2 30 18 = true := by decide +kernel
private theorem okc19 : row c true 2 30 19 = true := by decide +kernel
private theorem okc20 : row c true 2 30 20 = true := by decide +kernel
private theorem okc21 : row c true 2 30 21 = true := by decide +kernel
private theorem okc22 : row c true 2 30 22 = true := by decide +kernel
private theorem okc23 : row c true 2 30 23 = true := by decide +kernel
private theorem okc24 : row c true 2 30 24 = true := by decide +kernel
private theorem okc25 : row c true 2 30 25 = true := by decide +kernel
private theorem okc26 : row c true 2 30 26 = true := by decide +kernel
private theorem okc27 : row c true 2 30 27 = true := by decide +kernel
private theorem okc28 : row c true 2 30 28 = true := by decide +kernel
private theorem okc29 : row c true 2 30 29 = true := by decide +kernel
theorem okc : Near c 5 30 :=
  assemble (d := 2) (
  addRow okc29 (
  addRow okc28 (
  addRow okc27 (
  addRow okc26 (
  addRow okc25 (
  addRow okc24 (
  addRow okc23 (
  addRow okc22 (
  addRow okc21 (
  addRow okc20 (
  addRow okc19 (
  addRow okc18 (
  addRow okc17 (
  addRow okc16 (
  addRow okc15 (
  addRow okc14 (
  addRow okc13 (
  addRow okc12 (
  addRow okc11 (
  addRow okc10 (
  addRow okc9 (
  addRow okc8 (
  addRow okc7 (
  addRow okc6 (
  addRow okc5 (
  addRow okc4 (
  addRow okc3 (
  addRow okc2 (
  addRow okc1 (
  addRow okc0 (
  rfl)))))))))))))))))))))))))))))))
theorem ramsey_K3_K3_J5 : ThreeLower (K 3) (K 3) (J 5) 31 :=
  ⟨a,b,c,valid,oka,okb,okc⟩
#print axioms ramsey_K3_K3_J5
end triangleJ

namespace squareFive
def maska : Nat := 19322953547688178105470844197025137874929456888230063130646159315132010554746056701944005925618313332826617574714580542623006338015547615247174928987699294435497523848676880
def a := adj 24 maska
def maskb : Nat := 392963849195778313744420532739870294344062969894380657126273031189399486185379424467922828706456435350765897729677118171316889388150546432256507989666686449244138031554560
def b := adj 24 maskb
def maskc : Nat := 103949279654158020284483683501204550854548287673378259947058219844669303481097384444791912509760522962465341388949737164099468347367655910786755364597895676366070127680281070
def c := adj 24 maskc
theorem valid : Paint 24 a b c :=
  painted (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem oka : Square 24 a := squareOK (by decide +kernel)
theorem okb : Square 24 b := squareOK (by decide +kernel)
private theorem okc0 : row c false 4 24 0 = true := by decide +kernel
private theorem okc1 : row c false 4 24 1 = true := by decide +kernel
private theorem okc2 : row c false 4 24 2 = true := by decide +kernel
private theorem okc3 : row c false 4 24 3 = true := by decide +kernel
private theorem okc4 : row c false 4 24 4 = true := by decide +kernel
private theorem okc5 : row c false 4 24 5 = true := by decide +kernel
private theorem okc6 : row c false 4 24 6 = true := by decide +kernel
private theorem okc7 : row c false 4 24 7 = true := by decide +kernel
private theorem okc8 : row c false 4 24 8 = true := by decide +kernel
private theorem okc9 : row c false 4 24 9 = true := by decide +kernel
private theorem okc10 : row c false 4 24 10 = true := by decide +kernel
private theorem okc11 : row c false 4 24 11 = true := by decide +kernel
private theorem okc12 : row c false 4 24 12 = true := by decide +kernel
private theorem okc13 : row c false 4 24 13 = true := by decide +kernel
private theorem okc14 : row c false 4 24 14 = true := by decide +kernel
private theorem okc15 : row c false 4 24 15 = true := by decide +kernel
private theorem okc16 : row c false 4 24 16 = true := by decide +kernel
private theorem okc17 : row c false 4 24 17 = true := by decide +kernel
private theorem okc18 : row c false 4 24 18 = true := by decide +kernel
private theorem okc19 : row c false 4 24 19 = true := by decide +kernel
private theorem okc20 : row c false 4 24 20 = true := by decide +kernel
private theorem okc21 : row c false 4 24 21 = true := by decide +kernel
private theorem okc22 : row c false 4 24 22 = true := by decide +kernel
private theorem okc23 : row c false 4 24 23 = true := by decide +kernel
theorem okc : Complete c 5 24 :=
  assemble (d := 4) (
  addRow okc23 (
  addRow okc22 (
  addRow okc21 (
  addRow okc20 (
  addRow okc19 (
  addRow okc18 (
  addRow okc17 (
  addRow okc16 (
  addRow okc15 (
  addRow okc14 (
  addRow okc13 (
  addRow okc12 (
  addRow okc11 (
  addRow okc10 (
  addRow okc9 (
  addRow okc8 (
  addRow okc7 (
  addRow okc6 (
  addRow okc5 (
  addRow okc4 (
  addRow okc3 (
  addRow okc2 (
  addRow okc1 (
  addRow okc0 (
  rfl)))))))))))))))))))))))))
theorem ramsey_C4_C4_K5 : ThreeLower Square Square (K 5) 25 :=
  ⟨a,b,c,valid,oka,okb,okc⟩
#print axioms ramsey_C4_C4_K5
end squareFive

namespace squareSix
def maska : Nat := 48508508538810318411905316100561848030211526525936624095186138553585308359858762618238544709927129157299117484794609486443291679197189948298049887160063951522044699161789184134726531183247890636545914381849424289085322353752615223293054039429369261054662043934787584
def a := adj 30 maska
def maskb : Nat := 2122013385129085239722702157903983850284151647348757866514164559076027773425090737175968583799941832271507562212495708142502964428684838984434554603308507169991546650254324535340584359104524826119878117114624783775818776101991711891255284840454220652956749947109063589968
def b := adj 30 maskb
def maskc : Nat := 2104294353479647428290979953208537594642584043436245087543617440564414362822567280617412721055609669488949155807031815966980290462841841655805835199232794899056520639314569402460584244219676671122690289426041500489853519955446822871492893576122222461384852012386119120814
def c := adj 30 maskc
theorem valid : Paint 30 a b c :=
  painted (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem oka : Square 30 a := squareOK (by decide +kernel)
theorem okb : Square 30 b := squareOK (by decide +kernel)
private theorem okc0 : row c false 5 30 0 = true := by decide +kernel
private theorem okc1 : row c false 5 30 1 = true := by decide +kernel
private theorem okc2 : row c false 5 30 2 = true := by decide +kernel
private theorem okc3 : row c false 5 30 3 = true := by decide +kernel
private theorem okc4 : row c false 5 30 4 = true := by decide +kernel
private theorem okc5 : row c false 5 30 5 = true := by decide +kernel
private theorem okc6 : row c false 5 30 6 = true := by decide +kernel
private theorem okc7 : row c false 5 30 7 = true := by decide +kernel
private theorem okc8 : row c false 5 30 8 = true := by decide +kernel
private theorem okc9 : row c false 5 30 9 = true := by decide +kernel
private theorem okc10 : row c false 5 30 10 = true := by decide +kernel
private theorem okc11 : row c false 5 30 11 = true := by decide +kernel
private theorem okc12 : row c false 5 30 12 = true := by decide +kernel
private theorem okc13 : row c false 5 30 13 = true := by decide +kernel
private theorem okc14 : row c false 5 30 14 = true := by decide +kernel
private theorem okc15 : row c false 5 30 15 = true := by decide +kernel
private theorem okc16 : row c false 5 30 16 = true := by decide +kernel
private theorem okc17 : row c false 5 30 17 = true := by decide +kernel
private theorem okc18 : row c false 5 30 18 = true := by decide +kernel
private theorem okc19 : row c false 5 30 19 = true := by decide +kernel
private theorem okc20 : row c false 5 30 20 = true := by decide +kernel
private theorem okc21 : row c false 5 30 21 = true := by decide +kernel
private theorem okc22 : row c false 5 30 22 = true := by decide +kernel
private theorem okc23 : row c false 5 30 23 = true := by decide +kernel
private theorem okc24 : row c false 5 30 24 = true := by decide +kernel
private theorem okc25 : row c false 5 30 25 = true := by decide +kernel
private theorem okc26 : row c false 5 30 26 = true := by decide +kernel
private theorem okc27 : row c false 5 30 27 = true := by decide +kernel
private theorem okc28 : row c false 5 30 28 = true := by decide +kernel
private theorem okc29 : row c false 5 30 29 = true := by decide +kernel
theorem okc : Complete c 6 30 :=
  assemble (d := 5) (
  addRow okc29 (
  addRow okc28 (
  addRow okc27 (
  addRow okc26 (
  addRow okc25 (
  addRow okc24 (
  addRow okc23 (
  addRow okc22 (
  addRow okc21 (
  addRow okc20 (
  addRow okc19 (
  addRow okc18 (
  addRow okc17 (
  addRow okc16 (
  addRow okc15 (
  addRow okc14 (
  addRow okc13 (
  addRow okc12 (
  addRow okc11 (
  addRow okc10 (
  addRow okc9 (
  addRow okc8 (
  addRow okc7 (
  addRow okc6 (
  addRow okc5 (
  addRow okc4 (
  addRow okc3 (
  addRow okc2 (
  addRow okc1 (
  addRow okc0 (
  rfl)))))))))))))))))))))))))))))))
theorem ramsey_C4_C4_K6 : ThreeLower Square Square (K 6) 31 :=
  ⟨a,b,c,valid,oka,okb,okc⟩
#print axioms ramsey_C4_C4_K6
end squareSix
