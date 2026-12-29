import Init

abbrev F := Fin 5
abbrev T := F × F × F
def f0 : F := ⟨0, by decide⟩
def f1 : F := ⟨1, by decide⟩
def f2 : F := ⟨2, by decide⟩
def f3 : F := ⟨3, by decide⟩
def f4 : F := ⟨4, by decide⟩
def hit (x y : F) : Nat := if x = y then 1 else 0
def wt (x y z : F) :=
  hit x f0 + hit y f0 + hit z f0 + hit x y + hit x z + hit y z

theorem point : ∀ x y z : F, x + y + z = f0 →
    wt x y z = 1 + 5 * (hit x f0 * hit y f0) := by decide +kernel

def score : List T → Nat
  | [] => 0
  | (x,y,z) :: ts => wt x y z + score ts

theorem total (ts : List T) (h : ∀ t ∈ ts, t.1 + t.2.1 + t.2.2 = f0) :
    ∃ k : Nat, score ts = ts.length + 5*k := by
  induction ts with
  | nil => exact ⟨0, rfl⟩
  | cons t ts ih =>
    obtain ⟨k,e⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    obtain ⟨x,y,z⟩ := t
    refine ⟨hit x f0 * hit y f0 + k, ?_⟩
    change wt x y z + score ts = ts.length + 1 + _
    rw [point x y z (h _ List.mem_cons_self), e, Nat.add_add_add_comm,
      Nat.add_comm 1, Nat.mul_add]

theorem noTen (ts : List T) (n : ts.length = 10)
    (h : ∀ t ∈ ts, t.1 + t.2.1 + t.2.2 = f0)
    (pairs : score ts = 12) : False := by
  obtain ⟨k,e⟩ := total ts h
  rw [n, pairs] at e
  cases k with
  | zero => exact (by decide : ¬12 = 10 + 5 * 0) e
  | succ k =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm 10, Nat.add_assoc] at e
    have le := Nat.le_add_left 15 (5*k)
    rw [← e] at le
    exact (by decide : ¬15 ≤ 12) le

def tally (x : F) : List F → Nat
  | [] => 0
  | y :: ys => hit x y + tally x ys

theorem pigeon (xs : List F) :
    tally f0 xs + tally f1 xs + tally f2 xs + tally f3 xs + tally f4 xs =
    xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have unit : ∀ a : F, hit f0 a + hit f1 a + hit f2 a + hit f3 a + hit f4 a = 1 :=
      by decide +kernel
    simp only [tally, List.length_cons]
    rw [Nat.add_add_add_comm (hit f0 y), Nat.add_add_add_comm (hit f0 y + _),
        Nat.add_add_add_comm (hit f0 y + _ + _),
        Nat.add_add_add_comm (hit f0 y + _ + _ + _), unit, ih, Nat.add_comm]

theorem noEleven (xs : List F) (n : xs.length = 11)
    (h : ∀ a : F, tally a xs ≤ 1) : False := by
  have e := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (h f0) (h f1)) (h f2)) (h f3)) (h f4)
  rw [pigeon, n] at e
  exact (by decide : ¬11 ≤ 5) e

def entry (i j : Nat) : Nat :=
  let a := i / 5
  let b := j / 5
  let x := i % 5
  let y := j % 5
  let u := if b = 1 then 2 else if a = 0 then 4 else 1
  (u*x*x + (1+a*b)*x*y + (1-a)*(1+b)*y*y) % 5

def ten := List.range 10
def balanced (i j : Nat) : Bool :=
  let ds := ten.map fun k => (entry i k + 5 - entry j k) % 5
  (List.range 5).all fun r => ds.count r == 2

theorem witness :
    (ten.all fun i => ten.all fun j => i == j || balanced i j) = true := by
  decide +kernel

def scale : Nat := 10^50
def root : Nat := 103774904332554165119617735473042653634272062309365
def cap : Nat := 3827929643007201715298525311575818292460

theorem rounding :
    13*root^2 ≤ 14*scale^2 ∧ root < 65*scale ∧
    (65*scale + 64*root)*(65*scale-root)^64 <
      (cap+1)^2 * scale^65 * 2^128 ∧
    (cap+1)^2 < 129*16^64 := by
  decide +kernel

#print axioms rounding
#print axioms noTen
#print axioms noEleven
#print axioms witness
