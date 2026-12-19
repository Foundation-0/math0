/-!
Finite dual obstruction for six stationary forms. The fixed numbers are q=A/B and c=C/D.
Each prime word w has i binary positions, followed by a total of five or six
quaternary positions. The two positions before the word are zero. Cost is
measured by the indicators of *zero* form values. At and after the first
wildcard, all forms can retain their poles simultaneously.
-/
namespace Dual311

def A : Nat := 215217015056249937
def B : Nat := 200000000000000000
def C : Nat := 8127213450919989
def D : Nat := 10000000000000000

def unitMass := 6 * (A - B) * B ^ 14
def M := unitMass * 10 ^ 21
def early := (A ^ 15 - 3 * B ^ 15) * 2 * 10 ^ 21
def short := (A ^ 10 - 2 * B ^ 10) * 3 * B ^ 5 * 10 ^ 21
def m3 := 11271420296107884895 * unitMass
def m4 := 287834507584034725068 * unitMass
def m5 := 114792792275615204585 * unitMass
def m6 := 53000371892085060623 * unitMass

structure Word where
  i : Nat
  xs : List Nat
  mass : Nat

def words : List Word := [
  ⟨9,  [2,0,2,0,2,0,2,0,2,3,1,2,3,1],   early⟩,
  ⟨9,  [2,0,2,0,2,0,2,0,2,3,1,2,3,1,2], short - early - m3 - m4 - m5⟩,
  ⟨9,  [2,0,2,0,2,0,2,0,2,3,1,3,2,3,1], m3⟩,
  ⟨9,  [2,2,2,2,2,2,2,0,2,3,1,2,3,1,2], m4⟩,
  ⟨9,  [2,2,0,2,2,2,2,0,2,3,1,2,3,1,2], m5⟩,
  ⟨10, [2,0,2,0,2,0,2,0,2,2,3,1,2,3,1], m6⟩,
  ⟨10, [2,2,0,2,2,0,2,2,0,2,3,1,2,3,1], M - short - m6⟩ ]

def legal (w : Word) : Bool :=
  (w.i == 9 || w.i == 10) && (w.xs.length == w.i+5 || w.xs.length == w.i+6)
  && w.xs.length ≤ 15 && w.mass > 0
  && (w.xs.take w.i).all (fun x => x == 0 || x == 2)
  && (w.xs.drop w.i).all (fun x => x ≤ 3)

def total (f : Word → Nat) : Nat := (words.map (fun w => w.mass * f w)).sum

def momentTerm (k : Nat) := B ^ k * A ^ (15-k)

theorem valid :
    0 < B ∧ 0 < D ∧ 0 < M ∧ 40*A > 43*B ∧ 1000*A < 1077*B ∧
    2*C*(A + 2*B) < 5*D*B ∧ words.all legal = true ∧
    total (fun _ => 1) = M ∧
    2 * total (fun w => momentTerm w.i) = M * A ^ 15 ∧
    3 * total (fun w => momentTerm w.xs.length) = M * A ^ 15 := by
  decide +kernel

inductive Form where
  | x | xy | xz | x_yz | x_y_z | xy_z
open Form

def sides (f : Form) (x y z : Nat) : Nat × Nat :=
  match f with
  | .x => (x,0)
  | .xy => (x,y)
  | .xz => (x,z)
  | .x_yz => (x,y+z)
  | .x_y_z => (x+z,y)
  | .xy_z => (x+y,z)

def vanishes (f : Form) (x y z : Nat) : Bool :=
  (sides f x y z).1 == (sides f x y z).2

def hits (f : Form) (k y z : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts =>
    (if vanishes f t y z then A ^ (14-k) * B ^ k else 0) + hits f (k+1) t y ts

def saving (f : Form) := (A-B) * total (fun w => hits f 0 0 0 w.xs)

def age (f : Form) : Nat :=
  match f with
  | .x => A*A
  | .xy => A*B
  | _ => B*B

/-- In units of M A^15 D A B, the left side includes both the expected
discounted savings and the required contribution from the error heights. -/
def demand (f : Form) := saving f * D * A * B + (M * A ^ 15) * C * age f
def budget := M * A ^ 15 * D * A * B

set_option maxHeartbeats 4000000 in
theorem component (f : Form) : demand f < budget := by
  cases f <;> decide +kernel

theorem sum_strict (d : Form → Nat) (b : Nat) (h : ∀ f, d f < b)
    (f : Form) (fs : List Form) :
    ((f :: fs).map d).sum < (f :: fs).length * b := by
  induction fs generalizing f with
  | nil => simpa using h f
  | cons g gs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * b)]
    exact Nat.add_lt_add (h f) (ih g)

/-- Every list of forms with positive total degree has a strict shortfall.
Integer multiplicities are encoded by repetitions. -/
theorem obstruction (f : Form) (fs : List Form) :
    ((f :: fs).map demand).sum < (f :: fs).length * budget :=
  sum_strict demand budget component f fs

/-- Uniform prime position in the birth interval (1/q,1]. Coordinates are
multiplied by 6 A B^14. The interior cuts are q^14/3 and q^9/2. -/
def left := 6 * B ^ 15
def cut14 := 2 * A ^ 15
def cut9 := 3 * A ^ 10 * B ^ 5
def right := 6 * A * B ^ 14

def groupMass (i j : Nat) :=
  total fun w => if w.i = i ∧ w.xs.length = j then 1 else 0

theorem phases :
    A ^ 9 < 2 * B ^ 9 ∧ 2 * B ^ 10 < A ^ 10 ∧
    A ^ 14 < 3 * B ^ 14 ∧ 3 * B ^ 15 < A ^ 15 ∧
    left < cut14 ∧ cut14 < cut9 ∧ cut9 < right ∧
    M = (right - left) * 10 ^ 21 ∧
    groupMass 9 14 = (cut14 - left) * 10 ^ 21 ∧
    groupMass 9 15 = (cut9 - cut14) * 10 ^ 21 ∧
    groupMass 10 15 = (right - cut9) * 10 ^ 21 := by
  decide +kernel


/-- Six times the reciprocal subset sums of {1,2,3}. -/
def sixths : List Nat :=
  [0,6].flatMap fun a => [0,3].flatMap fun b => [0,2].map fun c => a+b+c

def forms : List Form := [.x, .xy, .xz, .x_yz, .x_y_z, .xy_z]

def safe (t y z : Nat) : Bool :=
  forms.all fun f =>
    let r := sides f t y z
    decide (r.1 ≤ 22 ∧ r.2 ≤ 22 ∧ r.1 ≠ r.2)

def next (y z : Nat) : Nat :=
  (sixths.find? (fun t => safe t y z)).getD 0

theorem transition_table :
    sixths.all (fun y => sixths.all (fun z =>
      sixths.contains (next y z) && safe (next y z) y z)) = true := by
  decide +kernel

theorem transition {y z : Nat} (hy : y ∈ sixths) (hz : z ∈ sixths) :
    next y z ∈ sixths ∧ safe (next y z) y z = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp transition_table y hy) z hz
  simpa only [Bool.and_eq_true, List.contains_iff_mem] using h

theorem safe_mod {t y z p : Nat} (h : safe t y z = true) (hp : 22 < p) (f : Form) :
    (sides f t y z).1 % p ≠ (sides f t y z).2 % p := by
  have hf : f ∈ forms := by cases f <;> simp [forms]
  obtain ⟨ha,hb,hd⟩ := of_decide_eq_true (List.all_eq_true.mp h f hf)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ha hp),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb hp)]
  exact hd

def stream (y z : Nat) : Nat → Nat
  | 0 => z
  | 1 => y
  | n+2 => next (stream y z (n+1)) (stream y z n)

theorem stream_valid {y z : Nat} (hy : y ∈ sixths) (hz : z ∈ sixths) (n : Nat) :
    stream y z (n+1) ∈ sixths ∧ stream y z n ∈ sixths := by
  induction n with
  | zero => exact ⟨hy,hz⟩
  | succ n ih => exact ⟨(transition ih.1 ih.2).1,ih.1⟩

theorem rescale {t : Nat} (ht : t ≤ 3) : 3*t ∈ sixths := by
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases h with h | h | h | h <;> subst t <;> decide

/-- A single infinite continuation from any pair of half-unit labels works
for every modulus above 22 at once. The digits from time 2 onward are
six times cofactor sums, using only the first three allowed cofactors. -/
theorem extension {u v : Nat} (hu : u ≤ 3) (hv : v ≤ 3) :
    ∃ s : Nat → Nat, s 0 = 3*v ∧ s 1 = 3*u ∧
      (∀ n, s n ∈ sixths) ∧
      ∀ n p : Nat, 22 < p → ∀ f : Form,
        (sides f (s (n+2)) (s (n+1)) (s n)).1 % p ≠
        (sides f (s (n+2)) (s (n+1)) (s n)).2 % p := by
  have h := stream_valid (rescale hu) (rescale hv)
  refine ⟨stream (3*u) (3*v),rfl,rfl,fun n => (h n).2,?_⟩
  intro n p hp f
  exact safe_mod (transition (h n).1 (h n).2).2 hp f

end Dual311
