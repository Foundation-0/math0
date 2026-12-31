import Init
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

/-!
# Exact Maximum Frustration of Mixed `K_4`-Spine Hyperbooks `K_4 ∨ (m K_1 ⊔ n K_2)`

Let `G_{m,n} = K_4 ∨ (m K_1 ⊔ n K_2)` (equivalently `m` copies of `K_5` and `n` copies of `K_6`
glued along a common `K_4` spine). For any signing `σ`, let `ℓ(G_{m,n}, σ)` be the minimum
number of negative edges over all switching-equivalent signings, and `F(G_{m,n}) = max_σ ℓ(G_{m,n}, σ)`.

Normalising vertex 3 of the `K_4` spine to `+1` leaves 8 spine switch states `X = Fin 8`.
Optimising each private page independently over its switching states yields:
- `core s : X → Nat` (6 spine edges, `mass = 24`),
- `one u : X → Nat` (single `K_1` page, `mass = 10`),
- `two p : X → Nat` (paired `K_2` page, `mass + fine ≤ 25`, where `fine p = 0` iff `p = twin u`).

Main results (Pure-`Init` Lean 4.36.0, ZERO axiom dependencies across ALL public theorems):
1. `upper`: `8 * k + fees b ≤ 24 + 10 * m + 25 * n` for every signing `(s, a, b)`.
2. `rigidity_mod8`: when `rem8 (cap m n) < 3` (in particular `2 * m + n ≡ 0 (mod 8)`), any signing
   attaining `div8 (cap m n) = ⌊(24 + 10*m + 25*n) / 8⌋` satisfies `fees b = 0`.
3. `sharp`: for all `m ≥ 5, n ≥ 1`, `F(G_{m,n}) = ⌊(24 + 10*m + 25*n) / 8⌋`.
4. **Complete `(m, n) ∈ ℕ²` classification (`complete_exact_frustration`):**
   For EVERY `m, n : Nat`,
   `F(G_{m,n}) = div8 (24 + 10*m + 25*n) - (if isException m n then 1 else 0)`,
   where `div8_floor` certifies `div8 c * 8 ≤ c < div8 c * 8 + 8` and the exact exception set
   consists of three infinite congruence families (`(4t, 0)` by a mod-2 parity lock,
   `(0, 8t)` for `t ≥ 1` and `(1, 8t + 7)` by a distance-2 neighbourhood `N_2(u)` mod-3
   inversion identity) together with exactly five sporadic boundary points:
   `(0, 2), (1, 6), (2, 5), (3, 2), (4, 8)`.
-/

abbrev X := Fin 8
abbrev P := X × X × Bool
abbrev S := Fin 64

def bit (x i : Nat) : Nat := x / 2 ^ i % 2

def core (s : S) (x : X) : Nat :=
  let e := fun (i j k : Nat) => (bit x.val i + bit x.val j + bit s.val k) % 2
  e 0 1 0 + e 0 2 1 + e 1 2 2 + e 0 3 3 + e 1 3 4 + e 2 3 5

def d (u x : X) : Nat :=
  let h := fun i => (bit u.val i + bit x.val i) % 2
  h 0 + h 1 + h 2

def one (u x : X) : Nat := min (d u x) (4 - d u x)

def two (p : P) (x : X) : Nat :=
  let a := d p.1 x
  let b := d p.2.1 x
  let e := p.2.2.toNat
  min (min (a + b) (8 - a - b) + e) (min (a + (4 - b)) (4 - a + b) + (1 - e))

def digit (n : Nat) : X := ⟨n % 8, Nat.mod_lt _ (by decide)⟩

abbrev F := X → Nat

def plus (f g : F) : F := fun x => f x + g x

def mass (f : F) : Nat :=
  let a := fun i => f (digit i)
  ((a 0 + a 1) + (a 2 + a 3)) + ((a 4 + a 5) + (a 6 + a 7))

theorem linear (f g : F) : mass (plus f g) = mass f + mass g := by
  unfold mass plus
  dsimp only
  have t (a b c d : X) :
      (f a + g a + (f b + g b)) + (f c + g c + (f d + g d)) =
      (f a + f b + (f c + f d)) + (g a + g b + (g c + g d)) := by
    rw [Nat.add_add_add_comm (f a), Nat.add_add_add_comm (f c),
        Nat.add_add_add_comm (f a + f b)]
  rw [t, t, Nat.add_add_add_comm (_ + _ + _)]

theorem spine : ∀ s : S, mass (core s) = 24 := by decide +kernel
theorem single : ∀ u : X, mass (one u) = 10 := by decide +kernel

def fine (p : P) : Nat := if p.1 = p.2.1 ∧ p.2.2 = true then 0 else 3

theorem paired : ∀ u v : X, ∀ e : Bool,
    mass (two (u, v, e)) + fine (u, v, e) ≤ 25 := by decide +kernel

def tot {α : Type} (f : α → F) : List α → F
  | [] => fun _ => 0
  | u :: l => plus (tot f l) (f u)

def fees : List P → Nat
  | [] => 0
  | u :: l => fees l + fine u

def cost (s : S) (a : List X) (b : List P) : F :=
  plus (plus (core s) (tot one a)) (tot two b)

def cap (m n : Nat) : Nat := 24 + 10 * m + 25 * n

/-! ### Zero-Axiom Elementary Arithmetic Primitives -/

private theorem andL {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem andR {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem beq_refl_z (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

private theorem beq_false_of_lt {x y : Nat} (h : y < x) : (x == y) = false := by
  match hxy : (x == y) with
  | false => rfl
  | true =>
    have heq : x = y := Nat.eq_of_beq_eq_true hxy
    rw [heq] at h
    exact False.elim (Nat.lt_irrefl y h)

private theorem nat_ne_of_beq_false {x y : Nat} (h : (x == y) = false) : x ≠ y := by
  intro heq
  change Nat.beq x y = false at h
  rw [heq, beq_refl_z] at h
  cases h

private theorem add_mul_z (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mul_assoc_z (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih =>
    rw [Nat.mul_add (a * b) k 1, Nat.mul_one, Nat.mul_add b k 1, Nat.mul_one,
        Nat.mul_add a (b * k) b, ih]

private theorem add_le_cancel_left {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem add_le_cancel_right {a b c : Nat} (h : b + a ≤ c + a) : b ≤ c := by
  rw [Nat.add_comm b a, Nat.add_comm c a] at h
  exact add_le_cancel_left h

private theorem add_cancel_right {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)

private theorem lt_of_mul_right_z {a b c : Nat} (h : a * c < b * c) : a < b :=
  match Nat.le_total b a with
  | .inl hba => False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right c hba)))
  | .inr hab =>
    match Nat.eq_or_lt_of_le hab with
    | .inl e => False.elim (Nat.lt_irrefl _ (e ▸ h))
    | .inr lt => lt

private theorem le_sub_1_of_lt {a b : Nat} (h : a < b) : a ≤ b - 1 :=
  match b, h with
  | 0, h => nomatch h
  | _ + 1, h => Nat.le_of_succ_le_succ h

private theorem sub_add_1_cancel {a : Nat} (h : 1 ≤ a) : a - 1 + 1 = a :=
  match a, h with
  | 0, h => nomatch h
  | _ + 1, _ => rfl

private theorem sub_1_add_comm {a b : Nat} (h : 1 ≤ a) : a + b - 1 = a - 1 + b :=
  match a, h with
  | 0, h => nomatch h
  | n + 1, _ => by rw [Nat.succ_add]; rfl

private theorem length_map_z {α β : Type} (f : α → β) (l : List α) :
    (l.map f).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem fin8_impossible {n : Nat} (hv : n + 8 < 8) : False :=
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hv (Nat.le_add_left 8 n))

def div8 : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
  | n + 8 => div8 n + 1

def rem8 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7
  | n + 8 => rem8 n

def rem4 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | n + 4 => rem4 n

def rem3 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2
  | n + 3 => rem3 n

def rem2 : Nat → Nat
  | 0 => 0 | 1 => 1
  | n + 2 => rem2 n

theorem div8_add_rem8 (n : Nat) : div8 n * 8 + rem8 n = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | 6 => rfl
    | 7 => rfl
    | r + 8 =>
      dsimp only [div8, rem8]
      rw [add_mul_z, Nat.one_mul, Nat.add_right_comm _ 8]
      exact congrArg (· + 8) (ih r (Nat.succ_le_succ (Nat.le_add_right r 7)))

theorem rem8_lt (n : Nat) : rem8 n < 8 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | 7 => decide
    | r + 8 => exact ih r (Nat.succ_le_succ (Nat.le_add_right r 7))

/-- `div8 n` is the exact integer floor `⌊n / 8⌋`. -/
theorem div8_floor (n : Nat) : div8 n * 8 ≤ n ∧ n < div8 n * 8 + 8 := by
  have hdm := div8_add_rem8 n
  constructor
  · have h1 := Nat.le_add_right (div8 n * 8) (rem8 n)
    rw [hdm] at h1
    exact h1
  · have h2 := Nat.add_lt_add_left (rem8_lt n) (div8 n * 8)
    rw [hdm] at h2
    exact h2

private theorem div8_add_mul8 (a q : Nat) : div8 (a + 8 * q) = div8 a + q := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_add 8 k 1, Nat.mul_one, ← Nat.add_assoc,
        show div8 (a + 8 * k + 8) = div8 (a + 8 * k) + 1 from rfl, ih]
    rfl

private theorem rem8_add_mul8 (a q : Nat) : rem8 (a + 8 * q) = rem8 a := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_add 8 k 1, Nat.mul_one, ← Nat.add_assoc,
        show rem8 (a + 8 * k + 8) = rem8 (a + 8 * k) from rfl, ih]

private theorem rem8_mul8 (q : Nat) : rem8 (8 * q) = 0 := by
  have h := rem8_add_mul8 0 q
  rw [Nat.zero_add] at h
  exact h

private theorem rem8_eq0_dest (n : Nat) (h : rem8 n = 0) : ∃ q, n = 8 * q := by
  refine ⟨div8 n, ?_⟩
  have hdm := div8_add_rem8 n
  rw [h, Nat.add_zero, Nat.mul_comm] at hdm
  exact hdm.symm

private theorem rem8_eq7_dest (n : Nat) (h : rem8 n = 7) : ∃ q, n = 8 * q + 7 := by
  refine ⟨div8 n, ?_⟩
  have hdm := div8_add_rem8 n
  rw [h, Nat.mul_comm] at hdm
  exact hdm.symm

private theorem rem4_add_8 (m : Nat) : rem4 (m + 8) = rem4 m := by
  rw [show m + 8 = m + 4 + 4 from rfl]
  rfl

private theorem rem4_eq0_dest (n : Nat) (h : rem4 n = 0) : ∃ q, n = 4 * q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨0, rfl⟩
    | 1 => cases h
    | 2 => cases h
    | 3 => cases h
    | r + 4 =>
      obtain ⟨q, hq⟩ := ih r (Nat.succ_le_succ (Nat.le_add_right r 3)) h
      refine ⟨q + 1, ?_⟩
      rw [Nat.mul_add 4 q 1, Nat.mul_one, ← hq]

private theorem rem2_add_2 (a : Nat) : rem2 (a + 2) = rem2 a := rfl

private theorem rem2_add_mul2 (a q : Nat) : rem2 (a + 2 * q) = rem2 a := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_add 2 k 1, Nat.mul_one, ← Nat.add_assoc, rem2_add_2, ih]

private theorem rem2_add_left (a b : Nat) : rem2 (a + b) = rem2 (rem2 a + b) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    match a with
    | 0 => rfl
    | 1 => rfl
    | r + 2 =>
      rw [Nat.add_right_comm r 2 b, rem2_add_2]
      exact ih r (Nat.succ_le_succ (Nat.le_add_right r 1))

private theorem rem2_add_right (a b : Nat) : rem2 (a + b) = rem2 (a + rem2 b) := by
  rw [Nat.add_comm a b, rem2_add_left, Nat.add_comm]

private theorem rem2_lt (n : Nat) : rem2 n < 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | r + 2 => exact ih r (Nat.succ_le_succ (Nat.le_add_right r 1))

private theorem rem2_ne_succ (p : Nat) : rem2 (p + 1) ≠ rem2 p := by
  have hlt := rem2_lt p
  rw [rem2_add_left]
  match rem2 p, hlt with
  | 0, _ => decide
  | 1, _ => decide
  | n + 2, hv => exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hv (Nat.le_add_left 2 n)))

private theorem rem2_rem2 (n : Nat) : rem2 (rem2 n) = rem2 n := by
  have hlt := rem2_lt n
  match rem2 n, hlt with
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, hv => exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hv (Nat.le_add_left 2 m)))

private theorem rem2_eq0_dest (n : Nat) (h : rem2 n = 0) : ∃ q, n = 2 * q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨0, rfl⟩
    | 1 => cases h
    | r + 2 =>
      obtain ⟨q, hq⟩ := ih r (Nat.succ_le_succ (Nat.le_add_right r 1)) h
      refine ⟨q + 1, ?_⟩
      rw [Nat.mul_add 2 q 1, Nat.mul_one, ← hq]

private theorem rem3_add_3 (a : Nat) : rem3 (a + 3) = rem3 a := rfl

private theorem rem3_add_mul3 (a q : Nat) : rem3 (a + 3 * q) = rem3 a := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_add 3 k 1, Nat.mul_one, ← Nat.add_assoc, rem3_add_3, ih]

private theorem rem3_mul3_add (q a : Nat) : rem3 (3 * q + a) = rem3 a := by
  rw [Nat.add_comm]
  exact rem3_add_mul3 a q

private theorem rem3_mul3 (q : Nat) : rem3 (3 * q) = 0 := by
  have h := rem3_add_mul3 0 q
  rw [Nat.zero_add] at h
  exact h

private theorem rem3_eq_of_lt {n : Nat} (h : n < 3) : rem3 n = n :=
  match n, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | m + 3, hv => False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hv (Nat.le_add_left 3 m)))

/-! ### Original Upper Bound, 64 Base Seeds, and Periodic Extension (`m ≥ 5, n ≥ 1`) -/

private theorem mass_tot_one (a : List X) : mass (tot one a) = 10 * a.length := by
  induction a with
  | nil => rfl
  | cons u l ih =>
    change mass (plus (tot one l) (one u)) = 10 * l.length + 10
    rw [linear, ih, single]

private theorem mass_tot_two (b : List P) : mass (tot two b) + fees b ≤ 25 * b.length := by
  induction b with
  | nil => exact Nat.le_refl 0
  | cons p l ih =>
    change mass (plus (tot two l) (two p)) + (fees l + fine p) ≤ 25 * l.length + 25
    rw [linear, Nat.add_add_add_comm]
    exact Nat.add_le_add ih (paired p.1 p.2.1 p.2.2)

private theorem mul8_eq (k : Nat) :
    k * 8 = ((k + k) + (k + k)) + ((k + k) + (k + k)) := by
  rw [show (8 : Nat) = 4 + 4 from rfl, Nat.mul_add, show (4 : Nat) = 2 + 2 from rfl,
      Nat.mul_add, Nat.mul_two]

theorem upper (s : S) (a : List X) (b : List P) (k : Nat)
    (h : ∀ x, k ≤ cost s a b x) :
    k * 8 + fees b ≤ cap a.length b.length := by
  have H : ((k + k) + (k + k)) + ((k + k) + (k + k)) ≤ mass (cost s a b) := by
    unfold mass
    dsimp only
    apply Nat.add_le_add <;> apply Nat.add_le_add <;> apply Nat.add_le_add <;> exact h _
  rw [← mul8_eq] at H
  apply Nat.le_trans (Nat.add_le_add_right H _)
  unfold cost cap
  rw [linear, linear, spine, mass_tot_one, Nat.add_assoc (24 + _)]
  exact Nat.add_le_add_left (mass_tot_two b) _

def code : List Nat := [
  1821401, 14033624, 131474136, 1020596952, 7343162432, 58744357952, 517785766721, 4181912789568,
  13703896, 113124056, 1051267800, 8090708697, 58745299648, 469948572376, 4318244708928, 33455302844992,
  116464344, 1065937607, 7179672920, 58752833216, 522564705624, 3759632622144, 34545958199872, 280836558099008,
  931715800, 7239953112, 65267882712, 538419174744, 3759648871104, 30077111837248, 276367661404736, 2120878196831936,
  7453760216, 67146930904, 459096497496, 4307387194712, 30077597848256, 279570313599704, 2123618599614144, 17687526337191256,
  56409512664, 537445849816, 3676027002200, 33139468229336, 276368835524288, 2141143777457856, 15399424386178392, 141500213952552280,
  477316307672, 1923680267073, 33187501398744, 240651887490752, 2210976724465344, 17973547232442048, 123195398344449368, 1132001685582159192,
  4159964928728, 33503181495000, 240763286238912, 1925241140197056, 17687605489743552, 143788395056117440, 985562954558905688, 7903162583140841152]

def get : List Nat → Nat → Nat
  | [], _ => 0
  | h :: _, 0 => h
  | _ :: l, n + 1 => get l n

def readX : Nat → Nat → List X
  | 0, _ => []
  | k + 1, z => digit z :: readX k (z / 8)

def twin (u : X) : P := (u, u, true)

def seed (i j : X) : S × List X × List P :=
  let z := get code (8 * i.val + j.val)
  let s : S := ⟨z % 8, Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 8)) (by decide)⟩
  (s, readX (5 + i.val) (z / 8), (readX (1 + j.val) (z / 8 ^ (6 + i.val))).map twin)

theorem seeds : ∀ i j : X,
    let (s, a, b) := seed i j
    a.length = 5 + i.val ∧ b.length = 1 + j.val ∧
    let c := cap a.length b.length
    c < c / 8 * 8 + 8 ∧ ∀ x, c / 8 ≤ cost s a b x := by decide +kernel

def pad {α : Type} (u : X → α) (l : List α) : List α :=
  u (digit 7) :: u (digit 6) :: u (digit 5) :: u (digit 4) ::
  u (digit 3) :: u (digit 2) :: u (digit 1) :: u (digit 0) :: l

theorem extra {α : Type} (f : α → F) (u : X → α) (l : List α) (x : X) :
    tot f (pad u l) x = tot f l x + tot f (pad u []) x := by
  dsimp only [pad, tot, plus]
  rw [Nat.zero_add]
  repeat rw [Nat.add_assoc]

theorem rows : ∀ x : X,
    tot one (pad id []) x = 10 ∧ tot two (pad twin []) x = 25 := by decide +kernel

def Attains (m n k : Nat) : Prop :=
  ∃ (s : S) (a : List X) (b : List P),
    a.length = m ∧ b.length = n ∧ ∀ x, k ≤ cost s a b x

def Wins (m n : Nat) : Prop :=
  ∃ (s : S) (a : List X) (b : List P) (k : Nat),
    a.length = m ∧ b.length = n ∧ cap m n < k * 8 + 8 ∧ ∀ x, k ≤ cost s a b x

theorem attains_step_m {m n k : Nat} (h : Attains m n k) : Attains (m + 8) n (k + 10) := by
  obtain ⟨s, a, b, ha, hb, hx⟩ := h
  refine ⟨s, pad id a, b, congrArg (· + 8) ha, hb, fun x => ?_⟩
  unfold cost plus
  rw [extra, (rows x).1, ← Nat.add_assoc, Nat.add_right_comm _ 10]
  exact Nat.add_le_add_right (hx x) 10

theorem attains_step_n {m n k : Nat} (h : Attains m n k) : Attains m (n + 8) (k + 25) := by
  obtain ⟨s, a, b, ha, hb, hx⟩ := h
  refine ⟨s, a, pad twin b, ha, congrArg (· + 8) hb, fun x => ?_⟩
  unfold cost plus
  rw [extra, (rows x).2, ← Nat.add_assoc]
  exact Nat.add_le_add_right (hx x) 25

theorem step (m n : Nat) (h : Wins m n) : Wins (m + 8) n ∧ Wins m (n + 8) := by
  obtain ⟨s, a, b, k, ha, hb, hc, hx⟩ := h
  constructor
  · refine ⟨s, pad id a, b, k + 10, congrArg (· + 8) ha, hb, ?_, ?_⟩
    · unfold cap at *
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_right_comm _ (10 * 8),
          Nat.mul_comm (k + 10), Nat.mul_add 8, Nat.mul_comm 8 k, Nat.add_right_comm (k * 8)]
      exact Nat.add_lt_add_right hc 80
    · intro x
      unfold cost plus
      rw [extra, (rows x).1, ← Nat.add_assoc, Nat.add_right_comm _ 10]
      exact Nat.add_le_add_right (hx x) 10
  · refine ⟨s, a, pad twin b, k + 25, ha, congrArg (· + 8) hb, ?_, ?_⟩
    · unfold cap at *
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm (k + 25), Nat.mul_add 8,
          Nat.mul_comm 8 k, Nat.add_right_comm (k * 8)]
      exact Nat.add_lt_add_right hc 200
    · intro x
      unfold cost plus
      rw [extra, (rows x).2, ← Nat.add_assoc]
      exact Nat.add_le_add_right (hx x) 25

theorem period (Q : Nat → Prop) (base : ∀ i : X, Q i.val)
    (more : ∀ k, Q k → Q (k + 8)) (k : Nat) : Q k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact base (digit 0)
    | 1 => exact base (digit 1)
    | 2 => exact base (digit 2)
    | 3 => exact base (digit 3)
    | 4 => exact base (digit 4)
    | 5 => exact base (digit 5)
    | 6 => exact base (digit 6)
    | 7 => exact base (digit 7)
    | r + 8 => exact more r (ih r (Nat.succ_le_succ (Nat.le_add_right r 7)))

theorem sharp (m n : Nat) (hm : 5 ≤ m) (hn : 1 ≤ n) : Wins m n := by
  obtain ⟨r, hr⟩ := Nat.le.dest hm
  obtain ⟨t, ht⟩ := Nat.le.dest hn
  rw [← hr, ← ht]
  refine period (fun v => Wins (5 + v) (1 + t)) ?_ ?_ r
  · intro i
    refine period (fun v => Wins (5 + i.val) (1 + v)) ?_ ?_ t
    · intro j
      have h := seeds i j
      generalize seed i j = w at h
      obtain ⟨s, a, b⟩ := w
      obtain ⟨ha, hb, hc, hx⟩ := h
      refine ⟨s, a, b, cap a.length b.length / 8, ha, hb, ?_, hx⟩
      rw [← ha, ← hb]
      exact hc
    · exact fun _ h => (step _ _ h).2
  · exact fun _ h => (step _ _ h).1

/-! ## Complete Classification Across All `(m, n) ∈ ℕ²` (Zero Axioms) -/

def isException (m n : Nat) : Bool :=
  (n == 0 && rem4 m == 0) ||
  (m == 0 && 1 ≤ n && rem8 n == 0) ||
  (m == 1 && rem8 n == 7) ||
  (m == 0 && n == 2) ||
  (m == 1 && n == 6) ||
  (m == 2 && n == 5) ||
  (m == 3 && n == 2) ||
  (m == 4 && n == 8)

def exactF (m n : Nat) : Nat :=
  div8 (cap m n) - if isException m n then 1 else 0

/-! ### Part A: Rigidity (`fees b = 0`) and Exact Slack Decomposition (`rem ∈ {0, 1, 2}`) -/

private theorem fees_div3 (b : List P) : rem3 (fees b) = 0 := by
  induction b with
  | nil => rfl
  | cons p l ih =>
    change rem3 (fees l + fine p) = 0
    unfold fine
    split
    · rw [Nat.add_zero]; exact ih
    · rw [rem3_add_3]; exact ih

theorem rigidity_mod8 (s : S) (a : List X) (b : List P)
    (hrem : rem8 (cap a.length b.length) < 3)
    (h : ∀ x, div8 (cap a.length b.length) ≤ cost s a b x) :
    fees b = 0 := by
  have hu := upper s a b (div8 (cap a.length b.length)) h
  have hu' : div8 (cap a.length b.length) * 8 + fees b ≤
      div8 (cap a.length b.length) * 8 + rem8 (cap a.length b.length) := by
    rw [div8_add_rem8]
    exact hu
  have hle : fees b ≤ rem8 (cap a.length b.length) := add_le_cancel_left hu'
  have hlt : fees b < 3 := Nat.lt_of_le_of_lt hle hrem
  have hm := rem3_eq_of_lt hlt
  rw [fees_div3 b] at hm
  exact hm.symm

private theorem fine_zero_twin (p : P) (h : fine p = 0) : p = twin p.1 := by
  unfold fine at h
  split at h
  · rename_i hcond
    rcases p with ⟨u, v, e⟩
    dsimp only at hcond
    rcases hcond with ⟨huv, he⟩
    rw [← huv, he]
    rfl
  · exact absurd h (by decide)

private theorem mass_twin (u : X) : mass (two (twin u)) = 25 := by
  have h : ∀ v : X, mass (two (twin v)) = 25 := by decide +kernel
  exact h u

private theorem mass_tot_two_eq (b : List P) (hf : fees b = 0) :
    mass (tot two b) = 25 * b.length := by
  induction b with
  | nil => rfl
  | cons p l ih =>
    change fees l + fine p = 0 at hf
    have hfl : fees l = 0 := Nat.eq_zero_of_add_eq_zero_right hf
    have hfp : fine p = 0 := Nat.eq_zero_of_add_eq_zero_left hf
    change mass (plus (tot two l) (two p)) = 25 * l.length + 25
    rw [linear, ih hfl, fine_zero_twin p hfp, mass_twin]

private theorem mass_cost_eq_cap (s : S) (a : List X) (b : List P) (hf : fees b = 0) :
    mass (cost s a b) = cap a.length b.length := by
  unfold cost cap
  rw [linear, linear, spine, mass_tot_one, mass_tot_two_eq b hf]

def bump (x0 x : X) : Nat := if x = x0 then 1 else 0

private theorem mass_ge_add_one (f : F) (k : Nat) (x0 : X)
    (hle : ∀ x, k ≤ f x) (hgt : k + 1 ≤ f x0) :
    k * 8 + 1 ≤ mass f := by
  rcases x0 with ⟨v, hv⟩
  have h0 := hle (digit 0); have h1 := hle (digit 1)
  have h2 := hle (digit 2); have h3 := hle (digit 3)
  have h4 := hle (digit 4); have h5 := hle (digit 5)
  have h6 := hle (digit 6); have h7 := hle (digit 7)
  unfold mass
  dsimp only
  rw [mul8_eq]
  match v with
  | 0 =>
    have H := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hgt h1) (Nat.add_le_add h2 h3))
      (Nat.add_le_add (Nat.add_le_add h4 h5) (Nat.add_le_add h6 h7))
    rw [Nat.add_right_comm k 1 k, Nat.add_right_comm (k + k) 1, Nat.add_right_comm ((k + k) + (k + k)) 1] at H
    exact H
  | 1 =>
    have H := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 hgt) (Nat.add_le_add h2 h3))
      (Nat.add_le_add (Nat.add_le_add h4 h5) (Nat.add_le_add h6 h7))
    rw [← Nat.add_assoc k k 1, Nat.add_right_comm (k + k) 1, Nat.add_right_comm ((k + k) + (k + k)) 1] at H
    exact H
  | 2 =>
    have H := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) (Nat.add_le_add hgt h3))
      (Nat.add_le_add (Nat.add_le_add h4 h5) (Nat.add_le_add h6 h7))
    rw [Nat.add_right_comm k 1 k, ← Nat.add_assoc (k + k) (k + k) 1, Nat.add_right_comm ((k + k) + (k + k)) 1] at H
    exact H
  | 3 =>
    have H := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) (Nat.add_le_add h2 hgt))
      (Nat.add_le_add (Nat.add_le_add h4 h5) (Nat.add_le_add h6 h7))
    rw [← Nat.add_assoc k k 1, ← Nat.add_assoc (k + k) (k + k) 1, Nat.add_right_comm ((k + k) + (k + k)) 1] at H
    exact H
  | 4 =>
    have H := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) (Nat.add_le_add h2 h3))
      (Nat.add_le_add (Nat.add_le_add hgt h5) (Nat.add_le_add h6 h7))
    rw [Nat.add_right_comm k 1 k, Nat.add_right_comm (k + k) 1, ← Nat.add_assoc ((k + k) + (k + k))] at H
    exact H
  | 5 =>
    have H := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) (Nat.add_le_add h2 h3))
      (Nat.add_le_add (Nat.add_le_add h4 hgt) (Nat.add_le_add h6 h7))
    rw [← Nat.add_assoc k k 1, Nat.add_right_comm (k + k) 1, ← Nat.add_assoc ((k + k) + (k + k))] at H
    exact H
  | 6 =>
    have H := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) (Nat.add_le_add h2 h3))
      (Nat.add_le_add (Nat.add_le_add h4 h5) (Nat.add_le_add hgt h7))
    rw [Nat.add_right_comm k 1 k, ← Nat.add_assoc (k + k) (k + k) 1, ← Nat.add_assoc ((k + k) + (k + k))] at H
    exact H
  | 7 =>
    have H := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) (Nat.add_le_add h2 h3))
      (Nat.add_le_add (Nat.add_le_add h4 h5) (Nat.add_le_add h6 hgt))
    rw [← Nat.add_assoc k k 1, ← Nat.add_assoc (k + k) (k + k) 1, ← Nat.add_assoc ((k + k) + (k + k))] at H
    exact H
  | _ + 8 => exact False.elim (fin8_impossible hv)

private theorem const_of_mass_eq (f : F) (k : Nat)
    (hle : ∀ x, k ≤ f x) (hm : mass f = k * 8) :
    ∀ x, f x = k := by
  intro x
  match Nat.eq_or_lt_of_le (hle x) with
  | .inl e => exact e.symm
  | .inr lt =>
    have hge := mass_ge_add_one f k x hle lt
    rw [hm] at hge
    exact False.elim (Nat.not_succ_le_self (k * 8) hge)

private theorem exists_gt_of_mass_gt (f : F) (k : Nat)
    (hle : ∀ x, k ≤ f x) (hm : k * 8 < mass f) :
    ∃ x0 : X, k + 1 ≤ f x0 := by
  have stepX (x : X) : f x = k ∨ k + 1 ≤ f x :=
    match Nat.eq_or_lt_of_le (hle x) with
    | .inl e => .inl e.symm
    | .inr lt => .inr lt
  match stepX (digit 0) with
  | .inr g => exact ⟨digit 0, g⟩
  | .inl e0 =>
    match stepX (digit 1) with
    | .inr g => exact ⟨digit 1, g⟩
    | .inl e1 =>
      match stepX (digit 2) with
      | .inr g => exact ⟨digit 2, g⟩
      | .inl e2 =>
        match stepX (digit 3) with
        | .inr g => exact ⟨digit 3, g⟩
        | .inl e3 =>
          match stepX (digit 4) with
          | .inr g => exact ⟨digit 4, g⟩
          | .inl e4 =>
            match stepX (digit 5) with
            | .inr g => exact ⟨digit 5, g⟩
            | .inl e5 =>
              match stepX (digit 6) with
              | .inr g => exact ⟨digit 6, g⟩
              | .inl e6 =>
                match stepX (digit 7) with
                | .inr g => exact ⟨digit 7, g⟩
                | .inl e7 =>
                  have hmass : mass f = k * 8 := by
                    unfold mass
                    dsimp only
                    rw [e0, e1, e2, e3, e4, e5, e6, e7, ← mul8_eq]
                  rw [hmass] at hm
                  exact False.elim (Nat.lt_irrefl _ hm)

private theorem mass_bump (x0 : X) : mass (bump x0) = 1 := by
  have h : ∀ x : X, mass (bump x) = 1 := by decide +kernel
  exact h x0

private theorem peel_one (f : F) (k : Nat) (x0 : X)
    (hle : ∀ x, k ≤ f x) (hgt : k + 1 ≤ f x0) :
    let g : F := fun x => f x - bump x0 x
    (∀ x, k ≤ g x) ∧ (∀ x, f x = g x + bump x0 x) ∧ mass f = mass g + 1 := by
  intro g
  have hge : ∀ x, k ≤ g x := by
    intro x
    dsimp only [g, bump]
    split
    · rename_i heq
      rw [heq]
      exact le_sub_1_of_lt hgt
    · rw [Nat.sub_zero]
      exact hle x
  have hsum : ∀ x, f x = g x + bump x0 x := by
    intro x
    dsimp only [g, bump]
    split
    · rename_i heq
      rw [heq]
      exact (sub_add_1_cancel (Nat.le_trans (Nat.le_add_left 1 k) hgt)).symm
    · rw [Nat.sub_zero, Nat.add_zero]
  have hmass : mass f = mass g + 1 := by
    have hf : mass f = mass (plus g (bump x0)) := by
      unfold mass plus
      dsimp only
      rw [hsum (digit 0), hsum (digit 1), hsum (digit 2), hsum (digit 3),
          hsum (digit 4), hsum (digit 5), hsum (digit 6), hsum (digit 7)]
    rw [hf, linear, mass_bump]
  exact ⟨hge, hsum, hmass⟩

private theorem rem1_decomp (f : F) (k : Nat)
    (hle : ∀ x, k ≤ f x) (hm : mass f = k * 8 + 1) :
    ∃ x0 : X, ∀ x, f x = k + bump x0 x := by
  have hlt : k * 8 < mass f := by rw [hm]; exact Nat.lt_succ_self _
  obtain ⟨x0, hgt⟩ := exists_gt_of_mass_gt f k hle hlt
  obtain ⟨hg, hsum, hmg⟩ := peel_one f k x0 hle hgt
  rw [hm] at hmg
  have hmg0 : mass (fun x => f x - bump x0 x) = k * 8 := add_cancel_right hmg.symm
  have hconst := const_of_mass_eq (fun x => f x - bump x0 x) k hg hmg0
  refine ⟨x0, fun x => ?_⟩
  rw [hsum x]
  dsimp only
  rw [hconst x]

private theorem rem2_decomp (f : F) (k : Nat)
    (hle : ∀ x, k ≤ f x) (hm : mass f = k * 8 + 2) :
    ∃ x1 x2 : X, ∀ x, f x = k + bump x1 x + bump x2 x := by
  have hlt : k * 8 < mass f := by
    rw [hm]
    exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  obtain ⟨x1, hgt⟩ := exists_gt_of_mass_gt f k hle hlt
  obtain ⟨hg, hsum, hmg⟩ := peel_one f k x1 hle hgt
  rw [hm] at hmg
  have hmg1 : mass (fun x => f x - bump x1 x) = k * 8 + 1 := add_cancel_right hmg.symm
  obtain ⟨x2, h2⟩ := rem1_decomp (fun x => f x - bump x1 x) k hg hmg1
  refine ⟨x1, x2, fun x => ?_⟩
  rw [hsum x]
  dsimp only
  rw [h2 x, Nat.add_right_comm]

/-! ### Part B: Infinite Family 1 (`n = 0`, `m` even) — Mod-2 Parity Lock -/

private def pop (x : X) : Nat := rem2 (bit x.val 0 + bit x.val 1 + bit x.val 2)

private theorem core_mod2 : ∀ s : S, ∀ x : X,
    rem2 (core s x) = rem2 (core s (digit 0) + pop x) := by decide +kernel

private theorem one_mod2 : ∀ u x : X,
    rem2 (one u x) = rem2 (one u (digit 0) + pop x) := by decide +kernel

private theorem tot_one_mod2 (a : List X) (x : X) :
    rem2 (tot one a x) = rem2 (tot one a (digit 0) + a.length * pop x) := by
  induction a with
  | nil =>
    dsimp only [tot, List.length]
    rw [Nat.zero_mul]
  | cons u l ih =>
    change rem2 (tot one l x + one u x) =
      rem2 ((tot one l (digit 0) + one u (digit 0)) + (l.length + 1) * pop x)
    rw [rem2_add_left, ih, ← rem2_add_left, rem2_add_right, one_mod2, ← rem2_add_right,
        add_mul_z, Nat.one_mul, Nat.add_add_add_comm]

private theorem le_succ_of_ne_rem2 {k v : Nat} (hle : k ≤ v) (hne : rem2 v ≠ rem2 k) :
    k + 1 ≤ v :=
  match Nat.eq_or_lt_of_le hle with
  | .inl e => False.elim (hne (congrArg rem2 e.symm))
  | .inr lt => lt

private theorem block4_a (k : Nat) :
    (k + (k + 1)) + ((k + 1) + k) = ((k + k) + (k + k)) + 2 := by
  rw [← Nat.add_assoc k k 1, Nat.add_right_comm k 1 k,
      Nat.add_add_add_comm (k + k) 1 (k + k) 1]

private theorem block4_b (k : Nat) :
    ((k + 1) + k) + (k + (k + 1)) = ((k + k) + (k + k)) + 2 := by
  rw [Nat.add_right_comm k 1 k, ← Nat.add_assoc k k 1,
      Nat.add_add_add_comm (k + k) 1 (k + k) 1]

/-- Parity-lock upper bound for `K_4 ∨ m K_1` when `m` is even: `8*k + 4 ≤ 24 + 10*m`. -/
theorem upper_n0_even (s : S) (a : List X) (k : Nat)
    (heven : rem2 a.length = 0)
    (h : ∀ x, k ≤ cost s a [] x) :
    k * 8 + 4 ≤ cap a.length 0 := by
  obtain ⟨half, hlen⟩ := rem2_eq0_dest a.length heven
  let p := rem2 (core s (digit 0) + tot one a (digit 0))
  have hpar : ∀ x : X, rem2 (cost s a [] x) = rem2 (p + pop x) := by
    intro x
    change rem2 ((core s x + tot one a x) + 0) = rem2 (p + pop x)
    rw [Nat.add_zero, rem2_add_left, core_mod2, ← rem2_add_left,
        rem2_add_right, tot_one_mod2, ← rem2_add_right,
        hlen, mul_assoc_z, Nat.add_right_comm (core s (digit 0)),
        ← Nat.add_assoc (core s (digit 0)),
        Nat.add_right_comm (core s (digit 0) + tot one a (digit 0)) (2 * _),
        rem2_add_mul2]
    dsimp only [p]
    exact rem2_add_left _ _
  have hmass : mass (cost s a []) = cap a.length 0 :=
    mass_cost_eq_cap s a [] rfl
  rw [← hmass]
  have h0 := h (digit 0); have h1 := h (digit 1)
  have h2 := h (digit 2); have h3 := h (digit 3)
  have h4 := h (digit 4); have h5 := h (digit 5)
  have h6 := h (digit 6); have h7 := h (digit 7)
  have hev_p : ∀ x : X, pop x = 0 → rem2 (cost s a [] x) = p := by
    intro x hx
    rw [hpar x, hx, Nat.add_zero]
    exact rem2_rem2 _
  have hodd_p : ∀ x : X, pop x = 1 → rem2 (cost s a [] x) = rem2 (p + 1) := by
    intro x hx
    rw [hpar x, hx]
  unfold mass
  dsimp only
  have h4k : k * 8 + 4 =
      ((k + (k + 1)) + ((k + 1) + k)) + (((k + 1) + k) + (k + (k + 1))) := by
    rw [block4_a, block4_b, Nat.add_add_add_comm, ← mul8_eq]
  have h4k' : k * 8 + 4 =
      (((k + 1) + k) + (k + (k + 1))) + ((k + (k + 1)) + ((k + 1) + k)) := by
    rw [block4_a, block4_b, Nat.add_add_add_comm, ← mul8_eq]
  match hpk : (p == rem2 k) with
  | true =>
    have heq : p = rem2 k := Nat.eq_of_beq_eq_true hpk
    have hp2 : rem2 p = p := rem2_rem2 _
    have hne : rem2 (p + 1) ≠ p := fun e => rem2_ne_succ p (e.trans hp2.symm)
    have g1 : k + 1 ≤ cost s a [] (digit 1) :=
      le_succ_of_ne_rem2 h1 (by rw [hodd_p (digit 1) rfl, ← heq]; exact hne)
    have g2 : k + 1 ≤ cost s a [] (digit 2) :=
      le_succ_of_ne_rem2 h2 (by rw [hodd_p (digit 2) rfl, ← heq]; exact hne)
    have g4 : k + 1 ≤ cost s a [] (digit 4) :=
      le_succ_of_ne_rem2 h4 (by rw [hodd_p (digit 4) rfl, ← heq]; exact hne)
    have g7 : k + 1 ≤ cost s a [] (digit 7) :=
      le_succ_of_ne_rem2 h7 (by rw [hodd_p (digit 7) rfl, ← heq]; exact hne)
    rw [h4k]
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add h0 g1) (Nat.add_le_add g2 h3))
      (Nat.add_le_add (Nat.add_le_add g4 h5) (Nat.add_le_add h6 g7))
  | false =>
    have hne : p ≠ rem2 k := nat_ne_of_beq_false hpk
    have g0 : k + 1 ≤ cost s a [] (digit 0) :=
      le_succ_of_ne_rem2 h0 (by rw [hev_p (digit 0) rfl]; exact hne)
    have g3 : k + 1 ≤ cost s a [] (digit 3) :=
      le_succ_of_ne_rem2 h3 (by rw [hev_p (digit 3) rfl]; exact hne)
    have g5 : k + 1 ≤ cost s a [] (digit 5) :=
      le_succ_of_ne_rem2 h5 (by rw [hev_p (digit 5) rfl]; exact hne)
    have g6 : k + 1 ≤ cost s a [] (digit 6) :=
      le_succ_of_ne_rem2 h6 (by rw [hev_p (digit 6) rfl]; exact hne)
    rw [h4k']
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add g0 h1) (Nat.add_le_add h2 g3))
      (Nat.add_le_add (Nat.add_le_add h4 g5) (Nat.add_le_add g6 h7))

theorem upper_n0_mod4 (s : S) (a : List X) (k : Nat)
    (h4 : rem4 a.length = 0) (h : ∀ x, k ≤ cost s a [] x) :
    k ≤ div8 (cap a.length 0) - 1 := by
  obtain ⟨q, hq⟩ := rem4_eq0_dest a.length h4
  have heven : rem2 a.length = 0 := by
    rw [hq, show (4 : Nat) = 2 * 2 from rfl, mul_assoc_z]
    have h0 := rem2_add_mul2 0 (2 * q)
    rw [Nat.zero_add] at h0
    exact h0
  have hu := upper_n0_even s a k heven h
  have hcap : cap a.length 0 = 8 * (3 + 5 * q) := by
    unfold cap
    rw [Nat.mul_zero, Nat.add_zero, hq, Nat.mul_add, ← mul_assoc_z, ← mul_assoc_z]
  have hrem : rem8 (cap a.length 0) = 0 := by
    rw [hcap]
    exact rem8_mul8 _
  have hdiv : cap a.length 0 = div8 (cap a.length 0) * 8 := by
    have hd := div8_add_rem8 (cap a.length 0)
    rw [hrem, Nat.add_zero] at hd
    exact hd.symm
  have hlt : k * 8 < cap a.length 0 :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) hu
  rw [hdiv] at hlt
  exact le_sub_1_of_lt (lt_of_mul_right_z hlt)

/-! ### Part C: Distance-2 Neighbourhood `N_2(u)` Inversion Identity & Mod-3 Obstructions -/

def n2 (u : X) (f : F) : Nat :=
  match u.val with
  | 0 => f (digit 3) + f (digit 5) + f (digit 6)
  | 1 => f (digit 2) + f (digit 4) + f (digit 7)
  | 2 => f (digit 1) + f (digit 4) + f (digit 7)
  | 3 => f (digit 0) + f (digit 5) + f (digit 6)
  | 4 => f (digit 1) + f (digit 2) + f (digit 7)
  | 5 => f (digit 0) + f (digit 3) + f (digit 6)
  | 6 => f (digit 0) + f (digit 3) + f (digit 5)
  | _ => f (digit 1) + f (digit 2) + f (digit 4)

theorem n2_linear (u : X) (f g : F) : n2 u (plus f g) = n2 u f + n2 u g := by
  have t (a b c : X) :
      ((f a + g a) + (f b + g b)) + (f c + g c) =
      (f a + f b + f c) + (g a + g b + g c) := by
    rw [Nat.add_add_add_comm (f a), Nat.add_add_add_comm (f a + f b)]
  rcases u with ⟨v, hv⟩
  match v with
  | 0 => exact t _ _ _
  | 1 => exact t _ _ _
  | 2 => exact t _ _ _
  | 3 => exact t _ _ _
  | 4 => exact t _ _ _
  | 5 => exact t _ _ _
  | 6 => exact t _ _ _
  | 7 => exact t _ _ _
  | _ + 8 => exact False.elim (fin8_impossible hv)

theorem n2_congr (u : X) {f g : F} (h : ∀ x, f x = g x) : n2 u f = n2 u g := by
  rcases u with ⟨v, hv⟩
  match v with
  | 0 => change f (digit 3) + f (digit 5) + f (digit 6) = g (digit 3) + g (digit 5) + g (digit 6); rw [h, h, h]
  | 1 => change f (digit 2) + f (digit 4) + f (digit 7) = g (digit 2) + g (digit 4) + g (digit 7); rw [h, h, h]
  | 2 => change f (digit 1) + f (digit 4) + f (digit 7) = g (digit 1) + g (digit 4) + g (digit 7); rw [h, h, h]
  | 3 => change f (digit 0) + f (digit 5) + f (digit 6) = g (digit 0) + g (digit 5) + g (digit 6); rw [h, h, h]
  | 4 => change f (digit 1) + f (digit 2) + f (digit 7) = g (digit 1) + g (digit 2) + g (digit 7); rw [h, h, h]
  | 5 => change f (digit 0) + f (digit 3) + f (digit 6) = g (digit 0) + g (digit 3) + g (digit 6); rw [h, h, h]
  | 6 => change f (digit 0) + f (digit 3) + f (digit 5) = g (digit 0) + g (digit 3) + g (digit 5); rw [h, h, h]
  | 7 => change f (digit 1) + f (digit 2) + f (digit 4) = g (digit 1) + g (digit 2) + g (digit 4); rw [h, h, h]
  | _ + 8 => exact False.elim (fin8_impossible hv)

theorem n2_const (u : X) (k : Nat) : n2 u (fun _ => k) = 3 * k := by
  have h3 : k + k + k = 3 * k := by
    rw [show (3 : Nat) = 1 + 1 + 1 from rfl, add_mul_z, add_mul_z, Nat.one_mul]
  rcases u with ⟨v, hv⟩
  match v with
  | 0 => exact h3
  | 1 => exact h3
  | 2 => exact h3
  | 3 => exact h3
  | 4 => exact h3
  | 5 => exact h3
  | 6 => exact h3
  | 7 => exact h3
  | _ + 8 => exact False.elim (fin8_impossible hv)

/-- Magic `N_2(u)` inversion identity for twin paired pages: `∑_{x ∈ N_2(u)} B_25[v][x] = 9 + 3 δ_{u,v}`. -/
theorem n2_twin : ∀ u v : X,
    n2 u (two (twin v)) = 9 + if u = v then 3 else 0 := by decide +kernel

theorem n2_tot_two_exact (u : X) (b : List P) (hf : fees b = 0) :
    ∃ d : Nat, n2 u (tot two b) = 9 * b.length + 3 * d := by
  induction b with
  | nil =>
    refine ⟨0, ?_⟩
    change n2 u (fun _ => 0) = 0
    rw [n2_const, Nat.mul_zero]
  | cons p l ih =>
    change fees l + fine p = 0 at hf
    have hfl : fees l = 0 := Nat.eq_zero_of_add_eq_zero_right hf
    have hfp : fine p = 0 := Nat.eq_zero_of_add_eq_zero_left hf
    obtain ⟨dl, hdl⟩ := ih hfl
    have htw := fine_zero_twin p hfp
    have hp2 := n2_twin u p.1
    rw [← htw] at hp2
    split at hp2
    · refine ⟨dl + 1, ?_⟩
      change n2 u (plus (tot two l) (two p)) = 9 * (l.length + 1) + 3 * (dl + 1)
      rw [n2_linear, hdl, hp2, Nat.mul_add 9, Nat.mul_one, Nat.mul_add 3, Nat.mul_one,
          Nat.add_add_add_comm]
    · refine ⟨dl, ?_⟩
      change n2 u (plus (tot two l) (two p)) = 9 * (l.length + 1) + 3 * dl
      rw [n2_linear, hdl, hp2, Nat.add_zero, Nat.mul_add 9, Nat.mul_one,
          Nat.add_right_comm (9 * l.length)]

/-- Unified `N_2(u)` obstruction: when `fees b = 0`, the `(core + tot one)` `N_2`-sum is
    bounded above by `n2 u (cost) - 9*n` and congruent to `n2 u (cost)` modulo 3 for all `u`. -/
theorem n2_obstruction (s : S) (a : List X) (b : List P) (hf : fees b = 0) (u : X) :
    n2 u (core s) + n2 u (tot one a) + 9 * b.length ≤ n2 u (cost s a b) ∧
    rem3 (n2 u (core s) + n2 u (tot one a)) = rem3 (n2 u (cost s a b)) := by
  obtain ⟨d, hd⟩ := n2_tot_two_exact u b hf
  have hc : n2 u (cost s a b) = (n2 u (core s) + n2 u (tot one a)) + 9 * b.length + 3 * d := by
    unfold cost
    rw [n2_linear, n2_linear, hd, ← Nat.add_assoc]
  constructor
  · rw [hc]
    exact Nat.le_add_right _ _
  · rw [hc, Nat.add_assoc (n2 u (core s) + n2 u (tot one a)),
        show 9 * b.length + 3 * d = 3 * (3 * b.length + d) by
          rw [Nat.mul_add, ← mul_assoc_z],
        rem3_add_mul3]

private def findBad8 (P : X → Bool) : X :=
  if P (digit 0) then digit 0
  else if P (digit 1) then digit 1
  else if P (digit 2) then digit 2
  else if P (digit 3) then digit 3
  else if P (digit 4) then digit 4
  else if P (digit 5) then digit 5
  else if P (digit 6) then digit 6
  else digit 7

private theorem n2_core_not_all_mod3_w :
    ∀ s : S,
      let u := findBad8 (fun u => rem3 (n2 u (core s)) != 0)
      rem3 (n2 u (core s)) ≠ 0 := by decide +kernel

private theorem n2_core_not_all_mod3 (s : S) :
    ∃ u : X, rem3 (n2 u (core s)) ≠ 0 :=
  ⟨_, n2_core_not_all_mod3_w s⟩

private theorem n2_m1_not_all_mod3_w :
    ∀ (s : S) (v x0 : X),
      let u := findBad8 (fun u => rem3 (n2 u (core s) + n2 u (one v)) != rem3 (n2 u (bump x0)))
      rem3 (n2 u (core s) + n2 u (one v)) ≠ rem3 (n2 u (bump x0)) := by decide +kernel

private theorem n2_m1_not_all_mod3 (s : S) (v x0 : X) :
    ∃ u : X, rem3 (n2 u (core s) + n2 u (one v)) ≠ rem3 (n2 u (bump x0)) :=
  ⟨_, n2_m1_not_all_mod3_w s v x0⟩

private theorem upper_div8 (s : S) (a : List X) (b : List P) (k : Nat)
    (h : ∀ x, k ≤ cost s a b x) : k ≤ div8 (cap a.length b.length) := by
  have hu := upper s a b k h
  have hle : k * 8 ≤ cap a.length b.length := Nat.le_trans (Nat.le_add_right _ _) hu
  have hlt : k * 8 < (div8 (cap a.length b.length) + 1) * 8 := by
    rw [add_mul_z, Nat.one_mul]
    exact Nat.lt_of_le_of_lt hle (div8_floor (cap a.length b.length)).2
  exact Nat.le_of_lt_succ (lt_of_mul_right_z hlt)

/-- Infinite family 2 (`m = 0, n = 8t, t ≥ 1`): mod-3 `N_2(u)` obstruction forces `k ≤ div8 cap - 1`. -/
theorem upper_m0_mod8 (s : S) (b : List P) (k : Nat)
    (hn : rem8 b.length = 0) (h : ∀ x, k ≤ cost s [] b x) :
    k ≤ div8 (cap 0 b.length) - 1 := by
  obtain ⟨q, hq⟩ := rem8_eq0_dest b.length hn
  have hcap : cap 0 b.length = 8 * (3 + 25 * q) := by
    unfold cap
    rw [Nat.mul_zero, Nat.add_zero, hq, Nat.mul_add, ← mul_assoc_z,
        Nat.mul_comm 25 8, mul_assoc_z]
  have hrem0 : rem8 (cap 0 b.length) = 0 := by rw [hcap]; exact rem8_mul8 _
  have htop : k ≤ div8 (cap 0 b.length) := upper_div8 s [] b k h
  match Nat.eq_or_lt_of_le htop with
  | .inr lt => exact le_sub_1_of_lt lt
  | .inl heq =>
    exfalso
    rw [heq] at h
    have hf : fees b = 0 :=
      rigidity_mod8 s [] b (show rem8 (cap 0 b.length) < 3 by rw [hrem0]; decide) h
    have hmc : mass (cost s [] b) = div8 (cap 0 b.length) * 8 := by
      rw [mass_cost_eq_cap s [] b hf]
      have hd := div8_add_rem8 (cap 0 b.length)
      rw [hrem0, Nat.add_zero] at hd
      exact hd.symm
    have hconst := const_of_mass_eq (cost s [] b) (div8 (cap 0 b.length)) h hmc
    obtain ⟨u, hu⟩ := n2_core_not_all_mod3 s
    have hmod := (n2_obstruction s [] b hf u).2
    have hnil : n2 u (tot one []) = 0 := by
      change n2 u (fun _ => 0) = 0
      rw [n2_const, Nat.mul_zero]
    rw [hnil, Nat.add_zero, n2_congr u hconst, n2_const, rem3_mul3] at hmod
    exact hu hmod

/-- Infinite family 3 (`m = 1, n = 8t + 7`): multiplicative mod-3 `N_2(u)` obstruction. -/
theorem upper_m1_mod8_7 (s : S) (v : X) (b : List P) (k : Nat)
    (hn : rem8 b.length = 7) (h : ∀ x, k ≤ cost s [v] b x) :
    k ≤ div8 (cap 1 b.length) - 1 := by
  obtain ⟨q, hq⟩ := rem8_eq7_dest b.length hn
  have hcap : cap 1 b.length = 1 + 8 * (26 + 25 * q) := by
    unfold cap
    rw [Nat.mul_one, hq, Nat.mul_add, ← Nat.add_assoc,
        Nat.mul_add 8, ← mul_assoc_z, Nat.mul_comm 25 8, mul_assoc_z]
    rw [show 24 + 10 + 8 * (25 * q) + 25 * 7 =
          (24 + 10 + 25 * 7) + 8 * (25 * q) by
            rw [Nat.add_right_comm _ (8 * _)]]
    rw [show (24 + 10 + 25 * 7 : Nat) = 1 + 8 * 26 from rfl, Nat.add_assoc]
  have hrem1 : rem8 (cap 1 b.length) = 1 := by
    rw [hcap, rem8_add_mul8]
    rfl
  have htop : k ≤ div8 (cap 1 b.length) := upper_div8 s [v] b k h
  match Nat.eq_or_lt_of_le htop with
  | .inr lt => exact le_sub_1_of_lt lt
  | .inl heq =>
    exfalso
    rw [heq] at h
    have hf : fees b = 0 :=
      rigidity_mod8 s [v] b (show rem8 (cap 1 b.length) < 3 by rw [hrem1]; decide) h
    have hmc : mass (cost s [v] b) = div8 (cap 1 b.length) * 8 + 1 := by
      rw [mass_cost_eq_cap s [v] b hf]
      have hd := div8_add_rem8 (cap 1 b.length)
      rw [hrem1] at hd
      exact hd.symm
    obtain ⟨x0, hx0⟩ := rem1_decomp (cost s [v] b) (div8 (cap 1 b.length)) h hmc
    obtain ⟨u, hu⟩ := n2_m1_not_all_mod3 s v x0
    have hmod := (n2_obstruction s [v] b hf u).2
    have hone : n2 u (tot one [v]) = n2 u (one v) := by
      change n2 u (plus (fun _ => 0) (one v)) = n2 u (one v)
      rw [n2_linear, n2_const, Nat.mul_zero, Nat.zero_add]
    have hrhs : n2 u (cost s [v] b) = 3 * div8 (cap 1 b.length) + n2 u (bump x0) := by
      have hpeq : ∀ x, cost s [v] b x = plus (fun _ => div8 (cap 1 b.length)) (bump x0) x := hx0
      rw [n2_congr u hpeq, n2_linear, n2_const]
    rw [hone, hrhs, rem3_mul3_add] at hmod
    exact hu hmod

/-! ### Part D: Spine Switching Normalisation & Five Sporadic Boundary Obstructions -/

private def xor3 (a b : X) : X :=
  digit (((bit a.val 0 + bit b.val 0) % 2) +
         2 * ((bit a.val 1 + bit b.val 1) % 2) +
         4 * ((bit a.val 2 + bit b.val 2) % 2))

private def sMask (s : S) : X := digit (s.val / 8)

private def sNorm (s : S) : X :=
  let t := sMask s
  digit (((bit s.val 0 + bit t.val 0 + bit t.val 1) % 2) +
         2 * ((bit s.val 1 + bit t.val 0 + bit t.val 2) % 2) +
         4 * ((bit s.val 2 + bit t.val 1 + bit t.val 2) % 2))

private def sEmb (x : X) : S := ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩

private theorem n2_core_norm : ∀ s : S, ∀ u : X,
    n2 (xor3 u (sMask s)) (core s) = n2 u (core (sEmb (sNorm s))) := by decide +kernel

private theorem n2_one_shift : ∀ v t u : X,
    n2 (xor3 u t) (one v) = n2 u (one (xor3 v t)) := by decide +kernel

private theorem n2_bump_shift : ∀ x0 t u : X,
    n2 (xor3 u t) (bump x0) = n2 u (bump (xor3 x0 t)) := by decide +kernel

private def insertX (x : X) : List X → List X
  | [] => [x]
  | y :: l => if x.val ≤ y.val then x :: y :: l else y :: insertX x l

private def sortX : List X → List X
  | [] => []
  | x :: l => insertX x (sortX l)

private theorem insertX_len (x : X) (l : List X) : (insertX x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    unfold insertX
    split
    · rfl
    · exact congrArg Nat.succ ih

private theorem sortX_len (l : List X) : (sortX l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    unfold sortX
    rw [insertX_len, ih]
    rfl

private theorem n2_tot_one_insertX (u x : X) (l : List X) :
    n2 u (tot one (insertX x l)) = n2 u (tot one l) + n2 u (one x) := by
  induction l with
  | nil =>
    change n2 u (plus (fun _ => 0) (one x)) = n2 u (fun _ => 0) + n2 u (one x)
    rw [n2_linear]
  | cons y tl ih =>
    unfold insertX
    split
    · change n2 u (plus (plus (tot one tl) (one y)) (one x)) =
        n2 u (plus (tot one tl) (one y)) + n2 u (one x)
      rw [n2_linear]
    · change n2 u (plus (tot one (insertX x tl)) (one y)) =
        n2 u (plus (tot one tl) (one y)) + n2 u (one x)
      rw [n2_linear, ih, n2_linear, Nat.add_right_comm]

private theorem n2_tot_one_sortX (u : X) (l : List X) :
    n2 u (tot one (sortX l)) = n2 u (tot one l) := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    change n2 u (tot one (insertX x (sortX tl))) = n2 u (plus (tot one tl) (one x))
    rw [n2_tot_one_insertX, ih, n2_linear]

private def IsSorted : List X → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => x.val ≤ y.val ∧ IsSorted (y :: l)

private theorem insertX_sorted (x : X) (l : List X) (h : IsSorted l) :
    IsSorted (insertX x l) := by
  induction l with
  | nil => trivial
  | cons y tl ih =>
    unfold insertX
    split
    · rename_i hle
      exact ⟨hle, h⟩
    · rename_i hnot
      have hgt : y.val ≤ x.val :=
        match Nat.le_total x.val y.val with
        | .inl hxy => False.elim (hnot hxy)
        | .inr hyx => hyx
      cases tl with
      | nil => exact ⟨hgt, trivial⟩
      | cons z tl2 =>
        obtain ⟨hyz, hz⟩ := h
        have ih' := ih hz
        unfold insertX at ih'
        unfold insertX
        split
        · rename_i hxz
          split at ih'
          · exact ⟨hgt, ih'⟩
          · rename_i hnxz; exact False.elim (hnxz hxz)
        · rename_i hnxz
          split at ih'
          · rename_i hxz; exact False.elim (hnxz hxz)
          · exact ⟨hyz, ih'⟩

private theorem sortX_sorted (l : List X) : IsSorted (sortX l) := by
  induction l with
  | nil => trivial
  | cons x tl ih => exact insertX_sorted x (sortX tl) ih

private theorem n2_tot_one_map_shift (t u : X) (l : List X) :
    n2 (xor3 u t) (tot one l) = n2 u (tot one (l.map (fun v => xor3 v t))) := by
  induction l with
  | nil =>
    rw [List.map_nil]
    change n2 (xor3 u t) (fun _ => 0) = n2 u (fun _ => 0)
    rw [n2_const, n2_const]
  | cons v tl ih =>
    rw [List.map_cons]
    change n2 (xor3 u t) (plus (tot one tl) (one v)) =
      n2 u (plus (tot one (tl.map (fun w => xor3 w t))) (one (xor3 v t)))
    rw [n2_linear, n2_linear, ih, n2_one_shift]

-- Division-free lookup tables for fast zero-axiom kernel replay of the 5 sporadic obstructions:
private def n2Core8 (s u : X) : Nat :=
  match s.val, u.val with
  | 0, u => match u with | 0 => 12 | 1 => 9 | 2 => 9 | 3 => 8 | 4 => 9 | 5 => 8 | 6 => 8 | _ => 9
  | 1, u => match u with | 0 => 11 | 1 => 10 | 2 => 10 | 3 => 7 | 4 => 8 | 5 => 9 | 6 => 9 | _ => 8
  | 2, u => match u with | 0 => 11 | 1 => 10 | 2 => 8 | 3 => 9 | 4 => 10 | 5 => 7 | 6 => 9 | _ => 8
  | 3, u => match u with | 0 => 10 | 1 => 11 | 2 => 9 | 3 => 8 | 4 => 9 | 5 => 8 | 6 => 10 | _ => 7
  | 4, u => match u with | 0 => 11 | 1 => 8 | 2 => 10 | 3 => 9 | 4 => 10 | 5 => 9 | 6 => 7 | _ => 8
  | 5, u => match u with | 0 => 10 | 1 => 9 | 2 => 11 | 3 => 8 | 4 => 9 | 5 => 10 | 6 => 8 | _ => 7
  | 6, u => match u with | 0 => 10 | 1 => 9 | 2 => 9 | 3 => 10 | 4 => 11 | 5 => 8 | 6 => 8 | _ => 7
  | _, u => match u with | 0 => 9 | 1 => 10 | 2 => 10 | 3 => 9 | 4 => 10 | 5 => 9 | 6 => 9 | _ => 6

private def n2One (v u : X) : Nat :=
  match v.val, u.val with
  | 0, u => match u with | 0 => 6 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 3 | 5 => 4 | 6 => 4 | _ => 3
  | 1, u => match u with | 0 => 3 | 1 => 6 | 2 => 4 | 3 => 3 | 4 => 4 | 5 => 3 | 6 => 3 | _ => 4
  | 2, u => match u with | 0 => 3 | 1 => 4 | 2 => 6 | 3 => 3 | 4 => 4 | 5 => 3 | 6 => 3 | _ => 4
  | 3, u => match u with | 0 => 4 | 1 => 3 | 2 => 3 | 3 => 6 | 4 => 3 | 5 => 4 | 6 => 4 | _ => 3
  | 4, u => match u with | 0 => 3 | 1 => 4 | 2 => 4 | 3 => 3 | 4 => 6 | 5 => 3 | 6 => 3 | _ => 4
  | 5, u => match u with | 0 => 4 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 4 | _ => 3
  | 6, u => match u with | 0 => 4 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 3 | 5 => 4 | 6 => 6 | _ => 3
  | _, u => match u with | 0 => 3 | 1 => 4 | 2 => 4 | 3 => 3 | 4 => 4 | 5 => 3 | 6 => 3 | _ => 6

private def n2Bump (x0 u : X) : Nat :=
  match x0.val, u.val with
  | 0, u => match u with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 1 | _ => 0
  | 1, u => match u with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 0 | _ => 1
  | 2, u => match u with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 0 | _ => 1
  | 3, u => match u with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 1 | 6 => 1 | _ => 0
  | 4, u => match u with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 1
  | 5, u => match u with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 0 | 6 => 1 | _ => 0
  | 6, u => match u with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 0 | _ => 0
  | _, u => match u with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 0 | _ => 0

private theorem n2Core8_eq : ∀ s u : X, n2 u (core (sEmb s)) = n2Core8 s u := by decide +kernel
private theorem n2One_eq : ∀ v u : X, n2 u (one v) = n2One v u := by decide +kernel
private theorem n2Bump_eq : ∀ x0 u : X, n2 u (bump x0) = n2Bump x0 u := by decide +kernel

private def bad_0_2 (s x1 x2 : X) : X :=
  findBad8 (fun u =>
    let lhs := n2Core8 s u
    let r := n2Bump x1 u + n2Bump x2 u
    !(decide (lhs ≤ 9 + r) && (rem3 lhs == rem3 r)))

private def bad_1_6 (s v0 : X) : X :=
  findBad8 (fun u =>
    let lhs := n2Core8 s u + n2One v0 u
    !(decide (lhs ≤ 15) && (rem3 lhs == 0)))

private def bad_2_5 (s v0 v1 x0 : X) : X :=
  findBad8 (fun u =>
    let lhs := n2Core8 s u + (n2One v0 u + n2One v1 u)
    let r := n2Bump x0 u
    !(decide (lhs ≤ 18 + r) && (rem3 lhs == rem3 r)))

private def bad_3_2 (s v0 v1 v2 : X) : X :=
  findBad8 (fun u =>
    let lhs := n2Core8 s u + (n2One v0 u + n2One v1 u + n2One v2 u)
    !(decide (lhs ≤ 21) && (rem3 lhs == 0)))

private def bad_4_8 (s v0 v1 v2 v3 : X) : X :=
  findBad8 (fun u =>
    let lhs := n2Core8 s u + (n2One v0 u + n2One v1 u + n2One v2 u + n2One v3 u)
    !(decide (lhs ≤ 27) && (rem3 lhs == 0)))

private theorem kill_0_2_tbl :
    ∀ (s x1 x2 : X), x1.val ≤ x2.val →
      let u := bad_0_2 s x1 x2
      let lhs := n2Core8 s u
      let r := n2Bump x1 u + n2Bump x2 u
      ¬ (lhs ≤ 9 + r ∧ rem3 lhs = rem3 r) := by decide +kernel

private theorem kill_1_6_tbl :
    ∀ (s v0 : X),
      let u := bad_1_6 s v0
      let lhs := n2Core8 s u + n2One v0 u
      ¬ (lhs ≤ 15 ∧ rem3 lhs = 0) := by decide +kernel

private theorem kill_2_5_tbl :
    ∀ (s v0 v1 x0 : X), v0.val ≤ v1.val →
      let u := bad_2_5 s v0 v1 x0
      let lhs := n2Core8 s u + (n2One v0 u + n2One v1 u)
      let r := n2Bump x0 u
      ¬ (lhs ≤ 18 + r ∧ rem3 lhs = rem3 r) := by decide +kernel

private theorem kill_3_2_tbl :
    ∀ (s v0 v1 v2 : X), v0.val ≤ v1.val → v1.val ≤ v2.val →
      let u := bad_3_2 s v0 v1 v2
      let lhs := n2Core8 s u + (n2One v0 u + n2One v1 u + n2One v2 u)
      ¬ (lhs ≤ 21 ∧ rem3 lhs = 0) := by decide +kernel

private theorem kill_4_8_tbl :
    ∀ (s v0 v1 v2 v3 : X), v0.val ≤ v1.val → v1.val ≤ v2.val → v2.val ≤ v3.val →
      let u := bad_4_8 s v0 v1 v2 v3
      let lhs := n2Core8 s u + (n2One v0 u + n2One v1 u + n2One v2 u + n2One v3 u)
      ¬ (lhs ≤ 27 ∧ rem3 lhs = 0) := by decide +kernel

private theorem kill_0_2 :
    ∀ (s x1 x2 : X), x1.val ≤ x2.val →
      ∃ u : X,
        let lhs := n2 u (core (sEmb s))
        let r := n2 u (bump x1) + n2 u (bump x2)
        ¬ (lhs ≤ 9 + r ∧ rem3 lhs = rem3 r) := by
  intro s x1 x2 h
  refine ⟨bad_0_2 s x1 x2, ?_⟩
  have hu := kill_0_2_tbl s x1 x2 h
  dsimp only at hu ⊢
  intro hbad
  rw [n2Core8_eq, n2Bump_eq, n2Bump_eq] at hbad
  exact hu hbad

private theorem kill_1_6 :
    ∀ (s v0 : X),
      ∃ u : X,
        let lhs := n2 u (core (sEmb s)) + n2 u (one v0)
        ¬ (lhs ≤ 15 ∧ rem3 lhs = 0) := by
  intro s v0
  refine ⟨bad_1_6 s v0, ?_⟩
  have hu := kill_1_6_tbl s v0
  dsimp only at hu ⊢
  intro hbad
  rw [n2Core8_eq, n2One_eq] at hbad
  exact hu hbad

private theorem kill_2_5 :
    ∀ (s v0 v1 x0 : X), v0.val ≤ v1.val →
      ∃ u : X,
        let lhs := n2 u (core (sEmb s)) + (n2 u (one v0) + n2 u (one v1))
        let r := n2 u (bump x0)
        ¬ (lhs ≤ 18 + r ∧ rem3 lhs = rem3 r) := by
  intro s v0 v1 x0 h
  refine ⟨bad_2_5 s v0 v1 x0, ?_⟩
  have hu := kill_2_5_tbl s v0 v1 x0 h
  dsimp only at hu ⊢
  intro hbad
  rw [n2Core8_eq, n2One_eq, n2One_eq, n2Bump_eq] at hbad
  exact hu hbad

private theorem kill_3_2 :
    ∀ (s v0 v1 v2 : X), v0.val ≤ v1.val → v1.val ≤ v2.val →
      ∃ u : X,
        let lhs := n2 u (core (sEmb s)) + (n2 u (one v0) + n2 u (one v1) + n2 u (one v2))
        ¬ (lhs ≤ 21 ∧ rem3 lhs = 0) := by
  intro s v0 v1 v2 h1 h2
  refine ⟨bad_3_2 s v0 v1 v2, ?_⟩
  have hu := kill_3_2_tbl s v0 v1 v2 h1 h2
  dsimp only at hu ⊢
  intro hbad
  rw [n2Core8_eq, n2One_eq, n2One_eq, n2One_eq] at hbad
  exact hu hbad

private theorem kill_4_8 :
    ∀ (s v0 v1 v2 v3 : X), v0.val ≤ v1.val → v1.val ≤ v2.val → v2.val ≤ v3.val →
      ∃ u : X,
        let lhs := n2 u (core (sEmb s)) +
          (n2 u (one v0) + n2 u (one v1) + n2 u (one v2) + n2 u (one v3))
        ¬ (lhs ≤ 27 ∧ rem3 lhs = 0) := by
  intro s v0 v1 v2 v3 h1 h2 h3
  refine ⟨bad_4_8 s v0 v1 v2 v3, ?_⟩
  have hu := kill_4_8_tbl s v0 v1 v2 v3 h1 h2 h3
  dsimp only at hu ⊢
  intro hbad
  rw [n2Core8_eq, n2One_eq, n2One_eq, n2One_eq, n2One_eq] at hbad
  exact hu hbad

private theorem n2_tot_one_0 (u : X) : n2 u (tot one []) = 0 := by
  change n2 u (fun _ => 0) = 0
  rw [n2_const, Nat.mul_zero]

private theorem n2_tot_one_1 (u v0 : X) : n2 u (tot one [v0]) = n2 u (one v0) := by
  change n2 u (plus (fun _ => 0) (one v0)) = n2 u (one v0)
  rw [n2_linear, n2_const, Nat.mul_zero, Nat.zero_add]

private theorem n2_tot_one_2 (u v0 v1 : X) :
    n2 u (tot one [v0, v1]) = n2 u (one v0) + n2 u (one v1) := by
  change n2 u (plus (tot one [v1]) (one v0)) = n2 u (one v0) + n2 u (one v1)
  rw [n2_linear, n2_tot_one_1, Nat.add_comm]

private theorem n2_tot_one_3 (u v0 v1 v2 : X) :
    n2 u (tot one [v0, v1, v2]) = n2 u (one v0) + n2 u (one v1) + n2 u (one v2) := by
  change n2 u (plus (tot one [v1, v2]) (one v0)) =
    n2 u (one v0) + n2 u (one v1) + n2 u (one v2)
  rw [n2_linear, n2_tot_one_2, Nat.add_comm, Nat.add_assoc]

private theorem n2_tot_one_4 (u v0 v1 v2 v3 : X) :
    n2 u (tot one [v0, v1, v2, v3]) =
      n2 u (one v0) + n2 u (one v1) + n2 u (one v2) + n2 u (one v3) := by
  change n2 u (plus (tot one [v1, v2, v3]) (one v0)) =
    n2 u (one v0) + n2 u (one v1) + n2 u (one v2) + n2 u (one v3)
  rw [n2_linear, n2_tot_one_3, Nat.add_comm, Nat.add_assoc, Nat.add_assoc,
      ← Nat.add_assoc (n2 u (one v0)), ← Nat.add_assoc (n2 u (one v0) + n2 u (one v1))]

private theorem zero_ne_succ_z {n : Nat} (h : 0 = n + 1) : False := Nat.noConfusion h
private theorem succ_ne_zero_z {n : Nat} (h : n + 1 = 0) : False := Nat.noConfusion h

private theorem len0_eq {α : Type} {l : List α} (h : l.length = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => exact False.elim (succ_ne_zero_z h)

private theorem len1_eq {α : Type} {l : List α} (h : l.length = 1) : ∃ a, l = [a] := by
  cases l with
  | nil => exact False.elim (zero_ne_succ_z h)
  | cons a tl =>
    cases tl with
    | nil => exact ⟨a, rfl⟩
    | cons _ _ => exact False.elim (succ_ne_zero_z (Nat.succ.inj h))

private theorem len2_eq {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  cases l with
  | nil => exact False.elim (zero_ne_succ_z h)
  | cons a tl =>
    obtain ⟨b, hb⟩ := len1_eq (Nat.succ.inj h)
    exact ⟨a, b, congrArg (a :: ·) hb⟩

private theorem len3_eq {α : Type} {l : List α} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  cases l with
  | nil => exact False.elim (zero_ne_succ_z h)
  | cons a tl =>
    obtain ⟨b, c, hbc⟩ := len2_eq (Nat.succ.inj h)
    exact ⟨a, b, c, congrArg (a :: ·) hbc⟩

private theorem len4_eq {α : Type} {l : List α} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  cases l with
  | nil => exact False.elim (zero_ne_succ_z h)
  | cons a tl =>
    obtain ⟨b, c, d, hbcd⟩ := len3_eq (Nat.succ.inj h)
    exact ⟨a, b, c, d, congrArg (a :: ·) hbcd⟩

private theorem le_sporadic_helper {k target : Nat}
    (hle : k ≤ target) (hne : k ≠ target) : k ≤ target - 1 :=
  match Nat.eq_or_lt_of_le hle with
  | .inl e => False.elim (hne e)
  | .inr lt => le_sub_1_of_lt lt

theorem upper_sporadic_0_2 (s : S) (b : List P) (hb : b.length = 2) (k : Nat)
    (h : ∀ x, k ≤ cost s [] b x) : k ≤ 8 := by
  have htop : k ≤ 9 := by
    have h' := upper_div8 s [] b k h
    rw [hb] at h'
    exact h'
  apply le_sporadic_helper htop
  intro heq
  rw [heq] at h
  have hf : fees b = 0 := by
    apply rigidity_mod8 s [] b
    · rw [hb]; decide
    · rw [hb]; exact h
  have hmc : mass (cost s [] b) = 9 * 8 + 2 := by
    rw [mass_cost_eq_cap s [] b hf, hb]; rfl
  obtain ⟨x1, x2, hrx⟩ := rem2_decomp (cost s [] b) 9 h hmc
  let t := sMask s
  let y1 := xor3 x1 t
  let y2 := xor3 x2 t
  have hpair : ∃ a1 a2 : X, a1.val ≤ a2.val ∧
      ∀ u, n2 u (bump y1) + n2 u (bump y2) = n2 u (bump a1) + n2 u (bump a2) :=
    match Nat.le_total y1.val y2.val with
    | .inl hle => ⟨y1, y2, hle, fun _ => rfl⟩
    | .inr hle => ⟨y2, y1, hle, fun _ => Nat.add_comm _ _⟩
  obtain ⟨a1, a2, hale, haeq⟩ := hpair
  obtain ⟨u, hu⟩ := kill_0_2 (sNorm s) a1 a2 hale
  have hobs := n2_obstruction s [] b hf (xor3 u t)
  rw [n2_core_norm, n2_tot_one_0, Nat.add_zero, hb] at hobs
  have hrhs : n2 (xor3 u t) (cost s [] b) =
      3 * 9 + (n2 u (bump a1) + n2 u (bump a2)) := by
    have hpeq : ∀ x, cost s [] b x =
        plus (plus (fun _ => 9) (bump x1)) (bump x2) x := hrx
    rw [n2_congr (xor3 u t) hpeq, n2_linear, n2_linear, n2_const,
        n2_bump_shift, n2_bump_shift, Nat.add_assoc, haeq u]
  rw [hrhs] at hobs
  have hle' : n2 u (core (sEmb (sNorm s))) ≤ 9 + (n2 u (bump a1) + n2 u (bump a2)) := by
    have h1 := hobs.1
    rw [show 3 * 9 + (n2 u (bump a1) + n2 u (bump a2)) =
          (9 + (n2 u (bump a1) + n2 u (bump a2))) + 9 * 2 by
            rw [Nat.add_right_comm 9, show 9 + 9 * 2 = 3 * 9 from rfl]] at h1
    exact add_le_cancel_right h1
  have hmod' : rem3 (n2 u (core (sEmb (sNorm s)))) = rem3 (n2 u (bump a1) + n2 u (bump a2)) := by
    have h2 := hobs.2
    rw [rem3_mul3_add] at h2
    exact h2
  exact hu ⟨hle', hmod'⟩

theorem upper_sporadic_1_6 (s : S) (a : List X) (b : List P)
    (ha : a.length = 1) (hb : b.length = 6) (k : Nat)
    (h : ∀ x, k ≤ cost s a b x) : k ≤ 22 := by
  have htop : k ≤ 23 := by
    have h' := upper_div8 s a b k h
    rw [ha, hb] at h'
    exact h'
  apply le_sporadic_helper htop
  intro heq
  rw [heq] at h
  have hf : fees b = 0 := by
    apply rigidity_mod8 s a b
    · rw [ha, hb]; decide
    · rw [ha, hb]; exact h
  have hmc : mass (cost s a b) = 23 * 8 := by
    rw [mass_cost_eq_cap s a b hf, ha, hb]; rfl
  have hconst := const_of_mass_eq (cost s a b) 23 h hmc
  obtain ⟨v0, ha_eq⟩ := len1_eq ha
  rw [ha_eq] at hconst
  let t := sMask s
  obtain ⟨u, hu⟩ := kill_1_6 (sNorm s) (xor3 v0 t)
  have hobs := n2_obstruction s [v0] b hf (xor3 u t)
  rw [n2_core_norm, n2_tot_one_map_shift, List.map_cons, List.map_nil,
      n2_tot_one_1, hb, n2_congr (xor3 u t) hconst, n2_const] at hobs
  have hle' : n2 u (core (sEmb (sNorm s))) + n2 u (one (xor3 v0 t)) ≤ 15 :=
    add_le_cancel_right (show _ + 9 * 6 ≤ 15 + 9 * 6 from hobs.1)
  have hmod' : rem3 (n2 u (core (sEmb (sNorm s))) + n2 u (one (xor3 v0 t))) = 0 := by
    rw [hobs.2, rem3_mul3]
  exact hu ⟨hle', hmod'⟩

theorem upper_sporadic_2_5 (s : S) (a : List X) (b : List P)
    (ha : a.length = 2) (hb : b.length = 5) (k : Nat)
    (h : ∀ x, k ≤ cost s a b x) : k ≤ 20 := by
  have htop : k ≤ 21 := by
    have h' := upper_div8 s a b k h
    rw [ha, hb] at h'
    exact h'
  apply le_sporadic_helper htop
  intro heq
  rw [heq] at h
  have hf : fees b = 0 := by
    apply rigidity_mod8 s a b
    · rw [ha, hb]; decide
    · rw [ha, hb]; exact h
  have hmc : mass (cost s a b) = 21 * 8 + 1 := by
    rw [mass_cost_eq_cap s a b hf, ha, hb]; rfl
  obtain ⟨x0, hx0⟩ := rem1_decomp (cost s a b) 21 h hmc
  let t := sMask s
  have hl_len : (sortX (a.map (fun v => xor3 v t))).length = 2 := by
    rw [sortX_len, length_map_z, ha]
  have hl_sort : IsSorted (sortX (a.map (fun v => xor3 v t))) := sortX_sorted _
  obtain ⟨v0, v1, hl_eq⟩ := len2_eq hl_len
  rw [hl_eq] at hl_sort
  obtain ⟨h01, _⟩ := hl_sort
  obtain ⟨u, hu⟩ := kill_2_5 (sNorm s) v0 v1 (xor3 x0 t) h01
  have hobs := n2_obstruction s a b hf (xor3 u t)
  rw [n2_core_norm, n2_tot_one_map_shift, ← n2_tot_one_sortX, hl_eq, n2_tot_one_2, hb] at hobs
  have hrhs : n2 (xor3 u t) (cost s a b) = 3 * 21 + n2 u (bump (xor3 x0 t)) := by
    have hpeq : ∀ x, cost s a b x = plus (fun _ => 21) (bump x0) x := hx0
    rw [n2_congr (xor3 u t) hpeq, n2_linear, n2_const, n2_bump_shift]
  rw [hrhs] at hobs
  have hle' : n2 u (core (sEmb (sNorm s))) + (n2 u (one v0) + n2 u (one v1)) ≤
      18 + n2 u (bump (xor3 x0 t)) := by
    have h1 := hobs.1
    rw [show 3 * 21 + n2 u (bump (xor3 x0 t)) =
          (18 + n2 u (bump (xor3 x0 t))) + 9 * 5 by
            rw [Nat.add_right_comm 18, show 18 + 9 * 5 = 3 * 21 from rfl]] at h1
    exact add_le_cancel_right h1
  have hmod' : rem3 (n2 u (core (sEmb (sNorm s))) + (n2 u (one v0) + n2 u (one v1))) =
      rem3 (n2 u (bump (xor3 x0 t))) := by
    have h2 := hobs.2
    rw [rem3_mul3_add] at h2
    exact h2
  exact hu ⟨hle', hmod'⟩

theorem upper_sporadic_3_2 (s : S) (a : List X) (b : List P)
    (ha : a.length = 3) (hb : b.length = 2) (k : Nat)
    (h : ∀ x, k ≤ cost s a b x) : k ≤ 12 := by
  have htop : k ≤ 13 := by
    have h' := upper_div8 s a b k h
    rw [ha, hb] at h'
    exact h'
  apply le_sporadic_helper htop
  intro heq
  rw [heq] at h
  have hf : fees b = 0 := by
    apply rigidity_mod8 s a b
    · rw [ha, hb]; decide
    · rw [ha, hb]; exact h
  have hmc : mass (cost s a b) = 13 * 8 := by
    rw [mass_cost_eq_cap s a b hf, ha, hb]; rfl
  have hconst := const_of_mass_eq (cost s a b) 13 h hmc
  let t := sMask s
  have hl_len : (sortX (a.map (fun v => xor3 v t))).length = 3 := by
    rw [sortX_len, length_map_z, ha]
  have hl_sort : IsSorted (sortX (a.map (fun v => xor3 v t))) := sortX_sorted _
  obtain ⟨v0, v1, v2, hl_eq⟩ := len3_eq hl_len
  rw [hl_eq] at hl_sort
  obtain ⟨h01, h12, _⟩ := hl_sort
  obtain ⟨u, hu⟩ := kill_3_2 (sNorm s) v0 v1 v2 h01 h12
  have hobs := n2_obstruction s a b hf (xor3 u t)
  rw [n2_core_norm, n2_tot_one_map_shift, ← n2_tot_one_sortX, hl_eq, n2_tot_one_3,
      hb, n2_congr (xor3 u t) hconst, n2_const] at hobs
  have hle' : n2 u (core (sEmb (sNorm s))) +
      (n2 u (one v0) + n2 u (one v1) + n2 u (one v2)) ≤ 21 :=
    add_le_cancel_right (show _ + 9 * 2 ≤ 21 + 9 * 2 from hobs.1)
  have hmod' : rem3 (n2 u (core (sEmb (sNorm s))) +
      (n2 u (one v0) + n2 u (one v1) + n2 u (one v2))) = 0 := by
    rw [hobs.2, rem3_mul3]
  exact hu ⟨hle', hmod'⟩

theorem upper_sporadic_4_8 (s : S) (a : List X) (b : List P)
    (ha : a.length = 4) (hb : b.length = 8) (k : Nat)
    (h : ∀ x, k ≤ cost s a b x) : k ≤ 32 := by
  have htop : k ≤ 33 := by
    have h' := upper_div8 s a b k h
    rw [ha, hb] at h'
    exact h'
  apply le_sporadic_helper htop
  intro heq
  rw [heq] at h
  have hf : fees b = 0 := by
    apply rigidity_mod8 s a b
    · rw [ha, hb]; decide
    · rw [ha, hb]; exact h
  have hmc : mass (cost s a b) = 33 * 8 := by
    rw [mass_cost_eq_cap s a b hf, ha, hb]; rfl
  have hconst := const_of_mass_eq (cost s a b) 33 h hmc
  let t := sMask s
  have hl_len : (sortX (a.map (fun v => xor3 v t))).length = 4 := by
    rw [sortX_len, length_map_z, ha]
  have hl_sort : IsSorted (sortX (a.map (fun v => xor3 v t))) := sortX_sorted _
  obtain ⟨v0, v1, v2, v3, hl_eq⟩ := len4_eq hl_len
  rw [hl_eq] at hl_sort
  obtain ⟨h01, h12, h23, _⟩ := hl_sort
  obtain ⟨u, hu⟩ := kill_4_8 (sNorm s) v0 v1 v2 v3 h01 h12 h23
  have hobs := n2_obstruction s a b hf (xor3 u t)
  rw [n2_core_norm, n2_tot_one_map_shift, ← n2_tot_one_sortX, hl_eq, n2_tot_one_4,
      hb, n2_congr (xor3 u t) hconst, n2_const] at hobs
  have hle' : n2 u (core (sEmb (sNorm s))) +
      (n2 u (one v0) + n2 u (one v1) + n2 u (one v2) + n2 u (one v3)) ≤ 27 :=
    add_le_cancel_right (show _ + 9 * 8 ≤ 27 + 9 * 8 from hobs.1)
  have hmod' : rem3 (n2 u (core (sEmb (sNorm s))) +
      (n2 u (one v0) + n2 u (one v1) + n2 u (one v2) + n2 u (one v3))) = 0 := by
    rw [hobs.2, rem3_mul3]
  exact hu ⟨hle', hmod'⟩

/-! ### Part E: 53 Explicit Boundary Witness Certificates (`n = 0` and `m ≤ 4`) -/

private def mkSeed (s : Nat) (al bl : List Nat) : S × List X × List P :=
  (⟨s % 64, Nat.mod_lt _ (by decide)⟩, al.map digit, (bl.map digit).map twin)

private def checkSeed (m n s : Nat) (al bl : List Nat) : Bool :=
  let (sv, a, b) := mkSeed s al bl
  let tgt := exactF m n
  a.length == m && b.length == n &&
  ([0, 1, 2, 3, 4, 5, 6, 7].all fun i => decide (tgt ≤ cost sv a b (digit i)))

private theorem attains_of_checkSeed (m n s : Nat) (al bl : List Nat)
    (h : checkSeed m n s al bl = true) : Attains m n (exactF m n) := by
  unfold checkSeed at h
  dsimp only at h
  have h1 := andL h
  have h2 := andR h
  have ha : (mkSeed s al bl).2.1.length = m := Nat.eq_of_beq_eq_true (andL h1)
  have hb : (mkSeed s al bl).2.2.length = n := Nat.eq_of_beq_eq_true (andR h1)
  refine ⟨(mkSeed s al bl).1, (mkSeed s al bl).2.1, (mkSeed s al bl).2.2, ha, hb, ?_⟩
  intro x
  rcases x with ⟨v, hv⟩
  have h0 := of_decide_eq_true (andL h2)
  have h2_1 := andR h2
  have h1' := of_decide_eq_true (andL h2_1)
  have h2_2 := andR h2_1
  have h2' := of_decide_eq_true (andL h2_2)
  have h2_3 := andR h2_2
  have h3' := of_decide_eq_true (andL h2_3)
  have h2_4 := andR h2_3
  have h4' := of_decide_eq_true (andL h2_4)
  have h2_5 := andR h2_4
  have h5' := of_decide_eq_true (andL h2_5)
  have h2_6 := andR h2_5
  have h6' := of_decide_eq_true (andL h2_6)
  have h2_7 := andR h2_6
  have h7' := of_decide_eq_true (andL h2_7)
  match v with
  | 0 => exact h0
  | 1 => exact h1'
  | 2 => exact h2'
  | 3 => exact h3'
  | 4 => exact h4'
  | 5 => exact h5'
  | 6 => exact h6'
  | 7 => exact h7'
  | _ + 8 => exact False.elim (fin8_impossible hv)

private def boundarySeeds : List (Nat × Nat × Nat × List Nat × List Nat) := [
  -- n = 0 (m = 0..7)
  (0, 0, 7, [], []),
  (1, 0, 7, [7], []),
  (2, 0, 7, [7, 7], []),
  (3, 0, 0, [5, 6, 6], []),
  (4, 0, 0, [5, 5, 6, 6], []),
  (5, 0, 1, [3, 4, 5, 6, 7], []),
  (6, 0, 1, [3, 3, 4, 5, 6, 7], []),
  (7, 0, 0, [1, 2, 3, 4, 5, 6, 6], []),
  -- m = 0, n = 1..8 and lifted (0, 10)
  (0, 1, 7, [], [7]),
  (0, 2, 0, [], [5, 6]),
  (0, 3, 0, [], [3, 5, 6]),
  (0, 4, 7, [], [3, 5, 6, 7]),
  (0, 5, 0, [], [3, 5, 5, 6, 6]),
  (0, 6, 0, [], [2, 3, 4, 5, 6, 7]),
  (0, 7, 0, [], [1, 2, 3, 4, 5, 6, 7]),
  (0, 8, 0, [], [0, 3, 5, 5, 5, 6, 6, 6]),
  (0, 10, 0, [], [1, 2, 3, 3, 4, 5, 5, 6, 6, 7]),
  -- m = 1, n = 1..8 and lifted (1, 14)
  (1, 1, 7, [7], [7]),
  (1, 2, 0, [6], [3, 5]),
  (1, 3, 0, [6], [3, 5, 6]),
  (1, 4, 0, [6], [3, 5, 5, 6]),
  (1, 5, 0, [7], [2, 3, 4, 5, 6]),
  (1, 6, 0, [7], [1, 2, 3, 4, 5, 6]),
  (1, 7, 0, [0], [1, 2, 3, 4, 5, 6, 6]),
  (1, 8, 7, [7], [0, 1, 2, 3, 4, 5, 6, 7]),
  (1, 14, 0, [0], [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7]),
  -- m = 2, n = 1..8 and lifted (2, 13)
  (2, 1, 0, [6, 6], [5]),
  (2, 2, 0, [5, 6], [5, 6]),
  (2, 3, 0, [4, 7], [3, 5, 6]),
  (2, 4, 7, [7, 7], [0, 3, 5, 6]),
  (2, 5, 0, [6, 7], [1, 2, 3, 4, 5]),
  (2, 6, 0, [6, 6], [1, 2, 3, 4, 5, 7]),
  (2, 7, 0, [5, 6], [1, 2, 3, 4, 5, 6, 7]),
  (2, 8, 0, [0, 7], [1, 2, 3, 4, 5, 5, 6, 6]),
  (2, 13, 0, [0, 7], [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7]),
  -- m = 3, n = 1..8 and lifted (3, 10)
  (3, 1, 0, [5, 6, 6], [5]),
  (3, 2, 0, [4, 6, 7], [3, 5]),
  (3, 3, 1, [3, 4, 7], [3, 5, 6]),
  (3, 4, 1, [0, 4, 7], [3, 3, 5, 6]),
  (3, 5, 0, [6, 6, 7], [1, 2, 3, 4, 5]),
  (3, 6, 0, [5, 6, 7], [1, 2, 3, 4, 5, 6]),
  (3, 7, 0, [0, 6, 7], [1, 2, 3, 4, 5, 5, 6]),
  (3, 8, 0, [0, 7, 7], [1, 2, 3, 4, 5, 5, 6, 6]),
  (3, 10, 7, [1, 2, 4], [0, 0, 3, 3, 5, 5, 6, 6, 7, 7]),
  -- m = 4, n = 1..8 and lifted (4, 16)
  (4, 1, 1, [4, 5, 6, 7], [3]),
  (4, 2, 1, [3, 4, 6, 7], [3, 5]),
  (4, 3, 1, [1, 2, 5, 6], [3, 4, 7]),
  (4, 4, 0, [5, 6, 6, 7], [1, 2, 3, 4]),
  (4, 5, 0, [0, 1, 2, 4], [3, 5, 5, 6, 6]),
  (4, 6, 0, [0, 6, 6, 6], [1, 2, 3, 4, 5, 7]),
  (4, 7, 0, [0, 6, 7, 7], [1, 2, 3, 4, 5, 5, 6]),
  (4, 8, 0, [0, 4, 7, 7], [1, 2, 3, 4, 5, 5, 6, 6]),
  (4, 16, 0, [0, 7, 7, 7], [0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6])
]

private theorem boundarySeeds_ok :
    boundarySeeds.all (fun ⟨m, n, s, al, bl⟩ => checkSeed m n s al bl) = true := by
  decide +kernel

private def nthOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | hd :: _, 0 => some hd
  | _ :: tl, n + 1 => nthOpt tl n

private theorem checkSeed_from_list (idx : Nat) (m n s : Nat) (al bl : List Nat)
    (hget : nthOpt boundarySeeds idx = some (m, n, s, al, bl)) :
    Attains m n (exactF m n) := by
  have hall : ∀ (l : List (Nat × Nat × Nat × List Nat × List Nat)) (i : Nat)
      (e : Nat × Nat × Nat × List Nat × List Nat),
      l.all (fun ⟨m, n, s, al, bl⟩ => checkSeed m n s al bl) = true →
      nthOpt l i = some e →
      checkSeed e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 = true := by
    intro l
    induction l with
    | nil =>
      intro i e _ h
      cases h
    | cons hd tl ih =>
      intro i e ha h
      cases i with
      | zero =>
        injection h with hhd
        rw [← hhd]
        exact andL ha
      | succ j =>
        exact ih j e (andR ha) h
  exact attains_of_checkSeed m n s al bl (hall boundarySeeds idx _ boundarySeeds_ok hget)

private theorem div8_cap_add_m (m n : Nat) : div8 (cap (m + 8) n) = div8 (cap m n) + 10 := by
  unfold cap
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_right_comm _ (10 * 8),
      show (10 * 8 : Nat) = 8 * 10 from rfl]
  exact div8_add_mul8 _ 10

private theorem div8_cap_add_n (m n : Nat) : div8 (cap m (n + 8)) = div8 (cap m n) + 25 := by
  unfold cap
  rw [Nat.mul_add, ← Nat.add_assoc, show (25 * 8 : Nat) = 8 * 25 from rfl]
  exact div8_add_mul8 _ 25

private theorem div8_cap_ge1 (m n : Nat) : 1 ≤ div8 (cap m n) := by
  have hlt : 0 < div8 (cap m n) := by
    have hfl := (div8_floor (cap m n)).2
    have h24 : 24 ≤ cap m n := by
      unfold cap
      exact Nat.le_trans (Nat.le_add_right 24 _) (Nat.le_add_right _ _)
    have h8 : 8 < div8 (cap m n) * 8 + 8 :=
      Nat.lt_of_lt_of_le (by decide : 8 < 24) (Nat.le_trans h24 (Nat.le_of_lt hfl))
    have hpos : 0 < div8 (cap m n) * 8 := by
      rw [Nat.add_comm] at h8
      exact add_le_cancel_left h8
    exact lt_of_mul_right_z (show 0 * 8 < div8 (cap m n) * 8 by rw [Nat.zero_mul]; exact hpos)
  exact hlt

private theorem exactF_n0_add8 (m : Nat) : exactF (m + 8) 0 = exactF m 0 + 10 := by
  unfold exactF isException
  rw [div8_cap_add_m, rem4_add_8]
  have hfalse : ∀ b : Bool, (b && false) = false := fun b => by cases b <;> rfl
  have horf : ∀ b : Bool, (b || false) = b := fun b => by cases b <;> rfl
  have htf : ∀ b : Bool, (true && b) = b := fun b => by cases b <;> rfl
  have hfl : ∀ b : Bool, (false && b) = false := fun b => by cases b <;> rfl
  change div8 (cap m 0) + 10 - (if (true && (rem4 m == 0)) || false || false || false || false || false || false || false then 1 else 0) =
    div8 (cap m 0) - (if (true && (rem4 m == 0)) || ((m == 0 && false) && true) || (m == 1 && false) ||
      (m == 0 && false) || (m == 1 && false) || (m == 2 && false) || (m == 3 && false) || (m == 4 && false) then 1 else 0) + 10
  rw [hfalse (m == 0), hfalse (m == 1), hfalse (m == 2), hfalse (m == 3), hfalse (m == 4),
      hfl true]
  repeat rw [horf]
  rw [htf]
  cases rem4 m == 0
  · rfl
  · change div8 (cap m 0) + 10 - 1 = div8 (cap m 0) - 1 + 10
    exact sub_1_add_comm (div8_cap_ge1 m 0)

/-- Exact frustration of pure `K_4`-spine books `K_4 ∨ m K_1` for ALL `m ≥ 0`. -/
theorem exact_n0_attains (m : Nat) : Attains m 0 (exactF m 0) := by
  refine period (fun v => Attains v 0 (exactF v 0)) ?_ ?_ m
  · intro i
    rcases i with ⟨v, hv⟩
    dsimp only
    match v with
    | 0 => exact checkSeed_from_list 0 0 0 7 [] [] rfl
    | 1 => exact checkSeed_from_list 1 1 0 7 [7] [] rfl
    | 2 => exact checkSeed_from_list 2 2 0 7 [7, 7] [] rfl
    | 3 => exact checkSeed_from_list 3 3 0 0 [5, 6, 6] [] rfl
    | 4 => exact checkSeed_from_list 4 4 0 0 [5, 5, 6, 6] [] rfl
    | 5 => exact checkSeed_from_list 5 5 0 1 [3, 4, 5, 6, 7] [] rfl
    | 6 => exact checkSeed_from_list 6 6 0 1 [3, 3, 4, 5, 6, 7] [] rfl
    | 7 => exact checkSeed_from_list 7 7 0 0 [1, 2, 3, 4, 5, 6, 6] [] rfl
    | _ + 8 => exact False.elim (fin8_impossible hv)
  · intro k hk
    rw [exactF_n0_add8]
    exact attains_step_m hk

private theorem exactF_m0_add8 (n : Nat) (hn : 3 ≤ n) :
    exactF 0 (n + 8) = exactF 0 n + 25 := by
  unfold exactF isException
  rw [div8_cap_add_n, show rem8 (n + 8) = rem8 n from rfl]
  have hn0 : (n == 0) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn)
  have hn0' : (n + 8 == 0) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_trans hn (Nat.le_add_right n 8)))
  have hn2 : (n == 2) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) hn)
  have hn2' : (n + 8 == 2) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_trans hn (Nat.le_add_right n 8)))
  have hge1 : decide (1 ≤ n) = true := decide_eq_true (Nat.le_trans (by decide : 1 ≤ 3) hn)
  have hge1' : decide (1 ≤ n + 8) = true := decide_eq_true (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_trans hn (Nat.le_add_right n 8)))
  rw [hn0, hn0', hn2, hn2', hge1, hge1']
  change div8 (cap 0 n) + 25 - (if false || ((true && true) && (rem8 n == 0)) || false || false || false || false || false || false then 1 else 0) =
    div8 (cap 0 n) - (if false || ((true && true) && (rem8 n == 0)) || false || false || false || false || false || false then 1 else 0) + 25
  cases rem8 n == 0
  · rfl
  · change div8 (cap 0 n) + 25 - 1 = div8 (cap 0 n) - 1 + 25
    exact sub_1_add_comm (div8_cap_ge1 0 n)

private theorem exactF_m1_add8 (n : Nat) (hn : 7 ≤ n) :
    exactF 1 (n + 8) = exactF 1 n + 25 := by
  unfold exactF isException
  rw [div8_cap_add_n, show rem8 (n + 8) = rem8 n from rfl]
  have hn0 : (n == 0) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 7) hn)
  have hn0' : (n + 8 == 0) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 7) (Nat.le_trans hn (Nat.le_add_right n 8)))
  have hn6 : (n == 6) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 6 < 7) hn)
  have hn6' : (n + 8 == 6) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 6 < 7) (Nat.le_trans hn (Nat.le_add_right n 8)))
  rw [hn0, hn0', hn6, hn6']
  change div8 (cap 1 n) + 25 - (if false || false || (true && (rem8 n == 7)) || false || false || false || false || false then 1 else 0) =
    div8 (cap 1 n) - (if false || false || (true && (rem8 n == 7)) || false || false || false || false || false then 1 else 0) + 25
  cases rem8 n == 7
  · rfl
  · change div8 (cap 1 n) + 25 - 1 = div8 (cap 1 n) - 1 + 25
    exact sub_1_add_comm (div8_cap_ge1 1 n)

private theorem exactF_m2_add8 (n : Nat) (hn : 6 ≤ n) :
    exactF 2 (n + 8) = exactF 2 n + 25 := by
  unfold exactF isException
  rw [div8_cap_add_n]
  have hn0 : (n == 0) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 6) hn)
  have hn0' : (n + 8 == 0) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 6) (Nat.le_trans hn (Nat.le_add_right n 8)))
  have hn5 : (n == 5) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 5 < 6) hn)
  have hn5' : (n + 8 == 5) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 5 < 6) (Nat.le_trans hn (Nat.le_add_right n 8)))
  rw [hn0, hn0', hn5, hn5']
  rfl

private theorem exactF_m3_add8 (n : Nat) (hn : 3 ≤ n) :
    exactF 3 (n + 8) = exactF 3 n + 25 := by
  unfold exactF isException
  rw [div8_cap_add_n]
  have hn0 : (n == 0) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hn)
  have hn0' : (n + 8 == 0) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_trans hn (Nat.le_add_right n 8)))
  have hn2 : (n == 2) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) hn)
  have hn2' : (n + 8 == 2) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_trans hn (Nat.le_add_right n 8)))
  rw [hn0, hn0', hn2, hn2']
  rfl

private theorem exactF_m4_add8 (n : Nat) (hn : 9 ≤ n) :
    exactF 4 (n + 8) = exactF 4 n + 25 := by
  unfold exactF isException
  rw [div8_cap_add_n]
  have hn0 : (n == 0) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 9) hn)
  have hn0' : (n + 8 == 0) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 9) (Nat.le_trans hn (Nat.le_add_right n 8)))
  have hn8 : (n == 8) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 8 < 9) hn)
  have hn8' : (n + 8 == 8) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 8 < 9) (Nat.le_trans hn (Nat.le_add_right n 8)))
  rw [hn0, hn0', hn8, hn8']
  rfl

private theorem exact_m0_attains (n : Nat) : Attains 0 n (exactF 0 n) := by
  match n with
  | 0 => exact exact_n0_attains 0
  | 1 => exact checkSeed_from_list 8 0 1 7 [] [7] rfl
  | 2 => exact checkSeed_from_list 9 0 2 0 [] [5, 6] rfl
  | r + 3 =>
    refine period (fun v => Attains 0 (v + 3) (exactF 0 (v + 3))) ?_ ?_ r
    · intro i
      rcases i with ⟨v, hv⟩
      dsimp only
      match v with
      | 0 => exact checkSeed_from_list 10 0 3 0 [] [3, 5, 6] rfl
      | 1 => exact checkSeed_from_list 11 0 4 7 [] [3, 5, 6, 7] rfl
      | 2 => exact checkSeed_from_list 12 0 5 0 [] [3, 5, 5, 6, 6] rfl
      | 3 => exact checkSeed_from_list 13 0 6 0 [] [2, 3, 4, 5, 6, 7] rfl
      | 4 => exact checkSeed_from_list 14 0 7 0 [] [1, 2, 3, 4, 5, 6, 7] rfl
      | 5 => exact checkSeed_from_list 15 0 8 0 [] [0, 3, 5, 5, 5, 6, 6, 6] rfl
      | 6 => exact attains_step_n (checkSeed_from_list 8 0 1 7 [] [7] rfl)
      | 7 => exact checkSeed_from_list 16 0 10 0 [] [1, 2, 3, 3, 4, 5, 5, 6, 6, 7] rfl
      | _ + 8 => exact False.elim (fin8_impossible hv)
    · intro k hk
      rw [Nat.add_right_comm k 8 3, exactF_m0_add8 (k + 3) (Nat.le_add_left 3 k)]
      exact attains_step_n hk

private theorem exact_m1_attains (n : Nat) : Attains 1 n (exactF 1 n) := by
  match n with
  | 0 => exact exact_n0_attains 1
  | 1 => exact checkSeed_from_list 17 1 1 7 [7] [7] rfl
  | 2 => exact checkSeed_from_list 18 1 2 0 [6] [3, 5] rfl
  | 3 => exact checkSeed_from_list 19 1 3 0 [6] [3, 5, 6] rfl
  | 4 => exact checkSeed_from_list 20 1 4 0 [6] [3, 5, 5, 6] rfl
  | 5 => exact checkSeed_from_list 21 1 5 0 [7] [2, 3, 4, 5, 6] rfl
  | 6 => exact checkSeed_from_list 22 1 6 0 [7] [1, 2, 3, 4, 5, 6] rfl
  | r + 7 =>
    refine period (fun v => Attains 1 (v + 7) (exactF 1 (v + 7))) ?_ ?_ r
    · intro i
      rcases i with ⟨v, hv⟩
      dsimp only
      match v with
      | 0 => exact checkSeed_from_list 23 1 7 0 [0] [1, 2, 3, 4, 5, 6, 6] rfl
      | 1 => exact checkSeed_from_list 24 1 8 7 [7] [0, 1, 2, 3, 4, 5, 6, 7] rfl
      | 2 => exact attains_step_n (checkSeed_from_list 17 1 1 7 [7] [7] rfl)
      | 3 => exact attains_step_n (checkSeed_from_list 18 1 2 0 [6] [3, 5] rfl)
      | 4 => exact attains_step_n (checkSeed_from_list 19 1 3 0 [6] [3, 5, 6] rfl)
      | 5 => exact attains_step_n (checkSeed_from_list 20 1 4 0 [6] [3, 5, 5, 6] rfl)
      | 6 => exact attains_step_n (checkSeed_from_list 21 1 5 0 [7] [2, 3, 4, 5, 6] rfl)
      | 7 => exact checkSeed_from_list 25 1 14 0 [0] [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7] rfl
      | _ + 8 => exact False.elim (fin8_impossible hv)
    · intro k hk
      rw [Nat.add_right_comm k 8 7, exactF_m1_add8 (k + 7) (Nat.le_add_left 7 k)]
      exact attains_step_n hk

private theorem exact_m2_attains (n : Nat) : Attains 2 n (exactF 2 n) := by
  match n with
  | 0 => exact exact_n0_attains 2
  | 1 => exact checkSeed_from_list 26 2 1 0 [6, 6] [5] rfl
  | 2 => exact checkSeed_from_list 27 2 2 0 [5, 6] [5, 6] rfl
  | 3 => exact checkSeed_from_list 28 2 3 0 [4, 7] [3, 5, 6] rfl
  | 4 => exact checkSeed_from_list 29 2 4 7 [7, 7] [0, 3, 5, 6] rfl
  | 5 => exact checkSeed_from_list 30 2 5 0 [6, 7] [1, 2, 3, 4, 5] rfl
  | r + 6 =>
    refine period (fun v => Attains 2 (v + 6) (exactF 2 (v + 6))) ?_ ?_ r
    · intro i
      rcases i with ⟨v, hv⟩
      dsimp only
      match v with
      | 0 => exact checkSeed_from_list 31 2 6 0 [6, 6] [1, 2, 3, 4, 5, 7] rfl
      | 1 => exact checkSeed_from_list 32 2 7 0 [5, 6] [1, 2, 3, 4, 5, 6, 7] rfl
      | 2 => exact checkSeed_from_list 33 2 8 0 [0, 7] [1, 2, 3, 4, 5, 5, 6, 6] rfl
      | 3 => exact attains_step_n (checkSeed_from_list 26 2 1 0 [6, 6] [5] rfl)
      | 4 => exact attains_step_n (checkSeed_from_list 27 2 2 0 [5, 6] [5, 6] rfl)
      | 5 => exact attains_step_n (checkSeed_from_list 28 2 3 0 [4, 7] [3, 5, 6] rfl)
      | 6 => exact attains_step_n (checkSeed_from_list 29 2 4 7 [7, 7] [0, 3, 5, 6] rfl)
      | 7 => exact checkSeed_from_list 34 2 13 0 [0, 7] [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7] rfl
      | _ + 8 => exact False.elim (fin8_impossible hv)
    · intro k hk
      rw [Nat.add_right_comm k 8 6, exactF_m2_add8 (k + 6) (Nat.le_add_left 6 k)]
      exact attains_step_n hk

private theorem exact_m3_attains (n : Nat) : Attains 3 n (exactF 3 n) := by
  match n with
  | 0 => exact exact_n0_attains 3
  | 1 => exact checkSeed_from_list 35 3 1 0 [5, 6, 6] [5] rfl
  | 2 => exact checkSeed_from_list 36 3 2 0 [4, 6, 7] [3, 5] rfl
  | r + 3 =>
    refine period (fun v => Attains 3 (v + 3) (exactF 3 (v + 3))) ?_ ?_ r
    · intro i
      rcases i with ⟨v, hv⟩
      dsimp only
      match v with
      | 0 => exact checkSeed_from_list 37 3 3 1 [3, 4, 7] [3, 5, 6] rfl
      | 1 => exact checkSeed_from_list 38 3 4 1 [0, 4, 7] [3, 3, 5, 6] rfl
      | 2 => exact checkSeed_from_list 39 3 5 0 [6, 6, 7] [1, 2, 3, 4, 5] rfl
      | 3 => exact checkSeed_from_list 40 3 6 0 [5, 6, 7] [1, 2, 3, 4, 5, 6] rfl
      | 4 => exact checkSeed_from_list 41 3 7 0 [0, 6, 7] [1, 2, 3, 4, 5, 5, 6] rfl
      | 5 => exact checkSeed_from_list 42 3 8 0 [0, 7, 7] [1, 2, 3, 4, 5, 5, 6, 6] rfl
      | 6 => exact attains_step_n (checkSeed_from_list 35 3 1 0 [5, 6, 6] [5] rfl)
      | 7 => exact checkSeed_from_list 43 3 10 7 [1, 2, 4] [0, 0, 3, 3, 5, 5, 6, 6, 7, 7] rfl
      | _ + 8 => exact False.elim (fin8_impossible hv)
    · intro k hk
      rw [Nat.add_right_comm k 8 3, exactF_m3_add8 (k + 3) (Nat.le_add_left 3 k)]
      exact attains_step_n hk

private theorem exact_m4_attains (n : Nat) : Attains 4 n (exactF 4 n) := by
  match n with
  | 0 => exact exact_n0_attains 4
  | 1 => exact checkSeed_from_list 44 4 1 1 [4, 5, 6, 7] [3] rfl
  | 2 => exact checkSeed_from_list 45 4 2 1 [3, 4, 6, 7] [3, 5] rfl
  | 3 => exact checkSeed_from_list 46 4 3 1 [1, 2, 5, 6] [3, 4, 7] rfl
  | 4 => exact checkSeed_from_list 47 4 4 0 [5, 6, 6, 7] [1, 2, 3, 4] rfl
  | 5 => exact checkSeed_from_list 48 4 5 0 [0, 1, 2, 4] [3, 5, 5, 6, 6] rfl
  | 6 => exact checkSeed_from_list 49 4 6 0 [0, 6, 6, 6] [1, 2, 3, 4, 5, 7] rfl
  | 7 => exact checkSeed_from_list 50 4 7 0 [0, 6, 7, 7] [1, 2, 3, 4, 5, 5, 6] rfl
  | 8 => exact checkSeed_from_list 51 4 8 0 [0, 4, 7, 7] [1, 2, 3, 4, 5, 5, 6, 6] rfl
  | r + 9 =>
    refine period (fun v => Attains 4 (v + 9) (exactF 4 (v + 9))) ?_ ?_ r
    · intro i
      rcases i with ⟨v, hv⟩
      dsimp only
      match v with
      | 0 => exact attains_step_n (checkSeed_from_list 44 4 1 1 [4, 5, 6, 7] [3] rfl)
      | 1 => exact attains_step_n (checkSeed_from_list 45 4 2 1 [3, 4, 6, 7] [3, 5] rfl)
      | 2 => exact attains_step_n (checkSeed_from_list 46 4 3 1 [1, 2, 5, 6] [3, 4, 7] rfl)
      | 3 => exact attains_step_n (checkSeed_from_list 47 4 4 0 [5, 6, 6, 7] [1, 2, 3, 4] rfl)
      | 4 => exact attains_step_n (checkSeed_from_list 48 4 5 0 [0, 1, 2, 4] [3, 5, 5, 6, 6] rfl)
      | 5 => exact attains_step_n (checkSeed_from_list 49 4 6 0 [0, 6, 6, 6] [1, 2, 3, 4, 5, 7] rfl)
      | 6 => exact attains_step_n (checkSeed_from_list 50 4 7 0 [0, 6, 7, 7] [1, 2, 3, 4, 5, 5, 6] rfl)
      | 7 => exact checkSeed_from_list 52 4 16 0 [0, 7, 7, 7] [0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6] rfl
      | _ + 8 => exact False.elim (fin8_impossible hv)
    · intro k hk
      rw [Nat.add_right_comm k 8 9, exactF_m4_add8 (k + 9) (Nat.le_add_left 9 k)]
      exact attains_step_n hk

private theorem exactF_ge5_ge1 (m n : Nat) (hm : 5 ≤ m) (hn : 1 ≤ n) :
    exactF m n = div8 (cap m n) := by
  unfold exactF isException
  have h50 : (m == 0) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 5) hm)
  have h51 : (m == 1) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 5) hm)
  have h52 : (m == 2) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 5) hm)
  have h53 : (m == 3) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 3 < 5) hm)
  have h54 : (m == 4) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 4 < 5) hm)
  have hn0 : (n == 0) = false := beq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hn)
  rw [h50, h51, h52, h53, h54, hn0]
  rfl

private theorem exact_upper_all (m n : Nat) (s : S) (a : List X) (b : List P) (k : Nat)
    (ha : a.length = m) (hb : b.length = n) (h : ∀ x, k ≤ cost s a b x) :
    k ≤ exactF m n := by
  unfold exactF
  cases hexc : isException m n
  · change k ≤ div8 (cap m n) - 0
    rw [Nat.sub_zero, ← ha, ← hb]
    exact upper_div8 s a b k h
  · change k ≤ div8 (cap m n) - 1
    unfold isException at hexc
    cases h1 : (n == 0 && rem4 m == 0)
    · rw [h1, Bool.false_or] at hexc
      cases h2 : (m == 0 && decide (1 ≤ n) && rem8 n == 0)
      · rw [h2, Bool.false_or] at hexc
        cases h3 : (m == 1 && rem8 n == 7)
        · rw [h3, Bool.false_or] at hexc
          cases h4 : (m == 0 && n == 2)
          · rw [h4, Bool.false_or] at hexc
            cases h5 : (m == 1 && n == 6)
            · rw [h5, Bool.false_or] at hexc
              cases h6 : (m == 2 && n == 5)
              · rw [h6, Bool.false_or] at hexc
                cases h7 : (m == 3 && n == 2)
                · rw [h7, Bool.false_or] at hexc
                  have hm4 : m = 4 := Nat.eq_of_beq_eq_true (andL hexc)
                  have hn8 : n = 8 := Nat.eq_of_beq_eq_true (andR hexc)
                  rw [hm4] at ha ⊢; rw [hn8] at hb ⊢
                  exact upper_sporadic_4_8 s a b ha hb k h
                · have hm3 : m = 3 := Nat.eq_of_beq_eq_true (andL h7)
                  have hn2 : n = 2 := Nat.eq_of_beq_eq_true (andR h7)
                  rw [hm3] at ha ⊢; rw [hn2] at hb ⊢
                  exact upper_sporadic_3_2 s a b ha hb k h
              · have hm2 : m = 2 := Nat.eq_of_beq_eq_true (andL h6)
                have hn5 : n = 5 := Nat.eq_of_beq_eq_true (andR h6)
                rw [hm2] at ha ⊢; rw [hn5] at hb ⊢
                exact upper_sporadic_2_5 s a b ha hb k h
            · have hm1 : m = 1 := Nat.eq_of_beq_eq_true (andL h5)
              have hn6 : n = 6 := Nat.eq_of_beq_eq_true (andR h5)
              rw [hm1] at ha ⊢; rw [hn6] at hb ⊢
              exact upper_sporadic_1_6 s a b ha hb k h
          · have hm0 : m = 0 := Nat.eq_of_beq_eq_true (andL h4)
            have hn2 : n = 2 := Nat.eq_of_beq_eq_true (andR h4)
            rw [hm0] at ha ⊢; rw [hn2] at hb ⊢
            have ha0 := len0_eq ha
            rw [ha0] at h
            exact upper_sporadic_0_2 s b hb k h
        · have hm1 : m = 1 := Nat.eq_of_beq_eq_true (andL h3)
          have hn7 : rem8 n = 7 := Nat.eq_of_beq_eq_true (andR h3)
          rw [hm1] at ha ⊢
          rw [← hb] at hn7 ⊢
          obtain ⟨v, hav⟩ := len1_eq ha
          rw [hav] at h
          exact upper_m1_mod8_7 s v b k hn7 h
      · have hm0 : m = 0 := Nat.eq_of_beq_eq_true (andL (andL h2))
        have hn8 : rem8 n = 0 := Nat.eq_of_beq_eq_true (andR h2)
        rw [hm0] at ha ⊢
        rw [← hb] at hn8 ⊢
        have ha0 := len0_eq ha
        rw [ha0] at h
        exact upper_m0_mod8 s b k hn8 h
    · have hn0 : n = 0 := Nat.eq_of_beq_eq_true (andL h1)
      have hm4 : rem4 m = 0 := Nat.eq_of_beq_eq_true (andR h1)
      rw [hn0] at hb ⊢
      rw [← ha] at hm4 ⊢
      have hb0 := len0_eq hb
      rw [hb0] at h
      exact upper_n0_mod4 s a k hm4 h

/-- Complete exact maximum frustration of `K_4 ∨ (m K_1 ⊔ n K_2)` for EVERY `(m, n) ∈ ℕ²`. -/
theorem complete_exact_frustration (m n : Nat) :
    (∀ (s : S) (a : List X) (b : List P) (k : Nat),
      a.length = m → b.length = n → (∀ x, k ≤ cost s a b x) → k ≤ exactF m n) ∧
    Attains m n (exactF m n) := by
  refine ⟨exact_upper_all m n, ?_⟩
  match m with
  | 0 => exact exact_m0_attains n
  | 1 => exact exact_m1_attains n
  | 2 => exact exact_m2_attains n
  | 3 => exact exact_m3_attains n
  | 4 => exact exact_m4_attains n
  | r + 5 =>
    match n with
    | 0 => exact exact_n0_attains (r + 5)
    | t + 1 =>
      rw [exactF_ge5_ge1 (r + 5) (t + 1) (Nat.le_add_left 5 r) (Nat.le_add_left 1 t)]
      obtain ⟨s, a, b, k, ha, hb, hc, hx⟩ :=
        sharp (r + 5) (t + 1) (Nat.le_add_left 5 r) (Nat.le_add_left 1 t)
      have hk_le : div8 (cap (r + 5) (t + 1)) ≤ k := by
        have hlt : div8 (cap (r + 5) (t + 1)) * 8 < (k + 1) * 8 := by
          rw [add_mul_z, Nat.one_mul]
          exact Nat.lt_of_le_of_lt (div8_floor (cap (r + 5) (t + 1))).1 hc
        exact Nat.le_of_lt_succ (lt_of_mul_right_z hlt)
      exact ⟨s, a, b, ha, hb, fun x => Nat.le_trans hk_le (hx x)⟩
