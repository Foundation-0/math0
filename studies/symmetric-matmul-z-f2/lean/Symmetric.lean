import Init

/- A coordinate certificate for the full ordered product of symmetric matrices.
   Rows and tensor positions are zero based. Wire numbers start at one. -/
namespace Symmetric
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Term where
  a : List Int
  b : List Int
  c : List Int

structure Stage where
  gates : List (Nat × Int)
  picks : List Nat

structure Scheme where
  terms : List Term
  left : Stage
  right : Stage
  finish : Stage

def reduce (binary : Bool) (x : Int) : Int :=
  if binary then x % 2 else x

def sym (i j : Nat) : Nat :=
  let r := min i j
  let s := max i j
  if r == 0 then s else if r == 1 then 2 + s else 5

-- Coefficient of A[i] B[j] in the entry at row k / 3 and column k % 3.
def target (i j k : Nat) : Int :=
  (List.range 3).foldl (fun acc t =>
    if sym (k / 3) t == i && sym t (k % 3) == j then acc + 1 else acc) 0

def coefficient (s : Scheme) (binary : Bool) (i j k : Nat) : Int :=
  reduce binary (s.terms.foldl (fun acc t =>
    acc + t.a.getD i 0 * t.b.getD j 0 * t.c.getD k 0) 0)

def Identity (s : Scheme) (binary : Bool) : Prop :=
  ∀ i j k : Nat, i < 6 → j < 6 → k < 9 → coefficient s binary i j k = target i j k

def allCoefficients (s : Scheme) (binary : Bool) : Bool :=
  (List.range 6).all fun i => (List.range 6).all fun j =>
    (List.range 9).all fun k => decide (coefficient s binary i j k = target i j k)

theorem fromCoordinates (s : Scheme) (b : Bool) (h : allCoefficients s b = true) :
    Identity s b := by
  intro i j k hi hj hk
  unfold allCoefficients at h
  have u := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have v := List.all_eq_true.mp u j (List.mem_range.mpr hj)
  exact of_decide_eq_true (List.all_eq_true.mp v k (List.mem_range.mpr hk))

def valid (d n : Nat) (p : Stage) (binary : Bool) : Bool :=
  p.picks.length == n &&
  p.picks.all (fun x => 0 < x && x ≤ d + p.gates.length) &&
  p.gates.zipIdx.all fun (g, i) =>
    0 < g.1 && g.1 ≤ d + i && 0 < g.2.natAbs && g.2.natAbs ≤ d + i &&
    g.1 != g.2.natAbs && (!binary || 0 < g.2)

def run (p : Stage) (binary : Bool) (inputs : List Int) : List Int :=
  let wires := p.gates.foldl (fun a g =>
    let x := a.getD (g.1 - 1) 0
    let y := a.getD (g.2.natAbs - 1) 0
    a ++ [reduce binary (if g.2 < 0 then x - y else x + y)]) inputs
  p.picks.map fun k => wires.getD (k - 1) 0

def basis (n k : Nat) : List Int :=
  (List.range n).map fun i => if i == k then 1 else 0

def legalRow (b : Bool) (n : Nat) (r : List Int) : Bool :=
  r.length == n && r.any (· != 0) &&
    r.all (fun x => x == 0 || x == 1 || (!b && x == -1))

-- Evaluate every column of every linear map on the corresponding basis vector.
def implements (s : Scheme) (b : Bool) : Bool :=
  valid 6 15 s.left b && valid 6 15 s.right b && valid 15 9 s.finish b &&
  s.terms.all (fun t => legalRow b 6 t.a && legalRow b 6 t.b && legalRow b 9 t.c) &&
  (List.range 6).all (fun i =>
    (run s.left b (basis 6 i) == s.terms.map (fun t => t.a.getD i 0)) &&
    (run s.right b (basis 6 i) == s.terms.map (fun t => t.b.getD i 0))) &&
  (List.range 15).map (fun r => run s.finish b (basis 15 r)) == s.terms.map Term.c

def cost (s : Scheme) : Nat × Nat × Nat :=
  (s.left.gates.length, s.right.gates.length, s.finish.gates.length)

def additions (s : Scheme) : Nat :=
  s.left.gates.length + s.right.gates.length + s.finish.gates.length

def nonzeros (s : Scheme) : Nat :=
  s.terms.foldl (fun a t => a + (t.a ++ t.b ++ t.c).countP (· != 0)) 0

-- In characteristic two a distinct requested non-unit row needs its own gate.
-- The third component counts rows of the transposed output map.
def forced (rows : List (List Int)) : Nat :=
  let modTwo := rows.map (fun r => r.map (reduce true))
  (modTwo.eraseDups.filter (fun r => 1 < r.countP (· != 0))).length

def distinctSums (s : Scheme) : Nat × Nat × Nat :=
  (forced (s.terms.map Term.a), forced (s.terms.map Term.b), forced (s.terms.map Term.c))

def integer : Scheme where
  terms := [
    ⟨[0, 1, 0, 0, 0, 0], [1, 0, 1, -1, 1, 0], [0, 0, 0, 1, 0, 0, -1, 0, 0]⟩,
    ⟨[1, -1, 0, 0, 0, 0], [0, 1, -1, 0, 0, 0], [-1, 0, -1, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[0, 1, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 0]⟩,
    ⟨[1, -1, -1, 0, 0, 0], [1, 1, -1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[0, 1, 0, -1, 0, 0], [0, 0, 0, 1, -1, 0], [0, 0, 0, 1, -1, 0, -1, 1, 0]⟩,
    ⟨[0, 0, 0, 0, 1, 0], [0, 1, -1, 1, 0, -1], [0, 0, -1, 0, 0, -1, 0, 0, 0]⟩,
    ⟨[0, 1, 0, 0, -1, 0], [0, 1, -1, 1, -1, 0], [0, 0, -1, 1, 0, -1, -1, 0, 0]⟩,
    ⟨[0, 0, 1, 0, -1, 0], [0, 0, 0, 0, 1, -1], [0, 0, -1, 0, 0, 0, 0, 0, -1]⟩,
    ⟨[0, 0, 0, 1, 1, 0], [0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 1, 1, 0, 0, 0]⟩,
    ⟨[0, 1, 0, -1, -1, 0], [0, 1, 0, 1, -1, 0], [0, 1, 1, -1, 1, 1, 1, -1, 0]⟩,
    ⟨[1, 0, 1, -1, -1, 0], [0, 1, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[0, 1, 1, -1, -1, 0], [0, 1, 0, 0, -1, 0], [0, -1, -1, 0, 0, 0, -1, 1, 0]⟩,
    ⟨[0, 1, 1, -1, 0, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, -1, 1, 0]⟩,
    ⟨[0, 0, 0, 0, 1, 1], [0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1]⟩,
    ⟨[0, 0, 1, 0, -1, -1], [0, 0, 1, 0, 1, -1], [0, 0, 0, 0, 0, 0, 0, 0, 1]⟩]
  left := ⟨[
    (5, 6), (4, 5), (3, -5), (2, -4), (2, -5), (2, 3),
    (1, -2), (3, -7), (2, -8), (3, 15), (1, -12), (7, 16),
    (13, 16)],
    [2, 13, 12, 17, 10, 5, 11, 9, 8, 15, 19, 16, 18, 7, 14]⟩
  right := ⟨[
    (5, -6), (4, -5), (3, 5), (2, -3), (2, -5), (2, 4),
    (1, 2), (3, 7), (8, 10), (2, 8), (1, 10), (7, 15),
    (13, -15)],
    [19, 10, 13, 17, 8, 18, 15, 7, 12, 16, 2, 11, 5, 9, 14]⟩
  finish := ⟨[
    (10, -5), (10, 9), (13, 12), (18, -16), (11, -12), (17, -6),
    (21, -7), (7, 1), (15, 14), (24, -8), (14, 3), (26, -19),
    (27, -23), (17, -5), (23, -16), (22, 20), (31, -2), (32, -8),
    (20, 17), (4, 3), (35, -2)],
    [36, 34, 33, 30, 29, 22, 28, 19, 25]⟩

def binary : Scheme where
  terms := [
    ⟨[0, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [1, 0, 1, 1, 0, 1, 1, 0, 1]⟩,
    ⟨[1, 1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 1, 1], [0, 0, 1, 0, 0, 1, 0, 0, 1]⟩,
    ⟨[0, 1, 1, 0, 0, 0], [1, 1, 1, 0, 1, 0], [0, 0, 1, 0, 0, 1, 1, 0, 1]⟩,
    ⟨[1, 1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[0, 1, 0, 1, 0, 0], [0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1, 1, 1, 1]⟩,
    ⟨[0, 0, 0, 0, 1, 0], [0, 1, 1, 1, 1, 0], [0, 0, 0, 1, 0, 1, 1, 0, 1]⟩,
    ⟨[0, 0, 1, 0, 1, 0], [0, 1, 1, 0, 1, 1], [0, 0, 0, 0, 0, 1, 0, 0, 1]⟩,
    ⟨[0, 0, 0, 1, 1, 0], [0, 1, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0]⟩,
    ⟨[0, 1, 0, 1, 1, 0], [0, 1, 0, 1, 1, 0], [0, 1, 0, 1, 1, 1, 1, 1, 1]⟩,
    ⟨[1, 0, 1, 1, 1, 0], [0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[0, 1, 1, 1, 1, 0], [0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 0, 1, 1, 1, 1]⟩,
    ⟨[0, 1, 1, 1, 0, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 1, 1]⟩,
    ⟨[0, 0, 0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1]⟩,
    ⟨[0, 1, 1, 0, 1, 1], [0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1]⟩]
  left := ⟨[
    (1, 2), (2, 3), (1, 8), (2, 4), (3, 5), (4, 5),
    (2, 12), (9, 13), (3, 13), (5, 6), (8, 16), (12, 17)],
    [2, 7, 3, 8, 9, 10, 5, 11, 12, 13, 14, 15, 18, 16, 17]⟩
  right := ⟨[
    (1, 2), (1, 3), (4, 5), (2, 4), (2, 9), (2, 5),
    (3, 6), (3, 5), (7, 14), (3, 11), (12, 13), (8, 17)],
    [7, 8, 18, 15, 3, 9, 16, 17, 10, 11, 2, 12, 5, 13, 14]⟩
  finish := ⟨[
    (7, 1), (10, 6), (17, 16), (18, 12), (19, 13), (4, 3),
    (20, 15), (21, 8), (5, 1), (23, 22), (25, 14), (20, 16),
    (22, 4), (23, 19), (17, 9), (24, 21), (12, 11), (32, 10),
    (33, 9), (24, 2)],
    [35, 34, 31, 18, 30, 29, 28, 27, 26]⟩

def published : Scheme where
  terms := [
    ⟨[0, 1, 1, 0, 0, 0], [1, -1, -1, 0, 1, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[1, 0, 1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1, -1], [0, 0, 0, 0, 0, 0, 1, 1, 1]⟩,
    ⟨[1, 1, 0, 0, 0, 0], [1, 0, -1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[1, 1, 1, 0, 0, 0], [1, -1, -1, 0, 0, 0], [-1, -1, -1, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[0, 1, 0, 0, 0, 0], [1, 0, -1, -1, 1, 0], [0, -1, 0, 1, 0, 0, 0, 0, 0]⟩,
    ⟨[0, 1, 0, 1, 0, 0], [0, 0, 0, 1, -1, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0]⟩,
    ⟨[0, 0, 0, 1, 1, 0], [0, 1, 0, -1, 0, 0], [0, 0, 0, 0, -1, -1, 0, 0, 0]⟩,
    ⟨[0, 0, 1, 0, 0, 0], [1, -1, 0, 0, 1, -1], [0, 0, -1, 0, 0, 0, 1, 0, 0]⟩,
    ⟨[0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, -1], [0, 0, 0, 0, 0, 0, -1, 0, -1]⟩,
    ⟨[0, 1, 0, 1, 1, 0], [0, 1, 0, -1, 1, 0], [0, 0, 0, 1, 1, 1, 0, 0, 0]⟩,
    ⟨[0, 0, 1, 0, 1, 0], [0, 1, -1, 0, -1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 0]⟩,
    ⟨[0, 1, 0, 0, 1, 0], [0, 1, -1, -1, 1, 0], [0, 0, 0, -1, 0, -1, 0, 0, 0]⟩,
    ⟨[0, 0, 0, 0, 1, 1], [0, 0, 1, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, -1, -1]⟩,
    ⟨[0, 0, 0, 0, 1, 0], [0, 1, -1, -1, 0, 1], [0, 0, 0, 0, 0, 1, 0, -1, 0]⟩]
  left := ⟨[
    (5, 6), (4, 5), (3, 6), (3, 5), (2, 5), (2, 4),
    (2, 3), (1, 3), (1, 2), (3, 7), (2, 8), (1, 13)],
    [13, 14, 16, 15, 18, 2, 12, 8, 3, 9, 17, 10, 11, 7, 5]⟩
  right := ⟨[
    (5, -6), (4, -5), (3, -6), (2, -4), (1, -2), (1, -3),
    (3, 7), (10, -9), (2, -8), (12, -2), (7, 11), (12, -8),
    (15, -3), (2, -13), (5, 16)],
    [21, 11, 13, 12, 16, 18, 8, 10, 17, 7, 15, 20, 19, 9, 14]⟩
  finish := ⟨[
    (1, -5), (11, -8), (3, -14), (18, -10), (18, 12), (20, -15),
    (12, 9), (22, 3), (23, -10), (17, 15), (25, -13), (17, 7),
    (11, 7), (28, 6), (29, -13), (16, 2), (31, -9), (16, 4),
    (33, -6), (4, 2), (35, -5)],
    [36, 34, 32, 30, 27, 26, 24, 21, 19]⟩

theorem integer_identity : Identity integer false :=
  fromCoordinates _ _ (by decide +kernel)

theorem integer_program : implements integer false = true := by decide +kernel

theorem integer_products : integer.terms.length = 15 := by decide +kernel

theorem integer_additions : cost integer = (13, 13, 21) ∧ additions integer = 47 := by decide +kernel

theorem integer_nonzeros : nonzeros integer = 115 := by decide +kernel

theorem binary_identity : Identity binary true :=
  fromCoordinates _ _ (by decide +kernel)

theorem binary_program : implements binary true = true := by decide +kernel

theorem binary_products : binary.terms.length = 15 := by decide +kernel

theorem binary_additions : cost binary = (12, 12, 20) ∧ additions binary = 44 := by decide +kernel

theorem binary_nonzeros : nonzeros binary = 122 := by decide +kernel

theorem published_identity : Identity published false :=
  fromCoordinates _ _ (by decide +kernel)

theorem published_program : implements published false = true := by decide +kernel

theorem published_products : published.terms.length = 15 := by decide +kernel

theorem published_additions : cost published = (12, 15, 21) ∧ additions published = 48 := by decide +kernel

theorem published_nonzeros : nonzeros published = 108 := by decide +kernel

theorem published_distinct : distinctSums published = (12, 15, 15) := by decide +kernel

theorem published_binary : Identity published true :=
  fromCoordinates _ _ (by decide +kernel)

#print axioms fromCoordinates
#print axioms integer_identity
#print axioms integer_program
#print axioms integer_products
#print axioms integer_additions
#print axioms integer_nonzeros
#print axioms binary_identity
#print axioms binary_program
#print axioms binary_products
#print axioms binary_additions
#print axioms binary_nonzeros
#print axioms published_identity
#print axioms published_program
#print axioms published_products
#print axioms published_additions
#print axioms published_nonzeros
#print axioms published_distinct
#print axioms published_binary

end Symmetric
