import Init

namespace Dist

/-! Odd-pairing certificate for nontrivial CSS logicals over GF(2).
Vectors are indicator functions `Nat → Bool` on coordinates `0, ..., n-1`. -/

/-- GF(2) dot product on the first `n` coordinates. -/
def dot : Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0, _, _ => false
  | n + 1, a, b => xor (a n && b n) (dot n a b)

/-- Coordinatewise sum over GF(2). -/
def vadd (a b : Nat → Bool) : Nat → Bool := fun i => xor (a i) (b i)

/-- GF(2) sum of a list of vectors (an arbitrary element of their span is such a sum
over a sub-collection). -/
def vsum : List (Nat → Bool) → (Nat → Bool)
  | [] => fun _ => false
  | r :: rs => vadd r (vsum rs)

theorem dot_vadd (n : Nat) (a b x : Nat → Bool) :
    dot n (vadd a b) x = xor (dot n a x) (dot n b x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot, ih, vadd]
    cases a n <;> cases b n <;> cases x n <;> cases dot n a x <;> cases dot n b x <;> rfl

theorem dot_nil (n : Nat) (x : Nat → Bool) : dot n (vsum []) x = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, vsum] at *; rw [ih]; rfl

theorem dot_congr (n : Nat) (a b x : Nat → Bool) (h : ∀ i, i < n → a i = b i) :
    dot n a x = dot n b x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot]
    rw [h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- Every GF(2) combination of rows orthogonal to `x` is orthogonal to `x`. -/
theorem vsum_orth (n : Nat) (x : Nat → Bool) (rows : List (Nat → Bool))
    (h : ∀ r, r ∈ rows → dot n r x = false) :
    ∀ S : List (Nat → Bool), (∀ r, r ∈ S → r ∈ rows) → dot n (vsum S) x = false := by
  intro S hS
  induction S with
  | nil => exact dot_nil n x
  | cons r rs ih =>
    simp only [vsum]
    rw [dot_vadd, h r (hS r (List.mem_cons_self ..)),
      ih (fun q hq => hS q (List.mem_cons_of_mem r hq))]
    rfl

/-- Odd-pairing certificate: if `x` is orthogonal to every row of the stabilizer matrix
and `dot v x = 1`, then `v` is not in the GF(2) row span (so `v`, if a cycle, is a
nontrivial logical). -/
theorem not_in_span (n : Nat) (x v : Nat → Bool) (rows : List (Nat → Bool))
    (h : ∀ r, r ∈ rows → dot n r x = false) (hv : dot n v x = true) :
    ∀ S : List (Nat → Bool), (∀ r, r ∈ S → r ∈ rows) → ∃ i, i < n ∧ vsum S i ≠ v i := by
  intro S hS
  apply Classical.byContradiction
  intro hne
  have heq : ∀ i, i < n → vsum S i = v i := by
    intro i hi
    apply Classical.byContradiction
    intro hneq
    exact hne ⟨i, hi, hneq⟩
  have h1 := vsum_orth n x rows h S hS
  rw [dot_congr n (vsum S) v x heq, hv] at h1
  exact Bool.noConfusion h1

/-! Sparse binary check matrices of a monomial quasi-cyclic matrix. -/

/-- Binary rows of a monomial matrix: entry `(j, s)` of row `i` puts, in block row
`(i, r)`, a one at coordinate `j * P + (r + s) % P`. -/
def rowsOf (M : List (List (Nat × Nat))) (P : Nat) : List (List Nat) :=
  M.flatMap (fun row => (List.range P).map (fun r => row.map (fun e => e.1 * P + (r + e.2) % P)))

/-- Size of the intersection of two coordinate lists. -/
def cnt (a b : List Nat) : Nat := (a.filter (fun c => b.contains c)).length

/-- `H v = 0` over GF(2) for the sparse binary rows of `M`. -/
def inKer (M : List (List (Nat × Nat))) (P : Nat) (v : List Nat) : Bool :=
  (rowsOf M P).all (fun ρ => cnt ρ v % 2 == 0)

/-- Polynomial CSS condition `A · conj(B)^T = 0` over `F2[t]/(t^P - 1)`: for every row
pair and every exponent `d`, the number of shared blocks `j` with
`a_j - b_j ≡ d (mod P)` is even. -/
def cssPoly (A B : List (List (Nat × Nat))) (P : Nat) : Bool :=
  A.all (fun a => B.all (fun b => (List.range P).all (fun d =>
    ((a.flatMap (fun e => (b.filter (fun f => f.1 == e.1)).map
        (fun f => (e.2 + P - f.2) % P))).filter (fun t => t == d)).length % 2 == 0)))

/-- Strictly increasing list (distinct coordinates). -/
def incr : List Nat → Bool
  | a :: b :: r => a < b && incr (b :: r)
  | _ => true

/-- Every row of `M` has exactly `w` monomials in distinct blocks. -/
def rowWeight (M : List (List (Nat × Nat))) (w : Nat) : Bool :=
  M.all (fun row => row.length == w && incr (row.map (·.1)))

end Dist
