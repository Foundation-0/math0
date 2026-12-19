/-
  Karp minimum-cycle-mean strong duality, Bellman–Ford potential certificates,
  min-plus (tropical) eigenvectors, and a phase-interference separation witness.

  Pure `Init`, no imports beyond the prelude, and every theorem is axiom-free.

  Encoding (all quantities in `Nat`, no subtraction):
  * A rational cycle-mean bound `λ = lamNum / lamDen` is kept as a numerator and
    denominator; a rational potential `u` is kept pre-scaled as `U = lamDen * u`.
  * The Bellman–Ford inequality `u i - u j ≤ w i j - λ` on edge `(i, j)` is
    written additively as `U i + lamNum ≤ U j + lamDen * w i j`.
  * Weights, potentials and `λ` are taken nonnegative. This loses nothing:
    potentials are defined up to an additive constant, and shifting every edge
    weight by `c` shifts every cycle mean by exactly `c` (`walkWeight_shift`).
-/

namespace KarpBellmanFordDual

/-! ## Section 0 — axiom-free arithmetic helpers -/

theorem add_left_cancel' : ∀ (k : Nat) {a b : Nat}, k + a = k + b → a = b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, a, b, h => by
      rw [Nat.succ_add, Nat.succ_add] at h
      exact add_left_cancel' k (Nat.succ.inj h)

theorem le_of_add_le_add_left' : ∀ (k : Nat) {a b : Nat}, k + a ≤ k + b → a ≤ b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, a, b, h => by
      rw [Nat.succ_add, Nat.succ_add] at h
      exact le_of_add_le_add_left' k (Nat.le_of_succ_le_succ h)

theorem mul_assoc' (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
      show a * b * c + a * b = a * (b * c + b)
      rw [Nat.mul_add, mul_assoc' a b c]

/-! ## Section 1 — graphs, walks, potentials, weak duality -/

/-- Edge membership in an edge list. -/
def InE : List (Nat × Nat) → Nat → Nat → Prop
  | [], _, _ => False
  | (x, y) :: t, a, b => (x = a ∧ y = b) ∨ InE t a b

/-- A walk from `a` visiting the vertices `p` in order, every step an edge of `E`. -/
def WalkIn (E : List (Nat × Nat)) : Nat → List Nat → Prop
  | _, [] => True
  | a, b :: bs => InE E a b ∧ WalkIn E b bs

/-- Final vertex of the walk. -/
def lastV : Nat → List Nat → Nat
  | a, [] => a
  | _, b :: bs => lastV b bs

/-- Total weight of the walk. -/
def walkWeight (w : Nat → Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | a, b :: bs => w a b + walkWeight w b bs

/-- Closed walk of length `p.length ≥ 1` from `s` back to `s` inside `E`. -/
structure ClosedWalk (E : List (Nat × Nat)) (s : Nat) (p : List Nat) : Prop where
  edges : WalkIn E s p
  closes : lastV s p = s
  nonempty : 1 ≤ p.length

/-- Bellman–Ford potential certificate for the cycle-mean bound `lamNum / lamDen`:
    `u i - u j ≤ w i j - λ` on every edge, with `U = lamDen * u`. -/
def Potential (E : List (Nat × Nat)) (w : Nat → Nat → Nat) (U : Nat → Nat)
    (lamNum lamDen : Nat) : Prop :=
  ∀ a b, InE E a b → U a + lamNum ≤ U b + lamDen * w a b

/-- Zero slack on every edge of a walk (complementary slackness). -/
def Tight (w : Nat → Nat → Nat) (U : Nat → Nat) (lamNum lamDen : Nat) :
    Nat → List Nat → Prop
  | _, [] => True
  | a, b :: bs => U a + lamNum = U b + lamDen * w a b ∧ Tight w U lamNum lamDen b bs

/-- Telescoping along an arbitrary walk: `Σ (u i - u j)` collapses to the endpoints. -/
theorem telescope_le (E : List (Nat × Nat)) (w : Nat → Nat → Nat) (U : Nat → Nat)
    (lamNum lamDen : Nat) (hU : Potential E w U lamNum lamDen) :
    ∀ (a : Nat) (p : List Nat), WalkIn E a p →
      U a + lamNum * p.length ≤ U (lastV a p) + lamDen * walkWeight w a p
  | a, [], _ => Nat.le_refl _
  | a, b :: bs, ⟨hab, hrest⟩ => by
      have h1 := hU a b hab
      have ih := telescope_le E w U lamNum lamDen hU b bs hrest
      show U a + lamNum * (bs.length + 1) ≤ U (lastV b bs) + lamDen * (w a b + walkWeight w b bs)
      rw [Nat.mul_succ, Nat.mul_add, ← Nat.add_assoc, Nat.add_right_comm (U a)]
      rw [Nat.add_comm (lamDen * w a b), ← Nat.add_assoc]
      apply Nat.le_trans (Nat.add_le_add_right h1 _)
      rw [Nat.add_right_comm]
      exact Nat.add_le_add_right ih _

/-- Equality form of the telescoping identity on a zero-slack walk. -/
theorem telescope_eq (w : Nat → Nat → Nat) (U : Nat → Nat) (lamNum lamDen : Nat) :
    ∀ (a : Nat) (p : List Nat), Tight w U lamNum lamDen a p →
      U a + lamNum * p.length = U (lastV a p) + lamDen * walkWeight w a p
  | a, [], _ => rfl
  | a, b :: bs, ⟨h1, hrest⟩ => by
      have ih := telescope_eq w U lamNum lamDen b bs hrest
      show U a + lamNum * (bs.length + 1) = U (lastV b bs) + lamDen * (w a b + walkWeight w b bs)
      rw [Nat.mul_succ, Nat.mul_add, ← Nat.add_assoc, Nat.add_right_comm (U a), h1]
      rw [Nat.add_comm (lamDen * w a b), ← Nat.add_assoc, Nat.add_right_comm (U b), ih]

/-- **Weak duality.** A Bellman–Ford certificate for `λ = lamNum / lamDen` bounds the
    mean of every closed walk from below: `L * lamNum ≤ lamDen * w(C)`. -/
theorem weak_duality_cycle (E : List (Nat × Nat)) (w : Nat → Nat → Nat) (U : Nat → Nat)
    (lamNum lamDen : Nat) (hU : Potential E w U lamNum lamDen)
    (s : Nat) (p : List Nat) (hC : ClosedWalk E s p) :
    p.length * lamNum ≤ lamDen * walkWeight w s p := by
  have h := telescope_le E w U lamNum lamDen hU s p hC.edges
  rw [hC.closes, Nat.mul_comm lamNum] at h
  exact le_of_add_le_add_left' _ h

/-- Constant weight shift moves every walk weight by `c * length` (justifies `Nat` weights). -/
theorem walkWeight_shift (w : Nat → Nat → Nat) (c : Nat) :
    ∀ (a : Nat) (p : List Nat),
      walkWeight (fun i j => w i j + c) a p = walkWeight w a p + c * p.length
  | _, [] => rfl
  | a, b :: bs => by
      show w a b + c + walkWeight (fun i j => w i j + c) b bs
          = w a b + walkWeight w b bs + c * (bs.length + 1)
      rw [walkWeight_shift w c b bs, Nat.mul_succ]
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm c, Nat.add_comm c (c * bs.length)]

/-! ## Section 2 — strong duality via a zero-slack (critical) cycle -/

/-- **Strong duality / Karp certificate.** A feasible potential plus a closed walk
    with zero slack on every edge pins `λ` down exactly: the critical cycle attains
    `L* * lamNum = lamDen * w(C*)`, every closed walk satisfies the weak bound, and
    hence (for `lamDen > 0`) `w(C*)/L* ≤ w(C)/L` for every closed walk `C`. -/
theorem strong_duality_from_zero_slack_cycle (E : List (Nat × Nat)) (w : Nat → Nat → Nat)
    (U : Nat → Nat) (lamNum lamDen : Nat) (hden : 0 < lamDen)
    (hU : Potential E w U lamNum lamDen)
    (s : Nat) (p : List Nat) (hC : ClosedWalk E s p) (hT : Tight w U lamNum lamDen s p) :
    p.length * lamNum = lamDen * walkWeight w s p ∧
    (∀ t q, ClosedWalk E t q → q.length * lamNum ≤ lamDen * walkWeight w t q) ∧
    (∀ t q, ClosedWalk E t q →
      walkWeight w s p * q.length ≤ walkWeight w t q * p.length) := by
  have heq : p.length * lamNum = lamDen * walkWeight w s p := by
    have h := telescope_eq w U lamNum lamDen s p hT
    rw [hC.closes, Nat.mul_comm lamNum] at h
    exact add_left_cancel' _ h
  refine ⟨heq, fun t q hq => weak_duality_cycle E w U lamNum lamDen hU t q hq, ?_⟩
  intro t q hq
  have hw := weak_duality_cycle E w U lamNum lamDen hU t q hq
  apply Nat.le_of_mul_le_mul_left _ hden
  calc lamDen * (walkWeight w s p * q.length)
      = lamDen * walkWeight w s p * q.length := (mul_assoc' _ _ _).symm
    _ = p.length * lamNum * q.length := by rw [heq]
    _ = p.length * (q.length * lamNum) := by rw [mul_assoc', Nat.mul_comm lamNum]
    _ ≤ p.length * (lamDen * walkWeight w t q) := Nat.mul_le_mul_left _ hw
    _ = lamDen * (walkWeight w t q * p.length) := by rw [Nat.mul_comm p.length, mul_assoc']

/-! ## Section 3 — right min-plus eigenvectors -/

/-- Right min-plus eigenvector `V = lamDen * v` with eigenvalue `lamNum / lamDen`:
    `min_j (w i j + v j) = λ + v i` at every node `i < n`, i.e. `≥` on every edge
    and `=` on at least one outgoing edge of each node. -/
structure TropicalEigen (n : Nat) (E : List (Nat × Nat)) (w : Nat → Nat → Nat)
    (V : Nat → Nat) (lamNum lamDen : Nat) : Prop where
  lower : ∀ a b, InE E a b → lamNum + V a ≤ lamDen * w a b + V b
  attained : ∀ a, a < n → ∃ b, InE E a b ∧ lamNum + V a = lamDen * w a b + V b

/-- **Eigenvector ⇒ potential.** A right tropical eigenvector is a Bellman–Ford
    certificate (in the `u i - u j ≤ w i j - λ` orientation the eigenvector itself is
    the potential; in the opposite orientation `u_j - u_i ≤ w_ij - λ` it is `u = -v`),
    so `λ` bounds every cycle mean from below. -/
theorem tropical_eigenvector_implies_potential (n : Nat) (E : List (Nat × Nat))
    (w : Nat → Nat → Nat) (V : Nat → Nat) (lamNum lamDen : Nat)
    (hV : TropicalEigen n E w V lamNum lamDen) :
    Potential E w V lamNum lamDen ∧
    (∀ s p, ClosedWalk E s p → p.length * lamNum ≤ lamDen * walkWeight w s p) := by
  have hP : Potential E w V lamNum lamDen := by
    intro a b hab
    have h := hV.lower a b hab
    rw [Nat.add_comm lamNum, Nat.add_comm (lamDen * w a b)] at h
    exact h
  exact ⟨hP, fun s p hC => weak_duality_cycle E w V lamNum lamDen hP s p hC⟩

/-! ## Section 4 — the concrete 4-node ring + chords instance (`λ = 3/2`) -/

/-- Edges `(0,1):3 (1,2):1 (2,3):4 (3,0):2 (0,2):2 (2,0):1 (1,3):2 (3,1):5`. -/
def E4 : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (2, 0), (1, 3), (3, 1)]

def w4 : Nat → Nat → Nat
  | 0, 1 => 3 | 1, 2 => 1 | 2, 3 => 4 | 3, 0 => 2
  | 0, 2 => 2 | 2, 0 => 1 | 1, 3 => 2 | 3, 1 => 5
  | _, _ => 0

/-- `2 * u` for `u = (1, 0, 1/2, 0)` (the source potential `(-1, 0, -1/2, 0)` written in
    the `u i - u j` orientation). -/
def U4 : Nat → Nat
  | 0 => 2 | 1 => 0 | 2 => 1 | _ => 0

/-- `2 * v + 2` for `v = (0, -1, -1/2, 1/2)` (eigenvectors are defined up to a constant). -/
def V4 : Nat → Nat
  | 0 => 2 | 1 => 0 | 2 => 1 | _ => 3

/-- Every edge of `E4` is one of the eight listed pairs. -/
theorem inE4_cases {a b : Nat} (h : InE E4 a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1.symm, h2.symm⟩))))))
  · exact h.elim

/-- (a) Bellman–Ford feasibility of `λ = 3/2` on all eight edges. -/
theorem t5_potential_feasible : Potential E4 w4 U4 3 2 := by
  intro a b h
  rcases inE4_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The critical cycle `0 → 2 → 0`. -/
theorem t5_critical_closed : ClosedWalk E4 0 [2, 0] :=
  ⟨⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))), trivial⟩, rfl, by decide⟩

/-- (b) Length `2`, weight `3`, zero slack on both critical edges. -/
theorem t5_critical_cycle :
    [2, 0].length = 2 ∧ walkWeight w4 0 [2, 0] = 3 ∧ Tight w4 U4 3 2 0 [2, 0] :=
  ⟨rfl, rfl, ⟨rfl, rfl, trivial⟩⟩

/-- Exact value: the minimum cycle mean of the instance is `3/2`, certified by duality. -/
theorem t5_min_cycle_mean :
    [2, 0].length * 3 = 2 * walkWeight w4 0 [2, 0] ∧
    (∀ t q, ClosedWalk E4 t q → q.length * 3 ≤ 2 * walkWeight w4 t q) ∧
    (∀ t q, ClosedWalk E4 t q → walkWeight w4 0 [2, 0] * q.length ≤ walkWeight w4 t q * 2) :=
  strong_duality_from_zero_slack_cycle E4 w4 U4 3 2 (by decide) t5_potential_feasible
    0 [2, 0] t5_critical_closed t5_critical_cycle.2.2

/-- (c) The seven elementary cycles, `(length, weight)`:
    `020 (2,3)`, `0120 (3,5)`, `0130 (3,7)`, `01230 (4,10)`, `0230 (3,8)`,
    `1231 (3,10)`, `131 (2,7)`; each satisfies `2 * weight ≥ 3 * length`. -/
theorem t5_seven_cycles :
    ([2, 0].length = 2 ∧ walkWeight w4 0 [2, 0] = 3 ∧ 3 * 2 ≤ 2 * 3) ∧
    ([1, 2, 0].length = 3 ∧ walkWeight w4 0 [1, 2, 0] = 5 ∧ 3 * 3 ≤ 2 * 5) ∧
    ([1, 3, 0].length = 3 ∧ walkWeight w4 0 [1, 3, 0] = 7 ∧ 3 * 3 ≤ 2 * 7) ∧
    ([1, 2, 3, 0].length = 4 ∧ walkWeight w4 0 [1, 2, 3, 0] = 10 ∧ 3 * 4 ≤ 2 * 10) ∧
    ([2, 3, 0].length = 3 ∧ walkWeight w4 0 [2, 3, 0] = 8 ∧ 3 * 3 ≤ 2 * 8) ∧
    ([2, 3, 1].length = 3 ∧ walkWeight w4 1 [2, 3, 1] = 10 ∧ 3 * 3 ≤ 2 * 10) ∧
    ([3, 1].length = 2 ∧ walkWeight w4 1 [3, 1] = 7 ∧ 3 * 2 ≤ 2 * 7) := by
  decide

/-- (d) `V4` is an exact right min-plus eigenvector with eigenvalue `3/2` on all 4 nodes. -/
theorem t5_eigenvector : TropicalEigen 4 E4 w4 V4 3 2 := by
  refine ⟨?_, ?_⟩
  · intro a b h
    rcases inE4_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro a ha
    match a, ha with
    | 0, _ => exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), rfl⟩
    | 1, _ => exact ⟨2, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
    | 2, _ => exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))), rfl⟩
    | 3, _ => exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩
    | k + 4, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 k))

/-- The eigenvector is itself a second, independent Bellman–Ford certificate. -/
theorem t5_eigenvector_potential :
    Potential E4 w4 V4 3 2 ∧
    (∀ s p, ClosedWalk E4 s p → p.length * 3 ≤ 2 * walkWeight w4 s p) :=
  tropical_eigenvector_implies_potential 4 E4 w4 V4 3 2 t5_eigenvector

/-! ## Section 5 — separation: idempotent min-plus vs signed phase interference -/

/-- Min-plus semiring on `Nat ∪ {∞}` (`none = ∞`, the tropical zero). -/
def tadd : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (Nat.min a b)

/-- Tropical addition is idempotent: `min a a = a`. -/
theorem tadd_idem : ∀ x : Option Nat, tadd x x = x
  | none => rfl
  | some a => congrArg some (by
      show @ite _ (a ≤ a) (Nat.decLe a a) a a = a
      cases Nat.decLe a a <;> rfl)

/-- Tropical addition is zero-sum-free: a sum is `∞` only if every summand is `∞`.
    In particular no finite element has an additive inverse — nothing cancels. -/
theorem tadd_eq_top : ∀ x y : Option Nat, tadd x y = none → x = none ∧ y = none
  | none, none, _ => ⟨rfl, rfl⟩
  | none, some _, h => by cases h
  | some _, none, h => by cases h
  | some _, some _, h => by cases h

theorem tadd_no_inverse (a : Nat) (y : Option Nat) : tadd (some a) y ≠ none :=
  fun h => by cases (tadd_eq_top _ _ h).1

/-- Gaussian-integer phasors (`re`, `im`) for the signed side. -/
def gadd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

def gmul (x y : Int × Int) : Int × Int := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Unit phasor `i^k` (phase `k·π/2`). -/
def ipow : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 => gmul (0, 1) (ipow k)

/-- **Separation witness on the 4-cycle.**
    Signed side: the splay state on a 4-node ring (phases `0, π/2, π, 3π/2`) has four
    unit phasors whose sum is exactly `0` — total destructive interference, and the
    scalar shadow `a + (-a) = 0` with `a = 1 ≠ 0`.
    Min-plus side: aggregating the same four (equal) cycle values tropically returns the
    common value, never the tropical zero `∞`; for every finite `a`, `min a a = a`. -/
theorem law5_separation :
    (gadd (gadd (ipow 0) (ipow 1)) (gadd (ipow 2) (ipow 3)) = (0, 0) ∧
      (ipow 0).1 * (ipow 0).1 + (ipow 0).2 * (ipow 0).2 = 1 ∧
      (ipow 1).1 * (ipow 1).1 + (ipow 1).2 * (ipow 1).2 = 1 ∧
      (ipow 2).1 * (ipow 2).1 + (ipow 2).2 * (ipow 2).2 = 1 ∧
      (ipow 3).1 * (ipow 3).1 + (ipow 3).2 * (ipow 3).2 = 1 ∧
      (1 : Int) + (-1) = 0 ∧ (1 : Int) ≠ 0) ∧
    (tadd (tadd (some 1) (some 1)) (tadd (some 1) (some 1)) = some 1 ∧
      ∀ a : Nat, tadd (some a) (some a) = some a ∧ tadd (some a) (some a) ≠ none) := by
  refine ⟨by decide, rfl, fun a => ⟨tadd_idem (some a), tadd_no_inverse a (some a)⟩⟩

end KarpBellmanFordDual

/-! ## Section 6 — axiom audit (every line must report no axioms) -/

#print axioms KarpBellmanFordDual.weak_duality_cycle
#print axioms KarpBellmanFordDual.walkWeight_shift
#print axioms KarpBellmanFordDual.strong_duality_from_zero_slack_cycle
#print axioms KarpBellmanFordDual.tropical_eigenvector_implies_potential
#print axioms KarpBellmanFordDual.t5_potential_feasible
#print axioms KarpBellmanFordDual.t5_critical_cycle
#print axioms KarpBellmanFordDual.t5_min_cycle_mean
#print axioms KarpBellmanFordDual.t5_seven_cycles
#print axioms KarpBellmanFordDual.t5_eigenvector
#print axioms KarpBellmanFordDual.t5_eigenvector_potential
#print axioms KarpBellmanFordDual.tadd_idem
#print axioms KarpBellmanFordDual.tadd_eq_top
#print axioms KarpBellmanFordDual.tadd_no_inverse
#print axioms KarpBellmanFordDual.law5_separation
