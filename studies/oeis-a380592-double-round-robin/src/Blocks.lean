import Init

/- Internal fixtures in a cyclic block are indexed by nonzero distance.
At each distance every team sees one home and one away fixture. -/
namespace Blocks

inductive Outcome where
  | home | draw | away

def points : Outcome → Nat × Nat
  | .home => (3, 0)
  | .draw => (1, 1)
  | .away => (0, 3)

def internal : List Outcome → Nat
  | [] => 0
  | r :: rs => (points r).1 + (points r).2 + internal rs

def decisive : List Outcome → Nat
  | [] => 0
  | .draw :: rs => decisive rs
  | _ :: rs => 1 + decisive rs

theorem internal_score (rs : List Outcome) :
    internal rs = 2 * rs.length + decisive rs ∧ decisive rs ≤ rs.length := by
  induction rs with
  | nil => simp [internal, decisive]
  | cons r rs ih =>
    cases r <;> simp [internal, decisive, points] <;> omega

/-- Each opposing block has p members and gives the same per-opponent award. -/
def score (p : Nat) (rs : List Outcome) (external : Nat) :=
  internal rs + p * external

theorem equal_scores_iff {p : Nat} {xs ys : List Outcome} {u v : Nat}
    (hx : xs.length + 1 = p) (hy : ys.length + 1 = p) :
    score p xs u = score p ys v ↔ decisive xs = decisive ys ∧ u = v := by
  obtain ⟨ax, bx⟩ := internal_score xs
  obtain ⟨ay, boundY⟩ := internal_score ys
  have len : ys.length = xs.length := by omega
  simp only [score, ax, ay, len, Nat.add_assoc, Nat.add_right_inj]
  constructor
  · intro h
    have r := congrArg (fun z => z % p) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show decisive xs < p by omega),
      Nat.mod_eq_of_lt (show decisive ys < p by omega)] at r
    rw [r] at h
    exact ⟨r, Nat.mul_left_cancel (by omega : 0 < p) (Nat.add_left_cancel h)⟩
  · rintro ⟨a, b⟩
    rw [a, b]

end Blocks
