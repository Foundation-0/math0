module

public import Erdos311.Defs

@[expose] public section

/-!
Finite dual obstruction for six stationary forms. The fixed numbers are q=A/B and c=C/D.
Each prime word w has i binary positions, followed by a total of five or six
quaternary positions. The two positions before the word are zero. Cost is
measured by the indicators of *zero* form values. At and after the first
wildcard, all forms can retain their poles simultaneously.
-/
namespace Dual311

theorem valid :
    0 < B ∧ 0 < D ∧ 0 < M ∧ 40*A > 43*B ∧ 1000*A < 1077*B ∧
    2*C*(A + 2*B) < 5*D*B ∧ words.all legal = true ∧
    total (fun _ => 1) = M ∧
    2 * total (fun w => momentTerm w.i) = M * A ^ 15 ∧
    3 * total (fun w => momentTerm w.xs.length) = M * A ^ 15 := by
  decide +kernel

open Form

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

theorem phases :
    A ^ 9 < 2 * B ^ 9 ∧ 2 * B ^ 10 < A ^ 10 ∧
    A ^ 14 < 3 * B ^ 14 ∧ 3 * B ^ 15 < A ^ 15 ∧
    left < cut14 ∧ cut14 < cut9 ∧ cut9 < right ∧
    M = (right - left) * 10 ^ 21 ∧
    groupMass 9 14 = (cut14 - left) * 10 ^ 21 ∧
    groupMass 9 15 = (cut9 - cut14) * 10 ^ 21 ∧
    groupMass 10 15 = (right - cut9) * 10 ^ 21 := by
  decide +kernel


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
