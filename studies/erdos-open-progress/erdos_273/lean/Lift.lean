import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic

namespace Lift273

/-- The residue of the j-th child in the full period r * D. -/
def child {r D : ℕ} (h : r.Coprime D) (a : ℕ) (j : Fin r) : ℕ :=
  (Nat.chineseRemainder h j.val a).val

/-- This step applies to arbitrary integers, including negative representatives. -/
theorem selectChild {D r a : ℕ} (h : r.Coprime D) (hr : 0 < r)
    {x : ℤ} (hx : x ≡ a [ZMOD D]) :
    ∃ j : Fin r, x ≡ child h a j [ZMOD ↑(r * D)] := by
  have h0 := Int.emod_nonneg x (show (r : ℤ) ≠ 0 by omega)
  have hu := Int.emod_lt_of_pos x (show (0 : ℤ) < r by omega)
  let j : Fin r := ⟨(x % r).toNat, by omega⟩
  have hj : x ≡ j.val [ZMOD r] := by
    change x % r = (((x % r).toNat : ℤ) % r)
    rw [Int.toNat_of_nonneg h0, Int.emod_emod]
  refine ⟨j, ?_⟩
  rw [Int.natCast_mul]
  apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using h :
    (r : ℤ).natAbs.Coprime (D : ℤ).natAbs)).mp
  exact ⟨hj.trans (Int.natCast_modEq_iff.mpr
    (Nat.chineseRemainder h j.val a).property.1).symm,
    hx.trans (Int.natCast_modEq_iff.mpr
    (Nat.chineseRemainder h j.val a).property.2).symm⟩

/-- r distinct usable divisors suffice for one designated class. -/
theorem singleLift {D r : ℕ} (a : ℕ) (hD : 0 < D) (hr : r.Prime)
    (fresh : ¬ r ∣ D) (d : Fin r → ℕ) (inj : Function.Injective d)
    (hd : ∀ j, d j ∣ D) (hp : ∀ j, (2 * (r * d j) + 1).Prime) :
    Function.Injective (fun j => r * d j) ∧
    (∀ j, 2 ≤ r * d j ∧ (2 * (r * d j) + 1).Prime ∧ ¬ (r * d j) ∣ D) ∧
    ∃ b : Fin r → ℕ,
      (∀ j, b j < r * d j ∧ b j ≡ a [MOD d j] ∧ b j ≡ j.val [MOD r]) ∧
      ∀ x : ℤ, x ≡ a [ZMOD D] → ∃ j, x ≡ b j [ZMOD ↑(r * d j)] := by
  let h := hr.coprime_iff_not_dvd.mpr fresh
  let b (j : Fin r) := child h a j % (r * d j)
  refine ⟨fun _ _ eq => inj (Nat.mul_left_cancel hr.pos eq), ?_, b, ?_, ?_⟩
  · intro j
    exact ⟨hr.two_le.trans (Nat.le_mul_of_pos_right r (Nat.pos_of_dvd_of_pos (hd j) hD)),
      hp j, fun he => fresh ((dvd_mul_right _ _).trans he)⟩
  · intro j
    have m : b j ≡ child h a j [MOD r * d j] := Nat.mod_modEq _ _
    have c := (Nat.chineseRemainder h j.val a).property
    exact ⟨Nat.mod_lt _ (Nat.mul_pos hr.pos (Nat.pos_of_dvd_of_pos (hd j) hD)),
      (m.of_dvd (dvd_mul_left _ _)).trans (c.2.of_dvd (hd j)),
      (m.of_dvd (dvd_mul_right _ _)).trans c.1⟩
  · intro x hx
    obtain ⟨j,hj⟩ := selectChild h hr.pos hx
    exact ⟨j,(hj.of_dvd (Int.ofNat_dvd.mpr (Nat.mul_dvd_mul_left r (hd j)))).trans
      (Int.natCast_modEq_iff.mpr (Nat.mod_modEq (child h a j) (r * d j))).symm⟩

/-- Two distinct primes outside a common base yield disjoint one-level pools.
Only freshness of the first prime is needed for the inequality. -/
theorem distinctRoots {D r s d f : ℕ} (hr : r.Prime) (hs : s.Prime)
    (ne : r ≠ s) (fresh : ¬ r ∣ D) (hf : f ∣ D) : r*d ≠ s*f := by
  intro eq
  have h : r ∣ s*f := eq ▸ dvd_mul_right r d
  rcases hr.dvd_mul.mp h with h₁ | h₂
  · exact ne ((Nat.prime_dvd_prime_iff_eq hr hs).mp h₁)
  · exact fresh (h₂.trans hf)

/-- Each half-modulus has a single global residue and parity. Repeated references
to the same row in a proof do not supply any additional congruence. -/
structure Table where
  bound : ℕ
  residue : ℕ → ℕ
  parity : ℕ → ℤ

def Valid (T : Table) (e : ℤ) (q : ℕ) : Prop :=
  2 ≤ q ∧ q ≤ T.bound ∧ (2*q + 1).Prime ∧ T.parity q = e

/-- A certificate for the designated class a modulo D, on side e.
Each branch may terminate with any compatible divisor, or split again. -/
inductive Tree (T : Table) (e : ℤ) : ℕ → ℕ → Prop
  | leaf {D a q : ℕ} (v : Valid T e q) (div : q ∣ D)
      (matchesRow : a ≡ T.residue q [MOD q]) : Tree T e D a
  | split {D a r : ℕ} (hr : r.Prime) (h : r.Coprime D)
      (branches : ∀ j : Fin r, Tree T e (r * D) (child h a j)) : Tree T e D a

/-- A split may use some eligible r*d rows immediately, attaching a
subtree only where such a row has not been assigned. -/
theorem partialLift {T : Table} {e : ℤ} {D a r : ℕ} (hr : r.Prime)
    (h : r.Coprime D)
    (cases : ∀ j : Fin r,
      (∃ d : ℕ, d ∣ D ∧ Valid T e (r*d) ∧
        T.residue (r*d) ≡ a [MOD d] ∧ T.residue (r*d) ≡ j.val [MOD r]) ∨
      Tree T e (r*D) (child h a j)) :
    Tree T e D a := by
  apply Tree.split hr h
  intro j
  rcases cases j with ⟨d,hd,v,ha,hj⟩ | subtree
  · refine Tree.leaf v (Nat.mul_dvd_mul_left r hd) ?_
    have c := (Nat.chineseRemainder h j.val a).property
    apply Int.natCast_modEq_iff.mp
    rw [Int.natCast_mul]
    apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using h.of_dvd_right hd :
      (r : ℤ).natAbs.Coprime (d : ℤ).natAbs)).mp
    exact ⟨Int.natCast_modEq_iff.mpr (c.1.trans hj.symm),
      Int.natCast_modEq_iff.mpr ((c.2.of_dvd hd).trans ha.symm)⟩
  · exact subtree

theorem Tree.sound {T : Table} {e : ℤ} {D a : ℕ} (t : Tree T e D a) (x : ℤ)
    (hx : x ≡ a [ZMOD D]) : ∃ q, Valid T e q ∧ x ≡ T.residue q [ZMOD q] := by
  induction t with
  | leaf v div h =>
      exact ⟨_, v, (hx.of_dvd (Int.ofNat_dvd.mpr div)).trans (Int.natCast_modEq_iff.mpr h)⟩
  | split hr h _ ih =>
      obtain ⟨j,hj⟩ := selectChild h hr.pos hx
      exact ih j hj

/-- If the designated classes cover both sides, the finite table gives an
ordinary strict covering by the original moduli. This is conditional. -/
theorem forest (T : Table)
    (roots : ∀ e : ℤ, 0 ≤ e → e < 2 → ∀ y : ℤ,
      ∃ D a : ℕ, 0 < D ∧ Tree T e D a ∧ y ≡ a [ZMOD D]) :
    ∃ (B : ℕ) (A : ℕ → ℤ), ∀ x : ℤ, ∃ m : ℕ,
      4 ≤ m ∧ m ≤ B ∧ (m + 1).Prime ∧ (m : ℤ) ∣ x - A m := by
  refine ⟨2 * T.bound, fun m => 2 * (T.residue (m/2) : ℤ) + T.parity (m/2), ?_⟩
  intro x
  obtain ⟨D,a,_,t,hx⟩ := roots (x%2) (by omega) (by omega) (x/2)
  obtain ⟨q,⟨lo,hi,hp,he⟩,hq⟩ := t.sound _ hx
  obtain ⟨k,hk⟩ := hq.symm.dvd
  refine ⟨2*q, by omega, by omega, hp, k, ?_⟩
  dsimp only
  rw [show 2*q/2 = q by omega, Int.natCast_mul, show ((2 : ℕ) : ℤ) = 2 by rfl, mul_assoc]
  omega

#print axioms selectChild
#print axioms singleLift
#print axioms distinctRoots
#print axioms partialLift
#print axioms Tree.sound
#print axioms forest
end Lift273
