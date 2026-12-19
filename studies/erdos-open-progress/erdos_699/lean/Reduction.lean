import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace Binomial699

theorem transfer {n i j d : ℕ} (hij : i ≤ j)
    (hd : d ∣ n.choose i) (hc : d.Coprime (n.choose j)) :
    d ∣ j.choose i := by
  apply hc.dvd_of_dvd_mul_left
  rw [Nat.choose_mul hij]
  exact dvd_mul_of_dvd_left hd _

theorem shared {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hlt : j.choose i < n.choose i := by
    have hpos : 0 < j.choose (i-1) := Nat.choose_pos (by omega)
    have hs : j.choose i < (j+1).choose i := by
      rw [Nat.choose_succ_left _ _ hi]
      omega
    exact hs.trans_le (Nat.choose_le_choose i hjn)
  have hnc : ¬(n.choose i).Coprime (n.choose j) := by
    intro hc
    have hd := transfer hij.le (dvd_refl _) hc
    exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd (Nat.choose_pos hij.le) hd)
  obtain ⟨p,hp,hpi,hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  exact ⟨p,hp,Nat.dvd_gcd hpi hpj⟩

theorem small {n i j : ℕ} (hi : 1 ≤ i) (hle : i ≤ 2)
    (hij : i < j) (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨p,hp,hd⟩ := shared hi hij (show j < n by omega)
  exact ⟨p,hp,hle.trans hp.two_le,hd⟩

theorem terminal {n i j p : ℕ} (hij : i < j) (hj : j ≤ n / 2)
    (hp : p.Prime) (hgt : n - i < p) (hle : p ≤ n) :
    i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  exact ⟨by omega, Nat.dvd_gcd
    (hp.dvd_choose (by omega) hgt hle)
    (hp.dvd_choose (by omega) (by omega) hle)⟩

#print axioms small
#print axioms terminal
#print axioms transfer
end Binomial699
