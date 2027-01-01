import BinaryCertificate
import Mathlib.Data.Nat.Dist
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FranelValuations
open Finset

def F (n r : ℕ) : ℕ := ∑ k ∈ range (n+1), n.choose k ^ r

theorem F_one (n : ℕ) : F n 1 = 2^n := by
  simp only [F, pow_one, Nat.sum_range_choose]

private def B (n i : ℕ) : ℤ := (-1)^i * n.choose i

private lemma ratio (n i : ℕ) (hi : i ≤ n) :
    (i+1 : ℤ)*B n (i+1) = ((i:ℤ)-n)*B n i := by
  have h := congrArg (fun k : ℕ => (k : ℤ)) (Nat.choose_succ_right_eq n i)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi] at h
  unfold B
  rw [pow_succ]
  linear_combination - ((-1:ℤ)^i)*h

private lemma unitB {p q n : ℕ} (hp : Nat.Prime p) (hn : n+1 = p^q)
    (i : ℕ) (hi : i ≤ n) : 1 ≡ B n i [ZMOD p] := by
  induction i with
  | zero => simp [B]
  | succ i ih =>
    apply (ih (by omega)).trans
    rw [Int.modEq_iff_dvd]
    by_contra he
    have ht : (p:ℤ)^q ∣ ((i:ℤ)+1)*(B n (i+1)-B n i) := by
      refine ⟨-B n i, ?_⟩
      have e : (n:ℤ)+1 = (p:ℤ)^q := by exact_mod_cast hn
      linear_combination ratio n i (by omega) - B n i * e
    have h := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right q he ht
    have d : p^q ∣ i+1 := by exact_mod_cast h
    have := Nat.le_of_dvd (by omega) d
    omega

private lemma sumMod {m : ℤ} {f g : ℕ → ℤ} (n : ℕ)
    (h : ∀ i < n, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ range n, f i ≡ ∑ i ∈ range n, g i [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => (h i (mem_range.mp hi)).dvd

-- A scaled difference quotient, with one digit of relative precision.
private lemma liftPow {p : ℕ} (ho : Odd p) (x y : ℤ)
    (hx : 1 ≡ x [ZMOD p]) (hy : 1 ≡ y [ZMOD p]) (a u : ℕ) :
    ∃ z : ℤ, (u : ℤ) ≡ z [ZMOD p] ∧
      x^(p^a*u) - y^(p^a*u) = (p:ℤ)^a * z * (x-y) := by
  induction a with
  | zero =>
    simp only [pow_zero, one_mul]
    refine ⟨_, ?_, (geom_sum₂_mul x y u).symm⟩
    have h := sumMod (f:=fun _ => 1) (g:=fun i => x^i*y^(u-1-i)) u
      (m:=(p:ℤ)) (fun i _ => by simpa using (hx.pow i).mul (hy.pow (u-1-i)))
    simpa using h
  | succ a ih =>
    obtain ⟨z,hz,ez⟩ := ih
    let r := p^a*u
    have ex : 1 ≡ x^r [ZMOD p] := by simpa using hx.pow r
    have ey : 1 ≡ y^r [ZMOD p] := by simpa using hy.pow r
    obtain ⟨b,eb⟩ := (ey.symm.trans ex).dvd
    have hg := odd_sq_dvd_geom_sum₂_sub (y^r) b ho
    rw [show y^r + (p:ℤ)*b = x^r by linear_combination -eb] at hg
    obtain ⟨k,hk⟩ := hg
    refine ⟨z * ((y^r)^(p-1) + p*k), ?_, ?_⟩
    · have h : 1 ≡ (y^r)^(p-1) [ZMOD p] := by simpa using ey.pow (p-1)
      have g : (0:ℤ) ≡ p*k [ZMOD p] := by rw [Int.modEq_iff_dvd, sub_zero]; exact dvd_mul_right _ _
      simpa using hz.mul (h.add g)
    · rw [show p^(a+1)*u = r*p by unfold r; ring, pow_mul x r p, pow_mul y r p,
        ← geom_sum₂_mul, pow_succ (p:ℤ)]
      change x^r - y^r = _ at ez
      rw [ez]
      linear_combination ((p:ℤ)^a*z*(x-y))*hk

-- Discrete summation by parts, with the binomial tail cleared of its denominator.
private lemma parts (n r : ℕ) (hr : Even (r+1)) :
    (n:ℤ)*F n (r+1) =
    ∑ i ∈ range n, ((i:ℤ)+1)*B n (i+1)*(B n (i+1)^r-B n i^r) := by
  have h : (F n (r+1) : ℤ) = ∑ i ∈ range (n+1), B n i^(r+1) := by
    have s (i : ℕ) : ((-1:ℤ)^i)^(r+1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hr.neg_one_pow, one_pow]
    simp [F,B,mul_pow,s]
  rw [h, mul_sum]
  let f (i : ℕ) := (i:ℤ)*B n i^(r+1)
  have e : (∑ i ∈ range (n+1), f i) = ∑ i ∈ range n, f (i+1) := by
    rw [sum_range_succ']; simp [f]
  calc
    _ = (∑ i ∈ range (n+1), f i) -
        ∑ i ∈ range (n+1), ((i:ℤ)+1)*B n (i+1)*B n i^r := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      unfold f
      rw [ratio n i (by have := mem_range.mp hi; omega), pow_succ]; ring
    _ = _ := by
      rw [e, sum_range_succ (fun i => ((i:ℤ)+1)*B n (i+1)*B n i^r),
        show B n (n+1) = 0 by simp [B], mul_zero, zero_mul, add_zero,
        ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold f
      rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring

private lemma valuation {p t : ℕ} [hp : Fact p.Prime] {a z : ℤ}
    (h : a = (p:ℤ)^t*z) (hz : ¬(p:ℤ) ∣ z) : padicValInt p a = t := by
  rw [h, padicValInt.mul (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
    (by rintro rfl; simp at hz), padicValInt.eq_zero_of_not_dvd hz, add_zero,
    ← Nat.cast_pow, padicValInt.of_nat, padicValNat.pow, padicValNat.self hp.out.one_lt, mul_one]

private lemma odd_aux {p q n a u : ℕ} (hp : p.Prime) (ho : Odd p)
    (hn : n+1 = p^q) (hd : ¬p ∣ n) (hu : ¬p ∣ u) (he : Even (p^a*u+1)) :
    padicValNat p (F n (p^a*u+1)) = q+a := by
  have : Fact p.Prime := ⟨hp⟩
  let r := p^a*u
  have step (i : ℕ) (hi : i < n) : ∃ w : ℤ, (u:ℤ) ≡ w [ZMOD p] ∧
      ((i:ℤ)+1)*B n (i+1)*(B n (i+1)^r - B n i^r) = (p:ℤ)^(q+a)*(-w) := by
    have x := unitB hp hn (i+1) hi
    have y := unitB hp hn i hi.le
    obtain ⟨z,hz,ez⟩ := liftPow ho _ _ x y a u
    refine ⟨z*B n (i+1)*B n i, by simpa using (hz.mul x).mul y, ?_⟩
    have e : (n:ℤ)+1 = (p:ℤ)^q := by exact_mod_cast hn
    unfold r
    rw [ez, pow_add]
    linear_combination ((p:ℤ)^a * z * B n (i+1)) * (ratio n i hi.le - B n i * e)
  choose! w hw ew using step
  let s := ∑ i ∈ range n, w i
  have es : (n:ℤ)*F n (r+1) = (p:ℤ)^(q+a)*(-s) := by
    rw [parts n r he, sum_congr rfl (fun i hi => ew i (mem_range.mp hi)), ← mul_sum, sum_neg_distrib]
  have hmod : (n:ℤ)*u ≡ s [ZMOD p] := by
    simpa [s] using sumMod (f:=fun _ => (u:ℤ)) (g:=w) n hw
  have ns : ¬(p:ℤ) ∣ -s := by
    rw [Int.dvd_neg]
    intro d
    have k : (p:ℤ) ∣ (n:ℤ)*u := (dvd_iff_dvd_of_dvd_sub hmod.dvd).mp d
    exact (hp.dvd_mul.mp (by exact_mod_cast k : p ∣ n*u)).elim hd hu
  have v := valuation es ns
  have nf : (F n (r+1) : ℤ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at es
    exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))
      (by intro h'; exact ns (by rw [h']; simp))) es.symm
  have nn : ¬(p:ℤ) ∣ n := by exact_mod_cast hd
  rw [padicValInt.mul (by intro h; exact nn (by rw [h]; simp)) nf,
      padicValInt.eq_zero_of_not_dvd nn, zero_add, padicValInt.of_nat] at v
  exact v

theorem odd_prime (p q r : ℕ) (hp : p.Prime) (ho : Odd p) (hq : 0 < q)
    (hr : 2 ≤ r) (he : Even r) :
    padicValNat p (F (p^q-1) r) = q + padicValNat p (r-1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : p^q-1+1 = p^q := Nat.sub_add_cancel (Nat.pow_pos hp.pos)
  have hd : ¬p ∣ p^q-1 := by
    intro h
    have d := Nat.dvd_sub (dvd_pow_self p hq.ne') h
    rw [show p^q-(p^q-1) = 1 by omega] at d
    exact hp.not_dvd_one d
  obtain ⟨a,u,hu,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : r-1 ≠ 0) p hp.ne_one
  have er : r = p^a*u+1 := by omega
  rw [e, er, padicValNat.mul (pow_ne_zero _ hp.ne_zero) (by rintro rfl; simp at hu),
    padicValNat.pow, padicValNat.self hp.one_lt, padicValNat.eq_zero_of_not_dvd hu,
    mul_one, add_zero]
  exact odd_aux hp ho hn hd hu (er ▸ he)

open BinaryCertificate

private lemma rowOdd {q n : ℕ} (hn : n+1 = 2^q) (i : ℕ) (hi : i ≤ n) :
    Odd (n.choose i) := by
  have e := unitB Nat.prime_two hn i hi
  have w : (1:ℤ) ≡ -1 [ZMOD 2] := by decide
  have h := e.trans ((w.symm.pow i).mul (Int.ModEq.refl (n.choose i)))
  simp only [one_pow, one_mul] at h
  rw [Nat.odd_iff]
  have g : 1 ≡ n.choose i [MOD 2] := by
    rw [Nat.modEq_iff_dvd]; push_cast; exact h.dvd
  exact g.symm

private lemma improve (d x t u : ℕ) (hd : d < M) (hx : x < M)
    (ht : u ∣ M) (hu : u ∣ t^2) (h : d*x ≡ 1 [MOD t]) :
    d * newton x d ≡ 1 [MOD u] := by
  have he : d * newton x d ≡ d * (x * (2+M^2-d*x)) [MOD u] :=
    ((Nat.mod_modEq _ M).of_dvd ht).mul_left d
  apply he.trans
  have le : d*x ≤ 2+M^2 := by
    rw [sq]; exact le_trans (Nat.mul_le_mul hd.le hx.le) (Nat.le_add_left _ _)
  rw [Nat.modEq_iff_dvd]
  push_cast [Nat.cast_sub le]
  have e := pow_dvd_pow_of_dvd h.dvd 2
  have g : (u:ℤ) ∣ ((1:ℤ) - d*x)^2 := by
    push_cast at e
    exact dvd_trans (by exact_mod_cast hu : (u:ℤ) ∣ (t:ℤ)^2) e
  have m : (u:ℤ) ∣ (M:ℤ)^2 := dvd_pow (by exact_mod_cast ht) (by decide)
  convert g.sub (dvd_mul_of_dvd_right m ((d:ℤ)*x)) using 1
  · rfl
  ring

private lemma invert (d : ℕ) (hd : d < M) (ho : Odd d) :
    d * inverse d ≡ 1 [MOD M] := by
  have h0 : d*d ≡ 1 [MOD 8] := by
    rw [← sq, Nat.modEq_iff_dvd]
    push_cast
    exact dvd_neg.mp (by rw [neg_sub]; exact Int.eight_dvd_sq_sub_one_of_odd (by exact_mod_cast ho))
  have small (x : ℕ) : newton x d < M := Nat.mod_lt _ (by decide)
  have h1 := improve d d 8 64 hd hd (by decide) (by decide) h0
  have h2 := improve d _ 64 4096 hd (small _) (by decide) (by decide) h1
  have h3 := improve d _ 4096 (2^24) hd (small _) (by decide) (by decide) h2
  have h4 := improve d _ (2^24) (2^48) hd (small _) (by decide) (by decide) h3
  exact improve d _ (2^48) M hd (small _) (by decide) (by decide) h4

private lemma stepRow {q n i : ℕ} (hn : n+1 = 2^q) (hq : q ≤ 20) (hi : i < n) :
    BinaryCertificate.next (2^q) (i+1) (n.choose i % M) = n.choose (i+1) % M := by
  let g := Nat.gcd (2^q) (i+1)
  let d := (i+1)/g
  let v := (2^q-(i+1))/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have gd : g ∣ i+1 := Nat.gcd_dvd_right _ _
  have gn : g ∣ 2^q := Nat.gcd_dvd_left _ _
  have e : n.choose i * v = n.choose (i+1) * d := by
    apply Nat.eq_of_mul_eq_mul_right gp
    rw [mul_assoc, mul_assoc, Nat.div_mul_cancel (Nat.dvd_sub gn gd),
      Nat.div_mul_cancel gd, Nat.choose_succ_right_eq, show 2^q-(i+1) = n-i by omega]
  have odd : Odd d := by
    have cp : Nat.Coprime (2^q/g) d := Nat.coprime_div_gcd_div_gcd gp
    obtain ⟨j,hj,r⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp gn
    have lt : j < q := by
      have := Nat.le_of_dvd (by omega) gd
      by_contra! hk
      have : j = q := by omega
      rw [this] at r
      omega
    have h2 : 2 ∣ 2^q/g := by
      rw [Nat.dvd_div_iff_mul_dvd gn, r, ← pow_succ]
      exact Nat.pow_dvd_pow _ lt
    exact Nat.coprime_two_left.mp (cp.of_dvd_left h2)
  have hdm : d < M := lt_of_le_of_lt (Nat.div_le_self _ _) (by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hq
    unfold M; omega)
  have inv := invert d hdm odd
  change _ % M = _
  suffices (n.choose i % M) * (v * inverse d) ≡ n.choose (i+1) [MOD M] from this
  apply ((Nat.mod_modEq _ _).mul_right _).trans
  rw [← mul_assoc, e, mul_assoc]
  simpa using inv.mul_left (n.choose (i+1))

private def partialSum (n k j : ℕ) :=
  ∑ i ∈ range k, (n.choose i % M) * delta (n.choose i % M)^j

private lemma walk_eq {q n : ℕ} (hn : n+1 = 2^q) (hq : q ≤ 20) (i : ℕ) (hi : i ≤ n) :
    walk (2^q) 0 i (1,0) =
      (n.choose i % M, ∑ k ∈ range i, pack (n.choose k % M)) := by
  induction i with
  | zero => simp [walk, M]
  | succ i ih =>
    change step _ (0+i) (walk (2^q) 0 i (1,0)) = _
    rw [Nat.zero_add, ih (by omega), sum_range_succ]
    unfold step; dsimp only; rw [stepRow hn hq hi, Nat.add_eq]

private lemma pack_eq (a : ℕ) :
    pack a = ∑ j ∈ range 23, radix^j * (a * delta a^(22-j)) := by
  have dt : delta a < radix := lt_trans (Nat.mod_lt _ (show 0 < M by decide))
    (show M < radix by decide +kernel)
  have e := geom_sum₂_mul_of_ge dt.le 23
  have r := Nat.eq_div_of_mul_eq_left (Nat.sub_ne_zero_of_lt dt) e
  simp only [pack, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, show ∀ a b : ℕ, Nat.div a b = a / b from fun _ _ => rfl]
  rw [← r, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private lemma readDigit (f : ℕ → ℕ) (k : ℕ) (h : ∀ j < k, f j < radix)
    (i : ℕ) (hi : i < k) :
    (∑ j ∈ range k, radix^j * f j) / radix^i % radix = f i := by
  induction i generalizing k f with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [sum_range_succ', pow_zero, Nat.div_one, one_mul, add_comm]
      simp_rw [pow_succ', mul_assoc, ← mul_sum]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 (by omega))]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [sum_range_succ', pow_zero, one_mul, add_comm]
      simp_rw [pow_succ' radix, mul_assoc, ← mul_sum]
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide +kernel : 0 < radix),
        Nat.div_eq_of_lt (h 0 (by omega)), zero_add]
      exact ih (fun j => f (j+1)) k (fun j hj => h _ (by omega)) (by omega)

private lemma extract {q n : ℕ} (hn : n+1 = 2^q) (hl : 2 ≤ q) (hu : q ≤ 20)
    (j : ℕ) (hj : j < 23) :
    digit (total q) j = partialSum n (2^(q-1)) j := by
  let k := 2^(q-1)
  have hk : k ≤ n := by
    have r : 2^q = k*2 := by unfold k; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have : 0 < k := Nat.pow_pos (by decide)
    omega
  have small : k ≤ 2^20 := Nat.pow_le_pow_right (by decide) (by omega)
  have bound (i : ℕ) (_ : i < 23) : partialSum n k (22-i) < radix := by
    calc
      _ ≤ ∑ _a ∈ range k, M * M^22 := by
        apply sum_le_sum
        exact fun a _ => Nat.mul_le_mul (Nat.mod_lt _ (by decide : 0 < M)).le
          ((Nat.pow_le_pow_left (Nat.mod_lt _ (by decide : 0 < M)).le _).trans
            (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = k * (M * M^22) := by simp
      _ ≤ 2^20 * (M * M^22) := Nat.mul_le_mul_right _ small
      _ < radix := by decide +kernel
  unfold total digit
  rw [walk_eq hn hu _ hk]
  simp only [pack_eq]
  rw [sum_comm]
  simp only [← mul_sum]
  have r := readDigit (fun i => partialSum n k (22-i)) 23 bound (22-j) (by omega)
  rw [show 22-(22-j) = j by omega] at r
  exact r

private def S (n j : ℕ) :=
  ∑ i ∈ range (n+1), n.choose i * (n.choose i ^ 2 - 1)^j

private lemma natSumMod {m : ℕ} {f g : ℕ → ℕ} (n : ℕ)
    (h : ∀ i < n, f i ≡ g i [MOD m]) :
    ∑ i ∈ range n, f i ≡ ∑ i ∈ range n, g i [MOD m] := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

private lemma momentMod {q n : ℕ} (hn : n+1 = 2^q) (hl : 2 ≤ q) (hu : q ≤ 20)
    (j : ℕ) (hj : j < 23) :
    S n j ≡ 2 * digit (total q) j [MOD M] := by
  let k := 2^(q-1)
  let f (i : ℕ) := n.choose i * (n.choose i ^ 2 - 1)^j
  have hk : n+1 = k+k := by
    rw [hn, ← two_mul, mul_comm]; unfold k; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have e : S n j = 2 * ∑ i ∈ range k, f i := by
    change ∑ i ∈ range (n+1), f i = _
    rw [hk, sum_range_add, two_mul]
    congr 1
    rw [← sum_range_reflect f k]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    unfold f
    rw [show k-1-i = n-(k+i) by omega, Nat.choose_symm (by omega)]
  rw [e, extract hn hl hu j hj]
  apply Nat.ModEq.mul_left
  apply natSumMod
  intro i hi
  have le : i ≤ n := by omega
  let x := n.choose i
  have pos : 0 < x := Nat.choose_pos le
  have r := (Nat.mod_modEq x M).symm
  have z : 0 < x % M := by
    have h := r.of_dvd (by decide : 2 ∣ M)
    have hx : x % 2 = 1 := Nat.odd_iff.mp (rowOdd hn i le)
    change x % 2 = x % M % 2 at h
    omega
  apply r.mul
  apply Nat.ModEq.pow
  have g := (r.pow 2).sub_right (Nat.pow_pos pos) (Nat.pow_pos z)
  rw [sq (x % M)] at g
  exact g.trans (Nat.mod_modEq _ M).symm

-- The three small rows have separate leading residues.
private def A (q : ℕ) := if q < 4 then 3 else 1
private def C (q : ℕ) := if q = 2 then 4 else if q = 3 then 2 else 6

private lemma oddLinear (q t : ℕ) : Odd (A q + C q * t) := by
  unfold A C
  rw [Nat.odd_iff]
  split_ifs <;> omega

private lemma digits (q : ℕ) (hl : 2 ≤ q) (hu : q ≤ 20) :
    let H := 2^(3*q-2)
    (2 * digit (total q) 1) % (8*H) = A q*H ∧
    (2 * digit (total q) 2) % (16*H) = 2*C q*H ∧
    ∀ j : Fin 23, 3 ≤ j.val → (2 * digit (total q) j.val) % (8*H*2^bits j.val) = 0 := by
  by_cases h : 5 ≤ q
  · simpa only [A,C,if_neg (show ¬q < 4 by omega), if_neg (show q ≠ 2 by omega),
      if_neg (show q ≠ 3 by omega), one_mul, valid, Nat.reduceMul] using checks q h hu
  rcases (show q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl|rfl|rfl <;> decide +kernel

private lemma moments {q n : ℕ} (hn : n+1 = 2^q) (hl : 2 ≤ q) (hu : q ≤ 20) :
    let h := 3*q-2
    S n 1 ≡ A q*2^h [MOD 8*2^h] ∧ S n 2 ≡ 2*C q*2^h [MOD 16*2^h] ∧
    ∀ j ≥ 3, ∀ i, 0 < i → i ≤ j → 2^(h+3+padicValNat 2 i) ∣ S n j := by
  intro h
  have bh : h ≤ 58 := by unfold h; omega
  obtain ⟨a,b,t⟩ := digits q hl hu
  have sub (k : ℕ) (hk : k ≤ 10) : 2^k * 2^h ∣ M := by
    rw [← pow_add]; exact Nat.pow_dvd_pow _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · apply ((momentMod hn hl hu 1 (by decide)).of_dvd (sub 3 (by decide))).trans
    exact (Nat.mod_modEq _ _).symm.trans (by exact congrArg (fun x : ℕ => x % (8*2^h)) a)
  · apply ((momentMod hn hl hu 2 (by decide)).of_dvd (sub 4 (by decide))).trans
    exact (Nat.mod_modEq _ _).symm.trans (by exact congrArg (fun x : ℕ => x % (16*2^h)) b)
  intro j hj i hi hij
  have dv : 2^padicValNat 2 i ∣ i := pow_padicValNat_dvd
  have le := (Nat.le_of_dvd hi dv).trans hij
  by_cases hj' : j < 23
  · have hb : bits j ≤ 4 := by unfold bits; split_ifs <;> omega
    have hb' : j < 2^(bits j+1) := by unfold bits; split_ifs <;> norm_num <;> omega
    have he : padicValNat 2 i ≤ bits j := by
      by_contra! hc
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hc
      omega
    have d : 8*2^h*2^bits j = 2^(h+3+bits j) := by rw [pow_add, pow_add]; ring
    have a1 := Nat.dvd_of_mod_eq_zero (t ⟨j,hj'⟩ hj)
    change 8*2^h*2^bits j ∣ 2 * digit (total q) j at a1
    rw [d] at a1
    have sub' : 2^(h+3+bits j) ∣ M := Nat.pow_dvd_pow _ (by omega)
    exact dvd_trans (Nat.pow_dvd_pow _ (by omega : h+3+padicValNat 2 i ≤ h+3+bits j))
      (((momentMod hn hl hu j hj').dvd_iff sub').mpr a1)
  · have estimate : j < 2^(j-18) := by
      have hj2 : 23 ≤ j := by omega
      clear le hij hj hj'
      induction j, hj2 using Nat.le_induction with
      | base => decide
      | succ j h ih =>
        rw [show j+1-18 = j-18+1 by omega, pow_succ]; omega
    have hb : padicValNat 2 i < j-18 := by
      by_contra! h'
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h'
      omega
    apply dvd_sum
    intro k hk
    have hd := Nat.eight_dvd_sq_sub_one_of_odd (rowOdd hn k (by have := mem_range.mp hk; omega))
    apply dvd_mul_of_dvd_right
    apply dvd_trans _ (pow_dvd_pow_of_dvd hd j)
    change 2^_ ∣ (2^3)^j
    rw [← pow_mul]
    exact Nat.pow_dvd_pow _ (by omega)

private lemma expandF (n u k : ℕ) (hk : u < k) :
    F n (2*u+1) = ∑ j ∈ range k, u.choose j * S n j := by
  unfold S F
  simp only [mul_sum]
  rw [sum_comm (s:=range k)]
  refine sum_congr rfl fun i hi => ?_
  have pos := Nat.choose_pos (show i ≤ n by have := mem_range.mp hi; omega)
  let x := n.choose i
  have e : x^(2*u+1) = x * ((x^2-1)+1)^u := by
    rw [Nat.sub_add_cancel (show 1 ≤ x^2 from Nat.pow_pos pos), pow_succ', pow_mul]
  rw [e, add_pow, mul_sum]
  rw [← sum_subset (range_mono hk : range (u+1) ⊆ range k)
    (f:=fun j => u.choose j * (x * (x^2-1)^j)) (by
      intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega), zero_mul])]
  refine sum_congr rfl fun j _ => ?_
  simp only [one_pow, mul_one, Nat.cast_id]; unfold x; ring

private lemma shiftTerm (v d j w h a : ℕ) (hd : 0 < d) (ha : 2^a ∣ d)
    (hw : ∀ i, 0 < i → i ≤ j → 2^(h+padicValNat 2 i) ∣ w) :
    (v+d).choose j * w ≡ v.choose j * w [MOD 2^(h+a)] := by
  induction v generalizing j with
  | zero =>
    rw [zero_add]
    cases j with
    | zero => simp; rfl
    | succ j =>
      rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos _), zero_mul, Nat.modEq_zero_iff_dvd]
      by_cases h : j+1 ≤ d
      · have e : d.choose (j+1) * (j+1) = d * (d-1).choose j := by
          cases d with
          | zero => omega
          | succ d => exact (Nat.add_one_mul_choose_eq d j).symm
        have dc := dvd_mul_of_dvd_left ha ((d-1).choose j)
        rw [← e, padicValNat_dvd_iff_le (Nat.mul_ne_zero (Nat.choose_pos h).ne'
          (Nat.succ_ne_zero j)), padicValNat.mul (Nat.choose_pos h).ne' (Nat.succ_ne_zero j)] at dc
        have dv : 2^padicValNat 2 (d.choose (j+1)) ∣ d.choose (j+1) := pow_padicValNat_dvd
        have dw := Nat.mul_dvd_mul dv (hw _ (Nat.succ_pos j) le_rfl)
        rw [← pow_add] at dw
        exact dvd_trans (Nat.pow_dvd_pow _ (by omega)) dw
      · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]; exact dvd_zero _
  | succ v ih =>
    cases j with
    | zero => simp; rfl
    | succ j =>
      rw [Nat.succ_add, Nat.choose_succ_succ, Nat.choose_succ_succ, add_mul, add_mul]
      exact (ih j (fun i hi hij => hw i hi (by omega))).add (ih _ hw)

private lemma twoChoose (v d : ℕ) (hd : 0 < d) :
    (v+d).choose 2 * 2 = v.choose 2 * 2 + d*(2*v+(d-1)) := by
  have e (n : ℕ) : n.choose 2 * 2 = n*(n-1) := by
    cases n with
    | zero => decide
    | succ n => simpa using (Nat.add_one_mul_choose_eq n 1).symm
  rw [e,e]
  cases d with
  | zero => omega
  | succ d =>
    cases v with
    | zero => simp
    | succ v =>
      rw [show v.succ+d.succ-1 = v+d+1 by omega, Nat.succ_sub_one, Nat.succ_sub_one]
      ring

private lemma shiftF {q n : ℕ} (hn : n+1 = 2^q) (hl : 2 ≤ q) (hu : q ≤ 20)
    (v d a : ℕ) (hd : 0 < d) (ha : 2^a ∣ d) :
    let h := 3*q-2
    F n (2*(v+d)+1) ≡ F n (2*v+1) + d*2^h*(A q+C q*(2*v+(d-1))) [MOD 8*2^(h+a)] := by
  intro h
  obtain ⟨s1,s2,t⟩ := moments hn hl hu
  let m := 8*2^(h+a)
  let k := v+d+1
  let term (u j : ℕ) := u.choose j * S n j
  let tail (u : ℕ) := ∑ i ∈ range k, term u (3+i)
  have E (u : ℕ) (hu : u ≤ v+d) :
      F n (2*u+1) = S n 0 + u*S n 1 + u.choose 2*S n 2 + tail u := by
    rw [expandF n u (3+k) (by unfold k; omega), sum_range_add]
    simp [sum_range_succ, tail, term]
  have tailEq : tail (v+d) ≡ tail v [MOD m] := by
    have me : m = 2^(h+3+a) := by unfold m; rw [pow_add, pow_add, pow_add]; ring
    rw [me]
    exact natSumMod k fun i _ => shiftTerm v d (3+i) _ (h+3) a hd ha (t (3+i) (by omega))
  have sub : m ∣ d*(8*2^h) := by
    unfold m
    rw [pow_add, ← mul_assoc, mul_comm _ (2^a)]
    exact Nat.mul_dvd_mul ha (dvd_refl _)
  have s : d*S n 1 ≡ d*(A q*2^h) [MOD m] := (s1.mul_left' d).of_dvd sub
  let z := (v+d).choose 2 - v.choose 2
  have ez : (v+d).choose 2 = v.choose 2 + z :=
    (Nat.add_sub_of_le (Nat.choose_le_choose _ (by omega))).symm
  have eq : z*2 = d*(2*v+(d-1)) := by have := twoChoose v d hd; omega
  have sub' : m ∣ z*(16*2^h) := by
    rw [show z*(16*2^h) = z*2*(8*2^h) by ring, eq]
    exact dvd_trans sub (by exact ⟨2*v+(d-1), by ring⟩)
  have s' : z*S n 2 ≡ z*(2*C q*2^h) [MOD m] := (s2.mul_left' z).of_dvd sub'
  rw [E _ le_rfl, E v (by omega), ez, add_mul v d, add_mul _ z]
  apply ((Nat.ModEq.refl (S n 0) |>.add ((Nat.ModEq.refl _).add s) |>.add
    ((Nat.ModEq.refl _).add s') |>.add tailEq)).trans
  suffices S n 0 + (v*S n 1 + d*(A q*2^h)) + (v.choose 2*S n 2 + z*(2*C q*2^h)) + tail v =
      S n 0 + v*S n 1 + v.choose 2*S n 2 + tail v + d*2^h*(A q+C q*(2*v+(d-1))) by
    rw [this]
  rw [show z*(2*C q*2^h) = z*2*(C q*2^h) by ring, eq]; ring

private lemma valCong {x y t : ℕ} (he : x ≡ 2^t * y [MOD 2^(t+1)]) (hy : Odd y) :
    padicValNat 2 x = t := by
  have g : 2^t ∣ x := (he.dvd_iff (Nat.pow_dvd_pow _ (by omega : t ≤ t+1))).mpr
    (dvd_mul_right _ _)
  have k : ¬ 2^(t+1) ∣ x := by
    rw [he.dvd_iff (dvd_refl _), pow_succ, Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))]
    exact Nat.not_even_iff_odd.mpr hy ∘ even_iff_two_dvd.mpr
  have hx : x ≠ 0 := by rintro rfl; simp at k
  rw [padicValNat_dvd_iff_le hx] at k g
  omega

private lemma difference {q n : ℕ} (hn : n+1 = 2^q) (hl : 2 ≤ q) (hu : q ≤ 20)
    (v d : ℕ) (hd : 0 < d) :
    padicValNat 2 (F n (2*(v+d)+1) - F n (2*v+1)) = 3*q-2 + padicValNat 2 d := by
  let h := 3*q-2
  let a := padicValNat 2 d
  obtain ⟨z,hz⟩ := (pow_padicValNat_dvd : 2^a ∣ d)
  have oz : Odd z := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro r
    have dv : 2^(a+1) ∣ d := by rw [pow_succ, hz]; exact Nat.mul_dvd_mul (dvd_refl _) r
    have := (padicValNat_dvd_iff_le hd.ne').mp dv
    unfold a at this; omega
  let y := A q+C q*(2*v+(d-1))
  have oy : Odd y := oddLinear q _
  have le : F n (2*v+1) ≤ F n (2*(v+d)+1) := by
    apply sum_le_sum
    exact fun i hi => Nat.pow_le_pow_right (Nat.choose_pos (by have := mem_range.mp hi; omega))
      (by omega)
  have e := shiftF hn hl hu v d a hd pow_padicValNat_dvd
  have m : 2^(h+a+1) ∣ 8*2^(h+a) := by rw [pow_succ, mul_comm 8]; exact Nat.mul_dvd_mul (dvd_refl _) (by decide)
  have g := (e.of_dvd m).sub_right le (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at g
  apply valCong (y:=z*y) _ (oz.mul oy)
  have r : d*2^h*y = 2^(h+a)*(z*y) := by rw [hz, pow_add]; ring
  exact g.trans (congrArg (fun x => x % 2^(h+a+1)) r)

/-- Absolute differences are encoded by natural distance. -/
theorem binary_difference (q u v : ℕ) (hl : 2 ≤ q) (hu : q ≤ 20) (hne : u ≠ v) :
    let n := 2^q-1
    padicValNat 2 (Nat.dist (F n (2*u+1)) (F n (2*v+1))) =
      3*q-2 + padicValNat 2 (Nat.dist u v) := by
  intro n
  have hn : n+1 = 2^q := Nat.sub_add_cancel (Nat.pow_pos (by decide))
  have aux (i j : ℕ) (h : i < j) :
      padicValNat 2 (Nat.dist (F n (2*j+1)) (F n (2*i+1))) =
        3*q-2 + padicValNat 2 (Nat.dist j i) := by
    have le : F n (2*i+1) ≤ F n (2*j+1) := by
      apply sum_le_sum
      exact fun k hk => Nat.pow_le_pow_right (Nat.choose_pos (by have := mem_range.mp hk; omega))
        (by omega)
    rw [Nat.dist_eq_sub_of_le_right le, Nat.dist_eq_sub_of_le_right h.le]
    simpa only [Nat.add_sub_of_le h.le] using difference hn hl hu i (j-i) (by omega)
  rcases lt_or_gt_of_ne hne with r | r
  · rw [Nat.dist_comm, Nat.dist_comm u]; exact aux _ _ r
  · exact aux _ _ r

private lemma jumpAux (x n b y : ℕ) (hx : x ≡ 2^n + 2^b*y [MOD 8*2^b])
    (hy : Odd y) (hj : n = b → 1+y ≡ 4 [MOD 8]) :
    padicValNat 2 x = if n = b then n+2 else min n b := by
  rcases lt_trichotomy n b with h | h | h
  · rw [if_neg h.ne, min_eq_left h.le]
    have d := Nat.pow_dvd_pow 2 h
    have u := hx.of_dvd (dvd_mul_of_dvd_right d 8)
    have k : 2^b*y ≡ 0 [MOD 2^(n+1)] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left d _)
    apply valCong (y:=1) _ (by decide)
    simpa using u.trans ((Nat.ModEq.refl _).add k)
  · rw [if_pos h]
    subst b
    have e := (hj rfl).mul_left' (2^n)
    have eq : 2^(n+2+1) = 8*2^n := by rw [Nat.add_assoc, pow_add]; ring
    apply valCong (y:=1) _ (by decide)
    rw [eq, pow_add, mul_one]
    apply hx.trans
    rw [mul_add, mul_one, mul_comm _ 8] at e
    exact e
  · rw [if_neg h.ne', min_eq_right h.le]
    have k : 2^n ≡ 0 [MOD 2^(b+1)] := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 h)
    have d : 2^(b+1) ∣ 8*2^b := by rw [pow_succ, mul_comm 8]; exact Nat.mul_dvd_mul (dvd_refl _) (by decide)
    apply valCong _ hy
    simpa using (hx.of_dvd d).trans (k.add (Nat.ModEq.refl _))

theorem binary_resonance (q m : ℕ) (hl : 2 ≤ q) (hu : q ≤ 20) (hm : 1 ≤ m) :
    let n := 2^q-1
    padicValNat 2 (F n (2^m+1)) =
      if m = 2^q + 2 - 3*q then n+2 else min n (3*q+m-3) := by
  intro n
  have hn : n+1 = 2^q := Nat.sub_add_cancel (Nat.pow_pos (by decide))
  have bound (h4 : 4 ≤ q) : 3*q+4 ≤ 2^q := by
    clear hn hu n hl
    induction q, h4 using Nat.le_induction with
    | base => decide
    | succ q h ih => rw [pow_succ]; omega
  let a := m-1
  let d := 2^a
  let b := 3*q+m-3
  let y := A q + C q*(d-1)
  have pos : 0 < d := Nat.pow_pos (by decide)
  have eq : b = 3*q-2+a := by unfold b a; omega
  have ex : F n (2^m+1) ≡ 2^n + 2^b*y [MOD 8*2^b] := by
    have e := shiftF hn hl hu 0 d a pos (dvd_refl _)
    have r : 2*d = 2^m := by unfold d a; rw [← pow_succ', Nat.sub_add_cancel hm]
    have r' : d*2^(3*q-2) = 2^b := by rw [eq, pow_add, mul_comm]
    simp only [zero_add, mul_zero, r, F_one, r', ← eq] at e
    exact e
  have hy : Odd y := oddLinear q _
  have hj : n = b → 1+y ≡ 4 [MOD 8] := by
    intro h
    by_cases h4 : 4 ≤ q
    · have r := bound h4
      have hd : 8 ∣ d := Nat.pow_dvd_pow 2 (by unfold a; unfold b at h; omega : 3 ≤ a)
      unfold y Nat.ModEq A C
      split_ifs <;> omega
    · rcases (show q = 2 ∨ q = 3 by omega) with rfl|rfl
      · unfold b at h; omega
      · have r : m = 1 := by unfold b at h; omega
        subst m; decide
  have iff' : m = 2^q+2-3*q ↔ n = b := by unfold b; omega
  rw [if_congr iff' rfl rfl]
  exact jumpAux _ _ _ _ ex hy hj

/-- The stable regime has no upper bound on the row width. -/
theorem binary_stable (q m : ℕ) (hq : 2 ≤ q) (hm : 2^q-2 ≤ m) :
    padicValNat 2 (F (2^q-1) (2^m+1)) = 2^q-1 := by
  let n := 2^q-1
  have hn : n+1 = 2^q := Nat.sub_add_cancel (Nat.pow_pos (by decide))
  have h4 := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  have pos : 0 < m := by omega
  apply valCong (y:=1) _ (by decide)
  rw [mul_one, ← F_one (2^q-1)]
  apply natSumMod
  intro i hi
  have odd := rowOdd hn i (by omega)
  let x := n.choose i
  change x^(2^m+1) ≡ x^1 [MOD 2^(n+1)]
  by_cases h : x = 1
  · rw [h, one_pow, one_pow]
  have hx : 1 < x := by have : 0 < x := Nat.choose_pos (by omega); omega
  have l := padicValNat.pow_two_sub_one_ge hx
    (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr odd)
    (by positivity : 2^m ≠ 0) (even_iff_two_dvd.mpr (dvd_pow_self 2 pos.ne'))
  rw [padicValNat.pow, padicValNat.self (by decide : 1 < 2), mul_one] at l
  have hy : 1 < x^(2^m) := one_lt_pow₀ hx (by positivity)
  have g : 1 ≡ x^(2^m) [MOD 2^(n+1)] :=
    (Nat.modEq_iff_dvd' hy.le).mpr ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))
  rw [pow_succ x, pow_one]
  simpa using g.symm.mul_right x

theorem alt_prefix (n k : ℕ) (hk : k < n) :
    ∑ i ∈ range (k + 1), ((-1 : ℤ) ^ i) * (n.choose i : ℤ)
      = ((-1 : ℤ) ^ k) * ((n-1).choose k : ℤ) := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih (by omega), Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

theorem alt_full (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ range (n+1), ((-1 : ℤ)^i) * (n.choose i : ℤ) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [sum_range_succ, alt_prefix _ _ (by omega), Nat.succ_sub_one,
      Nat.choose_self, Nat.choose_self, pow_succ]; ring

theorem alt_tail (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Ico k (n+1), ((-1 : ℤ)^i) * (n.choose i : ℤ)
      = ((-1 : ℤ)^k) * ((n-1).choose (k-1) : ℤ) := by
  cases k with
  | zero => omega
  | succ k =>
    have e := alt_full n (by omega)
    rw [← sum_range_add_sum_Ico _ (show k+1 ≤ n+1 by omega), alt_prefix n k (by omega)] at e
    rw [Nat.succ_sub_one, pow_succ]
    linear_combination e

end FranelValuations
