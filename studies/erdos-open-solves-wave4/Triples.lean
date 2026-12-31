import Erdos700

/-!
# Exact minimum for close prime triples

Write d = q - p, h = r - q and e = r - p. For e² < p there are three
possible minima. Two inequalities decide which pair of primes can be
absent from a binomial coefficient. The increasing-gap case with
2e² < p recovers the bound of Tresmontant.
-/

namespace Erdos700.Triples
open Finset

set_option maxHeartbeats 1200000

variable {p q r d h e a b c n k t x y m : ℕ}

/-! Kummer's criterion at the first three digits. -/

private theorem no_wrap (hk : k ≤ n) (hb : 0 < b) :
    k % b + (n - k) % b < b ↔ k % b ≤ n % b := by
  have hs := Nat.add_sub_of_le hk
  constructor
  · intro h
    have e := Nat.add_mod_of_add_mod_lt h
    rw [hs] at e
    omega
  · intro h
    by_contra! hge
    have he := Nat.add_mod k (n-k) b
    rw [hs, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (show k % b + (n-k) % b - b < b by
      have := Nat.mod_lt k hb
      have := Nat.mod_lt (n-k) hb
      omega)] at he
    have := Nat.mod_lt (n-k) hb
    omega

private theorem digits_le (hp : p.Prime) (hk : k ≤ n) (ha : ¬p ∣ n.choose k)
    (i : ℕ) (hi : 0 < i) : k % p ^ i ≤ n % p ^ i := by
  apply (no_wrap hk (pow_pos hp.pos i)).mp
  by_contra! h
  have hx := Nat.factorization_eq_zero_of_not_dvd ha
  rw [Nat.factorization_choose hp hk (show Nat.log p n < Nat.log p n + i + 1 by omega)] at hx
  exact (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨hi, by omega⟩, h⟩⟩).ne' hx

private def fits (a m x : ℕ) : Prop :=
  x % a ≤ m % a ∧ x % (a*a) ≤ m % (a*a)

private theorem strip (hp : p.Prime) (hk : k ≤ n) (ha : ¬p ∣ n.choose k)
    (hn : n = p * m) (he : k = p * x) : fits p m x := by
  have h2 := digits_le hp hk ha 2 (by decide)
  have h3 := digits_le hp hk ha 3 (by decide)
  rw [hn, he, pow_two, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h2
  rw [hn, he, show p ^ 3 = p * (p*p) by ring, Nat.mul_mod_mul_left,
    Nat.mul_mod_mul_left] at h3
  exact ⟨Nat.le_of_mul_le_mul_left h2 hp.pos, Nat.le_of_mul_le_mul_left h3 hp.pos⟩

private theorem absent (hp : p.Prime) (hk : k ≤ n) (hn : n = p * m)
    (he : k = p * x) (hm : 0 < m) (hsize : m < p ^ 3) (hf : fits p m x) :
    ¬p ∣ n.choose k := by
  intro h
  have hn0 : 0 < n := by rw [hn]; exact Nat.mul_pos hp.pos hm
  have hpos := hp.factorization_pos_of_dvd (Nat.choose_pos hk).ne' h
  have h4 : n < p ^ 4 := by rw [hn, pow_succ']; exact Nat.mul_lt_mul_of_pos_left hsize hp.pos
  rw [Nat.factorization_choose hp hk (Nat.log_lt_of_lt_pow hn0.ne' h4)] at hpos
  obtain ⟨i, hi⟩ := card_pos.mp hpos
  obtain ⟨hi, hc⟩ := mem_filter.mp hi
  have hb := mem_Ico.mp hi
  apply (not_lt_of_ge hc)
  apply (no_wrap hk (pow_pos hp.pos i)).mpr
  rw [he, hn]
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
  · simp
  · rw [pow_two, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    exact Nat.mul_le_mul_left _ hf.1
  · rw [show p ^ 3 = p * (p*p) by ring, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    exact Nat.mul_le_mul_left _ hf.2

private theorem divides (ha : a.Prime) (hd : a ∣ n) (hk : k ≤ n)
    (he : ¬ a ∣ n.choose k) : a ∣ k := by
  have h1 := digits_le ha hk he 1 (by decide)
  rw [pow_one, Nat.mod_eq_zero_of_dvd hd] at h1
  exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)

private theorem extract (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hn : n = a*b*c) (hk : 1 < k) (hkn : k ≤ n/2)
    (h1 : ¬ a ∣ n.choose k) (h2 : ¬ b ∣ n.choose k) :
    ∃ t, 0 < t ∧ 2*t ≤ c ∧ fits a (b*c) (b*t) ∧ fits b (a*c) (a*t) := by
  have hna : n = a * (b*c) := by rw [hn, Nat.mul_assoc]
  have hnb : n = b * (a*c) := by rw [hn]; ring
  have kle : k ≤ n := by omega
  have ha' := divides ha (show a ∣ n from ⟨_, hna⟩) kle h1
  have hb' := divides hb (show b ∣ n from ⟨_, hnb⟩) kle h2
  obtain ⟨t, ht⟩ := ((Nat.coprime_primes ha hb).mpr hab.ne).mul_dvd_of_dvd_of_dvd ha' hb'
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => by rw [ht, h, mul_zero] at hk; omega
  have ht2 : 2*t ≤ c := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ha.pos hb.pos)
    rw [show a*b*(2*t) = 2*(a*b*t) by ring, ← ht, ← hn]
    omega
  exact ⟨t, ht0, ht2, strip ha kle h1 hna (by rw [ht, Nat.mul_assoc]),
    strip hb kle h2 hnb (by rw [ht]; ring)⟩

private theorem attain (ha : a.Prime) (hb : b.Prime) (hn : n = a*b*c)
    (ht : 0 < t) (hlt : t < c) (hu : b*c < a^3) (hv : a*c < b^3)
    (h1 : fits a (b*c) (b*t)) (h2 : fits b (a*c) (a*t)) : f n ≤ c := by
  let k := a*b*t
  have hc : 0 < c := by omega
  have hab' : 1 < a*b := ha.one_lt.trans_le (Nat.le_mul_of_pos_right a hb.pos)
  have hk : 1 < k := hab'.trans_le (Nat.le_mul_of_pos_right _ ht)
  have hk' : 1 < n-k := by
    rw [hn, show k = a*b*t from rfl, ← Nat.mul_sub_left_distrib]
    exact hab'.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hkn : k ≤ n := by omega
  let g := Nat.gcd n (n.choose k)
  have hg : g ∈ fSet n := by
    by_cases hh : k ≤ n/2
    · exact ⟨k, hk, hh, rfl⟩
    · exact ⟨n-k, hk', by omega, by rw [Nat.choose_symm hkn]⟩
  have hca : a.Coprime g := ha.coprime_iff_not_dvd.mpr fun hd =>
    absent ha hkn (by rw [hn]; ring) (by unfold k; ring) (Nat.mul_pos hb.pos hc) hu h1
      (hd.trans (Nat.gcd_dvd_right _ _))
  have hcb : b.Coprime g := hb.coprime_iff_not_dvd.mpr fun hd =>
    absent hb hkn (by rw [hn]; ring) (by unfold k; ring) (Nat.mul_pos ha.pos hc) hv h2
      (hd.trans (Nat.gcd_dvd_right _ _))
  have hgd : g ∣ a*b*c := hn ▸ (show g ∣ n from Nat.gcd_dvd_left _ _)
  exact (show f n ≤ g from Nat.sInf_le hg).trans
    (Nat.le_of_dvd hc ((hca.mul_left hcb).symm.dvd_of_dvd_mul_left hgd))

/-! The two low digits of the three cofactors. -/

private theorem residue (he : x = y + b*m) (hy : y < b) : x % b = y := by
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

private theorem complement (he : x+y = b*m) (hy : 0 < y) (hyb : y ≤ b) :
    x % b = b-y := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at he; omega
  apply residue (m := m-1) _ (by omega)
  rw [Nat.mul_sub_left_distrib, mul_one]
  have := Nat.le_mul_of_pos_right b hm
  omega

private theorem upper_digits (hf : fits a m x) (hx : 2*x ≤ m) (hl : a*a ≤ m)
    (hu : m < 2*(a*a)) : x + a*a ≤ m := by
  have hs := hf.2
  rw [Nat.mod_eq_of_lt (show x < a*a by omega), Nat.mod_eq_sub_mod hl,
    Nat.mod_eq_of_lt (show m-a*a < a*a by omega)] at hs
  omega

private theorem fits_of (h1 : x % a ≤ m % a) (h2 : x + a*a ≤ m)
    (hu : m < 2*(a*a)) : fits a m x := by
  refine ⟨h1, ?_⟩
  rw [Nat.mod_eq_of_lt (show x < a*a by omega), Nat.mod_eq_sub_mod (show a*a ≤ m by omega),
    Nat.mod_eq_of_lt (show m-a*a < a*a by omega)]
  omega

private theorem fits_small (h1 : x % a ≤ m % a) (hx : x ≤ m) (hu : m < a*a) :
    fits a m x := by
  exact ⟨h1, by rw [Nat.mod_eq_of_lt hu]; exact (Nat.mod_le _ _).trans hx⟩

private structure Close (p q r d h e : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hd : 2 ≤ d
  hh : 2 ≤ h
  pq : q = p+d
  qr : r = q+h
  de : e = d+h
  gap : e*e < p

private theorem close (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) (hs : (r-p)^2 < p) : Close p q r (q-p) (r-q) (r-p) := by
  rw [pow_two] at hs
  have := Nat.mul_le_mul (show 2 ≤ r-p by omega) (show 2 ≤ r-p by omega)
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  have := hr.eq_two_or_odd
  constructor <;> first | assumption | omega

private theorem sizes (z : Close p q r d h e) :
    q*r < 2*(p*p) ∧ p*r < 2*(q*q) ∧ p*q < r*r ∧ 4*e < p := by
  obtain ⟨_,_,_,hd,hh,pq,qr,de,gap⟩ := z
  have h4 := (Nat.mul_le_mul_right e (show 4 ≤ e by omega)).trans_lt gap
  have h5 : r*r < 2*(p*p) := by
    have h2 : 4*r < 5*p := by omega
    nlinarith only [Nat.mul_lt_mul_of_pos_right h2 (show r > 0 by omega),
      Nat.mul_lt_mul_of_pos_right h2 (show p > 0 by omega)]
  have a : p < q := by omega
  have b : q < r := by omega
  refine ⟨(Nat.mul_le_mul_right _ b.le).trans_lt h5, ?_, ?_, h4⟩
  · exact (Nat.mul_le_mul_right r (a.trans b).le).trans_lt
      (h5.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul a.le a.le)))
  · exact Nat.mul_lt_mul_of_lt_of_lt (a.trans b) b

private theorem residues (z : Close p q r d h e) :
    q*r % p = d*e ∧ p*r % q = q-d*h ∧ p*q % r = e*h := by
  obtain ⟨_,_,_,hd,hh,pq,qr,de,gap⟩ := z
  have u : d*e < p := (Nat.mul_le_mul_right e (show d ≤ e by omega)).trans_lt gap
  have v : e*h < p := (Nat.mul_le_mul_left e (show h ≤ e by omega)).trans_lt gap
  have w := (Nat.mul_le_mul_right h (show d ≤ e by omega)).trans_lt v
  refine ⟨residue (m := p+d+e) ?_ u, complement (m := p+h) ?_
    (Nat.mul_pos (by omega) (by omega)) (by omega), residue (m := p-h) ?_ (by omega)⟩
  · rw [qr, pq, de]; ring
  · rw [qr, pq]; ring
  · rw [Nat.mul_sub_left_distrib, qr, pq, de]
    have := Nat.le_mul_of_pos_left h (show 0 < e by omega)
    have hc : (p+d+h)*h ≤ (p+d+h)*p := Nat.mul_le_mul_left _ (by omega)
    rw [← Nat.add_sub_assoc hc]
    apply Nat.eq_sub_of_add_eq
    ring

private theorem big (ha : a.Prime) (hs : m < 2*(a*a)) : m < a^3 := by
  rw [pow_succ', pow_two]
  exact hs.trans_le (Nat.mul_le_mul_right _ ha.two_le)

private theorem r_test (z : Close p q r d h e) (ht : 0 < t) (hx : x+y = r)
    (hy : 0 < y) (htu : y*t < r) :
    x*t % r ≤ p*q % r ↔ r ≤ y*t+e*h := by
  have hm : x*t + y*t = r*t := by rw [← Nat.add_mul, hx]
  rw [complement hm (Nat.mul_pos hy ht) htu.le, (residues z).2.2]
  omega

private theorem pr_identity (z : Close p q r d h e) :
    p*r + d*h + d*q = q*q + h*q := by
  rw [z.qr, z.pq]; ring

private theorem qr_identity (z : Close p q r d h e) :
    q*r = p*p + (e+d)*p + d*e := by
  rw [z.qr, z.pq, z.de]; ring

private theorem tilted (z : Close p q r d h e) (hi : d < h) : q*q < p*r := by
  have he := pr_identity z
  obtain ⟨_,_,_,hd,hh,pq,qr,de,gap⟩ := z
  have w := (Nat.mul_le_mul (show d ≤ e by omega) (show h ≤ e by omega)).trans_lt gap
  have := Nat.mul_le_mul_right q hi
  rw [Nat.succ_mul] at this
  omega

private theorem small_prod (z : Close p q r d h e) :
    d*h < p ∧ d*e < p ∧ e*h < p ∧ h*h < p := by
  have h1 : d ≤ e := by rw [z.de]; omega
  have h2 : h ≤ e := by rw [z.de]; omega
  exact ⟨(Nat.mul_le_mul h1 h2).trans_lt z.gap, (Nat.mul_le_mul_right _ h1).trans_lt z.gap,
    (Nat.mul_le_mul_left _ h2).trans_lt z.gap, (Nat.mul_le_mul h2 h2).trans_lt z.gap⟩

/-! Which pairs can be absent? -/

private theorem impossible_pq (z : Close p q r d h e) (hi : d < h) (ht : 0 < t)
    (hu : 2*t ≤ r) (hf : fits q (p*r) (p*t)) : False := by
  have ub := upper_digits hf (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ hu)
    (tilted z hi).le (sizes z).2.1
  have eq := pr_identity z
  have hm := hf.1
  rw [(residues z).2.1] at hm
  have hd := (small_prod z).1
  have h4 := (sizes z).2.2.2
  obtain ⟨_,_,_,hd',hh,pq,qr,de,gap⟩ := z
  have hth : t < h := by
    by_contra! hl
    have hle := Nat.mul_le_mul_left p hl
    have hw : p*h + q*q = p*r+d*q := by rw [qr,pq]; ring
    have := Nat.mul_pos (show 0 < d by omega) (show 0 < q by omega)
    omega
  have hx := Nat.mul_lt_mul_of_pos_left hth (show 0 < d by omega)
  rw [complement (show p*t + d*t = q*t by rw [← Nat.add_mul, pq])
    (Nat.mul_pos (by omega) ht) (by omega)] at hm
  omega

private theorem impossible_qr (z : Close p q r d h e) (hi : d < h) (hr : h*(2*h-1) < r)
    (ht : 0 < t) (hu : 2*t ≤ p) (hf : fits q (p*r) (r*t)) (hg : fits r (p*q) (q*t)) :
    False := by
  have ub := upper_digits hf (by rw [Nat.mul_left_comm, Nat.mul_comm p r]
                                 exact Nat.mul_le_mul_left _ hu)
    (tilted z hi).le (sizes z).2.1
  have eq := pr_identity z
  have hs := (small_prod z).2.2.2
  have fh := r_test z ht (x := q) (y := h) z.qr.symm (by have := z.hh; omega)
  obtain ⟨_,_,_,hd,hh,pq,qr,de,gap⟩ := z
  have ht' : t+d < h := by
    apply Nat.lt_of_mul_lt_mul_right (a := q)
    rw [Nat.add_mul, Nat.mul_comm t q]
    have := Nat.mul_lt_mul_of_pos_right (show q < r by omega) ht
    omega
  have hl := (fh (show h*t < r from (Nat.mul_le_mul_left h (by omega : t ≤ h)).trans_lt
    (by omega))).mp hg.1
  have he := Nat.mul_le_mul_left h (show t+e ≤ 2*h-1 by omega)
  rw [Nat.mul_add, Nat.mul_comm h e] at he
  omega

private theorem impossible_pr (z : Close p q r d h e) (hp : e*(e+d-1) < p)
    (ht : 0 < t) (hu : 2*t ≤ q) (hf : fits p (q*r) (r*t)) (hg : fits r (p*q) (p*t)) :
    False := by
  have eq := qr_identity z
  have ub := upper_digits hf (by rw [Nat.mul_left_comm, Nat.mul_comm q r]
                                 exact Nat.mul_le_mul_left _ hu) (by omega) (sizes z).1
  have hm := hf.1
  rw [(residues z).1] at hm
  have fr := r_test z ht (x := p) (y := e) (by rw [z.de, ← Nat.add_assoc, ← z.pq, z.qr])
    (by have := z.de; have := z.hd; omega)
  obtain ⟨_,_,_,hd,hh,pq,qr,de,gap⟩ := z
  have he : 0 < e := by omega
  have re : r = p+e := by omega
  have ht' : t < e+d := by
    by_contra! hl
    have ht1 := Nat.mul_le_mul_left r hl
    have ht2 : r*(e+d) = (e+d)*p + d*e + e*e := by rw [re]; ring
    have := Nat.mul_pos he he
    omega
  have sm := (Nat.mul_le_mul_left e (show t ≤ e+d-1 by omega)).trans_lt hp
  rw [residue (show r*t = e*t+p*t by rw [re]; ring) sm, Nat.mul_comm d e] at hm
  have hl := (fr (by omega)).mp hg.1
  have hx : e*e = e*d + e*h := by rw [de]; ring
  omega

private theorem rounded (hp : p.Prime) (he : 2 ≤ e) (he' : e < p) :
    ∃ t, 0 < t ∧ p ≤ e*t ∧ e*t < p+e := by
  refine ⟨p/e+1, Nat.succ_pos _, ?_⟩
  have heu := Nat.div_add_mod p e
  have hev := Nat.mod_lt p (show 0 < e by omega)
  have hw : p % e ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  rw [Nat.mul_add, mul_one]
  omega

private theorem attain_pr (z : Close p q r d h e) (hp : p ≤ e*(e+d-1)) :
    f (p*q*r) ≤ q := by
  have eq := qr_identity z
  obtain ⟨u,v,w,h4⟩ := sizes z
  obtain ⟨f1,_,_⟩ := residues z
  have fr := fun {t : ℕ} (ht : 0 < t) => r_test z (x := p) (y := e) ht
  obtain ⟨pp,_,rr,hd,hh,pq,qr,de,gap⟩ := z
  have he : 0 < e := by omega
  have re : r = p+e := by omega
  obtain ⟨t,ht,hl,hu'⟩ := rounded pp (show 2 ≤ e by omega) (by omega)
  have ht' : p ≤ e*t ∧ e*t < r := ⟨hl, by omega⟩
  have hv : t < e+d := by
    by_contra! hn
    have hx := Nat.mul_le_mul_left e (by omega : e+d-1+1 ≤ t)
    rw [Nat.mul_add, mul_one] at hx
    omega
  have lt : t < q := by omega
  refine attain pp rr (by ring) ht lt (big pp (by rw [Nat.mul_comm]; exact u))
    (big rr (by omega)) ?_ ?_
  · rw [Nat.mul_comm r q]
    apply fits_of _ _ u
    · rw [f1, residue (m := t+1) (y := e*t-p) (by
        rw [re, Nat.add_mul, Nat.mul_add, mul_one]; omega) (by omega)]
      have := Nat.le_mul_of_pos_left e (show 0 < d by omega)
      omega
    · have hx := Nat.mul_le_mul_right p hv
      rw [Nat.succ_mul, Nat.mul_comm t p] at hx
      have := Nat.le_mul_of_pos_left e (show 0 < d by omega)
      rw [eq, re, Nat.add_mul p e t]
      omega
  · apply fits_small _ (Nat.mul_le_mul_left p lt.le) w
    apply (fr ht re.symm he ht'.2).mpr
    have := Nat.le_mul_of_pos_right e (show 0 < h by omega)
    omega

private theorem attain_qr (z : Close p q r d h e) (hs : h ≤ d ∨ r ≤ h*(2*h-1)) :
    f (p*q*r) ≤ p := by
  obtain ⟨_,v,w,h4⟩ := sizes z
  have eq := pr_identity z
  have f2 := (residues z).2.1
  obtain ⟨dh,_,eh,h2⟩ := small_prod z
  have fr := fun {t : ℕ} (ht : 0 < t) => r_test z (x := q) (y := h) ht
  obtain ⟨_,qq,rr,hd,hh,pq,qr,de,gap⟩ := z
  have h0 : 0 < h := by omega
  have aux : ∀ t, 0 < t → t < p → h*t < r → r ≤ h*t + e*h →
      fits q (p*r) (r*t) → f (p*q*r) ≤ p := by
    intro t ht lt hu hl fit
    refine attain qq rr (by ring) ht lt (big qq (by rw [Nat.mul_comm]; exact v))
      (big rr (by rw [Nat.mul_comm]; omega)) (by rwa [Nat.mul_comm r p]) ?_
    rw [Nat.mul_comm q p]
    exact fits_small ((fr ht qr.symm h0 hu).mpr hl) (by rw [Nat.mul_comm p q]; exact Nat.mul_le_mul_left q lt.le) w
  rcases hs with hle | hle
  · obtain ⟨t,ht,hl',hu'⟩ := rounded qq hh (by omega)
    have ht' : q ≤ h*t ∧ h*t < r := ⟨hl', by omega⟩
    have lt : t < p := by
      have := Nat.mul_le_mul_right t hh
      omega
    have hl := Nat.le_mul_of_pos_left h (show 0 < e by omega)
    refine aux t ht lt ht'.2 (by omega) (fits_small ?_ (by
      rw [Nat.mul_comm r t]; exact Nat.mul_le_mul_right r lt.le) ?_)
    · rw [f2, residue (m := t+1) (y := h*t-q) (by
        rw [qr, Nat.add_mul, Nat.mul_add, mul_one]; omega) (by omega)]
      have := Nat.mul_le_mul_right h (show d+1 ≤ e by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
    · have := Nat.mul_le_mul_right q hle
      have := Nat.mul_pos (show 0 < d by omega) h0
      omega
  · let t := h-d-1
    have gt : d+1 < h := by
      by_contra! hx
      have := Nat.mul_le_mul_left h (show 2*h-1 ≤ e by omega)
      rw [Nat.mul_comm h e] at this
      omega
    rw [Nat.mul_sub_left_distrib, mul_one, ← Nat.mul_assoc, Nat.mul_comm h 2,
      Nat.mul_assoc] at hle
    have eq' : e*h = d*h + h*h := by rw [de, Nat.add_mul]
    have ht : 0 < t := by unfold t; omega
    have lt : t < p := by unfold t; omega
    have te : t+d+1 = h := by unfold t; omega
    have ty : h*t+d*h+h = h*h := by
      conv => rhs; rhs; rw [← te]
      ring
    refine aux t ht lt (by omega) (by omega) (fits_of ?_ ?_ v)
    · rw [f2, residue (m := t) (y := h*t) (by rw [qr]; ring) (by omega)]
      omega
    · have eq'' : h*q = q*t+d*q+q := by
        conv => lhs; lhs; rw [← te]
        ring
      rw [qr, Nat.add_mul q h t]
      rw [qr] at eq
      omega

private theorem at_largest (z : Close p q r d h e) :
    (fSet (p*q*r)).Nonempty ∧ f (p*q*r) ≤ p*q := by
  have w := (sizes z).2.2.1
  have v := (residues z).2.2
  obtain ⟨pp,qq,rr,hd,hh,pq,qr,de,_⟩ := z
  have h2 : 2 ≤ p*q := pp.two_le.trans (Nat.le_mul_of_pos_right _ qq.pos)
  have hb : r ≤ p*q*r/2 := by have := Nat.mul_le_mul_right r h2; omega
  have hm : Nat.gcd (p*q*r) ((p*q*r).choose r) ∈ fSet (p*q*r) := ⟨_,rr.one_lt,hb,rfl⟩
  refine ⟨⟨_,hm⟩, (show f (p*q*r) ≤ _ from Nat.sInf_le hm).trans ?_⟩
  have hf : fits r (p*q) 1 := fits_small (by
    rw [Nat.mod_eq_of_lt rr.one_lt, v]; exact Nat.mul_pos (by omega) (by omega)) (by omega) w
  have ha := absent rr (show r ≤ p*q*r by omega) (Nat.mul_comm _ _)
    (Nat.mul_one r).symm (by omega) (big rr (by omega)) hf
  have hco := rr.coprime_iff_not_dvd.mpr ha
  have hx := hco.symm.of_dvd_left (Nat.gcd_dvd_right (p*q*r) ((p*q*r).choose r))
  exact Nat.le_of_dvd (by omega) (hx.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _))

private theorem two_factors (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hn : n = a*b*c) (hc : 0 < c) (h1 : a ∣ n.choose k) (h2 : b ∣ n.choose k) :
    a*b ≤ Nat.gcd n (n.choose k) :=
  Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by
    rw [hn]; exact Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc)) (Nat.dvd_gcd ⟨c,hn⟩
      (((Nat.coprime_primes ha hb).mpr hab.ne).mul_dvd_of_dvd_of_dvd h1 h2))

private theorem one_factor (hd : a ∣ n) (hn : 0 < n) (h1 : a ∣ n.choose k) :
    a ≤ Nat.gcd n (n.choose k) := by
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) (Nat.dvd_gcd hd h1)

private theorem minimum (z : Close p q r d h e) :
    f (p*q*r) =
      if h ≤ d ∨ r ≤ h*(2*h-1) then p
      else if p ≤ e*(e+d-1) then q else p*q := by
  obtain ⟨ne,upper⟩ := at_largest z
  obtain ⟨k,hk,hkn,hg⟩ := (show f (p*q*r) ∈ fSet (p*q*r) from Nat.sInf_mem ne)
  have pp := z.hp
  have qq := z.hq
  have rr := z.hr
  have pq : p < q := by rw [z.pq]; have := z.hd; omega
  have qr : q < r := by rw [z.qr]; have := z.hh; omega
  have np : p ∣ p*q*r := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have nq : q ∣ p*q*r := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have nr : r ∣ p*q*r := dvd_mul_left _ _
  have pos := Nat.mul_pos (Nat.mul_pos pp.pos qq.pos) rr.pos
  have kle : k ≤ p*q*r := by omega
  have any : p ≤ f (p*q*r) := by
    rw [hg]
    by_cases h1 : p ∣ (p*q*r).choose k
    · exact one_factor np pos h1
    by_cases h2 : q ∣ (p*q*r).choose k
    · exact pq.le.trans (one_factor nq pos h2)
    by_cases h3 : r ∣ (p*q*r).choose k
    · exact (pq.trans qr).le.trans (one_factor nr pos h3)
    have cp := (Nat.coprime_primes pp qq).mpr pq.ne
    have cr := ((Nat.coprime_primes pp rr).mpr (pq.trans qr).ne).mul_left
      ((Nat.coprime_primes qq rr).mpr qr.ne)
    have dv := cr.mul_dvd_of_dvd_of_dvd
      (cp.mul_dvd_of_dvd_of_dvd (divides pp np kle h1) (divides qq nq kle h2))
      (divides rr nr kle h3)
    have := Nat.le_of_dvd (by omega : 0 < k) dv
    omega
  split
  · rename_i hs
    exact le_antisymm (attain_qr z hs) any
  rename_i hn
  have hi : d < h := by omega
  have hu : h*(2*h-1) < r := by omega
  have alt : q ∣ (p*q*r).choose k ∨ r ∣ (p*q*r).choose k := by
    by_contra! he
    obtain ⟨t,ht,ht',hf,hg'⟩ := extract qq rr qr (c := p) (by ring) hk hkn he.1 he.2
    rw [Nat.mul_comm r p] at hf
    rw [Nat.mul_comm q p] at hg'
    exact impossible_qr z hi hu ht ht' hf hg'
  split
  · rename_i hs
    refine le_antisymm (attain_pr z hs) ?_
    rw [hg]
    exact alt.elim (one_factor nq pos) fun h3 => qr.le.trans (one_factor nr pos h3)
  rename_i hs
  refine le_antisymm upper ?_
  rw [hg]
  by_cases h1 : p ∣ (p*q*r).choose k
  · rcases alt with h2 | h3
    · exact two_factors pp qq pq rfl rr.pos h1 h2
    · exact (Nat.mul_le_mul_left p qr.le).trans
        (two_factors pp rr (pq.trans qr) (by ring) qq.pos h1 h3)
  have h2 : q ∣ (p*q*r).choose k := by
    by_contra hnq
    obtain ⟨t,ht,ht',_,hf⟩ := extract pp qq pq rfl hk hkn h1 hnq
    exact impossible_pq z hi ht ht' hf
  by_cases h3 : r ∣ (p*q*r).choose k
  · exact (Nat.mul_le_mul pq.le qr.le).trans (two_factors qq rr qr (by ring) pp.pos h2 h3)
  obtain ⟨t,ht,ht',hf,hg'⟩ := extract pp rr (pq.trans qr) (c := q) (by ring) hk hkn h1 h3
  rw [Nat.mul_comm r q] at hf
  exact (impossible_pr z (by omega) ht ht' hf hg').elim

/-- The minimum takes three possible values throughout the range (r-p)² < p. -/
theorem exact_value (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) (hs : (r-p)^2 < p) :
    let d := q-p
    let h := r-q
    let e := r-p
    f (p*q*r) =
      if h ≤ d ∨ r ≤ h*(2*h-1) then p
      else if p ≤ e*(e+d-1) then q else p*q :=
  minimum (close hp hq hr hpq hqr hs)

/-- A necessary and sufficient gap test for equality in the same range. -/
theorem equality_iff (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q)
    (hqr : q < r) (hs : (r-p)^2 < p) :
    let d := q-p
    let h := r-q
    let e := r-p
    f (p*q*r) = (p*q*r) / P (p*q*r) ↔ d < h ∧ h*(2*h-1) < r ∧ e*(e+d-1) < p := by
  have hP : P (p*q*r) = r := by
    unfold P
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, hr.primeFactors]
    simp only [Finset.sup_union, Finset.sup_singleton, id_eq]
    change max (max p q) r = r
    omega
  have hlt : q < p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  dsimp only
  rw [hP, Nat.mul_div_cancel _ hr.pos, exact_value hp hq hr hpq hqr hs]
  split_ifs <;> omega

end Erdos700.Triples

#print axioms Erdos700.Triples.exact_value
#print axioms Erdos700.Triples.equality_iff
