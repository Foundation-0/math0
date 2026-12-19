import Erdos700

/-!
# Five distinct prime factors in Erdős 700(a)

The first possible largest prime is 37. The first possible product is 21630.
For each other product in either range a certificate gives one index and
two prime factors omitted by its binomial coefficient.
-/

namespace Erdos700
namespace Five

open Finset

private def carry (n k p j : ℕ) : Bool :=
  Nat.ble (p ^ j) (k % (p ^ j) + (n - k) % (p ^ j))

private def seen (n k p h : ℕ) : Bool :=
  (List.range' 1 h).any (carry n k p)

private def part (n k p : ℕ) : ℕ :=
  if seen n k p 16 then p else 1

private def score (n k c d e : ℕ) : ℕ :=
  part n k 2 * part n k 3 * part n k c * part n k d * part n k e

private def segment (n c d e start len : ℕ) : Bool :=
  (List.range' start len).all (fun k => Nat.ble (n / e) (score n k c d e))

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

variable {a b c d e n k p h : ℕ}

private theorem visible (hp : p.Prime) (hk : k ≤ n) (hd : p ∣ n) :
    part n k p ∣ p ∧ part n k p ∣ Nat.gcd n (n.choose k) := by
  unfold part
  split
  · rename_i he
    obtain ⟨i, hi, hc⟩ := List.any_eq_true.mp he
    obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hi
    refine ⟨dvd_refl _, Nat.dvd_gcd hd ((hp.dvd_iff_one_le_factorization
      (Nat.choose_pos hk).ne').mpr ?_)⟩
    rw [Nat.factorization_choose hp hk (show Nat.log p n < Nat.log p n + 17 by omega)]
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, by omega⟩, Nat.ble_eq.mp hc⟩⟩
  · exact ⟨one_dvd _, one_dvd _⟩

private theorem combine {i j x y z : ℕ} (hij : i.Coprime j)
    (hx : x ∣ i ∧ x ∣ z) (hy : y ∣ j ∧ y ∣ z) : x * y ∣ i * j ∧ x * y ∣ z :=
  ⟨Nat.mul_dvd_mul hx.1 hy.1,
    (Nat.Coprime.of_dvd hx.1 hy.1 hij).mul_dvd_of_dvd_of_dvd hx.2 hy.2⟩

private theorem absent (hp : p.Prime) (hk : k ≤ n) (hn : 0 < n)
    (hh : n < p ^ h) (he : seen n k p h = false) :
    p.Coprime (Nat.gcd n (n.choose k)) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hpos := hp.factorization_pos_of_dvd (Nat.choose_pos hk).ne'
    (hd.trans (Nat.gcd_dvd_right _ _))
  rw [Nat.factorization_choose hp hk (Nat.log_lt_of_lt_pow hn.ne' hh)] at hpos
  obtain ⟨i, hi⟩ := card_pos.mp hpos
  obtain ⟨hi, hc⟩ := mem_filter.mp hi
  have hh' := mem_Ico.mp hi
  have : seen n k p h = true := List.any_eq_true.mpr
    ⟨i, List.mem_range'_1.mpr ⟨hh'.1, by omega⟩, Nat.ble_eq.mpr hc⟩
  simp [he] at this

private theorem from_segment {u v : ℕ} (hs : segment n c d e u v = true)
    (lo : u ≤ k) (hi : k < u + v) : n / e ≤ score n k c d e :=
  Nat.ble_eq.mp (List.all_eq_true.mp hs k (List.mem_range'_1.mpr ⟨lo, hi⟩))

private theorem positive (hc : c.Prime) (hd : d.Prime) (he : e.Prime)
    (hfac : 2 ∣ n ∧ 3 ∣ n ∧ c ∣ n ∧ d ∣ n ∧ e ∣ n ∧
      Nat.Coprime 6 c ∧ Nat.Coprime (6 * c) d ∧ Nat.Coprime (6 * c * d) e)
    (hsize : 1 < e ∧ e ≤ n / 2 ∧ n < e ^ 5 ∧ seen n e e 5 = false)
    (hall : ∀ k, 1 < k → k ≤ n / 2 → n / e ≤ score n k c d e) : f n = n / e := by
  obtain ⟨h2, h3, hcn, hdn, hen, h6, h6c, h6cd⟩ := hfac
  obtain ⟨hel, heh, hh, hu⟩ := hsize
  have mem : Nat.gcd n (n.choose e) ∈ fSet n := ⟨e, hel, heh, rfl⟩
  have hn : 0 < n := by omega
  refine le_antisymm ((show f n ≤ _ from Nat.sInf_le mem).trans ?_) ?_
  · have hco := absent he (by omega : e ≤ n) hn hh hu
    have hdiv : Nat.gcd n (n.choose e) ∣ e * (n / e) := by
      rw [Nat.mul_div_cancel' hen]
      exact Nat.gcd_dvd_left _ _
    exact Nat.le_of_dvd (Nat.div_pos (by omega) (by omega)) (hco.symm.dvd_of_dvd_mul_left hdiv)
  · have hm : f n ∈ fSet n := Nat.sInf_mem ⟨_, mem⟩
    obtain ⟨k, hk, hkn, eq⟩ := hm
    have kle : k ≤ n := by omega
    have h23 := combine (by decide : Nat.Coprime 2 3)
      (visible Nat.prime_two kle h2) (visible Nat.prime_three kle h3)
    have h23c := combine h6 h23 (visible hc kle hcn)
    have h23cd := combine h6c h23c (visible hd kle hdn)
    have hscore := (combine h6cd h23cd (visible he kle hen)).2
    rw [eq]
    exact (hall k hk hkn).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) hscore)

/-! A failed equality is certified by a pair of omitted prime factors. -/

private def rejects (n e k p q : ℕ) : Bool :=
  decide (1 < k ∧ k ≤ n / 2 ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
    e < p * q ∧ p * q ∣ n ∧ n < p ^ 24 ∧ n < q ^ 24) &&
    !(seen n k p 24) && !(seen n k q 24)

private theorem reject_sound {q : ℕ} (he : e ∣ n) (hc : rejects n e k p q = true) :
    f n < n / e := by
  simp only [rejects, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hk, hkn, hp, hq, _, hlt, hdiv, h1, h2⟩, ha⟩, hb⟩ := hc
  have hn : 0 < n := by omega
  have hco := (absent hp (by omega : k ≤ n) hn h1 ha).mul_left
    (absent hq (by omega : k ≤ n) hn h2 hb)
  let g := Nat.gcd n (n.choose k)
  have hmem : g ∈ fSet n := ⟨k, hk, hkn, rfl⟩
  have hgd : g ∣ p * q * (n / (p * q)) := by
    rw [Nat.mul_div_cancel' hdiv]
    exact Nat.gcd_dvd_left _ _
  have hpos := Nat.div_pos (Nat.le_of_dvd hn hdiv) (Nat.mul_pos hp.pos hq.pos)
  have hle : g ≤ n / (p * q) := Nat.le_of_dvd hpos (hco.symm.dvd_of_dvd_mul_left hgd)
  have hl : n / (p * q) < n / e := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hp.pos hq.pos)]
    exact (Nat.div_mul_cancel he).symm.trans_lt (Nat.mul_lt_mul_of_pos_left hlt
      (Nat.div_pos (Nat.le_of_dvd hn he) (Nat.pos_of_dvd_of_pos he hn)))
  exact (show f n ≤ g from Nat.sInf_le hmem).trans_lt
    (hle.trans_lt hl)

private def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]
private def large : List ℕ := [41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]

private def below (u : ℕ) := small.filter fun v => decide (v < u)

private def rows (e : ℕ) : List ℕ :=
  let ds := below (if e ≤ 37 then e else 24)
  (ds.flatMap fun d => (below d).flatMap fun c =>
    (below c).flatMap fun b => (below b).map fun a => a * b * c * d * e).filter
      (fun n => decide ((e ≤ 37 ∨ n ≤ 21630) ∧ n ≠ 48174 ∧ n ≠ 21630))

private def verify (e : ℕ) : List ℕ → List (ℕ × ℕ × ℕ) → Bool
  | [], [] => true
  | n :: ns, (k, p, q) :: cs => rejects n e k p q && verify e ns cs
  | _, _ => false

private theorem covered (he : e ∣ n) {ns : List ℕ} {cs : List (ℕ × ℕ × ℕ)}
    (hcheck : verify e ns cs = true) (hn : n ∈ ns) : f n < n / e := by
  induction ns generalizing cs with
  | nil => simp at hn
  | cons i is ih =>
    cases cs with
    | nil => simp [verify] at hcheck
    | cons t ts =>
      rcases t with ⟨k,p,q⟩
      rw [verify, Bool.and_eq_true] at hcheck
      rcases List.mem_cons.mp hn with rfl | h
      · exact reject_sound he hcheck.1
      · exact ih hcheck.2 h

private theorem primes103 (hp : p.Prime) (h : p ≤ 103) : p ∈ small ++ large := by
  have hcheck : ∀ t ∈ List.range 104, t.Prime → t ∈ small ++ large := by decide +kernel
  exact hcheck p (List.mem_range.mpr (by omega)) hp

private theorem primes37 (hp : p.Prime) (h : p ≤ 37) : p ∈ small := by
  have hcheck : ∀ t ∈ List.range 38, t.Prime → t ∈ small := by decide +kernel
  exact hcheck p (List.mem_range.mpr (by omega)) hp

private theorem last_factor (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (he : e.Prime) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    P (a*b*c*d*e) = e := by
  have hab0 := Nat.mul_ne_zero ha.ne_zero hb.ne_zero
  have hc0 := Nat.mul_ne_zero hab0 hc.ne_zero
  have hd0 := Nat.mul_ne_zero hc0 hd.ne_zero
  unfold P
  rw [Nat.primeFactors_mul hd0 he.ne_zero, Nat.primeFactors_mul hc0 hd.ne_zero,
    Nat.primeFactors_mul hab0 hc.ne_zero, Nat.primeFactors_mul ha.ne_zero hb.ne_zero,
    ha.primeFactors, hb.primeFactors, hc.primeFactors, hd.primeFactors, he.primeFactors]
  simp only [Finset.sup_union, Finset.sup_singleton, id_eq]
  change max (max (max (max a b) c) d) e = e
  omega

private theorem bounds (ha : a.Prime) (hc : c.Prime)
    (hd : d.Prime) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (lower : 37 < e) (upper : a*b*c*d*e ≤ 21630) : d < 24 ∧ e ≤ 103 := by
  have ha2 := ha.two_le
  have hb3 : 3 ≤ b := by omega
  have hc5 : 5 ≤ c := by
    by_contra! h
    exact (by decide : ¬ Nat.Prime 4) ((show c = 4 by omega) ▸ hc)
  have hd7 : 7 ≤ d := by
    by_contra! h
    exact (by decide : ¬ Nat.Prime 6) ((show d = 6 by omega) ▸ hd)
  have h30 : 30 ≤ a*b*c := Nat.mul_le_mul (Nat.mul_le_mul ha2 hb3) hc5
  have h210 : 210 ≤ a*b*c*d := Nat.mul_le_mul h30 hd7
  have h1 := (Nat.mul_le_mul_right e h210).trans upper
  have h2 := (Nat.mul_le_mul (Nat.mul_le_mul_right d h30) lower).trans upper
  omega

private theorem in_rows (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hr : e ≤ 37 ∨ a*b*c*d*e ≤ 21630)
    (h1 : a*b*c*d*e ≠ 48174) (h2 : a*b*c*d*e ≠ 21630) :
    e ≤ 103 ∧ a*b*c*d*e ∈ rows e := by
  have h : d < (if e ≤ 37 then e else 24) ∧ e ≤ 103 := by
    split
    · exact ⟨hde, by omega⟩
    · exact bounds ha hc hd hab hbc hcd (by omega) (by omega)
  have hd37 : d ≤ 37 := by split at h <;> omega
  have lt (x y : ℕ) (hp : x.Prime) (hx : x ≤ 37) (hy : x < y) : x ∈ below y :=
    List.mem_filter.mpr ⟨primes37 hp hx, decide_eq_true hy⟩
  refine ⟨h.2, List.mem_filter.mpr ⟨?_, decide_eq_true ⟨hr, h1, h2⟩⟩⟩
  exact List.mem_flatMap.mpr ⟨d, lt d _ hd hd37 h.1, List.mem_flatMap.mpr
    ⟨c, lt c d hc (by omega) hcd, List.mem_flatMap.mpr
    ⟨b, lt b c hb (by omega) hbc, List.mem_map.mpr ⟨a, lt a b ha (by omega) hab, rfl⟩⟩⟩⟩

/- Certificates are in increasing order of (e,d,c,b,a). Each entry is (index,p,q). -/
private def data : ℕ → List (ℕ × ℕ × ℕ)
  | 11 => [
      (30,3,5)]
  | 13 => [
      (168,2,7), (15,3,5), (70,2,7), (264,2,11), (1890,3,5)]
  | 17 => [
      (34,2,17), (264,2,11), (44,2,11), (34,2,17), (84,3,7),
      (2210,2,13), (21,3,7), (78,2,13), (567,3,7), (66,2,11),
      (22,2,11), (741,3,13), (242,2,11), (21,3,7), (700,5,7)]
  | 19 => [
      (21,3,7), (22,2,11), (66,2,11), (2310,2,11), (21,3,7),
      (130,2,13), (2052,2,19), (520,2,13), (735,3,7), (44,2,11),
      (546,2,13), (165,3,11), (22,2,11), (33,3,11), (35,5,7),
      (136,2,17), (34,2,17), (105,5,7), (867,3,17), (68,2,17),
      (66,2,11), (33,3,11), (16456,2,11), (15561,3,19), (105,5,7),
      (520,2,13), (65,5,13), (39,3,13), (130,2,13), (21,3,7),
      (65,5,13), (154,2,11), (19686,3,17), (55,5,11), (847,7,11)]
  | 23 => [
      (598,2,23), (1058,2,23), (165,3,11), (46,2,23), (33,3,11),
      (2379,3,13), (3081,3,13), (130,2,13), (39,3,13), (260,2,13),
      (26,2,13), (2673,3,11), (26,2,13), (297,3,11), (105,5,7),
      (1104,2,23), (34,2,17), (34,2,17), (867,3,17), (68,2,17),
      (8194,2,17), (363,3,11), (34,2,17), (165,3,11), (3535,5,7),
      (546,2,13), (130,2,13), (2535,3,13), (338,2,13), (39,3,13),
      (2625,5,7), (208,2,13), (33,3,11), (55,5,11), (134470,7,17),
      (38,2,19), (304,2,19), (38,2,19), (741,3,19), (138,2,23),
      (6916,2,19), (165,3,11), (1216,2,19), (264,3,11), (70,5,7),
      (260,2,13), (1352,2,13), (1053,3,13), (4654,2,13), (39,3,13),
      (35,5,7), (52,2,13), (759,3,11), (275,5,11), (50820,7,11),
      (532,2,19), (8208,2,19), (357,3,17), (68,2,17), (7293,3,17),
      (85000,5,17), (34,2,17), (132,3,11), (55,5,11), (154,7,11),
      (130,2,13), (39,3,13), (3250,5,13), (182,7,13), (2717,11,13)]
  | 29 => [
      (1856,2,29), (290,2,29), (1044,2,29), (58,2,29), (33,3,11),
      (39,3,13), (464,2,29), (1044,2,29), (35,5,7), (290,2,29),
      (58,2,29), (132,3,11), (77,7,11), (1782,3,11), (1375,5,11),
      (4292,2,29), (34,2,17), (68,2,17), (19686,3,17), (1802,2,17),
      (68,2,17), (20097,3,11), (2176,2,17), (132,3,11), (16905,5,7),
      (1044,2,29), (14858,2,17), (39,3,13), (34,2,17), (39,3,13),
      (35,5,7), (68,2,17), (19767,3,11), (385,5,11), (154,7,11),
      (2679,3,19), (38,2,19), (1026,2,19), (741,3,19), (2052,2,19),
      (1026,2,19), (33,3,11), (2166,2,19), (165,3,11), (5250,5,7),
      (1824,2,19), (76,2,19), (39,3,13), (152,2,19), (29406,3,13),
      (700,5,7), (912,2,19), (165,3,11), (55,5,11), (8239,7,11),
      (136,2,17), (34,2,17), (51,3,17), (357,7,17), (513,3,19),
      (35,5,7), (9248,2,17), (7293,3,17), (55,5,11), (77,7,11),
      (68,2,17), (15912,13,17), (33150,5,13), (4823,7,13), (3146,11,13),
      (552,2,23), (46,2,23), (1058,2,23), (2208,3,23), (598,2,23),
      (138,2,23), (165,3,11), (46,2,23), (3168,3,11), (35,5,7),
      (552,2,23), (644,2,23), (273,3,13), (16928,2,23), (546,7,13),
      (105,5,7), (2346,2,23), (33,3,11), (4400,5,11), (77,7,11),
      (322,2,23), (34,2,17), (867,3,17), (11288,2,17), (357,3,17),
      (350,5,7), (34,2,17), (165,3,11), (4125,5,11), (154,7,11),
      (9860,2,17), (39,3,13), (2535,5,13), (2457,7,13), (187,11,17),
      (57,3,19), (34314,2,19), (57,3,19), (4104,2,19), (741,3,19),
      (2800,5,7), (16644,2,19), (2673,3,11), (18755,5,11), (77,7,11),
      (266,2,19), (39,3,13), (195,5,13), (364,7,13), (1573,11,13),
      (34,2,17), (102,3,17), (680,5,17), (84133,7,17), (1496,11,17),
      (741,13,19)]
  | 31 => [
      (651,3,31), (310,2,31), (434,2,31), (62,2,31), (15312,3,11),
      (741,3,13), (858,3,13), (35,5,7), (805,5,7), (992,2,31),
      (275,5,11), (66,3,11), (558,2,31), (264,3,11), (3150,5,7),
      (155,5,31), (34,2,17), (17500,5,7), (408,3,17), (68,2,17),
      (34,2,17), (33,3,11), (7174,2,17), (363,3,11), (770,5,7),
      (39,3,13), (2312,2,17), (351,3,13), (34,2,17), (5355,3,17),
      (1400,5,7), (2176,2,17), (19767,3,11), (780,5,13), (77,7,11),
      (1026,2,19), (8322,2,19), (350,5,7), (114,3,19), (152,2,19),
      (14592,2,19), (22638,3,11), (154,7,11), (33,3,11), (385,5,7),
      (38,2,19), (3380,5,13), (39,3,13), (38,2,19), (39780,3,13),
      (105,5,7), (3146,11,13), (33,3,11), (385,5,11), (154,7,11),
      (34,2,17), (34,2,17), (1479,3,17), (8322,2,19), (51,3,17),
      (3430,5,7), (34,2,17), (165,3,11), (3190,5,11), (77,7,11),
      (34,2,17), (3159,3,13), (195,5,13), (364,7,13), (429,11,13),
      (138,2,23), (138,2,23), (598,2,23), (13386,3,23), (322,2,23),
      (92,2,23), (33,3,11), (138,2,23), (79005,3,23), (17500,5,7),
      (46,2,23), (65,5,13), (39,3,13), (644,2,23), (2457,7,13),
      (35,5,7), (138,2,23), (99,3,11), (6655,5,11), (154,7,11),
      (306,3,17), (34,2,17), (276,3,23), (578,2,17), (765,3,17),
      (35,5,7), (34,2,17), (495,3,11), (275,5,11), (8239,7,11),
      (19720,2,17), (99229,13,17), (65,5,13), (17654,7,13), (2717,11,13),
      (8322,2,19), (38,2,19), (57,3,19), (1178,2,19), (2277,3,23),
      (3500,5,7), (35872,2,19), (165,3,11), (55,5,11), (693,7,11),
      (76,2,19), (39,3,13), (1755,5,13), (3458,7,19), (1573,11,13),
      (34,2,17), (765,3,17), (85,5,17), (595,7,17), (374,11,17),
      (884,13,17), (6789,3,31), (58,2,29), (464,2,29), (15312,3,29),
      (1218,2,29), (18755,5,11), (99,3,11), (1102,2,29), (1353,3,11),
      (350,5,7), (232,2,29), (18560,2,29), (261,3,29), (290,2,29),
      (39,3,13), (35,5,7), (3074,2,29), (759,3,11), (275,5,11),
      (18634,7,11), (34,2,17), (34,2,17), (1785,3,17), (578,2,17),
      (102,3,17), (3150,5,7), (34,2,17), (1221,3,11), (55,5,11),
      (154,7,11), (34,2,17), (39,3,13), (94640,5,13), (46137,7,13),
      (286,11,13), (4180,2,19), (2584,2,19), (78735,3,29), (1558,2,19),
      (399,7,19), (35,5,7), (38,2,19), (1485,3,11), (1900,5,19),
      (77,7,11), (17024,2,19), (7059,3,13), (260,5,13), (182,7,13),
      (2717,11,13), (34816,2,17), (4998,3,17), (6885,5,17), (357,7,17),
      (374,11,17), (221,13,17), (138,2,23), (690,2,23), (14904,3,23),
      (644,2,23), (138,3,23), (945,5,7), (46,2,23), (132,3,11),
      (55,5,11), (50589,7,11), (1196,13,23), (39,3,13), (598,13,23),
      (546,7,13), (143,11,13), (34,2,17), (255,3,17), (1275,5,17),
      (2618,7,17), (162426,11,23), (5083,13,17), (38,2,19), (513,3,19),
      (380,5,19), (399,7,19), (209,11,19), (2223,13,19), (1615,17,19)]
  | 37 => [
      (74,2,37), (1184,2,37), (518,2,37), (74,2,37), (111,3,37),
      (74,2,37), (74,2,37), (518,2,37), (39,3,13), (39,3,13),
      (518,2,37), (39,3,13), (74,2,37), (4407,3,13), (55,5,11),
      (148,2,37), (1554,2,37), (74,2,37), (408,3,17), (357,3,17),
      (518,2,37), (19686,3,17), (2146,2,37), (765,3,17), (165,5,11),
      (518,2,37), (74,2,37), (102,3,17), (296,2,37), (351,3,13),
      (65,5,13), (148,2,37), (6591,3,13), (55,5,11), (364,7,13),
      (513,3,19), (532,2,19), (380,5,19), (171,3,19), (38,2,19),
      (1554,2,37), (32889,3,19), (38,2,19), (57,3,19), (4400,5,11),
      (1026,2,19), (38,2,19), (4407,3,13), (456,2,19), (6591,3,13),
      (65,5,13), (69730,2,19), (507,3,13), (16250,5,13), (154,7,11),
      (1479,3,17), (722,2,19), (1224,3,17), (35074,2,19), (7296,3,19),
      (760,5,19), (187,11,17), (102,3,17), (275,5,11), (9702,7,11),
      (1216,2,19), (19686,3,17), (65,5,13), (28574,7,13), (572,11,13),
      (138,2,23), (138,2,23), (2208,2,23), (414,3,23), (2116,2,23),
      (138,2,23), (2277,3,23), (46,2,23), (138,3,23), (1375,5,11),
      (74,2,37), (598,13,23), (273,3,13), (17664,2,23), (8991,3,37),
      (6955,5,13), (666,2,37), (177957,3,13), (55,5,11), (182,7,13),
      (51,3,17), (1288,2,23), (19686,3,17), (552,2,23), (7293,3,17),
      (3220,5,23), (322,2,23), (51,3,17), (55,5,11), (154,7,11),
      (2116,2,23), (39,3,13), (79105,5,13), (2457,7,13), (33319,11,13),
      (38,2,19), (152,2,19), (741,3,19), (46,2,23), (57,3,19),
      (159410,5,19), (8322,2,19), (1083,3,19), (165,5,11), (154,7,11),
      (131594,2,19), (59052,3,19), (130,5,13), (546,7,13), (2717,11,13),
      (114,2,19), (6681,3,17), (85,5,17), (119,7,17), (374,11,17),
      (30940,13,17), (58,2,29), (1218,3,29), (8288,2,37), (261,3,29),
      (87,3,29), (16650,2,37), (87,3,29), (58,2,29), (154,7,11),
      (16225,5,11), (174,2,29), (8288,2,37), (3654,3,29), (148,2,37),
      (351,3,13), (65,5,13), (58,2,29), (39,3,13), (55,5,11),
      (77,7,11), (518,2,37), (51330,2,29), (51,3,17), (1160,2,29),
      (19686,3,17), (6375,5,17), (1682,2,29), (255,3,17), (18755,5,11),
      (154,7,11), (1160,2,29), (351,3,13), (6890,5,13), (2548,7,13),
      (286,11,13), (1026,2,19), (76,2,19), (1083,3,19), (2242,2,19),
      (114,3,19), (7030,5,19), (137218,2,19), (57,3,19), (4400,5,11),
      (154,7,11), (4234,2,29), (39,3,13), (137655,5,19), (273,7,13),
      (429,11,13), (38,2,19), (102,3,17), (6375,5,17), (357,7,17),
      (374,11,17), (1488656,13,17), (552,2,23), (1150,5,23), (2277,3,23),
      (1058,2,23), (345,3,23), (1265,5,23), (138,2,23), (759,3,23),
      (55,5,11), (693,7,11), (598,2,23), (2223,3,13), (130,5,13),
      (364,7,13), (73216,11,13), (46,2,23), (5202,3,17), (85,5,17),
      (357,7,17), (374,11,17), (25194,13,17), (266,2,19), (57,3,19),
      (437,19,23), (2527,7,19), (1463,11,19), (1235,13,19), (14858,17,19),
      (74,2,37), (4514,2,37), (93,3,31), (310,2,31), (1178,2,31),
      (93,3,31), (62,2,31), (2511,3,31), (55,5,11), (74,2,37),
      (518,2,37), (507,3,13), (370,2,37), (39,3,13), (37510,5,31),
      (74,2,37), (39,3,13), (55,5,11), (77,7,11), (6834,3,17),
      (4526,2,31), (867,3,17), (74,2,37), (255,3,17), (85,5,17),
      (2976,2,31), (19686,3,17), (385,5,11), (644259,7,11), (74,2,37),
      (2301,3,13), (260,5,13), (117663,7,13), (15730,11,13), (5766,2,31),
      (4104,2,19), (57,3,19), (1102,2,19), (570,3,19), (137750,5,19),
      (147668,2,19), (741,3,19), (55,5,11), (4851,7,11), (8474,2,19),
      (351,3,13), (130,5,13), (182,7,13), (374374,11,13), (68704,2,19),
      (204,3,17), (172125,5,17), (119,7,17), (374,11,17), (11050,13,17),
      (74,2,37), (6900,5,23), (1488,3,31), (8742,2,31), (2760,3,23),
      (31280,5,23), (32798,2,31), (138,3,23), (162525,5,11), (77,7,11),
      (322,2,23), (39,3,13), (260,5,13), (371826,7,13), (61479,11,23),
      (138,2,23), (102,3,17), (6375,5,17), (2499,7,17), (339592,11,17),
      (884,13,17), (38,2,19), (513,3,19), (380,5,19), (399,7,19),
      (1463,11,19), (299,13,23), (391,17,23), (666,2,37), (518,2,37),
      (26274,3,29), (203,7,29), (87,3,29), (4205,5,29), (206978,2,37),
      (1953,3,31), (55,5,11), (17556,7,11), (74240,2,29), (351,3,13),
      (65,5,13), (546,7,13), (4433,11,13), (58,2,29), (19686,3,17),
      (6375,5,17), (357,7,17), (14773,11,17), (884,13,17), (114,2,19),
      (741,3,19), (380,5,19), (399,7,19), (1463,11,19), (2223,13,19),
      (8398,17,19), (2162,2,23), (5106,3,23), (3220,5,23), (25116,7,23),
      (1771,11,23), (299,13,23), (782,17,23), (7429,19,23)]
  | 41 => [
      (1722,3,41), (82,2,41), (82,2,41), (82,2,41), (164,2,41)]
  | 43 => [
      (258,2,43), (258,2,43), (258,2,43), (520,5,13)]
  | 47 => [
      (1034,2,47), (385,5,11), (282,2,47)]
  | 53 => [
      (106,2,53), (318,3,53), (4420,5,13)]
  | 59 => [
      (4130,2,59), (1947,3,59)]
  | 61 => [
      (732,3,61), (366,3,61)]
  | 67 => [
      (134,2,67)]
  | 71 => [
      (568,2,71)]
  | 73 => [
      (2336,2,73)]
  | 79 => [
      (7110,3,79)]
  | 83 => [
      (249,3,83)]
  | 89 => [
      (2403,3,89)]
  | 97 => [
      (1552,2,97)]
  | 101 => [
      (202,2,101)]
  | _ => []

private theorem row2 : verify 2 (rows 2) (data 2) = true := by decide +kernel
private theorem row3 : verify 3 (rows 3) (data 3) = true := by decide +kernel
private theorem row5 : verify 5 (rows 5) (data 5) = true := by decide +kernel
private theorem row7 : verify 7 (rows 7) (data 7) = true := by decide +kernel
private theorem row11 : verify 11 (rows 11) (data 11) = true := by decide +kernel
private theorem row13 : verify 13 (rows 13) (data 13) = true := by decide +kernel
private theorem row17 : verify 17 (rows 17) (data 17) = true := by decide +kernel
private theorem row19 : verify 19 (rows 19) (data 19) = true := by decide +kernel
private theorem row23 : verify 23 (rows 23) (data 23) = true := by decide +kernel
private theorem row29 : verify 29 (rows 29) (data 29) = true := by decide +kernel
private theorem row31 : verify 31 (rows 31) (data 31) = true := by decide +kernel
private theorem row37 : verify 37 (rows 37) (data 37) = true := by decide +kernel
private theorem row41 : verify 41 (rows 41) (data 41) = true := by decide +kernel
private theorem row43 : verify 43 (rows 43) (data 43) = true := by decide +kernel
private theorem row47 : verify 47 (rows 47) (data 47) = true := by decide +kernel
private theorem row53 : verify 53 (rows 53) (data 53) = true := by decide +kernel
private theorem row59 : verify 59 (rows 59) (data 59) = true := by decide +kernel
private theorem row61 : verify 61 (rows 61) (data 61) = true := by decide +kernel
private theorem row67 : verify 67 (rows 67) (data 67) = true := by decide +kernel
private theorem row71 : verify 71 (rows 71) (data 71) = true := by decide +kernel
private theorem row73 : verify 73 (rows 73) (data 73) = true := by decide +kernel
private theorem row79 : verify 79 (rows 79) (data 79) = true := by decide +kernel
private theorem row83 : verify 83 (rows 83) (data 83) = true := by decide +kernel
private theorem row89 : verify 89 (rows 89) (data 89) = true := by decide +kernel
private theorem row97 : verify 97 (rows 97) (data 97) = true := by decide +kernel
private theorem row101 : verify 101 (rows 101) (data 101) = true := by decide +kernel
private theorem row103 : verify 103 (rows 103) (data 103) = true := by decide +kernel

private theorem verified (h : e ∈ small ++ large) : verify e (rows e) (data e) = true := by
  simp only [small, large, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact row2
  · exact row3
  · exact row5
  · exact row7
  · exact row11
  · exact row13
  · exact row17
  · exact row19
  · exact row23
  · exact row29
  · exact row31
  · exact row37
  · exact row41
  · exact row43
  · exact row47
  · exact row53
  · exact row59
  · exact row61
  · exact row67
  · exact row71
  · exact row73
  · exact row79
  · exact row83
  · exact row89
  · exact row97
  · exact row101
  · exact row103

private theorem block21630_2 :
    segment 21630 5 7 103 2 2048 = true := by decide +kernel
private theorem block21630_2050 :
    segment 21630 5 7 103 2050 2048 = true := by decide +kernel
private theorem block21630_4098 :
    segment 21630 5 7 103 4098 2048 = true := by decide +kernel
private theorem block21630_6146 :
    segment 21630 5 7 103 6146 2048 = true := by decide +kernel
private theorem block21630_8194 :
    segment 21630 5 7 103 8194 2048 = true := by decide +kernel
private theorem block21630_10242 :
    segment 21630 5 7 103 10242 574 = true := by decide +kernel

theorem equality_21630 : f 21630 = 21630 / 103 := by
  apply positive (c := 5) (d := 7) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  intro k hk hkn
  by_cases h2 : k < 2050
  · exact from_segment block21630_2 (by omega) (by omega)
  by_cases h2050 : k < 4098
  · exact from_segment block21630_2050 (by omega) (by omega)
  by_cases h4098 : k < 6146
  · exact from_segment block21630_4098 (by omega) (by omega)
  by_cases h6146 : k < 8194
  · exact from_segment block21630_6146 (by omega) (by omega)
  by_cases h8194 : k < 10242
  · exact from_segment block21630_8194 (by omega) (by omega)
  exact from_segment block21630_10242 (by omega) (by omega)

private theorem block48174_2 :
    segment 48174 7 31 37 2 2048 = true := by decide +kernel
private theorem block48174_2050 :
    segment 48174 7 31 37 2050 2048 = true := by decide +kernel
private theorem block48174_4098 :
    segment 48174 7 31 37 4098 2048 = true := by decide +kernel
private theorem block48174_6146 :
    segment 48174 7 31 37 6146 2048 = true := by decide +kernel
private theorem block48174_8194 :
    segment 48174 7 31 37 8194 2048 = true := by decide +kernel
private theorem block48174_10242 :
    segment 48174 7 31 37 10242 2048 = true := by decide +kernel
private theorem block48174_12290 :
    segment 48174 7 31 37 12290 2048 = true := by decide +kernel
private theorem block48174_14338 :
    segment 48174 7 31 37 14338 2048 = true := by decide +kernel
private theorem block48174_16386 :
    segment 48174 7 31 37 16386 2048 = true := by decide +kernel
private theorem block48174_18434 :
    segment 48174 7 31 37 18434 2048 = true := by decide +kernel
private theorem block48174_20482 :
    segment 48174 7 31 37 20482 2048 = true := by decide +kernel
private theorem block48174_22530 :
    segment 48174 7 31 37 22530 1558 = true := by decide +kernel

theorem equality_48174 : f 48174 = 48174 / 37 := by
  apply positive (c := 7) (d := 31) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)
  intro k hk hkn
  by_cases h2 : k < 2050
  · exact from_segment block48174_2 (by omega) (by omega)
  by_cases h2050 : k < 4098
  · exact from_segment block48174_2050 (by omega) (by omega)
  by_cases h4098 : k < 6146
  · exact from_segment block48174_4098 (by omega) (by omega)
  by_cases h6146 : k < 8194
  · exact from_segment block48174_6146 (by omega) (by omega)
  by_cases h8194 : k < 10242
  · exact from_segment block48174_8194 (by omega) (by omega)
  by_cases h10242 : k < 12290
  · exact from_segment block48174_10242 (by omega) (by omega)
  by_cases h12290 : k < 14338
  · exact from_segment block48174_12290 (by omega) (by omega)
  by_cases h14338 : k < 16386
  · exact from_segment block48174_14338 (by omega) (by omega)
  by_cases h16386 : k < 18434
  · exact from_segment block48174_16386 (by omega) (by omega)
  by_cases h18434 : k < 20482
  · exact from_segment block48174_18434 (by omega) (by omega)
  by_cases h20482 : k < 22530
  · exact from_segment block48174_20482 (by omega) (by omega)
  exact from_segment block48174_22530 (by omega) (by omega)

/-- Products of five distinct primes in increasing order. -/
def fivePrimes (n : ℕ) : Prop :=
  ∃ a b c d e : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ e.Prime ∧
    a < b ∧ b < c ∧ c < d ∧ d < e ∧ n = a*b*c*d*e

private theorem first_product : fivePrimes 21630 ∧ P 21630 = 103 := by
  refine ⟨⟨2, 3, 5, 7, 103, by decide⟩, ?_⟩
  exact last_factor (a := 2) (b := 3) (c := 5) (d := 7) (e := 103)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem first_cap : fivePrimes 48174 ∧ P 48174 = 37 := by
  refine ⟨⟨2, 3, 7, 31, 37, by decide⟩, ?_⟩
  exact last_factor (a := 2) (b := 3) (c := 7) (d := 31) (e := 37)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Complete equality classification up to either of the two sharp thresholds. -/
theorem classification (hn : fivePrimes n) (h : P n ≤ 37 ∨ n ≤ 21630) :
    f n = n / P n ↔ n = 48174 ∨ n = 21630 := by
  constructor
  · intro hf
    obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,h1,h2,h3,h4,rfl⟩ := hn
    rw [last_factor ha hb hc hd he h1 h2 h3 h4] at h hf
    by_contra! hne
    obtain ⟨hle, hmem⟩ := in_rows ha hb hc hd h1 h2 h3 h4 h hne.1 hne.2
    exact (covered (dvd_mul_left _ _) (verified (primes103 he hle)) hmem).ne hf
  · rintro (rfl | rfl)
    · rw [first_cap.2, equality_48174]
    · rw [first_product.2, equality_21630]

/-- The smallest product attaining equality. -/
theorem least_product :
    IsLeast {n | fivePrimes n ∧ f n = n / P n} 21630 := by
  refine ⟨⟨first_product.1, by rw [first_product.2, equality_21630]⟩, ?_⟩
  rintro n ⟨hn, hf⟩
  by_contra! h
  have := (classification hn (Or.inr h.le)).mp hf
  omega

/-- The smallest possible largest prime factor is attained just once. -/
theorem least_cap :
    IsLeast {p | ∃ n, fivePrimes n ∧ f n = n / P n ∧ P n = p} 37 ∧
      ∀ n, fivePrimes n → P n ≤ 37 → (f n = n / P n ↔ n = 48174) := by
  have unique : ∀ n, fivePrimes n → P n ≤ 37 → (f n = n / P n ↔ n = 48174) := by
    intro n hn h
    rw [classification hn (Or.inl h)]
    have hne : n ≠ 21630 := by
      rintro rfl
      rw [first_product.2] at h
      omega
    exact or_iff_left hne
  refine ⟨⟨⟨48174, first_cap.1, by rw [first_cap.2, equality_48174], first_cap.2⟩, ?_⟩, unique⟩
  rintro p ⟨n, hn, hf, rfl⟩
  by_contra! h
  rw [(unique n hn h.le).mp hf, first_cap.2] at h
  omega

end Five
end Erdos700

#print axioms Erdos700.Five.equality_21630
#print axioms Erdos700.Five.equality_48174
#print axioms Erdos700.Five.classification
#print axioms Erdos700.Five.least_product
#print axioms Erdos700.Five.least_cap
