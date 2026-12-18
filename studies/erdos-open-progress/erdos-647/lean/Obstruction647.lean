import Init

/-!
A necessary condition for the divisor-function barrier of Erdős problem 647.
This module uses only Lean's Init library. All variables for divisibility,
multiplicities, exponents and offsets are natural numbers.
-/

namespace Erdos647

def divisors (m : Nat) : List Nat :=
  (List.range (m + 1)).filter (fun a => decide (0 < a ∧ a ∣ m))

def tau (m : Nat) : Nat := (divisors m).length

def Barrier (n : Nat) : Prop := ∀ m, 0 < m → m < n → m + tau m ≤ n + 2

def Prime (q : Nat) : Prop := 1 < q ∧ ∀ d e, q = d * e → d = 1 ∨ e = 1

private theorem mem {a m : Nat} (hm : 0 < m) :
    a ∈ divisors m ↔ 0 < a ∧ a ∣ m := by
  simp only [divisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm h.2), h⟩⟩

private theorem nd (m : Nat) : (divisors m).Nodup :=
  List.Pairwise.filter _ List.nodup_range

private theorem longer {l r : List Nat} (h : l.Nodup) (hs : l ⊆ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    have hr := hs (List.mem_cons_self : a ∈ a :: l)
    have aux : l ⊆ r.erase a := by
      intro b hb
      have ne : b ≠ a := fun heq => ha (heq ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (hs (List.mem_cons_of_mem _ hb))
    have hlen := ih hl aux
    rw [List.length_erase_of_mem hr] at hlen
    have := List.length_pos_of_mem hr
    rw [List.length_cons]
    omega

private def layer (k q : Nat) : List Nat := (divisors k).map (· * q)

private theorem layer_nd {k q : Nat} (hq : 0 < q) : (layer k q).Nodup :=
  List.Pairwise.map _ (fun _ _ h he => h (Nat.mul_right_cancel hq he)) (nd k)

private theorem layer_sub {k d q : Nat} (hk : 0 < k) (hq : 0 < q) (hd : 0 < d)
    (hdq : d ∣ q) : layer k d ⊆ divisors (k * q) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hb0,hbk⟩ := (mem hk).mp hb
  exact (mem (Nat.mul_pos hk hq)).mpr ⟨Nat.mul_pos hb0 hd, Nat.mul_dvd_mul hbk hdq⟩

private theorem included {k q : Nat} (hk : 0 < k) (hq : 0 < q) :
    divisors k ⊆ divisors (k * q) := by
  intro a ha
  obtain ⟨ha0,hak⟩ := (mem hk).mp ha
  exact (mem (Nat.mul_pos hk hq)).mpr ⟨ha0, Nat.dvd_trans hak (Nat.dvd_mul_right k q)⟩

theorem double_bound {k q : Nat} (hk : 0 < k) (big : k < q) :
    2 * tau k ≤ tau (k * q) := by
  have hq : 0 < q := by omega
  have h : (divisors k ++ layer k q).Nodup := by
    refine List.nodup_append.mpr ⟨nd k, layer_nd hq, ?_⟩
    intro a ha b hb he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have h1 := Nat.le_of_dvd hk ((mem hk).mp ha).2
    have h2 := Nat.le_of_dvd (Nat.mul_pos ((mem hk).mp hc).1 hq) (Nat.dvd_mul_left q c)
    omega
  have h' : divisors k ++ layer k q ⊆ divisors (k * q) := by
    intro a ha
    exact (List.mem_append.mp ha).elim (fun h => included hk hq h)
      (fun h => layer_sub hk hq hq (Nat.dvd_refl q) h)
  have v := longer h h'
  simp only [List.length_append, layer, List.length_map] at v
  unfold tau
  omega

theorem obstacle {n k d : Nat} (h : Barrier n) (hk : 0 < k) (hd : 0 < d)
    (hit : d ∣ (n - k)) (big : d * d + k < n) (over : k + 2 < 2 * tau d) : False := by
  obtain ⟨q, hq⟩ := hit
  have b : d < q := by
    apply Classical.byContradiction
    intro hle
    have := Nat.mul_le_mul_left d (Nat.le_of_not_gt hle)
    omega
  have := double_bound hd b
  have h' := h (d * q) (by omega) (by omega)
  omega


private theorem step2 {n : Nat} (h : Barrier n) (hn : 24 < n) (hw : 1 ∣ n) : 2 ∣ n := by
  have alternatives : 2 ∣ n ∨ n % 2 = 1 := by omega
  rcases alternatives with yes | no
  · exact yes
  · exact False.elim (obstacle (d:=2) (k:=1) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))

private theorem step4 {n : Nat} (h : Barrier n) (hn : 24 < n) (hw : 2 ∣ n) : 4 ∣ n := by
  have alternatives : 4 ∣ n ∨ n % 4 = 2 := by omega
  rcases alternatives with yes | no
  · exact yes
  · exact False.elim (obstacle (d:=4) (k:=2) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))

private theorem step12 {n : Nat} (h : Barrier n) (hn : 24 < n) (hw : 4 ∣ n) : 12 ∣ n := by
  by_cases small : n ≤ 38
  · have smallCases : n = 28 ∨ n = 32 ∨ 12 ∣ n := by omega
    rcases smallCases with rfl | rfl | yes
    · exact False.elim (obstacle (d:=3) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim ((show ¬ (30 + tau 30 ≤ 32 + 2) by decide +kernel) (h 30 (by decide) (by decide)))
    · exact yes
  have alternatives : 12 ∣ n ∨ n % 12 = 4 ∨ n % 12 = 8 := by omega
  rcases alternatives with yes | no | no
  · exact yes
  · exact False.elim (obstacle (d:=3) (k:=1) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=6) (k:=2) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))

private theorem step24 {n : Nat} (h : Barrier n) (hn : 24 < n) (hw : 12 ∣ n) : 24 ∣ n := by
  by_cases small : n ≤ 68
  · have smallCases : n = 36 ∨ n = 60 ∨ 24 ∣ n := by omega
    rcases smallCases with rfl | rfl | yes
    · exact False.elim (obstacle (d:=5) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim ((show ¬ (56 + tau 56 ≤ 60 + 2) by decide +kernel) (h 56 (by decide) (by decide)))
    · exact yes
  have alternatives : 24 ∣ n ∨ n % 24 = 12 := by omega
  rcases alternatives with yes | no
  · exact yes
  · exact False.elim (obstacle (d:=8) (k:=4) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))

private theorem step72 {n : Nat} (h : Barrier n) (hn : 24 < n) (hw : 24 ∣ n) : 72 ∣ n := by
  by_cases small : n ≤ 330
  · have smallCases : n = 48 ∨ n = 96 ∨ n = 120 ∨ n = 168 ∨ n = 192 ∨ n = 240 ∨ n = 264 ∨ n = 312 ∨ 72 ∣ n := by omega
    rcases smallCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | yes
    · exact False.elim ((show ¬ (45 + tau 45 ≤ 48 + 2) by decide +kernel) (h 45 (by decide) (by decide)))
    · exact False.elim (obstacle (d:=5) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=7) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim ((show ¬ (165 + tau 165 ≤ 168 + 2) by decide +kernel) (h 165 (by decide) (by decide)))
    · exact False.elim (obstacle (d:=9) (k:=3) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=14) (k:=2) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=9) (k:=3) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=10) (k:=2) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact yes
  have alternatives : 72 ∣ n ∨ n % 72 = 24 ∨ n % 72 = 48 := by omega
  rcases alternatives with yes | no | no
  · exact yes
  · exact False.elim (obstacle (d:=18) (k:=6) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=9) (k:=3) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))

private theorem step360 {n : Nat} (h : Barrier n) (hn : 24 < n) (hw : 72 ∣ n) : 360 ∣ n := by
  by_cases small : n ≤ 404
  · have smallCases : n = 72 ∨ n = 144 ∨ n = 216 ∨ n = 288 ∨ 360 ∣ n := by omega
    rcases smallCases with rfl | rfl | rfl | rfl | yes
    · exact False.elim ((show ¬ (70 + tau 70 ≤ 72 + 2) by decide +kernel) (h 70 (by decide) (by decide)))
    · exact False.elim (obstacle (d:=10) (k:=4) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=5) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=7) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact yes
  have alternatives : 360 ∣ n ∨ n % 360 = 72 ∨ n % 360 = 144 ∨ n % 360 = 216 ∨ n % 360 = 288 := by omega
  rcases alternatives with yes | no | no | no | no
  · exact yes
  · exact False.elim (obstacle (d:=10) (k:=2) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=20) (k:=4) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=5) (k:=1) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=15) (k:=3) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))

private theorem step2520 {n : Nat} (h : Barrier n) (hn : 24 < n) (hw : 360 ∣ n) : 2520 ∣ n := by
  by_cases small : n ≤ 1770
  · have smallCases : n = 360 ∨ n = 720 ∨ n = 1080 ∨ n = 1440 ∨ 2520 ∣ n := by omega
    rcases smallCases with rfl | rfl | rfl | rfl | yes
    · exact False.elim ((show ¬ (357 + tau 357 ≤ 360 + 2) by decide +kernel) (h 357 (by decide) (by decide)))
    · exact False.elim ((show ¬ (715 + tau 715 ≤ 720 + 2) by decide +kernel) (h 715 (by decide) (by decide)))
    · exact False.elim (obstacle (d:=13) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=35) (k:=5) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact yes
  have alternatives : 2520 ∣ n ∨ n % 2520 = 360 ∨ n % 2520 = 720 ∨ n % 2520 = 1080 ∨ n % 2520 = 1440 ∨ n % 2520 = 1800 ∨ n % 2520 = 2160 := by omega
  rcases alternatives with yes | no | no | no | no | no | no
  · exact yes
  · exact False.elim (obstacle (d:=21) (k:=3) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=42) (k:=6) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=14) (k:=2) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=35) (k:=5) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=7) (k:=1) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=28) (k:=4) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))

private theorem step27720 {n : Nat} (h : Barrier n) (hn : 24 < n) (hw : 2520 ∣ n) : 27720 ∣ n := by
  by_cases small : n ≤ 39222
  · have smallCases : n = 2520 ∨ n = 5040 ∨ n = 7560 ∨ n = 10080 ∨ n = 12600 ∨ n = 15120 ∨ n = 17640 ∨ n = 20160 ∨ n = 22680 ∨ n = 25200 ∨ n = 30240 ∨ n = 32760 ∨ n = 35280 ∨ n = 37800 ∨ 27720 ∣ n := by omega
    rcases smallCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | yes
    · exact False.elim (obstacle (d:=11) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=22) (k:=2) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=32) (k:=8) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=22) (k:=4) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=39) (k:=3) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=13) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=31) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=19) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=34) (k:=2) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=78) (k:=6) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=11) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=17) (k:=1) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=33) (k:=3) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=22) (k:=4) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact yes
  have alternatives : 27720 ∣ n ∨ n % 27720 = 2520 ∨ n % 27720 = 5040 ∨ n % 27720 = 7560 ∨ n % 27720 = 10080 ∨ n % 27720 = 12600 ∨ n % 27720 = 15120 ∨ n % 27720 = 17640 ∨ n % 27720 = 20160 ∨ n % 27720 = 22680 ∨ n % 27720 = 25200 := by omega
  rcases alternatives with yes | no | no | no | no | no | no | no | no | no | no
  · exact yes
  · exact False.elim (obstacle (d:=11) (k:=1) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=22) (k:=2) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=33) (k:=3) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=44) (k:=4) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=55) (k:=5) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=66) (k:=6) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=198) (k:=18) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=88) (k:=8) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=99) (k:=9) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=110) (k:=10) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))

private theorem step360360 {n : Nat} (h : Barrier n) (hn : 24 < n) (hw : 27720 ∣ n) : 360360 ∣ n := by
  by_cases small : n ≤ 97368
  · have smallCases : n = 27720 ∨ n = 55440 ∨ n = 83160 ∨ 360360 ∣ n := by omega
    rcases smallCases with rfl | rfl | rfl | yes
    · exact False.elim (obstacle (d:=26) (k:=4) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=51) (k:=3) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact False.elim (obstacle (d:=78) (k:=12) h (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    · exact yes
  have alternatives : 360360 ∣ n ∨ n % 360360 = 27720 ∨ n % 360360 = 55440 ∨ n % 360360 = 83160 ∨ n % 360360 = 110880 ∨ n % 360360 = 138600 ∨ n % 360360 = 166320 ∨ n % 360360 = 194040 ∨ n % 360360 = 221760 ∨ n % 360360 = 249480 ∨ n % 360360 = 277200 ∨ n % 360360 = 304920 ∨ n % 360360 = 332640 := by omega
  rcases alternatives with yes | no | no | no | no | no | no | no | no | no | no | no | no
  · exact yes
  · exact False.elim (obstacle (d:=52) (k:=4) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=104) (k:=8) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=156) (k:=12) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=39) (k:=3) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=260) (k:=20) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=312) (k:=24) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=26) (k:=2) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=78) (k:=6) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=130) (k:=10) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=13) (k:=1) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=65) (k:=5) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))
  · exact False.elim (obstacle (d:=117) (k:=9) h (by decide) (by decide) (by omega) (by omega) (by decide +kernel))

theorem wheel {n : Nat} (h : Barrier n) (hn : 24 < n) : 360360 ∣ n := by
  apply step360360 h hn
  apply step27720 h hn
  apply step2520 h hn
  apply step360 h hn
  apply step72 h hn
  apply step24 h hn
  apply step12 h hn
  apply step4 h hn
  exact step2 h hn (Nat.one_dvd n)

private theorem separate {k q d : Nat} (hk : 0 < k) (hd : 1 < d)
    (hdq : d ∣ q) (cop : ∀ f, f ∣ k → f ∣ q → f = 1) :
    ∀ a, a ∈ divisors k → ∀ b, b ∈ layer k d → a ≠ b := by
  intro a ha b hb he
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  have hd' : d ∣ a := he.symm ▸ Nat.dvd_mul_left d c
  have := cop d (Nat.dvd_trans hd' ((mem hk).mp ha).2) hdq
  omega

theorem triple_bound {k q d e : Nat} (hk : 0 < k) (hd : 1 < d) (he : 1 < e)
    (fac : q = d * e) (cop : ∀ f, f ∣ k → f ∣ q → f = 1) :
    3 * tau k ≤ tau (k * q) := by
  have dp : 0 < d := by omega
  have hq : 1 < q := by
    have := Nat.mul_le_mul hd he
    omega
  have qp : 0 < q := by omega
  have hdq : d ∣ q := ⟨e,fac⟩
  have h : (divisors k ++ layer k d ++ layer k q).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr
      ⟨nd k, layer_nd dp, separate hk hd hdq cop⟩, layer_nd qp, ?_⟩
    intro a ha b hb
    rcases List.mem_append.mp ha with ha | ha
    · exact separate hk hq (Nat.dvd_refl q) cop a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    intro heq
    rw [fac, Nat.mul_comm d e, ← Nat.mul_assoc] at heq
    have eq := Nat.mul_right_cancel dp heq
    have hex : e ∣ x := ⟨y, by rw [eq, Nat.mul_comm]⟩
    have heq' : e ∣ q := ⟨d, by rw [fac, Nat.mul_comm]⟩
    have := cop e (Nat.dvd_trans hex ((mem hk).mp hx).2) heq'
    omega
  have h' : divisors k ++ layer k d ++ layer k q ⊆ divisors (k * q) := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (List.mem_append.mp ha).elim (fun v => included hk qp v)
        (fun v => layer_sub hk qp dp hdq v)
    · exact layer_sub hk qp qp (Nat.dvd_refl q) ha
  have v := longer h h'
  simp only [List.length_append, layer, List.length_map] at v
  unfold tau
  omega

theorem forced_prime {n k q : Nat} (h : Barrier n) (hk : 0 < k) (hq : 1 < q)
    (fac : n = k * (q + 1)) (hkq : k ∣ (q + 1) * (q + 1))
    (strict : k + 2 < 3 * tau k) : Prime q := by
  refine ⟨hq, ?_⟩
  have hlt := Nat.mul_pos hk (show 0 < q by omega)
  rw [Nat.mul_add, Nat.mul_one] at fac
  have h' := h (k * q) hlt (by omega)
  intro d e hde
  have hd : d ≠ 0 := by intro hz; rw [hz, Nat.zero_mul] at hde; omega
  have he : e ≠ 0 := by intro hz; rw [hz, Nat.mul_zero] at hde; omega
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases he1 : e = 1
  · exact Or.inr he1
  have cop : ∀ f, f ∣ k → f ∣ q → f = 1 := by
    intro f hfk hfq
    have v := Nat.dvd_trans hfk hkq
    rw [Nat.add_mul, Nat.one_mul] at v
    have w := (Nat.dvd_add_iff_right (Nat.dvd_trans hfq
      (Nat.dvd_mul_right q (q + 1)))).mpr v
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right hfq).mpr w)
  have := triple_bound hk (show 1 < d by omega) (show 1 < e by omega) hde cop
  omega

private theorem first_prime {n : Nat} (h : Barrier n) (hn : 24 < n) : Prime (n - 1) := by
  have hw := wheel h hn
  refine ⟨by omega, ?_⟩
  intro d e fac
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases he1 : e = 1
  · exact Or.inr he1
  have hd : d ≠ 0 := by intro hz; rw [hz, Nat.zero_mul] at fac; omega
  have he : e ≠ 0 := by intro hz; rw [hz, Nat.mul_zero] at fac; omega
  have hde : d ≠ e := by
    intro eq
    subst e
    have mo : d * d % 3 = 2 := by omega
    rw [Nat.mul_mod] at mo
    have m : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases m with m | m | m <;> rw [m] at mo <;> omega
  have h1 := Nat.mul_lt_mul_of_pos_left (show 1 < e by omega) (show 0 < d by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) (show 0 < e by omega)
  rw [Nat.mul_one] at h1
  rw [Nat.one_mul] at h2
  have hnd : [1,d,e,d*e].Nodup := by
    simp
    omega
  have hs : [1,d,e,d*e] ⊆ divisors (d*e) := by
    intro a ha
    apply (mem (show 0 < d * e by omega)).mpr
    simp only [List.mem_cons,List.not_mem_nil] at ha
    rcases ha with rfl | rfl | rfl | rfl | hbad
    · exact ⟨by decide,Nat.one_dvd _⟩
    · exact ⟨by omega,Nat.dvd_mul_right _ _⟩
    · exact ⟨by omega,Nat.dvd_mul_left _ _⟩
    · exact ⟨by omega,Nat.dvd_refl _⟩
    · contradiction
  have count : 4 ≤ tau (d * e) := longer hnd hs
  have := h (d * e) (by omega) (by omega)
  omega

def Shifts : List Nat := [1,2,3,4,6,12]

private theorem six_divides {n k : Nat} (hn : 360360 ∣ n) (hk : k ∈ Shifts) :
    k ∣ n ∧ 6 ∣ n/k ∧ 0 < k := by
  simp only [Shifts, List.mem_cons, List.not_mem_nil] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | bad <;> first | contradiction | omega

theorem six_primes {n k : Nat} (h : Barrier n) (hn : 24 < n) (hk : k ∈ Shifts) :
    Prime (n / k - 1) := by
  have hw := wheel h hn
  obtain ⟨dk,d6,kp⟩ := six_divides hw hk
  have hq : 1 < n/k - 1 := by
    have hq0 : 0 < n/k := by
      have f := Nat.mul_div_cancel' dk
      by_cases hz : n/k = 0
      · rw [hz,Nat.mul_zero] at f
        omega
      · exact Nat.pos_of_ne_zero hz
    omega
  have fac : n = k * (n/k - 1 + 1) := by
    rw [Nat.sub_add_cancel (show 1 ≤ n/k by omega)]
    exact (Nat.mul_div_cancel' dk).symm
  by_cases hk1 : k = 1
  · rw [hk1, Nat.div_one]
    exact first_prime h hn
  apply forced_prime h kp hq fac
  · rw [Nat.sub_add_cancel (show 1 ≤ n/k by omega)]
    have hk36 : k ∣ 6 * 6 := by
      simp only [Shifts, List.mem_cons, List.not_mem_nil] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | bad <;> first | contradiction | omega
    exact Nat.dvd_trans hk36 (Nat.mul_dvd_mul d6 d6)
  · simp only [Shifts, List.mem_cons, List.not_mem_nil] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | bad
    · contradiction
    all_goals first | contradiction | decide +kernel

private theorem pow_diff {a b : Nat} (h : b ≤ a) (t : Nat) :
    a - b ∣ a ^ t - b ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := Nat.dvd_trans ih (Nat.dvd_mul_right (a ^ t - b ^ t) a)
    have h2 := Nat.dvd_mul_left (a - b) (b ^ t)
    have h3 := Nat.dvd_add h1 h2
    rw [Nat.sub_mul, Nat.mul_sub] at h3
    have h4 := Nat.mul_le_mul_right a (Nat.pow_le_pow_left h t)
    have h5 := Nat.mul_le_mul_left (b ^ t) h
    rw [Nat.pow_succ, Nat.pow_succ]
    rw [show a ^ t * a - b ^ t * b = a ^ t * a - b ^ t * a + (b ^ t * a - b ^ t * b) by omega]
    exact h3

private theorem pow_large {a b t : Nat} (hg : b + 2 ≤ a) (ht : 2 ≤ t) :
    a - b < a ^ t - b ^ t := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  induction s with
  | zero =>
    have h := Nat.mul_le_mul_right a hg
    have h' := Nat.mul_le_mul_left b (show b ≤ a by omega)
    rw [Nat.add_mul] at h
    rw [Nat.pow_two, Nat.pow_two]
    omega
  | succ s ih =>
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ]
    have h := Nat.mul_le_mul_right a (show b ^ (2+s) ≤ a ^ (2+s) by omega)
    have h' := Nat.mul_le_mul_left (b ^ (2+s)) (show b ≤ a by omega)
    have h'' := Nat.mul_le_mul_left (a ^ (2+s) - b ^ (2+s)) (show 1 ≤ a by omega)
    rw [Nat.mul_one, Nat.sub_mul] at h''
    omega

theorem no_scaled_difference {n k a b t : Nat} (h : Barrier n) (hn : 24 < n)
    (hk : k ∈ Shifts) (hg : b + 2 ≤ a) (ht : 2 ≤ t) :
    n ≠ k * (a ^ t - b ^ t + 1) := by
  have hp := six_primes h hn hk
  have kp := (six_divides (wheel h hn) hk).2.2
  intro he
  have he' : n / k = a ^ t - b ^ t + 1 := Nat.div_eq_of_eq_mul_left kp
    (by rw [he, Nat.mul_comm])
  rw [he', Nat.add_sub_cancel] at hp
  obtain ⟨c,hc⟩ := pow_diff (show b ≤ a by omega) t
  have := pow_large hg ht
  rcases hp.2 _ _ hc with hh | hh
  · omega
  · rw [hh, Nat.mul_one] at hc
    omega

theorem no_scaled_power {n k a t : Nat} (h : Barrier n) (hn : 24 < n)
    (hk : k ∈ Shifts) (ht : 2 ≤ t) : n ≠ k * a ^ t := by
  obtain ⟨_,d6,kp⟩ := six_divides (wheel h hn) hk
  intro he
  have he' : n / k = a ^ t := Nat.div_eq_of_eq_mul_left kp (by rw [he, Nat.mul_comm])
  have ha : 3 ≤ a := by
    rw [he'] at d6
    have hm : a ^ t % 3 = 0 := by omega
    have h01 : 1 < a ^ t := by
      have := (six_primes h hn hk).1
      omega
    have hx : a ≤ 2 → a = 0 ∨ a = 1 ∨ a = 2 := by omega
    by_cases hbig : 3 ≤ a
    · exact hbig
    rcases hx (by omega) with h0 | h1 | h2
    · rw [h0, Nat.zero_pow (show 0 < t by omega)] at h01
      omega
    · rw [h1, Nat.one_pow] at h01
      omega
    · have aux : ∀ s : Nat, 2 ^ s % 3 ≠ 0 := by
        intro s
        induction s with
        | zero => decide
        | succ s ih =>
          rw [Nat.pow_succ, Nat.mul_mod]
          have : 2 ^ s % 3 = 1 ∨ 2 ^ s % 3 = 2 := by omega
          rcases this with e | e <;> rw [e] <;> decide
      rw [h2] at hm
      exact False.elim (aux t hm)
  apply no_scaled_difference h hn hk (b:=1) ha ht
  have := (six_primes h hn hk).1
  rw [Nat.one_pow, Nat.sub_add_cancel (show 1 ≤ a ^ t by omega)]
  exact he


private theorem odd_cube (x r : Nat) : x ^ (2 * r + 1) % 3 = x % 3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, Nat.pow_add,
      Nat.mul_mod, ih, Nat.pow_mod x 2]
    have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with m | m | m <;> rw [m] <;> decide

/-- At exponents at least three the bases may even be consecutive. -/
theorem no_scaled_difference_ge_three {n k a b t : Nat} (h : Barrier n)
    (hn : 24 < n) (hk : k ∈ Shifts) (hg : b < a) (ht : 3 ≤ t) :
    n ≠ k * (a ^ t - b ^ t + 1) := by
  by_cases gap : b + 2 ≤ a
  · exact no_scaled_difference h hn hk gap (by omega)
  have adj : a = b + 1 := by omega
  obtain ⟨_,d6,kp⟩ := six_divides (wheel h hn) hk
  intro he
  have he' : n / k = a ^ t - b ^ t + 1 := Nat.div_eq_of_eq_mul_left kp
    (by rw [he, Nat.mul_comm])
  have hq := (six_primes h hn hk).1
  by_cases hb : b = 0
  · rw [adj, hb, Nat.one_pow, Nat.zero_pow (show 0 < t by omega), Nat.sub_zero] at he'
    omega
  have split : t = 2 * (t / 2) ∨ t = 2 * (t / 2) + 1 := by omega
  rcases split with even | odd
  · have bigGap : b ^ 2 + 2 ≤ a ^ 2 := by
      rw [adj, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add,
          Nat.mul_one, Nat.one_mul]
      omega
    apply no_scaled_difference h hn hk bigGap (show 2 ≤ t / 2 by omega)
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← even]
    exact he
  · have ha : a ^ t % 3 = a % 3 := by rw [odd, odd_cube]
    have hb' : b ^ t % 3 = b % 3 := by rw [odd, odd_cube]
    omega

/-- Divisors of a smaller number and their complements in a larger multiple. -/
theorem double_of_square {u v : Nat} (hu : 0 < u) (hd : u ∣ v) (hs : u * u < v) :
    2 * tau u ≤ tau v := by
  obtain ⟨q,rfl⟩ := hd
  apply double_bound hu
  apply Classical.byContradiction
  intro hn
  have := Nat.mul_le_mul_left u (Nat.le_of_not_gt hn)
  omega

private theorem cube_step {x y k : Nat} (hk : 0 < k) (hg : k < x - y) :
    k * (x - y) * (k * (x - y)) < k * (x ^ 3 - y ^ 3) := by
  rw [Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ hk
  have h1 := Nat.mul_lt_mul_of_pos_right hg (show 0 < x - y by omega)
  have h2 := Nat.mul_self_le_mul_self (show x - y ≤ x by omega)
  have h3 := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le h1 h2) (show 0 < x - y by omega)
  have h4 := Nat.mul_le_mul_left y (Nat.mul_self_le_mul_self (show y ≤ x by omega))
  rw [Nat.sub_mul x y (x * x)] at h3
  rw [Nat.pow_succ, Nat.pow_succ y, Nat.pow_two, Nat.pow_two,
      Nat.mul_comm (x * x) x, Nat.mul_comm (y * y) y]
  omega

def diff (a b r : Nat) : Nat := a ^ (3 ^ r) - b ^ (3 ^ r)

theorem tower_bound {k a b : Nat} (hk : 0 < k) (hg : k < a - b) (r : Nat) :
    k < diff a b r ∧ 2 ^ (r + 1) * tau k ≤ tau (k * diff a b r) := by
  induction r with
  | zero =>
    simp only [diff, Nat.pow_zero, Nat.pow_one, Nat.zero_add]
    exact ⟨hg, double_bound hk hg⟩
  | succ r ih =>
    obtain ⟨g,lb⟩ := ih
    have fs : diff a b (r + 1) = (a ^ (3 ^ r)) ^ 3 - (b ^ (3 ^ r)) ^ 3 := by
      unfold diff
      rw [Nat.pow_succ 3 r, Nat.pow_mul, Nat.pow_mul]
    have dv : diff a b r ∣ diff a b (r + 1) := by
      rw [fs]
      exact pow_diff (Nat.pow_le_pow_left (show b ≤ a by omega) (3 ^ r)) 3
    have big : k * diff a b r * (k * diff a b r) < k * diff a b (r + 1) := by
      rw [fs]
      exact cube_step hk g
    have dp : 0 < diff a b r := by omega
    have kp := Nat.mul_pos hk dp
    have lb' := double_of_square kp (Nat.mul_dvd_mul_left k dv) big
    have pos : 0 < diff a b (r + 1) := by
      by_cases hz : diff a b (r + 1) = 0
      · rw [hz,Nat.mul_zero] at big
        omega
      · exact Nat.pos_of_ne_zero hz
    have := Nat.le_of_dvd pos dv
    refine ⟨by omega, ?_⟩
    rw [Nat.pow_succ 2 (r+1), Nat.mul_comm (2 ^ (r + 1)) 2, Nat.mul_assoc]
    omega

/-- No fixed upper bound on the shift k is assumed here. -/
theorem no_tower {k a b r : Nat} (hk : 0 < k) (hg : k < a - b)
    (excess : k + 2 < 2 ^ (r + 1) * tau k) : ¬ Barrier (k * (diff a b r + 1)) := by
  intro h
  obtain ⟨g,lb⟩ := tower_bound hk hg r
  rw [Nat.mul_add, Nat.mul_one] at h
  have := h (k * diff a b r) (Nat.mul_pos hk (by omega)) (by omega)
  omega

end Erdos647

#print axioms Erdos647.wheel
#print axioms Erdos647.triple_bound
#print axioms Erdos647.forced_prime
#print axioms Erdos647.six_primes
#print axioms Erdos647.no_scaled_difference
#print axioms Erdos647.no_scaled_power
#print axioms Erdos647.no_scaled_difference_ge_three
#print axioms Erdos647.tower_bound
#print axioms Erdos647.no_tower
