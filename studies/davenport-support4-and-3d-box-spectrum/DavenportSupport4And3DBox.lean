import Init

namespace DavenportSupport4And3DBox

/-!
# Exact Support-4 Rectangular Davenport Constant & 3D Box Support-4/5 Ceiling

Pure-`Init` Lean 4.36.0 formalization of:
- Part 1: Bezout, GCD, and Universal 2D-Cone Pigeonhole Lemma (`int_cone_pigeonhole`).
- Part 2: 2D Rectangular 3-Support Foundation & Corner-Edge Rigidity (`two_min3_sharing_two_ne_length`).
- Part 3: Exact 2D Rectangular Support-4 Davenport Theorem (`exact_davenport_four_support_rect`):
          `D^(4)(R) = D^(3)(R) - 1 = 4*m*n - δ(m, n) - 1` for all `2 ≤ m ≤ n`.
- Part 4: 3D Box Support-4 Davenport Ceiling & Exact Attainment Criterion
          (`box3d_davenport4_ceiling_iff`, `cube3d_never_attains_ceiling`,
          `box3d_sharp_consecutive_families`).
- Part 5: 3D Support-5 Rank-3 Wall Collapse (`box3d_rank3_support5_lt_ceiling`,
          `box3d_rank3_support5_exists_ceiling_sub_two`).
-/

/-! ### Part 1: Bezout, GCD, and Universal 2D-Cone Pigeonhole Lemma -/

theorem nat_bezout (a b : Nat) : ∃ u v : Int, u * a + v * b = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      exact ⟨0, 1, by simp⟩
    · have hpos : 0 < a := Nat.pos_of_ne_zero ha
      have hlt : b % a < a := Nat.mod_lt b hpos
      obtain ⟨u, v, huv⟩ := ih (b % a) hlt a
      have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
      have hdiv : (b : Int) = (a : Int) * (b / a : Nat) + (b % a : Nat) := by
        have h := Nat.div_add_mod b a
        omega
      refine ⟨v - u * (b / a : Nat), u, ?_⟩
      rw [hgcd, ← huv]
      have hmod : ((b % a : Nat) : Int) = (b : Int) - (a : Int) * (b / a : Nat) := by omega
      rw [hmod]
      grind

theorem int_bezout (a b : Int) : ∃ u v : Int, u * a + v * b = (Int.gcd a b : Int) := by
  obtain ⟨u, v, huv⟩ := nat_bezout a.natAbs b.natAbs
  have hgcd : Int.gcd a b = Nat.gcd a.natAbs b.natAbs := rfl
  rw [hgcd, ← huv]
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · refine ⟨u, v, ?_⟩
    have h1 : (a.natAbs : Int) = a := Int.natAbs_of_nonneg ha
    have h2 : (b.natAbs : Int) = b := Int.natAbs_of_nonneg hb
    rw [h1, h2]
  · refine ⟨u, -v, ?_⟩
    have h1 : (a.natAbs : Int) = a := Int.natAbs_of_nonneg ha
    have h2 : (b.natAbs : Int) = -b := by omega
    rw [h1, h2]; grind
  · refine ⟨-u, v, ?_⟩
    have h1 : (a.natAbs : Int) = -a := by omega
    have h2 : (b.natAbs : Int) = b := Int.natAbs_of_nonneg hb
    rw [h1, h2]; grind
  · refine ⟨-u, -v, ?_⟩
    have h1 : (a.natAbs : Int) = -a := by omega
    have h2 : (b.natAbs : Int) = -b := by omega
    rw [h1, h2]; grind

theorem int_gcd_eq_one_iff (a b : Int) : Int.gcd a b = 1 ↔ ∃ u v : Int, u * a + v * b = 1 := by
  constructor
  · intro h
    obtain ⟨u, v, huv⟩ := int_bezout a b
    rw [h] at huv
    exact ⟨u, v, huv⟩
  · rintro ⟨u, v, huv⟩
    obtain ⟨da, hda⟩ := Int.gcd_dvd_left a b
    obtain ⟨db, hdb⟩ := Int.gcd_dvd_right a b
    have hdvd : (Int.gcd a b : Int) ∣ 1 := by
      refine ⟨u * da + v * db, ?_⟩
      rw [← huv, hda, hdb]
      grind
    have hle : (Int.gcd a b : Int) ≤ 1 := Int.le_of_dvd (by omega) hdvd
    have hne : Int.gcd a b ≠ 0 := by
      intro h0
      rw [h0] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      omega
    omega

theorem int_dvd_of_dvd_mul_coprime {g a b : Int}
    (hcop : ∃ u v : Int, u * a + v * g = 1) (hdvd : g ∣ a * b) : g ∣ b := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hdvd with ⟨k, hk⟩
  refine ⟨u * k + v * b, ?_⟩
  have h1 : b = (u * a + v * g) * b := by rw [huv]; omega
  grind

def boolToNat : Bool → Nat
  | true => 1
  | false => 0

def countP (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countP f n + boolToNat (f n)

theorem countP_congr (f g : Nat → Bool) (n : Nat)
    (h : ∀ k, k < n → f k = g k) : countP f n = countP g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countP]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem countP_and_ge (f g : Nat → Bool) (n : Nat) :
    countP f n + countP g n ≤ countP (fun k => f k && g k) n + n := by
  induction n with
  | zero => simp [countP]
  | succ n ih =>
    simp only [countP]
    cases f n <;> cases g n <;> simp [boolToNat] <;> omega

theorem countP_le_self (f : Nat → Bool) (n : Nat) : countP f n ≤ n := by
  induction n with
  | zero => simp [countP]
  | succ n ih =>
    simp only [countP]
    cases f n <;> simp [boolToNat] <;> omega

theorem countP_erase (f : Nat → Bool) (x n : Nat) (hxn : x < n) (hfx : f x = true) :
    countP (fun k => f k && decide (k ≠ x)) n + 1 = countP f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [countP]
    by_cases h : x = n
    · subst h
      have heq : countP (fun k => f k && decide (k ≠ x)) x = countP f x :=
        countP_congr _ _ x (fun k hk => by
          have hne : k ≠ x := by omega
          simp [hne])
      rw [heq, hfx]
      simp [boolToNat]
    · have hlt : x < n := by omega
      have hne : n ≠ x := by omega
      have hih := ih hlt
      have hdec : decide (n ≠ x) = true := decide_eq_true hne
      rw [hdec, Bool.and_true]
      omega

theorem countP_ge_of_inj (f : Nat → Bool) (n m : Nat) (φ : Nat → Nat)
    (hbound : ∀ r, r < m → φ r < n)
    (hmem : ∀ r, r < m → f (φ r) = true)
    (hinj : ∀ r1 r2, r1 < m → r2 < m → φ r1 = φ r2 → r1 = r2) :
    m ≤ countP f n := by
  induction m generalizing f with
  | zero => omega
  | succ m ih =>
    let f' : Nat → Bool := fun k => f k && decide (k ≠ φ m)
    have herase : countP f' n + 1 = countP f n :=
      countP_erase f (φ m) n (hbound m (by omega)) (hmem m (by omega))
    have hih := ih f'
      (fun r hr => hbound r (by omega))
      (fun r hr => by
        dsimp [f']
        have hfr := hmem r (by omega)
        have hne : φ r ≠ φ m := by
          intro heq
          have := hinj r m (by omega) (by omega) heq
          omega
        simp [hfr, hne])
      (fun r1 r2 hr1 hr2 heq => hinj r1 r2 (by omega) (by omega) heq)
    omega

theorem exists_ge2_of_countP_ge3 (h : Nat → Bool) (n : Nat) (hc : 3 ≤ countP h n) :
    ∃ k, 2 ≤ k ∧ k < n ∧ h k = true := by
  induction n with
  | zero => simp [countP] at hc
  | succ n ih =>
    by_cases hn2 : n < 2
    · have hle := countP_le_self h (n + 1)
      omega
    · simp only [countP] at hc
      cases hhn : h n
      · rw [hhn] at hc
        simp [boolToNat] at hc
        obtain ⟨k, hk1, hk2, hk3⟩ := ih hc
        exact ⟨k, hk1, by omega, hk3⟩
      · exact ⟨n, by omega, by omega, hhn⟩

theorem nat_mod_inv {u d : Nat} (hd : 2 ≤ d) (hg : Nat.gcd u d = 1) :
    ∃ uinv : Nat, uinv < d ∧ (uinv * u) % d = 1 := by
  obtain ⟨a, b, hab⟩ := nat_bezout u d
  rw [hg] at hab
  have hd_pos : (0 : Int) < (d : Int) := by omega
  let r : Int := a % (d : Int)
  have hr0 : 0 ≤ r := Int.emod_nonneg a (by omega)
  have hrd : r < (d : Int) := Int.emod_lt_of_pos a hd_pos
  refine ⟨r.toNat, by omega, ?_⟩
  have hrt : (r.toNat : Int) = r := by omega
  have hmod : ((r.toNat * u : Nat) : Int) = (r.toNat : Int) * (u : Int) := by
    exact Int.natCast_mul r.toNat u
  have hdiv : a = (d : Int) * (a / (d : Int)) + r := (Int.mul_ediv_add_emod a (d : Int)).symm
  have h1 : (r * (u : Int)) % (d : Int) = 1 % (d : Int) := by
    have hdiff : r * (u : Int) - 1 = (d : Int) * (-((a / (d : Int)) * (u : Int)) - b) := by grind
    have hmul : r * (u : Int) = 1 + (d : Int) * (-((a / (d : Int)) * (u : Int)) - b) := by omega
    rw [hmul, Int.add_mul_emod_self_left]
  have h1' : (1 : Int) % (d : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1'] at h1
  have h2 : (((r.toNat * u) % d : Nat) : Int) = ((r.toNat * u : Nat) : Int) % (d : Int) := by
    exact Int.natCast_emod (r.toNat * u) d
  rw [hmod, hrt] at h2
  omega

theorem countP_mul_mod_ge {d u : Nat} (hd : 2 ≤ d) (hud : u < d) (hgu : Nat.gcd u d = 1) :
    u + 1 ≤ countP (fun k => decide ((k * u) % d ≤ u)) d := by
  obtain ⟨uinv, _, hinv⟩ := nat_mod_inv hd hgu
  apply countP_ge_of_inj (fun k => decide ((k * u) % d ≤ u)) d (u + 1)
    (fun r => (r * uinv) % d)
  · intro r _
    exact Nat.mod_lt _ (by omega)
  · intro r hr
    have hmul : (((r * uinv) % d) * u) % d = r := by
      have h1 : (((r * uinv) % d) * u) % d = (r * (uinv * u)) % d := by
        rw [Nat.mod_mul_mod, Nat.mul_assoc]
      rw [h1, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmul]
    simp; omega
  · intro r1 r2 hr1 hr2 heq
    have h1 : (((r1 * uinv) % d) * u) % d = r1 := by
      have ha : (((r1 * uinv) % d) * u) % d = (r1 * (uinv * u)) % d := by
        rw [Nat.mod_mul_mod, Nat.mul_assoc]
      rw [ha, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (((r2 * uinv) % d) * u) % d = r2 := by
      have ha : (((r2 * uinv) % d) * u) % d = (r2 * (uinv * u)) % d := by
        rw [Nat.mod_mul_mod, Nat.mul_assoc]
      rw [ha, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [← h1, heq, h2]

theorem pigeonhole_cone_sum_le {d u v : Nat}
    (hd : 2 ≤ d) (hud : u < d) (hvd : v < d)
    (hgu : Nat.gcd u d = 1) (hgv : Nat.gcd v d = 1)
    (hgt : d < u + v) :
    ∃ k : Nat, 2 ≤ k ∧ k < d ∧ (k * u) % d ≤ u ∧ (k * v) % d ≤ v := by
  let f : Nat → Bool := fun k => decide ((k * u) % d ≤ u)
  let g : Nat → Bool := fun k => decide ((k * v) % d ≤ v)
  have hf : u + 1 ≤ countP f d := countP_mul_mod_ge hd hud hgu
  have hg : v + 1 ≤ countP g d := countP_mul_mod_ge hd hvd hgv
  have hand := countP_and_ge f g d
  have hc3 : 3 ≤ countP (fun k => f k && g k) d := by omega
  obtain ⟨k, hk2, hkd, hfg⟩ := exists_ge2_of_countP_ge3 (fun k => f k && g k) d hc3
  have hfk : f k = true := by
    cases h1 : f k
    · rw [h1] at hfg; simp at hfg
    · rfl
  have hgk : g k = true := by
    cases h1 : g k
    · rw [h1] at hfg; simp at hfg
    · rfl
  refine ⟨k, hk2, hkd, ?_, ?_⟩
  · dsimp [f] at hfk; exact of_decide_eq_true hfk
  · dsimp [g] at hgk; exact of_decide_eq_true hgk

theorem int_cone_pigeonhole {d u v : Int}
    (hd : 2 ≤ d) (hu0 : 0 < u) (hud : u < d) (hv0 : 0 < v) (hvd : v < d)
    (hgu : Int.gcd u d = 1) (hgv : Int.gcd v d = 1)
    (hgt : d < u + v) :
    ∃ k qu qv u' v' : Int,
      2 ≤ k ∧ k < d ∧
      0 < u' ∧ u' < u ∧
      0 < v' ∧ v' < v ∧
      k * u = qu * d + u' ∧
      k * v = qv * d + v' := by
  have hgu_nat : Nat.gcd u.toNat d.toNat = 1 := by
    have h1 : u.natAbs = u.toNat := by omega
    have h2 : d.natAbs = d.toNat := by omega
    change Nat.gcd u.natAbs d.natAbs = 1 at hgu
    rw [h1, h2] at hgu; exact hgu
  have hgv_nat : Nat.gcd v.toNat d.toNat = 1 := by
    have h1 : v.natAbs = v.toNat := by omega
    have h2 : d.natAbs = d.toNat := by omega
    change Nat.gcd v.natAbs d.natAbs = 1 at hgv
    rw [h1, h2] at hgv; exact hgv
  obtain ⟨k, hk2, hkd, hku, hkv⟩ := pigeonhole_cone_sum_le
    (show 2 ≤ d.toNat by omega) (show u.toNat < d.toNat by omega) (show v.toNat < d.toNat by omega)
    hgu_nat hgv_nat (by omega)
  let ki : Int := (k : Int)
  let qu : Int := ((k * u.toNat) / d.toNat : Nat)
  let qv : Int := ((k * v.toNat) / d.toNat : Nat)
  let u' : Int := ((k * u.toNat) % d.toNat : Nat)
  let v' : Int := ((k * v.toNat) % d.toNat : Nat)
  have hdivu : ki * u = qu * d + u' := by
    have h := Nat.div_add_mod (k * u.toNat) d.toNat
    have hu_eq : (u.toNat : Int) = u := by omega
    have hd_eq : (d.toNat : Int) = d := by omega
    have : ((k * u.toNat : Nat) : Int) =
        ((d.toNat : Int) * (((k * u.toNat) / d.toNat : Nat) : Int) + (((k * u.toNat) % d.toNat : Nat) : Int)) := by
      omega
    have hm : ((k * u.toNat : Nat) : Int) = (k : Int) * (u.toNat : Int) := Int.natCast_mul k u.toNat
    rw [hm, hu_eq, hd_eq] at this
    dsimp [ki, qu, u']; grind
  have hdivv : ki * v = qv * d + v' := by
    have h := Nat.div_add_mod (k * v.toNat) d.toNat
    have hv_eq : (v.toNat : Int) = v := by omega
    have hd_eq : (d.toNat : Int) = d := by omega
    have : ((k * v.toNat : Nat) : Int) =
        ((d.toNat : Int) * (((k * v.toNat) / d.toNat : Nat) : Int) + (((k * v.toNat) % d.toNat : Nat) : Int)) := by
      omega
    have hm : ((k * v.toNat : Nat) : Int) = (k : Int) * (v.toNat : Int) := Int.natCast_mul k v.toNat
    rw [hm, hv_eq, hd_eq] at this
    dsimp [ki, qv, v']; grind
  have hcop_u := (int_gcd_eq_one_iff u d).1 hgu
  have hcop_v := (int_gcd_eq_one_iff v d).1 hgv
  have hu'_pos : 0 < u' := by
    by_cases h0 : u' = 0
    · have hdvd : d ∣ u * ki := ⟨qu, by grind⟩
      have hdk := int_dvd_of_dvd_mul_coprime hcop_u hdvd
      have hle := Int.le_of_dvd (by omega) hdk
      omega
    · have : 0 ≤ u' := Int.natCast_nonneg _
      omega
  have hu'_lt : u' < u := by
    by_cases heq : u' = u
    · have hdvd : d ∣ u * (ki - 1) := ⟨qu, by grind⟩
      have hdk := int_dvd_of_dvd_mul_coprime hcop_u hdvd
      have hle := Int.le_of_dvd (by omega) hdk
      omega
    · omega
  have hv'_pos : 0 < v' := by
    by_cases h0 : v' = 0
    · have hdvd : d ∣ v * ki := ⟨qv, by grind⟩
      have hdk := int_dvd_of_dvd_mul_coprime hcop_v hdvd
      have hle := Int.le_of_dvd (by omega) hdk
      omega
    · have : 0 ≤ v' := Int.natCast_nonneg _
      omega
  have hv'_lt : v' < v := by
    by_cases heq : v' = v
    · have hdvd : d ∣ v * (ki - 1) := ⟨qv, by grind⟩
      have hdk := int_dvd_of_dvd_mul_coprime hcop_v hdvd
      have hle := Int.le_of_dvd (by omega) hdk
      omega
    · omega
  exact ⟨ki, qu, qv, u', v', by omega, by omega, hu'_pos, hu'_lt, hv'_pos, hv'_lt, hdivu, hdivv⟩

/-! ### Part 2: 2D Rectangular 3-Support Foundation & Corner-Edge Rigidity -/

namespace Part2_2D

theorem int_prim3 {a b c : Int} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ g a' b' c' u v w : Int,
      0 < g ∧ 0 < a' ∧ 0 < b' ∧ 0 < c' ∧
      a = g * a' ∧ b = g * b' ∧ c = g * c' ∧
      u * a' + v * b' + w * c' = 1 := by
  let g23 : Nat := Int.gcd b c
  let g : Nat := Int.gcd a (g23 : Int)
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a (g23 : Int)
  obtain ⟨k23, hk23⟩ := Int.gcd_dvd_right a (g23 : Int)
  obtain ⟨c2, hc2⟩ := Int.gcd_dvd_left b c
  obtain ⟨c3, hc3⟩ := Int.gcd_dvd_right b c
  have hg_pos : 0 < g := by
    by_cases h0 : g = 0
    · change a = (g : Int) * a' at ha'; rw [h0] at ha'; omega
    · omega
  let b' := k23 * c2
  let c' := k23 * c3
  have hae : a = (g : Int) * a' := ha'
  have hbe : b = (g : Int) * b' := by
    change b = (g : Int) * (k23 * c2)
    have h1 : (g23 : Int) = (g : Int) * k23 := hk23
    have h2 : b = (g23 : Int) * c2 := hc2
    grind
  have hce : c = (g : Int) * c' := by
    change c = (g : Int) * (k23 * c3)
    have h1 : (g23 : Int) = (g : Int) * k23 := hk23
    have h2 : c = (g23 : Int) * c3 := hc3
    grind
  have ha'p : 0 < a' := Int.pos_of_mul_pos_right (show 0 < (g : Int) * a' by omega) (by omega)
  have hb'p : 0 < b' := Int.pos_of_mul_pos_right (show 0 < (g : Int) * b' by omega) (by omega)
  have hc'p : 0 < c' := Int.pos_of_mul_pos_right (show 0 < (g : Int) * c' by omega) (by omega)
  obtain ⟨u1, v1, h1⟩ := int_bezout a (g23 : Int)
  obtain ⟨u2, v2, h2⟩ := int_bezout b c
  have hcomb : (g : Int) * (u1 * a' + (v1 * u2) * b' + (v1 * v2) * c') = (g : Int) := by
    have h1' : u1 * a + v1 * (g23 : Int) = (g : Int) := h1
    have h2' : u2 * b + v2 * c = (g23 : Int) := h2
    grind
  have hbez : u1 * a' + (v1 * u2) * b' + (v1 * v2) * c' = 1 := by
    have hsub : (g : Int) * (u1 * a' + (v1 * u2) * b' + (v1 * v2) * c' - 1) = 0 := by grind
    rcases Int.mul_eq_zero.1 hsub with h | h
    · omega
    · omega
  exact ⟨(g : Int), a', b', c', u1, v1 * u2, v1 * v2, by omega, ha'p, hb'p, hc'p, hae, hbe, hce, hbez⟩

theorem int_prim4 {a1 a2 a3 a4 : Int} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (hpos : 0 < a1 + a2 + a3 + a4) :
    ∃ g r1 r2 r3 r4 u1 u2 u3 u4 : Int,
      0 < g ∧ 0 ≤ r1 ∧ 0 ≤ r2 ∧ 0 ≤ r3 ∧ 0 ≤ r4 ∧
      a1 = g * r1 ∧ a2 = g * r2 ∧ a3 = g * r3 ∧ a4 = g * r4 ∧
      u1 * r1 + u2 * r2 + u3 * r3 + u4 * r4 = 1 := by
  let g34 : Nat := Int.gcd a3 a4
  let g234 : Nat := Int.gcd a2 (g34 : Int)
  let g : Nat := Int.gcd a1 (g234 : Int)
  obtain ⟨r1, hr1⟩ := Int.gcd_dvd_left a1 (g234 : Int)
  obtain ⟨k234, hk234⟩ := Int.gcd_dvd_right a1 (g234 : Int)
  obtain ⟨c2, hc2⟩ := Int.gcd_dvd_left a2 (g34 : Int)
  obtain ⟨k34, hk34⟩ := Int.gcd_dvd_right a2 (g34 : Int)
  obtain ⟨c3, hc3⟩ := Int.gcd_dvd_left a3 a4
  obtain ⟨c4, hc4⟩ := Int.gcd_dvd_right a3 a4
  let r2 := k234 * c2
  let r3 := k234 * k34 * c3
  let r4 := k234 * k34 * c4
  have he1 : a1 = (g : Int) * r1 := hr1
  have he2 : a2 = (g : Int) * r2 := by
    have p1 : (g234 : Int) = (g : Int) * k234 := hk234
    have p2 : a2 = (g234 : Int) * c2 := hc2
    dsimp [r2]; grind
  have he3 : a3 = (g : Int) * r3 := by
    have p1 : (g234 : Int) = (g : Int) * k234 := hk234
    have p2 : (g34 : Int) = (g234 : Int) * k34 := hk34
    have p3 : a3 = (g34 : Int) * c3 := hc3
    dsimp [r3]; grind
  have he4 : a4 = (g : Int) * r4 := by
    have p1 : (g234 : Int) = (g : Int) * k234 := hk234
    have p2 : (g34 : Int) = (g234 : Int) * k34 := hk34
    have p3 : a4 = (g34 : Int) * c4 := hc4
    dsimp [r4]; grind
  have hg_pos : 0 < g := by
    by_cases h0 : g = 0
    · rw [h0] at he1 he2 he3 he4; omega
    · omega
  have hr1n : 0 ≤ r1 := Int.nonneg_of_mul_nonneg_right (show 0 ≤ (g : Int) * r1 by omega) (by omega)
  have hr2n : 0 ≤ r2 := Int.nonneg_of_mul_nonneg_right (show 0 ≤ (g : Int) * r2 by omega) (by omega)
  have hr3n : 0 ≤ r3 := Int.nonneg_of_mul_nonneg_right (show 0 ≤ (g : Int) * r3 by omega) (by omega)
  have hr4n : 0 ≤ r4 := Int.nonneg_of_mul_nonneg_right (show 0 ≤ (g : Int) * r4 by omega) (by omega)
  obtain ⟨u1, v1, hb1⟩ := int_bezout a1 (g234 : Int)
  obtain ⟨u2, v2, hb2⟩ := int_bezout a2 (g34 : Int)
  obtain ⟨u3, v3, hb3⟩ := int_bezout a3 a4
  have hcomb : (g : Int) * (u1 * r1 + (v1 * u2) * r2 + (v1 * v2 * u3) * r3 + (v1 * v2 * v3) * r4) = (g : Int) := by
    have q1 : u1 * a1 + v1 * (g234 : Int) = (g : Int) := hb1
    have q2 : u2 * a2 + v2 * (g34 : Int) = (g234 : Int) := hb2
    have q3 : u3 * a3 + v3 * a4 = (g34 : Int) := hb3
    grind
  have hbez : u1 * r1 + (v1 * u2) * r2 + (v1 * v2 * u3) * r3 + (v1 * v2 * v3) * r4 = 1 := by
    have hsub : (g : Int) * (u1 * r1 + (v1 * u2) * r2 + (v1 * v2 * u3) * r3 + (v1 * v2 * v3) * r4 - 1) = 0 := by grind
    rcases Int.mul_eq_zero.1 hsub with h | h
    · omega
    · omega
  exact ⟨(g : Int), r1, r2, r3, r4, u1, v1 * u2, v1 * v2 * u3, v1 * v2 * v3,
    by omega, hr1n, hr2n, hr3n, hr4n, he1, he2, he3, he4, hbez⟩

def InRect (m n x y : Int) : Prop :=
  -m ≤ x ∧ x ≤ m ∧ -n ≤ y ∧ y ≤ n

def ZeroSum3 (x1 y1 x2 y2 x3 y3 a1 a2 a3 : Int) : Prop :=
  a1 * x1 + a2 * x2 + a3 * x3 = 0 ∧ a1 * y1 + a2 * y2 + a3 * y3 = 0

def Minimal3 (x1 y1 x2 y2 x3 y3 a1 a2 a3 : Int) : Prop :=
  ∀ b1 b2 b3 : Int,
    0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 →
    0 < b1 + b2 + b3 →
    ZeroSum3 x1 y1 x2 y2 x3 y3 b1 b2 b3 →
    b1 = a1 ∧ b2 = a2 ∧ b3 = a3

def MinZeroSum3 (m n l : Int) : Prop :=
  ∃ x1 y1 x2 y2 x3 y3 a1 a2 a3 : Int,
    InRect m n x1 y1 ∧ InRect m n x2 y2 ∧ InRect m n x3 y3 ∧
    (x1, y1) ≠ (x2, y2) ∧ (x2, y2) ≠ (x3, y3) ∧ (x3, y3) ≠ (x1, y1) ∧
    0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧
    l = a1 + a2 + a3 ∧
    ZeroSum3 x1 y1 x2 y2 x3 y3 a1 a2 a3 ∧
    Minimal3 x1 y1 x2 y2 x3 y3 a1 a2 a3

def AdmissiblePair (m n i j : Int) : Prop :=
  0 < i ∧ 0 < j ∧
  Int.gcd i m = 1 ∧ Int.gcd j n = 1 ∧ Int.gcd (2 * m - i) (2 * n - j) = 1

def Test (m n l : Int) : Prop :=
  ∃ i j p q r : Int,
    0 < i ∧ 0 < j ∧ l = 2 * m * (2 * n) - i * j ∧
    p * (n * (2 * m - i)) + q * (m * (2 * n - j)) + r * l = 1

def SpectrumTest (m n l : Int) : Prop :=
  ∃ i j : Int, AdmissiblePair m n i j ∧ l = 4 * m * n - i * j

def Circuit (m n l : Int) : Prop :=
  ∃ x y z u v w a b c p q r : Int,
    -m ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ m ∧
    -n ≤ u ∧ u ≤ w ∧ w ≤ n ∧ -n ≤ v ∧ v ≤ n ∧
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x * v - y * u ∧ l = a + b + c ∧
    a * x + b * y + c * z = 0 ∧ a * u + b * v + c * w = 0 ∧
    p * a + q * b + r * l = 1

theorem test_iff_spectrumTest {m n l : Int} : Test m n l ↔ SpectrumTest m n l := by
  constructor
  · rintro ⟨i, j, p, q, r, hi, hj, hl, hbez⟩
    refine ⟨i, j, ⟨hi, hj, ?_, ?_, ?_⟩, by grind⟩
    · exact (int_gcd_eq_one_iff i m).2
        ⟨-n * p - j * r, 2 * n * p + q * (2 * n - j) + 4 * n * r, by grind⟩
    · exact (int_gcd_eq_one_iff j n).2
        ⟨-m * q - i * r, p * (2 * m - i) + 2 * m * q + 4 * m * r, by grind⟩
    · exact (int_gcd_eq_one_iff (2 * m - i) (2 * n - j)).2
        ⟨p * n + r * j, q * m + 2 * r * m, by grind⟩
  · rintro ⟨i, j, ⟨hi, hj, h1, h2, h3⟩, hl⟩
    obtain ⟨a1, b1, hb1⟩ := (int_gcd_eq_one_iff i m).1 h1
    obtain ⟨a2, b2, hb2⟩ := (int_gcd_eq_one_iff j n).1 h2
    obtain ⟨a3, b3, hb3⟩ := (int_gcd_eq_one_iff (2 * m - i) (2 * n - j)).1 h3
    refine ⟨i, j, a3 * b2 - 2 * b3 * a1, b3 * b1 - 2 * a3 * a2, a3 * a2 + b3 * a1,
      hi, hj, by grind, by grind⟩

theorem min1D_pos_pos_neg {M c1 c2 c3 a1 a2 a3 : Int}
    (hc1 : 0 < c1) (hc1M : c1 ≤ M) (hc2 : 0 < c2) (hc2M : c2 ≤ M)
    (hc3 : 0 < c3) (hc3M : c3 ≤ M)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (_ha3 : 0 < a3)
    (hsum : a1 * c1 + a2 * c2 = a3 * c3)
    (hmin : ∀ b1 b2 b3 : Int,
      0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 →
      0 < b1 + b2 + b3 → b1 * c1 + b2 * c2 = b3 * c3 →
      b1 = a1 ∧ b2 = a2 ∧ b3 = a3) :
    a1 + a2 + a3 ≤ 4 * M - 3 := by
  have ha1_lt : a1 < c3 := by
    by_cases h : c3 ≤ a1
    · have h1 := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ c1 by omega)
      have h2 := Int.mul_pos ha2 hc2
      have h3 : c1 * c3 < a3 * c3 := by rw [Int.mul_comm c1 c3]; omega
      have h4 := Int.lt_of_mul_lt_mul_right h3 (by omega)
      have hm := hmin c3 0 c1 (by omega) h (by omega) (by omega) (by omega) (by omega)
        (by omega) (by grind)
      omega
    · omega
  have ha2_lt : a2 < c3 := by
    by_cases h : c3 ≤ a2
    · have h1 := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ c2 by omega)
      have h2 := Int.mul_pos ha1 hc1
      have h3 : c2 * c3 < a3 * c3 := by rw [Int.mul_comm c2 c3]; omega
      have h4 := Int.lt_of_mul_lt_mul_right h3 (by omega)
      have hm := hmin 0 c3 c2 (by omega) (by omega) (by omega) h (by omega) (by omega)
        (by omega) (by grind)
      omega
    · omega
  have ha3_lt : a3 < 2 * M := by
    have h1 := Int.mul_le_mul (show a1 ≤ c3 - 1 by omega) hc1M (by omega) (by omega)
    have h2 := Int.mul_le_mul (show a2 ≤ c3 - 1 by omega) hc2M (by omega) (by omega)
    have h3 : a3 * c3 < (2 * M) * c3 := by
      have : (c3 - 1) * M + (c3 - 1) * M = (2 * M) * c3 - 2 * M := by grind
      omega
    exact Int.lt_of_mul_lt_mul_right h3 (by omega)
  omega

theorem min1D_bound {M x1 x2 x3 a1 a2 a3 : Int}
    (hx1l : -M ≤ x1) (hx1r : x1 ≤ M) (hx1ne : x1 ≠ 0)
    (hx2l : -M ≤ x2) (hx2r : x2 ≤ M) (hx2ne : x2 ≠ 0)
    (hx3l : -M ≤ x3) (hx3r : x3 ≤ M) (hx3ne : x3 ≠ 0)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hsum : a1 * x1 + a2 * x2 + a3 * x3 = 0)
    (hmin : ∀ b1 b2 b3 : Int,
      0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 →
      0 < b1 + b2 + b3 → b1 * x1 + b2 * x2 + b3 * x3 = 0 →
      b1 = a1 ∧ b2 = a2 ∧ b3 = a3) :
    a1 + a2 + a3 ≤ 4 * M - 3 := by
  by_cases s1 : 0 < x1 <;> by_cases s2 : 0 < x2 <;> by_cases s3 : 0 < x3
  · have := Int.mul_pos ha1 s1; have := Int.mul_pos ha2 s2; have := Int.mul_pos ha3 s3; omega
  · exact min1D_pos_pos_neg s1 hx1r s2 hx2r (show 0 < -x3 by omega) (by omega)
      ha1 ha2 ha3 (by grind) (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 h8 =>
        hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 (by grind))
  · have h := min1D_pos_pos_neg s1 hx1r s3 hx3r (show 0 < -x2 by omega) (by omega)
      ha1 ha3 ha2 (by grind) (fun b1 b3 b2 h1 h2 h3 h4 h5 h6 h7 h8 => by
        have hm := hmin b1 b2 b3 h1 h2 h5 h6 h3 h4 (by omega) (by grind)
        exact ⟨hm.1, hm.2.2, hm.2.1⟩)
    omega
  · have h := min1D_pos_pos_neg (show 0 < -x2 by omega) (by omega) (show 0 < -x3 by omega) (by omega)
      s1 hx1r ha2 ha3 ha1 (by grind) (fun b2 b3 b1 h1 h2 h3 h4 h5 h6 h7 h8 => by
        have hm := hmin b1 b2 b3 h5 h6 h1 h2 h3 h4 (by omega) (by grind)
        exact ⟨hm.2.1, hm.2.2, hm.1⟩)
    omega
  · have h := min1D_pos_pos_neg s2 hx2r s3 hx3r (show 0 < -x1 by omega) (by omega)
      ha2 ha3 ha1 (by grind) (fun b2 b3 b1 h1 h2 h3 h4 h5 h6 h7 h8 => by
        have hm := hmin b1 b2 b3 h5 h6 h1 h2 h3 h4 (by omega) (by grind)
        exact ⟨hm.2.1, hm.2.2, hm.1⟩)
    omega
  · have h := min1D_pos_pos_neg (show 0 < -x1 by omega) (by omega) (show 0 < -x3 by omega) (by omega)
      s2 hx2r ha1 ha3 ha2 (by grind) (fun b1 b3 b2 h1 h2 h3 h4 h5 h6 h7 h8 => by
        have hm := hmin b1 b2 b3 h1 h2 h5 h6 h3 h4 (by omega) (by grind)
        exact ⟨hm.1, hm.2.2, hm.2.1⟩)
    omega
  · exact min1D_pos_pos_neg (show 0 < -x1 by omega) (by omega) (show 0 < -x2 by omega) (by omega)
      s3 hx3r ha1 ha2 ha3 (by grind) (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 h8 =>
        hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 (by grind))
  · have := Int.mul_pos ha1 (show 0 < -x1 by omega)
    have := Int.mul_pos ha2 (show 0 < -x2 by omega)
    have := Int.mul_pos ha3 (show 0 < -x3 by omega)
    grind

theorem collinear_le_threshold {m n x1 y1 x2 y2 x3 y3 a1 a2 a3 : Int}
    (hm : 2 ≤ m) (hn : m ≤ n)
    (hr1 : InRect m n x1 y1) (hr2 : InRect m n x2 y2) (hr3 : InRect m n x3 y3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hz : ZeroSum3 x1 y1 x2 y2 x3 y3 a1 a2 a3)
    (hmin : Minimal3 x1 y1 x2 y2 x3 y3 a1 a2 a3)
    (hcol : x1 * y2 - x2 * y1 = 0) :
    a1 + a2 + a3 ≤ 4 * m * n - 2 * m := by
  have hnz1 : x1 ≠ 0 ∨ y1 ≠ 0 := by
    by_cases hx : x1 = 0
    · by_cases hy : y1 = 0
      · have := hmin 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) ⟨by grind, by grind⟩
        omega
      · exact Or.inr hy
    · exact Or.inl hx
  have hnz2 : x2 ≠ 0 ∨ y2 ≠ 0 := by
    by_cases hx : x2 = 0
    · by_cases hy : y2 = 0
      · have := hmin 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) ⟨by grind, by grind⟩
        omega
      · exact Or.inr hy
    · exact Or.inl hx
  have hnz3 : x3 ≠ 0 ∨ y3 ≠ 0 := by
    by_cases hx : x3 = 0
    · by_cases hy : y3 = 0
      · have := hmin 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) ⟨by grind, by grind⟩
        omega
      · exact Or.inr hy
    · exact Or.inl hx
  obtain ⟨hzx, hzy⟩ := hz
  have hdet2 : x3 * y1 - x1 * y3 = 0 := by
    have hmul : a3 * (x3 * y1 - x1 * y3) = a2 * (x1 * y2 - x2 * y1) := by grind
    rw [hcol] at hmul
    rcases Int.mul_eq_zero.1 (show a3 * (x3 * y1 - x1 * y3) = 0 by omega) with h | h
    · omega
    · exact h
  have hbound : 4 * n - 3 ≤ 4 * m * n - 2 * m := by
    have h1 := Int.mul_le_mul_of_nonneg_left (show 2 ≤ m by omega) (show 0 ≤ n by omega)
    have h2 := Int.mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) (show 0 ≤ 2 * n - 1 by omega)
    grind
  rcases hnz1 with hx1 | hy1
  · have hx2 : x2 ≠ 0 := by
      intro h0; rw [h0] at hcol
      rcases Int.mul_eq_zero.1 (show x1 * y2 = 0 by omega) with h | h
      · exact hx1 h
      · rcases hnz2 with h2 | h2
        · exact h2 h0
        · exact h2 h
    have hx3 : x3 ≠ 0 := by
      intro h0; rw [h0] at hdet2
      rcases Int.mul_eq_zero.1 (show x1 * y3 = 0 by omega) with h | h
      · exact hx1 h
      · rcases hnz3 with h3 | h3
        · exact h3 h0
        · exact h3 h
    have h1d := min1D_bound hr1.1 hr1.2.1 hx1 hr2.1 hr2.2.1 hx2 hr3.1 hr3.2.1 hx3
      ha1 ha2 ha3 hzx (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 h8 => by
        have hby : x1 * (b1 * y1 + b2 * y2 + b3 * y3) = 0 := by grind
        rcases Int.mul_eq_zero.1 hby with h | h
        · exact False.elim (hx1 h)
        · exact hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 ⟨h8, h⟩)
    omega
  · have hy2 : y2 ≠ 0 := by
      intro h0; rw [h0] at hcol
      rcases Int.mul_eq_zero.1 (show x2 * y1 = 0 by omega) with h | h
      · rcases hnz2 with h2 | h2
        · exact h2 h
        · exact h2 h0
      · exact hy1 h
    have hy3 : y3 ≠ 0 := by
      intro h0; rw [h0] at hdet2
      rcases Int.mul_eq_zero.1 (show x3 * y1 = 0 by omega) with h | h
      · rcases hnz3 with h3 | h3
        · exact h3 h
        · exact h3 h0
      · exact hy1 h
    have h1d := min1D_bound hr1.2.2.1 hr1.2.2.2 hy1 hr2.2.2.1 hr2.2.2.2 hy2 hr3.2.2.1 hr3.2.2.2 hy3
      ha1 ha2 ha3 hzy (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 h8 => by
        have hbx : y1 * (b1 * x1 + b2 * x2 + b3 * x3) = 0 := by grind
        rcases Int.mul_eq_zero.1 hbx with h | h
        · exact False.elim (hy1 h)
        · exact hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 h7 ⟨h, h8⟩)
    omega

theorem minimal3_bezout {x1 y1 x2 y2 x3 y3 a1 a2 a3 : Int}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hz : ZeroSum3 x1 y1 x2 y2 x3 y3 a1 a2 a3)
    (hmin : Minimal3 x1 y1 x2 y2 x3 y3 a1 a2 a3) :
    ∃ p q r : Int, p * a1 + q * a2 + r * (a1 + a2 + a3) = 1 := by
  obtain ⟨g, b1, b2, b3, u, v, w, hg, hb1p, hb2p, hb3p, h1, h2, h3, hbez⟩ := int_prim3 ha1 ha2 ha3
  have hg1 : g = 1 := by
    by_cases hge : 2 ≤ g
    · have hb1l : b1 < a1 := by
        have := Int.mul_le_mul_of_nonneg_right hge (show 0 ≤ b1 by omega); omega
      have hb2l : b2 ≤ a2 := by
        have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ g by omega) (show 0 ≤ b2 by omega); omega
      have hb3l : b3 ≤ a3 := by
        have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ g by omega) (show 0 ≤ b3 by omega); omega
      obtain ⟨hzx, hzy⟩ := hz
      have hbzx : b1 * x1 + b2 * x2 + b3 * x3 = 0 := by
        rcases Int.mul_eq_zero.1 (show g * (b1 * x1 + b2 * x2 + b3 * x3) = 0 by grind) with h | h
        · omega
        · exact h
      have hbzy : b1 * y1 + b2 * y2 + b3 * y3 = 0 := by
        rcases Int.mul_eq_zero.1 (show g * (b1 * y1 + b2 * y2 + b3 * y3) = 0 by grind) with h | h
        · omega
        · exact h
      have hm := hmin b1 b2 b3 (by omega) (by omega) (by omega) hb2l (by omega) hb3l
        (by omega) ⟨hbzx, hbzy⟩
      omega
    · omega
  rw [hg1] at h1 h2 h3
  exact ⟨u - w, v - w, w, by grind⟩

/-- Corner-edge geometric lock for any 3-support minimal zero-sum triple of length > 4mn - 2m. -/
def CornerEdgeLock (m n : Int) (pV pH pC : Int × Int) (l : Int) : Prop :=
  ∃ sx sy : Int, (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧
    pC = (sx * m, sy * n) ∧
    pV.1 = -sx * m ∧ -n < pV.2 ∧ pV.2 < n ∧
    pH.2 = -sy * n ∧ -m < pH.1 ∧ pH.1 < m ∧
    l = 4 * m * n - (m - sx * pH.1) * (n - sy * pV.2)

def CornerEdgePerm (m n : Int) (p1 p2 p3 : Int × Int) (l : Int) : Prop :=
  CornerEdgeLock m n p1 p2 p3 l ∨
  CornerEdgeLock m n p1 p3 p2 l ∨
  CornerEdgeLock m n p2 p1 p3 l ∨
  CornerEdgeLock m n p2 p3 p1 l ∨
  CornerEdgeLock m n p3 p1 p2 l ∨
  CornerEdgeLock m n p3 p2 p1 l

theorem sorted_pos_cornerEdgeLock {m n x y z u v w a b c p q r : Int}
    (hm : 2 ≤ m) (hn : m ≤ n)
    (hx : -m ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ m)
    (hu : -n ≤ u) (huw : u ≤ w) (hw : w ≤ n) (hv : -n ≤ v) (_hv2 : v ≤ n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < x * v - y * u)
    (hl : 4 * m * n - 2 * m < a + b + c)
    (hx0 : a * x + b * y + c * z = 0) (hy0 : a * u + b * v + c * w = 0)
    (hbez : p * a + q * b + r * (a + b + c) = 1) :
    CornerEdgeLock m n (x, u) (y, v) (z, w) (a + b + c) ∧
    Test m n (a + b + c) := by
  let l := a + b + c
  have h4mn : 2 * m * (2 * n) = 4 * m * n := by grind
  let g := p * (y * w - z * v) + q * (z * u - x * w) +
    r * (y * w - z * v + (z * u - x * w) + (x * v - y * u))
  have A : y * w - z * v = g * a := by grind
  have B : z * u - x * w = g * b := by grind
  have C : x * v - y * u = g * c := by grind
  have hg := Int.pos_of_mul_pos_left (show 0 < g * c by omega) hc
  have E : g * l + (z - y) * (w - u) = (z - x) * (w - v) := by grind
  have h1 := Int.mul_nonneg (show 0 ≤ z - y by omega) (show 0 ≤ w - u by omega)
  have h2 := Int.mul_le_mul_of_nonneg_right (show 1 ≤ g by omega) (show 0 ≤ l by omega)
  have h3 := Int.mul_le_mul_of_nonneg_left (show w - v ≤ 2 * n by omega) (show 0 ≤ z - x by omega)
  have X : z - x = 2 * m := by
    have t : (2 * m - 1) * (2 * n) < (z - x) * (2 * n) := by
      rw [Int.sub_mul, Int.one_mul]; omega
    have := Int.lt_of_mul_lt_mul_right t (by omega)
    omega
  rw [X] at E
  have t : 2 * m * (2 * n - 1) < 2 * m * (w - v) := by
    rw [Int.mul_sub, Int.mul_one]; omega
  have := Int.lt_of_mul_lt_mul_left t (by omega)
  have ends : x = -m ∧ z = m ∧ v = -n ∧ w = n := by omega
  rw [show w - v = 2 * n by omega] at E
  have h4 := Int.mul_le_mul_of_nonneg_left (show 2 ≤ 2 * n by omega) (show 0 ≤ 2 * m by omega)
  have h5 := Int.lt_of_mul_lt_mul_right (show g * l < 2 * l by omega) (by omega)
  have D : g = 1 := by omega
  have hy_lt : y < m := by
    by_cases h : y = m
    · have := Int.le_of_dvd (show (0 : Int) < 1 by omega)
        (show m ∣ 1 from ⟨2 * n * p + (n + u) * q + 4 * n * r, by grind⟩)
      omega
    · omega
  have hu_lt : u < n := by
    by_cases h : u = n
    · have := Int.le_of_dvd (show (0 : Int) < 1 by omega)
        (show n ∣ 1 from ⟨(m + y) * p + 2 * m * q + 4 * m * r, by grind⟩)
      omega
    · omega
  have hy_gt : -m < y := by
    by_cases h : y = -m
    · have : y * w - z * v = 0 := by grind
      have hga : g * a = 0 := by omega
      have := Int.mul_pos hg ha
      omega
    · omega
  have hu_gt : -n < u := by
    by_cases h : u = -n
    · have : z * u - x * w = 0 := by grind
      have hgb : g * b = 0 := by omega
      have := Int.mul_pos hg hb
      omega
    · omega
  refine ⟨⟨1, 1, Or.inl rfl, Or.inl rfl, by grind, by grind, hu_gt, hu_lt, by grind, hy_gt, hy_lt, by grind⟩,
    ⟨m - y, n - u, p, q, r, by omega, by omega, by grind, by grind⟩⟩

theorem cornerEdgeLock_neg_y {m n : Int} {pV pH pC : Int × Int} {l : Int}
    (h : CornerEdgeLock m n (pV.1, -pV.2) (pH.1, -pH.2) (pC.1, -pC.2) l) :
    CornerEdgeLock m n pV pH pC l := by
  rcases h with ⟨sx, sy, hsx, hsy, hC, hV1, hV2, hV3, hH1, hH2, hH3, hl⟩
  refine ⟨sx, -sy, hsx, by rcases hsy with h | h <;> simp [h], ?_, hV1, by omega, by omega, ?_, hH2, hH3, ?_⟩
  · have hC1 : pC.1 = sx * m := congrArg Prod.fst hC
    have hC2 : -pC.2 = sy * n := congrArg Prod.snd hC
    cases pC; dsimp at hC1 hC2; congr 1; grind
  · dsimp at hH1; grind
  · dsimp at hl; grind

theorem cornerEdgeLock_neg_x {m n : Int} {pV pH pC : Int × Int} {l : Int}
    (h : CornerEdgeLock m n (-pV.1, pV.2) (-pH.1, pH.2) (-pC.1, pC.2) l) :
    CornerEdgeLock m n pV pH pC l := by
  rcases h with ⟨sx, sy, hsx, hsy, hC, hV1, hV2, hV3, hH1, hH2, hH3, hl⟩
  refine ⟨-sx, sy, by rcases hsx with h | h <;> simp [h], hsy, ?_, ?_, hV2, hV3, hH1, by omega, by omega, ?_⟩
  · have hC1 : -pC.1 = sx * m := congrArg Prod.fst hC
    have hC2 : pC.2 = sy * n := congrArg Prod.snd hC
    cases pC; dsimp at hC1 hC2; congr 1; grind
  · dsimp at hV1; grind
  · dsimp at hl; grind

theorem sorted_to_lock_and_test {m n x y z u v w a b c p q r : Int}
    (hm : 2 ≤ m) (hn : m ≤ n)
    (hx : -m ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ m)
    (hu : -n ≤ u) (hu2 : u ≤ n) (hv : -n ≤ v) (hv2 : v ≤ n) (hw : -n ≤ w) (hw2 : w ≤ n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hdet : x * v - y * u ≠ 0)
    (hl : 4 * m * n - 2 * m < a + b + c)
    (hx0 : a * x + b * y + c * z = 0) (hy0 : a * u + b * v + c * w = 0)
    (hbez : p * a + q * b + r * (a + b + c) = 1) :
    (CornerEdgeLock m n (x, u) (y, v) (z, w) (a + b + c) ∨
     CornerEdgeLock m n (z, w) (y, v) (x, u) (a + b + c)) ∧
    Test m n (a + b + c) := by
  have helper : ∀ (u' v' w' : Int),
      -n ≤ u' → u' ≤ n → -n ≤ v' → v' ≤ n → -n ≤ w' → w' ≤ n →
      0 < x * v' - y * u' → a * u' + b * v' + c * w' = 0 →
      (CornerEdgeLock m n (x, u') (y, v') (z, w') (a + b + c) ∨
       CornerEdgeLock m n (z, w') (y, v') (x, u') (a + b + c)) ∧
      Test m n (a + b + c) := by
    intro u' v' w' hu' hu2' hv' hv2' hw' hw2' hd' hy0'
    by_cases huw : u' ≤ w'
    · have h := sorted_pos_cornerEdgeLock hm hn hx hxy hyz hz hu' huw hw2' hv' hv2'
        ha hb hc hd' hl hx0 hy0' hbez
      exact ⟨Or.inl h.1, h.2⟩
    · have hd1 : 0 < (-z) * v' - (-y) * w' := by
        have hmul : c * (y * w' - z * v') = a * (x * v' - y * u') := by grind
        have hpos : 0 < c * (y * w' - z * v') := by rw [hmul]; exact Int.mul_pos ha hd'
        have := Int.pos_of_mul_pos_right hpos hc
        grind
      have h := sorted_pos_cornerEdgeLock (x := -z) (y := -y) (z := -x) (u := w') (v := v') (w := u')
        (a := c) (b := b) (c := a) (p := -p) (q := q - p) (r := r + p)
        hm hn (by omega) (by omega) (by omega) (by omega)
        hw' (by omega) hu2' hv' hv2' hc hb ha hd1 (by omega) (by grind) (by grind) (by grind)
      have hlock := cornerEdgeLock_neg_x (pV := (z, w')) (pH := (y, v')) (pC := (x, u'))
        (by simpa [show c + b + a = a + b + c by omega] using h.1)
      exact ⟨Or.inr hlock, by simpa [show c + b + a = a + b + c by omega] using h.2⟩
  by_cases hpos : 0 < x * v - y * u
  · exact helper u v w hu hu2 hv hv2 hw hw2 hpos hy0
  · have h := helper (-u) (-v) (-w) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by grind) (by grind)
    refine ⟨?_, h.2⟩
    rcases h.1 with h1 | h2
    · exact Or.inl (cornerEdgeLock_neg_y (pV := (x, u)) (pH := (y, v)) (pC := (z, w)) h1)
    · exact Or.inr (cornerEdgeLock_neg_y (pV := (z, w)) (pH := (y, v)) (pC := (x, u)) h2)

theorem min3_gt_threshold_lock {m n x1 y1 x2 y2 x3 y3 a1 a2 a3 : Int}
    (hm : 2 ≤ m) (hn : m ≤ n)
    (hr1 : InRect m n x1 y1) (hr2 : InRect m n x2 y2) (hr3 : InRect m n x3 y3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hz : ZeroSum3 x1 y1 x2 y2 x3 y3 a1 a2 a3)
    (hmin : Minimal3 x1 y1 x2 y2 x3 y3 a1 a2 a3)
    (hl : 4 * m * n - 2 * m < a1 + a2 + a3) :
    CornerEdgePerm m n (x1, y1) (x2, y2) (x3, y3) (a1 + a2 + a3) ∧
    Test m n (a1 + a2 + a3) := by
  have hdet : x1 * y2 - x2 * y1 ≠ 0 := by
    intro h0
    have hle := collinear_le_threshold hm hn hr1 hr2 hr3 ha1 ha2 ha3 hz hmin h0
    omega
  obtain ⟨p, q, r, hbez⟩ := minimal3_bezout ha1 ha2 ha3 hz hmin
  obtain ⟨hzx, hzy⟩ := hz
  have hdet1 : x2 * y3 - x3 * y2 ≠ 0 := by
    intro h0
    have hmul : a3 * (x2 * y3 - x3 * y2) = a1 * (x1 * y2 - x2 * y1) := by grind
    rw [h0] at hmul
    rcases Int.mul_eq_zero.1 (show a1 * (x1 * y2 - x2 * y1) = 0 by omega) with h | h
    · omega
    · exact hdet h
  have hdet2 : x3 * y1 - x1 * y3 ≠ 0 := by
    intro h0
    have hmul : a3 * (x3 * y1 - x1 * y3) = a2 * (x1 * y2 - x2 * y1) := by grind
    rw [h0] at hmul
    rcases Int.mul_eq_zero.1 (show a2 * (x1 * y2 - x2 * y1) = 0 by omega) with h | h
    · omega
    · exact hdet h
  by_cases h12 : x1 ≤ x2
  · by_cases h23 : x2 ≤ x3
    · have h := sorted_to_lock_and_test hm hn hr1.1 h12 h23 hr3.2.1
        hr1.2.2.1 hr1.2.2.2 hr2.2.2.1 hr2.2.2.2 hr3.2.2.1 hr3.2.2.2
        ha1 ha2 ha3 hdet hl hzx hzy hbez
      exact ⟨by rcases h.1 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))), h.2⟩
    · by_cases h13 : x1 ≤ x3
      · have h := sorted_to_lock_and_test (p := p - q) (q := -q) (r := r + q)
          hm hn hr1.1 h13 (by omega) hr2.2.1
          hr1.2.2.1 hr1.2.2.2 hr3.2.2.1 hr3.2.2.2 hr2.2.2.1 hr2.2.2.2
          ha1 ha3 ha2 (by intro h0; exact hdet2 (by omega)) (by omega)
          (by grind) (by grind) (by grind)
        have heq : a1 + a3 + a2 = a1 + a2 + a3 := by omega
        rw [heq] at h
        exact ⟨by rcases h.1 with h1 | h2; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr (Or.inr (Or.inl h2))), h.2⟩
      · have h := sorted_to_lock_and_test (p := -q) (q := p - q) (r := r + q)
          hm hn hr3.1 (by omega) h12 hr2.2.1
          hr3.2.2.1 hr3.2.2.2 hr1.2.2.1 hr1.2.2.2 hr2.2.2.1 hr2.2.2.2
          ha3 ha1 ha2 hdet2 (by omega)
          (by grind) (by grind) (by grind)
        have heq : a3 + a1 + a2 = a1 + a2 + a3 := by omega
        rw [heq] at h
        exact ⟨by rcases h.1 with h1 | h2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))); exact Or.inr (Or.inr (Or.inl h2)), h.2⟩
  · by_cases h13 : x1 ≤ x3
    · have h := sorted_to_lock_and_test (p := q) (q := p) (r := r)
        hm hn hr2.1 (by omega) h13 hr3.2.1
        hr2.2.2.1 hr2.2.2.2 hr1.2.2.1 hr1.2.2.2 hr3.2.2.1 hr3.2.2.2
        ha2 ha1 ha3 (by intro h0; exact hdet (by omega)) (by omega)
        (by grind) (by grind) (by grind)
      have heq : a2 + a1 + a3 = a1 + a2 + a3 := by omega
      rw [heq] at h
      exact ⟨by rcases h.1 with h1 | h2; exact Or.inr (Or.inr (Or.inl h1)); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))), h.2⟩
    · by_cases h23 : x2 ≤ x3
      · have h := sorted_to_lock_and_test (p := q - p) (q := -p) (r := r + p)
          hm hn hr2.1 h23 (by omega) hr1.2.1
          hr2.2.2.1 hr2.2.2.2 hr3.2.2.1 hr3.2.2.2 hr1.2.2.1 hr1.2.2.2
          ha2 ha3 ha1 hdet1 (by omega)
          (by grind) (by grind) (by grind)
        have heq : a2 + a3 + a1 = a1 + a2 + a3 := by omega
        rw [heq] at h
        exact ⟨by rcases h.1 with h1 | h2; exact Or.inr (Or.inr (Or.inr (Or.inl h1))); exact Or.inr (Or.inl h2), h.2⟩
      · have h := sorted_to_lock_and_test (p := -p) (q := q - p) (r := r + p)
          hm hn hr3.1 (show x3 ≤ x2 by omega) (show x2 ≤ x1 by omega) hr1.2.1
          hr3.2.2.1 hr3.2.2.2 hr2.2.2.1 hr2.2.2.2 hr1.2.2.1 hr1.2.2.2
          ha3 ha2 ha1 (by intro h0; exact hdet1 (by omega)) (by omega)
          (by grind) (by grind) (by grind)
        have heq : a3 + a2 + a1 = a1 + a2 + a3 := by omega
        rw [heq] at h
        exact ⟨by rcases h.1 with h1 | h2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1)))); exact Or.inl h2, h.2⟩

theorem cornerEdgeLock_same_VH {m n l1 l2 : Int} {pV pH pC1 pC2 : Int × Int}
    (hm : 2 ≤ m) (_hn : m ≤ n)
    (h1 : CornerEdgeLock m n pV pH pC1 l1)
    (h2 : CornerEdgeLock m n pV pH pC2 l2) : pC1 = pC2 := by
  rcases h1 with ⟨sx1, sy1, hsx1, hsy1, hC1, hV1, _, _, hH1, _, _, _⟩
  rcases h2 with ⟨sx2, sy2, hsx2, hsy2, hC2, hV2, _, _, hH2, _, _, _⟩
  have hsx : sx1 = sx2 := by
    rcases hsx1 with h1 | h1 <;> rcases hsx2 with h2 | h2 <;> subst h1 <;> subst h2 <;> omega
  have hsy : sy1 = sy2 := by
    rcases hsy1 with h1 | h1 <;> rcases hsy2 with h2 | h2 <;> subst h1 <;> subst h2 <;> omega
  rw [hC1, hC2, hsx, hsy]

theorem cornerEdgeLock_same_HC {m n l1 l2 : Int} {pV1 pV2 pH pC : Int × Int}
    (hm : 2 ≤ m) (_hn : m ≤ n) (hne : pV1 ≠ pV2)
    (h1 : CornerEdgeLock m n pV1 pH pC l1)
    (h2 : CornerEdgeLock m n pV2 pH pC l2) : l1 ≠ l2 := by
  rcases h1 with ⟨sx1, sy1, hsx1, hsy1, hC1, hV1x, _, _, _, hH1a, hH1b, hl1⟩
  rcases h2 with ⟨sx2, sy2, hsx2, hsy2, hC2, hV2x, _, _, _, _, _, hl2⟩
  have hC1x : pC.1 = sx1 * m := congrArg Prod.fst hC1
  have hC2x : pC.1 = sx2 * m := congrArg Prod.fst hC2
  have hC1y : pC.2 = sy1 * n := congrArg Prod.snd hC1
  have hC2y : pC.2 = sy2 * n := congrArg Prod.snd hC2
  have hsx : sx1 = sx2 := by
    rcases hsx1 with h1 | h1 <;> rcases hsx2 with h2 | h2 <;> subst h1 <;> subst h2 <;> omega
  have hsy : sy1 = sy2 := by
    rcases hsy1 with h1 | h1 <;> rcases hsy2 with h2 | h2 <;> subst h1 <;> subst h2 <;> omega
  subst hsx; subst hsy
  have hy_ne : pV1.2 ≠ pV2.2 := by
    intro heq
    apply hne
    cases pV1; cases pV2
    dsimp at hV1x hV2x heq
    congr 1; omega
  have hpos : 0 < m - sx1 * pH.1 := by
    rcases hsx1 with h | h <;> subst h <;> omega
  have hdiff : sy1 * pV1.2 ≠ sy1 * pV2.2 := by
    rcases hsy1 with h | h <;> subst h <;> omega
  intro hleq
  have hmul : (m - sx1 * pH.1) * (n - sy1 * pV1.2) = (m - sx1 * pH.1) * (n - sy1 * pV2.2) := by omega
  have hsub : (m - sx1 * pH.1) * ((n - sy1 * pV1.2) - (n - sy1 * pV2.2)) = 0 := by grind
  rcases Int.mul_eq_zero.1 hsub with h | h
  · omega
  · omega

theorem cornerEdgeLock_same_VC {m n l1 l2 : Int} {pV pH1 pH2 pC : Int × Int}
    (hm : 2 ≤ m) (_hn : m ≤ n) (hne : pH1 ≠ pH2)
    (h1 : CornerEdgeLock m n pV pH1 pC l1)
    (h2 : CornerEdgeLock m n pV pH2 pC l2) : l1 ≠ l2 := by
  rcases h1 with ⟨sx1, sy1, hsx1, hsy1, hC1, _, hV1a, hV1b, hH1y, _, _, hl1⟩
  rcases h2 with ⟨sx2, sy2, hsx2, hsy2, hC2, _, _, _, hH2y, _, _, hl2⟩
  have hC1x : pC.1 = sx1 * m := congrArg Prod.fst hC1
  have hC2x : pC.1 = sx2 * m := congrArg Prod.fst hC2
  have hC1y : pC.2 = sy1 * n := congrArg Prod.snd hC1
  have hC2y : pC.2 = sy2 * n := congrArg Prod.snd hC2
  have hsx : sx1 = sx2 := by
    rcases hsx1 with h1 | h1 <;> rcases hsx2 with h2 | h2 <;> subst h1 <;> subst h2 <;> omega
  have hsy : sy1 = sy2 := by
    rcases hsy1 with h1 | h1 <;> rcases hsy2 with h2 | h2 <;> subst h1 <;> subst h2 <;> omega
  subst hsx; subst hsy
  have hx_ne : pH1.1 ≠ pH2.1 := by
    intro heq
    apply hne
    cases pH1; cases pH2
    dsimp at hH1y hH2y heq
    congr 1; omega
  have hpos : 0 < n - sy1 * pV.2 := by
    rcases hsy1 with h | h <;> subst h <;> omega
  have hdiff : sx1 * pH1.1 ≠ sx1 * pH2.1 := by
    rcases hsx1 with h | h <;> subst h <;> omega
  intro hleq
  have hmul : (m - sx1 * pH1.1) * (n - sy1 * pV.2) = (m - sx1 * pH2.1) * (n - sy1 * pV.2) := by omega
  have hsub : ((m - sx1 * pH1.1) - (m - sx1 * pH2.1)) * (n - sy1 * pV.2) = 0 := by grind
  rcases Int.mul_eq_zero.1 hsub with h | h
  · omega
  · omega

theorem cornerEdgeLock_type_bounds {m n l : Int} {pV pH pC : Int × Int}
    (h : CornerEdgeLock m n pV pH pC l) :
    (pV.1 = m ∨ pV.1 = -m) ∧ -n < pV.2 ∧ pV.2 < n ∧
    -m < pH.1 ∧ pH.1 < m ∧ (pH.2 = n ∨ pH.2 = -n) ∧
    (pC.1 = m ∨ pC.1 = -m) ∧ (pC.2 = n ∨ pC.2 = -n) := by
  rcases h with ⟨sx, sy, hsx, hsy, hC, hV1, hV2, hV3, hH1, hH2, hH3, _⟩
  have hC1 : pC.1 = sx * m := congrArg Prod.fst hC
  have hC2 : pC.2 = sy * n := congrArg Prod.snd hC
  refine ⟨?_, hV2, hV3, hH2, hH3, ?_, ?_, ?_⟩
  · rcases hsx with h | h <;> subst h <;> omega
  · rcases hsy with h | h <;> subst h <;> omega
  · rcases hsx with h | h <;> subst h <;> omega
  · rcases hsy with h | h <;> subst h <;> omega

/-- Core rigidity: two distinct 3-support minimal zero-sum triples above 4mn - 2m
    sharing two vectors can never have equal length. -/
theorem two_cornerEdgePerm_sharing_two_ne_length {m n l1 l2 : Int}
    {p1 p2 p3 p4 : Int × Int}
    (hm : 2 ≤ m) (hn : m ≤ n)
    (hne34 : p3 ≠ p4)
    (h1 : CornerEdgePerm m n p1 p2 p3 l1)
    (h2 : CornerEdgePerm m n p1 p2 p4 l2) :
    l1 ≠ l2 := by
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2
  · exact False.elim (hne34 (cornerEdgeLock_same_VH hm hn h1 h2))
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · exact cornerEdgeLock_same_VC hm hn hne34 h1 h2
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · exact False.elim (hne34 (cornerEdgeLock_same_VH hm hn h1 h2))
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · exact cornerEdgeLock_same_VC hm hn hne34 h1 h2
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · exact cornerEdgeLock_same_HC hm hn hne34 h1 h2
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · have t1 := cornerEdgeLock_type_bounds h1; have t2 := cornerEdgeLock_type_bounds h2; omega
  · exact cornerEdgeLock_same_HC hm hn hne34 h1 h2

theorem test_to_minZeroSum3_witness {m n l : Int} (hm : 2 ≤ m) (hn : m ≤ n)
    (hl : 4 * m * n - 2 * m < l) (ht : Test m n l) :
    ∃ i j a b c : Int,
      0 < i ∧ 0 < j ∧ i < 2 * m ∧ j < 2 * n ∧ i * j < 2 * m ∧
      l = 4 * m * n - i * j ∧
      a = n * (2 * m - i) ∧ b = m * (2 * n - j) ∧ c = n * i + m * j - i * j ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧
      InRect m n (-m) (n - j) ∧ InRect m n (m - i) (-n) ∧ InRect m n m n ∧
      (-m, n - j) ≠ (m - i, -n) ∧ (m - i, -n) ≠ (m, n) ∧ (m, n) ≠ (-m, n - j) ∧
      ZeroSum3 (-m) (n - j) (m - i) (-n) m n a b c ∧
      Minimal3 (-m) (n - j) (m - i) (-n) m n a b c := by
  rcases ht with ⟨i, j, p, q, r, hi, hj, heq, H⟩
  have hij : i * j < 2 * m := by grind
  have s := Int.mul_pos hi hj
  have hi_le : i ≤ i * j := Int.le_of_dvd s ⟨j, rfl⟩
  have hj_le : j ≤ i * j := Int.le_of_dvd s ⟨i, Int.mul_comm _ _⟩
  have A : 0 < n * (2 * m - i) := Int.mul_pos (by omega) (by omega)
  have B : 0 < m * (2 * n - j) := Int.mul_pos (by omega) (by omega)
  have C : 0 < n * i + m * j - i * j := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ i by omega) (show 0 ≤ n by omega)
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) (show 0 ≤ m by omega)
    omega
  have hd : 0 < (-m) * (-n) - (m - i) * (n - j) := by grind
  refine ⟨i, j, n * (2 * m - i), m * (2 * n - j), n * i + m * j - i * j,
    hi, hj, by omega, by omega, hij, by grind, rfl, rfl, rfl, A, B, C,
    ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega⟩,
    ?_, ?_, ?_, ⟨by grind, by grind⟩, ?_⟩
  · intro heq'; have := congrArg Prod.fst heq'; omega
  · intro heq'; have := congrArg Prod.snd heq'; omega
  · intro heq'; have := congrArg Prod.fst heq'; omega
  · intro b1 b2 b3 hb1l hb1r hb2l hb2r hb3l hb3r hbpos ⟨hbzx, hbzy⟩
    let a := n * (2 * m - i)
    let b := m * (2 * n - j)
    let c := n * i + m * j - i * j
    have hdet : (-m) * (-n) - (m - i) * (n - j) = c := by grind
    have h1c : b1 * c = a * b3 := by
      have hsub : (b1 * c - a * b3) * c = 0 := by grind
      rcases Int.mul_eq_zero.1 hsub with h0 | h0 <;> omega
    have h2c : b2 * c = b * b3 := by
      have hsub : (b2 * c - b * b3) * c = 0 := by grind
      rcases Int.mul_eq_zero.1 hsub with h0 | h0 <;> omega
    have h12 : b1 * b = a * b2 := by
      have hsub : (b1 * b - a * b2) * c = 0 := by grind
      rcases Int.mul_eq_zero.1 hsub with h0 | h0 <;> omega
    let k : Int := p * b1 + q * b2 + r * (b1 + b2 + b3)
    have hbez : p * a + q * b + r * (a + b + c) = 1 := by
      have hsum : a + b + c = l := by grind
      rw [hsum]; exact H
    have hk1 : b1 = k * a := by
      have h1 : b1 = b1 * (p * a + q * b + r * (a + b + c)) := by rw [hbez]; omega
      dsimp [k]; grind
    have hk2 : b2 = k * b := by
      have h2 : b2 = b2 * (p * a + q * b + r * (a + b + c)) := by rw [hbez]; omega
      dsimp [k]; grind
    have hk3 : b3 = k * c := by
      have h3 : b3 = b3 * (p * a + q * b + r * (a + b + c)) := by rw [hbez]; omega
      dsimp [k]; grind
    have hkpos : 0 < k := Int.pos_of_mul_pos_left (show 0 < k * (a + b + c) by grind) (by omega)
    have hkle : k ≤ 1 := by
      by_cases h2 : 2 ≤ k
      · have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ a by omega); omega
      · omega
    have hkeq : k = 1 := by omega
    rw [hkeq] at hk1 hk2 hk3; omega

theorem test_to_minZeroSum3 {m n l : Int} (hm : 2 ≤ m) (hn : m ≤ n)
    (hl : 4 * m * n - 2 * m < l) (ht : Test m n l) : MinZeroSum3 m n l := by
  obtain ⟨i, j, a, b, c, _, _, _, _, _, heq, ha, hb, hc, ha0, hb0, hc0,
    hr1, hr2, hr3, hne1, hne2, hne3, hz, hmin⟩ := test_to_minZeroSum3_witness hm hn hl ht
  exact ⟨-m, n - j, m - i, -n, m, n, a, b, c, hr1, hr2, hr3, hne1, hne2, hne3,
    ha0, hb0, hc0, by grind, hz, hmin⟩

theorem climb_test {m n l : Int} (hm : 2 ≤ m) (hn : m ≤ n)
    (hl : 4 * m * n - 2 * m < l) (t : Test m n l) :
    ∃ L, 4 * m * n - 2 * m < L ∧ Test m n L ∧ ∀ k, Test m n k → k ≤ L := by
  by_cases h : ∃ k, l < k ∧ Test m n k
  · obtain ⟨k, hk, tk⟩ := h
    exact climb_test hm hn (by omega) tk
  · refine ⟨l, hl, t, fun k tk => ?_⟩
    by_cases e : l < k
    · exact False.elim (h ⟨k, e, tk⟩)
    · omega
termination_by (4 * m * n - l).toNat
decreasing_by
  obtain ⟨i, j, _, _, _, hi, hj, heq, _⟩ := tk
  have h4mn : 2 * m * (2 * n) = 4 * m * n := by grind
  have := Int.mul_pos hi hj
  omega

theorem sharp_davenport3 {m n : Int} (hm : 2 ≤ m) (hn : m ≤ n) :
    ∃ L i0 j0 : Int,
      4 * m * n - 2 * m < L ∧
      AdmissiblePair m n i0 j0 ∧
      L = 4 * m * n - i0 * j0 ∧
      Test m n L ∧
      MinZeroSum3 m n L ∧
      (∀ k, MinZeroSum3 m n k → k ≤ L) ∧
      (∀ i j, AdmissiblePair m n i j → i0 * j0 ≤ i * j) := by
  have hbase : Test m n (4 * m * n - 2 * m + 1) :=
    ⟨2 * m - 1, 1, 0, -2, 1, by omega, by omega, by grind, by grind⟩
  obtain ⟨L, hL, hT, hmaxT⟩ := climb_test hm hn (by omega) hbase
  obtain ⟨i0, j0, hadm, hLeq⟩ := test_iff_spectrumTest.1 hT
  refine ⟨L, i0, j0, hL, hadm, hLeq, hT, test_to_minZeroSum3 hm hn hL hT, ?_, ?_⟩
  · intro k hk
    by_cases hgt : 4 * m * n - 2 * m < k
    · rcases hk with ⟨x1, y1, x2, y2, x3, y3, a1, a2, a3,
        hr1, hr2, hr3, _, _, _, ha1, ha2, ha3, heq, hz, hmin⟩
      rw [heq] at hgt ⊢
      exact hmaxT _ (min3_gt_threshold_lock hm hn hr1 hr2 hr3 ha1 ha2 ha3 hz hmin hgt).2
    · omega
  · intro i j hij
    have hle := hmaxT (4 * m * n - i * j) (test_iff_spectrumTest.2 ⟨i, j, hij, rfl⟩)
    omega

end Part2_2D

/-! ### Part 3: Exact 2D Rectangular Support-4 Davenport Theorem (`D^(4)(R) = D^(3)(R) - 1`) -/

namespace Part3_2D_Support4

open Part2_2D

def ZeroSum4_2D (x1 y1 x2 y2 x3 y3 x4 y4 a1 a2 a3 a4 : Int) : Prop :=
  a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 = 0 ∧
  a1 * y1 + a2 * y2 + a3 * y3 + a4 * y4 = 0

def Minimal4_2D (x1 y1 x2 y2 x3 y3 x4 y4 a1 a2 a3 a4 : Int) : Prop :=
  ∀ b1 b2 b3 b4 : Int,
    0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 → 0 ≤ b4 → b4 ≤ a4 →
    0 < b1 + b2 + b3 + b4 →
    ZeroSum4_2D x1 y1 x2 y2 x3 y3 x4 y4 b1 b2 b3 b4 →
    b1 = a1 ∧ b2 = a2 ∧ b3 = a3 ∧ b4 = a4

def MinZeroSum4_2D (m n l : Int) : Prop :=
  ∃ x1 y1 x2 y2 x3 y3 x4 y4 a1 a2 a3 a4 : Int,
    InRect m n x1 y1 ∧ InRect m n x2 y2 ∧ InRect m n x3 y3 ∧ InRect m n x4 y4 ∧
    (x1, y1) ≠ (x2, y2) ∧ (x1, y1) ≠ (x3, y3) ∧ (x1, y1) ≠ (x4, y4) ∧
    (x2, y2) ≠ (x3, y3) ∧ (x2, y2) ≠ (x4, y4) ∧ (x3, y3) ≠ (x4, y4) ∧
    0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < a4 ∧
    l = a1 + a2 + a3 + a4 ∧
    ZeroSum4_2D x1 y1 x2 y2 x3 y3 x4 y4 a1 a2 a3 a4 ∧
    Minimal4_2D x1 y1 x2 y2 x3 y3 x4 y4 a1 a2 a3 a4

/-! #### 3.1: 1D 4-support collinear bound (`≤ 6M - 4`) -/

theorem min1D_4_pos3_neg1 {M c1 c2 c3 c4 a1 a2 a3 a4 : Int}
    (hc1 : 0 < c1) (hc1M : c1 ≤ M) (hc2 : 0 < c2) (hc2M : c2 ≤ M)
    (hc3 : 0 < c3) (hc3M : c3 ≤ M) (hc4 : 0 < c4) (hc4M : c4 ≤ M)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (_ha4 : 0 < a4)
    (hsum : a1 * c1 + a2 * c2 + a3 * c3 = a4 * c4)
    (hmin : ∀ b1 b2 b3 b4 : Int,
      0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 → 0 ≤ b4 → b4 ≤ a4 →
      0 < b1 + b2 + b3 + b4 → b1 * c1 + b2 * c2 + b3 * c3 = b4 * c4 →
      b1 = a1 ∧ b2 = a2 ∧ b3 = a3 ∧ b4 = a4) :
    a1 + a2 + a3 + a4 ≤ 6 * M - 4 := by
  have ha1_lt : a1 < c4 := by
    by_cases h : c4 ≤ a1
    · have h1 := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ c1 by omega)
      have h2 := Int.mul_pos ha2 hc2
      have h3 := Int.mul_pos ha3 hc3
      have h4 : c1 * c4 < a4 * c4 := by rw [Int.mul_comm c1 c4]; omega
      have h5 := Int.lt_of_mul_lt_mul_right h4 (by omega)
      have hm := hmin c4 0 0 c1 (by omega) h (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by grind)
      omega
    · omega
  have ha2_lt : a2 < c4 := by
    by_cases h : c4 ≤ a2
    · have h1 := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ c2 by omega)
      have h2 := Int.mul_pos ha1 hc1
      have h3 := Int.mul_pos ha3 hc3
      have h4 : c2 * c4 < a4 * c4 := by rw [Int.mul_comm c2 c4]; omega
      have h5 := Int.lt_of_mul_lt_mul_right h4 (by omega)
      have hm := hmin 0 c4 0 c2 (by omega) (by omega) (by omega) h (by omega) (by omega)
        (by omega) (by omega) (by omega) (by grind)
      omega
    · omega
  have ha3_lt : a3 < c4 := by
    by_cases h : c4 ≤ a3
    · have h1 := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ c3 by omega)
      have h2 := Int.mul_pos ha1 hc1
      have h3 := Int.mul_pos ha2 hc2
      have h4 : c3 * c4 < a4 * c4 := by rw [Int.mul_comm c3 c4]; omega
      have h5 := Int.lt_of_mul_lt_mul_right h4 (by omega)
      have hm := hmin 0 0 c4 c3 (by omega) (by omega) (by omega) (by omega) (by omega) h
        (by omega) (by omega) (by omega) (by grind)
      omega
    · omega
  have ha4_lt : a4 < 3 * M := by
    have h1 := Int.mul_le_mul (show a1 ≤ c4 - 1 by omega) hc1M (by omega) (by omega)
    have h2 := Int.mul_le_mul (show a2 ≤ c4 - 1 by omega) hc2M (by omega) (by omega)
    have h3 := Int.mul_le_mul (show a3 ≤ c4 - 1 by omega) hc3M (by omega) (by omega)
    have h4 : a4 * c4 < (3 * M) * c4 := by
      have : (c4 - 1) * M + (c4 - 1) * M + (c4 - 1) * M = (3 * M) * c4 - 3 * M := by grind
      omega
    exact Int.lt_of_mul_lt_mul_right h4 (by omega)
  omega

theorem min1D_4_pos2_neg2 {M c1 c2 c3 c4 a1 a2 a3 a4 : Int}
    (hc1 : 0 < c1) (hc1M : c1 ≤ M) (hc2 : 0 < c2) (hc2M : c2 ≤ M)
    (hc3 : 0 < c3) (hc3M : c3 ≤ M) (hc4 : 0 < c4) (hc4M : c4 ≤ M)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hsum : a1 * c1 + a2 * c2 = a3 * c3 + a4 * c4)
    (hmin : ∀ b1 b2 b3 b4 : Int,
      0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 → 0 ≤ b4 → b4 ≤ a4 →
      0 < b1 + b2 + b3 + b4 → b1 * c1 + b2 * c2 = b3 * c3 + b4 * c4 →
      b1 = a1 ∧ b2 = a2 ∧ b3 = a3 ∧ b4 = a4) :
    a1 + a2 + a3 + a4 ≤ 6 * M - 4 := by
  have h13 : ¬ (c3 ≤ a1 ∧ c1 ≤ a3) := by
    rintro ⟨h1, h3⟩
    have hm := hmin c3 0 c1 0 (by omega) h1 (by omega) (by omega) (by omega) h3
      (by omega) (by omega) (by omega) (by grind)
    omega
  have h14 : ¬ (c4 ≤ a1 ∧ c1 ≤ a4) := by
    rintro ⟨h1, h4⟩
    have hm := hmin c4 0 0 c1 (by omega) h1 (by omega) (by omega) (by omega) (by omega)
      (by omega) h4 (by omega) (by grind)
    omega
  have h23 : ¬ (c3 ≤ a2 ∧ c2 ≤ a3) := by
    rintro ⟨h2, h3⟩
    have hm := hmin 0 c3 c2 0 (by omega) (by omega) (by omega) h2 (by omega) h3
      (by omega) (by omega) (by omega) (by grind)
    omega
  have h24 : ¬ (c4 ≤ a2 ∧ c2 ≤ a4) := by
    rintro ⟨h2, h4⟩
    have hm := hmin 0 c4 0 c2 (by omega) (by omega) (by omega) h2 (by omega) (by omega)
      (by omega) h4 (by omega) (by grind)
    omega
  have ha1_2M : a1 < 2 * M := by
    by_cases h : c3 ≤ a1 ∧ c4 ≤ a1
    · have ha3_lt : a3 < c1 := by omega
      have ha4_lt : a4 < c1 := by omega
      have p1 := Int.mul_le_mul (show a3 ≤ c1 - 1 by omega) hc3M (by omega) (by omega)
      have p2 := Int.mul_le_mul (show a4 ≤ c1 - 1 by omega) hc4M (by omega) (by omega)
      have p3 := Int.mul_pos ha2 hc2
      have p4 : a1 * c1 < (2 * M) * c1 := by
        have : (c1 - 1) * M + (c1 - 1) * M = (2 * M) * c1 - 2 * M := by grind
        omega
      exact Int.lt_of_mul_lt_mul_right p4 (by omega)
    · omega
  have ha2_2M : a2 < 2 * M := by
    by_cases h : c3 ≤ a2 ∧ c4 ≤ a2
    · have ha3_lt : a3 < c2 := by omega
      have ha4_lt : a4 < c2 := by omega
      have p1 := Int.mul_le_mul (show a3 ≤ c2 - 1 by omega) hc3M (by omega) (by omega)
      have p2 := Int.mul_le_mul (show a4 ≤ c2 - 1 by omega) hc4M (by omega) (by omega)
      have p3 := Int.mul_pos ha1 hc1
      have p4 : a2 * c2 < (2 * M) * c2 := by
        have : (c2 - 1) * M + (c2 - 1) * M = (2 * M) * c2 - 2 * M := by grind
        omega
      exact Int.lt_of_mul_lt_mul_right p4 (by omega)
    · omega
  have ha3_2M : a3 < 2 * M := by
    by_cases h : c1 ≤ a3 ∧ c2 ≤ a3
    · have ha1_lt : a1 < c3 := by omega
      have ha2_lt : a2 < c3 := by omega
      have p1 := Int.mul_le_mul (show a1 ≤ c3 - 1 by omega) hc1M (by omega) (by omega)
      have p2 := Int.mul_le_mul (show a2 ≤ c3 - 1 by omega) hc2M (by omega) (by omega)
      have p3 := Int.mul_pos ha4 hc4
      have p4 : a3 * c3 < (2 * M) * c3 := by
        have : (c3 - 1) * M + (c3 - 1) * M = (2 * M) * c3 - 2 * M := by grind
        omega
      exact Int.lt_of_mul_lt_mul_right p4 (by omega)
    · omega
  have ha4_2M : a4 < 2 * M := by
    by_cases h : c1 ≤ a4 ∧ c2 ≤ a4
    · have ha1_lt : a1 < c4 := by omega
      have ha2_lt : a2 < c4 := by omega
      have p1 := Int.mul_le_mul (show a1 ≤ c4 - 1 by omega) hc1M (by omega) (by omega)
      have p2 := Int.mul_le_mul (show a2 ≤ c4 - 1 by omega) hc2M (by omega) (by omega)
      have p3 := Int.mul_pos ha3 hc3
      have p4 : a4 * c4 < (2 * M) * c4 := by
        have : (c4 - 1) * M + (c4 - 1) * M = (2 * M) * c4 - 2 * M := by grind
        omega
      exact Int.lt_of_mul_lt_mul_right p4 (by omega)
    · omega
  by_cases hleft : M ≤ a1 ∨ M ≤ a2
  · rcases hleft with h1 | h2
    · have : a3 < c1 := by omega
      have : a4 < c1 := by omega
      omega
    · have : a3 < c2 := by omega
      have : a4 < c2 := by omega
      omega
  · omega

theorem min1D_4_bound {M x1 x2 x3 x4 a1 a2 a3 a4 : Int}
    (hx1l : -M ≤ x1) (hx1r : x1 ≤ M) (hx1ne : x1 ≠ 0)
    (hx2l : -M ≤ x2) (hx2r : x2 ≤ M) (hx2ne : x2 ≠ 0)
    (hx3l : -M ≤ x3) (hx3r : x3 ≤ M) (hx3ne : x3 ≠ 0)
    (hx4l : -M ≤ x4) (hx4r : x4 ≤ M) (hx4ne : x4 ≠ 0)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hsum : a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 = 0)
    (hmin : ∀ b1 b2 b3 b4 : Int,
      0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 → 0 ≤ b4 → b4 ≤ a4 →
      0 < b1 + b2 + b3 + b4 → b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4 = 0 →
      b1 = a1 ∧ b2 = a2 ∧ b3 = a3 ∧ b4 = a4) :
    a1 + a2 + a3 + a4 ≤ 6 * M - 4 := by
  by_cases s1 : 0 < x1 <;> by_cases s2 : 0 < x2 <;> by_cases s3 : 0 < x3 <;> by_cases s4 : 0 < x4
  · have := Int.mul_pos ha1 s1; have := Int.mul_pos ha2 s2
    have := Int.mul_pos ha3 s3; have := Int.mul_pos ha4 s4; omega
  · exact min1D_4_pos3_neg1 s1 hx1r s2 hx2r s3 hx3r (show 0 < -x4 by omega) (by omega)
      ha1 ha2 ha3 ha4 (by grind (instances := 0)) (fun b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        hmin b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by grind (instances := 0)))
  · have h := min1D_4_pos3_neg1 s1 hx1r s2 hx2r s4 hx4r (show 0 < -x3 by omega) (by omega)
      ha1 ha2 ha4 ha3 (by grind (instances := 0)) (fun b1 b2 b4 b3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hm := hmin b1 b2 b3 b4 h1 h2 h3 h4 h7 h8 h5 h6 (by omega) (by grind (instances := 0))
        exact ⟨hm.1, hm.2.1, hm.2.2.2, hm.2.2.1⟩)
    omega
  · exact min1D_4_pos2_neg2 s1 hx1r s2 hx2r (show 0 < -x3 by omega) (by omega)
      (show 0 < -x4 by omega) (by omega) ha1 ha2 ha3 ha4 (by grind (instances := 0))
      (fun b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        hmin b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by grind (instances := 0)))
  · have h := min1D_4_pos3_neg1 s1 hx1r s3 hx3r s4 hx4r (show 0 < -x2 by omega) (by omega)
      ha1 ha3 ha4 ha2 (by grind (instances := 0)) (fun b1 b3 b4 b2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hm := hmin b1 b2 b3 b4 h1 h2 h7 h8 h3 h4 h5 h6 (by omega) (by grind (instances := 0))
        exact ⟨hm.1, hm.2.2.1, hm.2.2.2, hm.2.1⟩)
    omega
  · have h := min1D_4_pos2_neg2 s1 hx1r s3 hx3r (show 0 < -x2 by omega) (by omega)
      (show 0 < -x4 by omega) (by omega) ha1 ha3 ha2 ha4 (by grind (instances := 0))
      (fun b1 b3 b2 b4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hm := hmin b1 b2 b3 b4 h1 h2 h5 h6 h3 h4 h7 h8 (by omega) (by grind (instances := 0))
        exact ⟨hm.1, hm.2.2.1, hm.2.1, hm.2.2.2⟩)
    omega
  · have h := min1D_4_pos2_neg2 s1 hx1r s4 hx4r (show 0 < -x2 by omega) (by omega)
      (show 0 < -x3 by omega) (by omega) ha1 ha4 ha2 ha3 (by grind (instances := 0))
      (fun b1 b4 b2 b3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hm := hmin b1 b2 b3 b4 h1 h2 h5 h6 h7 h8 h3 h4 (by omega) (by grind (instances := 0))
        exact ⟨hm.1, hm.2.2.2, hm.2.1, hm.2.2.1⟩)
    omega
  · have h := min1D_4_pos3_neg1 (show 0 < -x2 by omega) (by omega) (show 0 < -x3 by omega) (by omega)
      (show 0 < -x4 by omega) (by omega) s1 hx1r ha2 ha3 ha4 ha1 (by grind (instances := 0))
      (fun b2 b3 b4 b1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hm := hmin b1 b2 b3 b4 h7 h8 h1 h2 h3 h4 h5 h6 (by omega) (by grind (instances := 0))
        exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2, hm.1⟩)
    omega
  · have h := min1D_4_pos3_neg1 s2 hx2r s3 hx3r s4 hx4r (show 0 < -x1 by omega) (by omega)
      ha2 ha3 ha4 ha1 (by grind (instances := 0)) (fun b2 b3 b4 b1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hm := hmin b1 b2 b3 b4 h7 h8 h1 h2 h3 h4 h5 h6 (by omega) (by grind (instances := 0))
        exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2, hm.1⟩)
    omega
  · have h := min1D_4_pos2_neg2 s2 hx2r s3 hx3r (show 0 < -x1 by omega) (by omega)
      (show 0 < -x4 by omega) (by omega) ha2 ha3 ha1 ha4 (by grind (instances := 0))
      (fun b2 b3 b1 b4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hm := hmin b1 b2 b3 b4 h5 h6 h1 h2 h3 h4 h7 h8 (by omega) (by grind (instances := 0))
        exact ⟨hm.2.1, hm.2.2.1, hm.1, hm.2.2.2⟩)
    omega
  · have h := min1D_4_pos2_neg2 s2 hx2r s4 hx4r (show 0 < -x1 by omega) (by omega)
      (show 0 < -x3 by omega) (by omega) ha2 ha4 ha1 ha3 (by grind (instances := 0))
      (fun b2 b4 b1 b3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hm := hmin b1 b2 b3 b4 h5 h6 h1 h2 h7 h8 h3 h4 (by omega) (by grind (instances := 0))
        exact ⟨hm.2.1, hm.2.2.2, hm.1, hm.2.2.1⟩)
    omega
  · have h := min1D_4_pos3_neg1 (show 0 < -x1 by omega) (by omega) (show 0 < -x3 by omega) (by omega)
      (show 0 < -x4 by omega) (by omega) s2 hx2r ha1 ha3 ha4 ha2 (by grind (instances := 0))
      (fun b1 b3 b4 b2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hm := hmin b1 b2 b3 b4 h1 h2 h7 h8 h3 h4 h5 h6 (by omega) (by grind (instances := 0))
        exact ⟨hm.1, hm.2.2.1, hm.2.2.2, hm.2.1⟩)
    omega
  · have h := min1D_4_pos2_neg2 s3 hx3r s4 hx4r (show 0 < -x1 by omega) (by omega)
      (show 0 < -x2 by omega) (by omega) ha3 ha4 ha1 ha2 (by grind (instances := 0))
      (fun b3 b4 b1 b2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hm := hmin b1 b2 b3 b4 h5 h6 h7 h8 h1 h2 h3 h4 (by omega) (by grind (instances := 0))
        exact ⟨hm.2.2.1, hm.2.2.2, hm.1, hm.2.1⟩)
    omega
  · have h := min1D_4_pos3_neg1 (show 0 < -x1 by omega) (by omega) (show 0 < -x2 by omega) (by omega)
      (show 0 < -x4 by omega) (by omega) s3 hx3r ha1 ha2 ha4 ha3 (by grind (instances := 0))
      (fun b1 b2 b4 b3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hm := hmin b1 b2 b3 b4 h1 h2 h3 h4 h7 h8 h5 h6 (by omega) (by grind (instances := 0))
        exact ⟨hm.1, hm.2.1, hm.2.2.2, hm.2.2.1⟩)
    omega
  · exact min1D_4_pos3_neg1 (show 0 < -x1 by omega) (by omega) (show 0 < -x2 by omega) (by omega)
      (show 0 < -x3 by omega) (by omega) s4 hx4r ha1 ha2 ha3 ha4 (by grind (instances := 0))
      (fun b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        hmin b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 h9 (by grind (instances := 0)))
  · have p1 := Int.mul_pos ha1 (show 0 < -x1 by omega)
    have p2 := Int.mul_pos ha2 (show 0 < -x2 by omega)
    have p3 := Int.mul_pos ha3 (show 0 < -x3 by omega)
    have p4 := Int.mul_pos ha4 (show 0 < -x4 by omega)
    grind (instances := 0)

theorem collinear4_2d_le_threshold {m n x1 y1 x2 y2 x3 y3 x4 y4 a1 a2 a3 a4 : Int}
    (hm : 2 ≤ m) (hn : m ≤ n)
    (hr1 : InRect m n x1 y1) (hr2 : InRect m n x2 y2)
    (hr3 : InRect m n x3 y3) (hr4 : InRect m n x4 y4)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hz : ZeroSum4_2D x1 y1 x2 y2 x3 y3 x4 y4 a1 a2 a3 a4)
    (hmin : Minimal4_2D x1 y1 x2 y2 x3 y3 x4 y4 a1 a2 a3 a4)
    (hd12 : x1 * y2 - x2 * y1 = 0) (hd13 : x1 * y3 - x3 * y1 = 0) (hd14 : x1 * y4 - x4 * y1 = 0) :
    a1 + a2 + a3 + a4 ≤ 4 * m * n - 2 * m := by
  have hnz1 : x1 ≠ 0 ∨ y1 ≠ 0 := by
    by_cases hx : x1 = 0
    · by_cases hy : y1 = 0
      · have := hmin 1 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) ⟨by grind, by grind⟩; omega
      · exact Or.inr hy
    · exact Or.inl hx
  have hnz2 : x2 ≠ 0 ∨ y2 ≠ 0 := by
    by_cases hx : x2 = 0
    · by_cases hy : y2 = 0
      · have := hmin 0 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) ⟨by grind, by grind⟩; omega
      · exact Or.inr hy
    · exact Or.inl hx
  have hnz3 : x3 ≠ 0 ∨ y3 ≠ 0 := by
    by_cases hx : x3 = 0
    · by_cases hy : y3 = 0
      · have := hmin 0 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) ⟨by grind, by grind⟩; omega
      · exact Or.inr hy
    · exact Or.inl hx
  have hnz4 : x4 ≠ 0 ∨ y4 ≠ 0 := by
    by_cases hx : x4 = 0
    · by_cases hy : y4 = 0
      · have := hmin 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) ⟨by grind, by grind⟩; omega
      · exact Or.inr hy
    · exact Or.inl hx
  have hbound : 6 * n - 4 ≤ 4 * m * n - 2 * m := by
    have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) (show 0 ≤ 2 * n - 1 by omega)
    grind
  obtain ⟨hzx, hzy⟩ := hz
  rcases hnz1 with hx1 | hy1
  · have hx2 : x2 ≠ 0 := by
      intro h0; rw [h0] at hd12
      rcases Int.mul_eq_zero.1 (show x1 * y2 = 0 by omega) with h | h
      · exact hx1 h
      · rcases hnz2 with h2 | h2
        · exact h2 h0
        · exact h2 h
    have hx3 : x3 ≠ 0 := by
      intro h0; rw [h0] at hd13
      rcases Int.mul_eq_zero.1 (show x1 * y3 = 0 by omega) with h | h
      · exact hx1 h
      · rcases hnz3 with h3 | h3
        · exact h3 h0
        · exact h3 h
    have hx4 : x4 ≠ 0 := by
      intro h0; rw [h0] at hd14
      rcases Int.mul_eq_zero.1 (show x1 * y4 = 0 by omega) with h | h
      · exact hx1 h
      · rcases hnz4 with h4 | h4
        · exact h4 h0
        · exact h4 h
    have h1d := min1D_4_bound hr1.1 hr1.2.1 hx1 hr2.1 hr2.2.1 hx2 hr3.1 hr3.2.1 hx3 hr4.1 hr4.2.1 hx4
      ha1 ha2 ha3 ha4 hzx (fun b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hby : x1 * (b1 * y1 + b2 * y2 + b3 * y3 + b4 * y4) = 0 := by
          grind (instances := 0)
        rcases Int.mul_eq_zero.1 hby with h | h
        · exact False.elim (hx1 h)
        · exact hmin b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⟨h10, h⟩)
    omega
  · have hy2 : y2 ≠ 0 := by
      intro h0; rw [h0] at hd12
      rcases Int.mul_eq_zero.1 (show x2 * y1 = 0 by omega) with h | h
      · rcases hnz2 with h2 | h2
        · exact h2 h
        · exact h2 h0
      · exact hy1 h
    have hy3 : y3 ≠ 0 := by
      intro h0; rw [h0] at hd13
      rcases Int.mul_eq_zero.1 (show x3 * y1 = 0 by omega) with h | h
      · rcases hnz3 with h3 | h3
        · exact h3 h
        · exact h3 h0
      · exact hy1 h
    have hy4 : y4 ≠ 0 := by
      intro h0; rw [h0] at hd14
      rcases Int.mul_eq_zero.1 (show x4 * y1 = 0 by omega) with h | h
      · rcases hnz4 with h4 | h4
        · exact h4 h
        · exact h4 h0
      · exact hy1 h
    have h1d := min1D_4_bound hr1.2.2.1 hr1.2.2.2 hy1 hr2.2.2.1 hr2.2.2.2 hy2
      hr3.2.2.1 hr3.2.2.2 hy3 hr4.2.2.1 hr4.2.2.2 hy4
      ha1 ha2 ha3 ha4 hzy (fun b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have hbx : y1 * (b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4) = 0 := by
          grind (instances := 0)
        rcases Int.mul_eq_zero.1 hbx with h | h
        · exact False.elim (hy1 h)
        · exact hmin b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⟨h, h10⟩)
    omega

/-! #### 3.2: 2-support bound and 4-ratio min/max extraction -/

theorem min2_2d_le_2n {m n x1 y1 x2 y2 b1 b2 : Int}
    (hm : 2 ≤ m) (hn : m ≤ n)
    (hr1 : InRect m n x1 y1) (hr2 : InRect m n x2 y2)
    (hnz1 : x1 ≠ 0 ∨ y1 ≠ 0)
    (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hzx : b1 * x1 + b2 * x2 = 0) (hzy : b1 * y1 + b2 * y2 = 0)
    (hmin : ∀ c1 c2 : Int, 0 ≤ c1 → c1 ≤ b1 → 0 ≤ c2 → c2 ≤ b2 →
      0 < c1 + c2 → c1 * x1 + c2 * x2 = 0 → c1 * y1 + c2 * y2 = 0 →
      c1 = b1 ∧ c2 = b2) :
    b1 + b2 ≤ 4 * m * n - 2 * m := by
  have hg1 : Int.gcd b1 b2 = 1 := by
    let g := Int.gcd b1 b2
    obtain ⟨c1, hc1⟩ := Int.gcd_dvd_left b1 b2
    obtain ⟨c2, hc2⟩ := Int.gcd_dvd_right b1 b2
    have hc1' : b1 = (g : Int) * c1 := hc1
    have hc2' : b2 = (g : Int) * c2 := hc2
    have hgpos : 0 < g := by
      by_cases h0 : g = 0
      · rw [h0] at hc1'; omega
      · omega
    have hc1p : 0 < c1 := Int.pos_of_mul_pos_right (show 0 < (g : Int) * c1 by omega) (by omega)
    have hc2p : 0 < c2 := Int.pos_of_mul_pos_right (show 0 < (g : Int) * c2 by omega) (by omega)
    have hc1le : c1 ≤ b1 := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (g : Int) by omega) (show 0 ≤ c1 by omega); omega
    have hc2le : c2 ≤ b2 := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (g : Int) by omega) (show 0 ≤ c2 by omega); omega
    have hczx : c1 * x1 + c2 * x2 = 0 := by
      rcases Int.mul_eq_zero.1 (show (g : Int) * (c1 * x1 + c2 * x2) = 0 by grind (instances := 0)) with h | h
      · omega
      · exact h
    have hczy : c1 * y1 + c2 * y2 = 0 := by
      rcases Int.mul_eq_zero.1 (show (g : Int) * (c1 * y1 + c2 * y2) = 0 by grind (instances := 0)) with h | h
      · omega
      · exact h
    have heq := hmin c1 c2 (by omega) hc1le (by omega) hc2le (by omega) hczx hczy
    have h1 : (g : Int) * c1 = 1 * c1 := by omega
    have hsub : ((g : Int) - 1) * c1 = 0 := by grind (instances := 0)
    rcases Int.mul_eq_zero.1 hsub with h | h <;> omega
  have hcop := (int_gcd_eq_one_iff b1 b2).1 hg1
  have hcop' : ∃ u v : Int, u * b2 + v * b1 = 1 := by
    rcases hcop with ⟨u, v, huv⟩; exact ⟨v, u, by grind (instances := 0)⟩
  have h2n : 2 * n ≤ 4 * m * n - 2 * m := by
    have p := Int.mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) (show 0 ≤ 2 * n - 1 by omega)
    grind (instances := 0)
  rcases hr1 with ⟨hx1l, hx1r, hy1l, hy1r⟩
  rcases hr2 with ⟨hx2l, hx2r, hy2l, hy2r⟩
  rcases hnz1 with hx1 | hy1
  · have hx2 : x2 ≠ 0 := by
      intro h0; rw [h0] at hzx
      rcases Int.mul_eq_zero.1 (show b1 * x1 = 0 by omega) with h | h
      · omega
      · exact hx1 h
    have hd1 : b1 ∣ x2 := int_dvd_of_dvd_mul_coprime hcop' ⟨-x1, by grind (instances := 0)⟩
    have hd2 : b2 ∣ x1 := int_dvd_of_dvd_mul_coprime hcop ⟨-x2, by grind (instances := 0)⟩
    have hb1le : b1 ≤ m := by
      by_cases hp : 0 < x2
      · have := Int.le_of_dvd hp hd1; omega
      · have := Int.le_of_dvd (show 0 < -x2 by omega) (Int.dvd_neg.2 hd1); omega
    have hb2le : b2 ≤ m := by
      by_cases hp : 0 < x1
      · have := Int.le_of_dvd hp hd2; omega
      · have := Int.le_of_dvd (show 0 < -x1 by omega) (Int.dvd_neg.2 hd2); omega
    omega
  · have hy2 : y2 ≠ 0 := by
      intro h0; rw [h0] at hzy
      rcases Int.mul_eq_zero.1 (show b1 * y1 = 0 by omega) with h | h
      · omega
      · exact hy1 h
    have hd1 : b1 ∣ y2 := int_dvd_of_dvd_mul_coprime hcop' ⟨-y1, by grind (instances := 0)⟩
    have hd2 : b2 ∣ y1 := int_dvd_of_dvd_mul_coprime hcop ⟨-y2, by grind (instances := 0)⟩
    have hb1le : b1 ≤ n := by
      by_cases hp : 0 < y2
      · have := Int.le_of_dvd hp hd1; omega
      · have := Int.le_of_dvd (show 0 < -y2 by omega) (Int.dvd_neg.2 hd1); omega
    have hb2le : b2 ≤ n := by
      by_cases hp : 0 < y1
      · have := Int.le_of_dvd hp hd2; omega
      · have := Int.le_of_dvd (show 0 < -y1 by omega) (Int.dvd_neg.2 hd2); omega
    omega

theorem ratio_trans {w1 a1 w2 a2 w3 a3 : Int}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (h12 : w1 * a2 ≤ w2 * a1) (h23 : w2 * a3 ≤ w3 * a2) :
    w1 * a3 ≤ w3 * a1 := by
  have p1 := Int.mul_le_mul_of_nonneg_right h12 (show 0 ≤ a3 by omega)
  have p2 := Int.mul_le_mul_of_nonneg_right h23 (show 0 ≤ a1 by omega)
  have hmul : (w1 * a3) * a2 ≤ (w3 * a1) * a2 := by grind
  exact Int.le_of_mul_le_mul_right hmul ha2

theorem min_ratio2 {w1 a1 w2 a2 : Int} (ha1 : 0 < a1) (ha2 : 0 < a2) :
    ∃ wm am : Int, ((wm = w1 ∧ am = a1) ∨ (wm = w2 ∧ am = a2)) ∧
      0 < am ∧ wm * a1 ≤ w1 * am ∧ wm * a2 ≤ w2 * am := by
  by_cases h : w1 * a2 ≤ w2 * a1
  · exact ⟨w1, a1, Or.inl ⟨rfl, rfl⟩, ha1, by omega, h⟩
  · exact ⟨w2, a2, Or.inr ⟨rfl, rfl⟩, ha2, by omega, by omega⟩

theorem max_ratio2 {w1 a1 w2 a2 : Int} (ha1 : 0 < a1) (ha2 : 0 < a2) :
    ∃ wM aM : Int, ((wM = w1 ∧ aM = a1) ∨ (wM = w2 ∧ aM = a2)) ∧
      0 < aM ∧ w1 * aM ≤ wM * a1 ∧ w2 * aM ≤ wM * a2 := by
  by_cases h : w2 * a1 ≤ w1 * a2
  · exact ⟨w1, a1, Or.inl ⟨rfl, rfl⟩, ha1, by omega, h⟩
  · exact ⟨w2, a2, Or.inr ⟨rfl, rfl⟩, ha2, by omega, by omega⟩

theorem min_max_ratio4 {w1 w2 w3 w4 a1 a2 a3 a4 : Int}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hw3 : w3 ≠ 0) (hw4 : w4 = 0) :
    ∃ wp ap wq aq : Int,
      ((wp = w1 ∧ ap = a1) ∨ (wp = w2 ∧ ap = a2) ∨ (wp = w3 ∧ ap = a3) ∨ (wp = w4 ∧ ap = a4)) ∧
      ((wq = w1 ∧ aq = a1) ∨ (wq = w2 ∧ aq = a2) ∨ (wq = w3 ∧ aq = a3) ∨ (wq = w4 ∧ aq = a4)) ∧
      0 < ap ∧ 0 < aq ∧ wp * aq < wq * ap ∧
      wp * a1 ≤ w1 * ap ∧ wp * a2 ≤ w2 * ap ∧ wp * a3 ≤ w3 * ap ∧ wp * a4 ≤ w4 * ap ∧
      w1 * aq ≤ wq * a1 ∧ w2 * aq ≤ wq * a2 ∧ w3 * aq ≤ wq * a3 ∧ w4 * aq ≤ wq * a4 := by
  obtain ⟨m12, am12, hm12, ham12, h12a, h12b⟩ := min_ratio2 ha1 ha2
  obtain ⟨m34, am34, hm34, ham34, h34a, h34b⟩ := min_ratio2 ha3 ha4
  obtain ⟨wp, ap, hwp, hap, hpa, hpb⟩ := min_ratio2 ham12 ham34
  obtain ⟨M12, aM12, hM12, haM12, H12a, H12b⟩ := max_ratio2 ha1 ha2
  obtain ⟨M34, aM34, hM34, haM34, H34a, H34b⟩ := max_ratio2 ha3 ha4
  obtain ⟨wq, aq, hwq, haq, Hqa, Hqb⟩ := max_ratio2 haM12 haM34
  have hp1 : wp * a1 ≤ w1 * ap := ratio_trans hap ham12 ha1 hpa h12a
  have hp2 : wp * a2 ≤ w2 * ap := ratio_trans hap ham12 ha2 hpa h12b
  have hp3 : wp * a3 ≤ w3 * ap := ratio_trans hap ham34 ha3 hpb h34a
  have hp4 : wp * a4 ≤ w4 * ap := ratio_trans hap ham34 ha4 hpb h34b
  have hq1 : w1 * aq ≤ wq * a1 := ratio_trans ha1 haM12 haq H12a Hqa
  have hq2 : w2 * aq ≤ wq * a2 := ratio_trans ha2 haM12 haq H12b Hqa
  have hq3 : w3 * aq ≤ wq * a3 := ratio_trans ha3 haM34 haq H34a Hqb
  have hq4 : w4 * aq ≤ wq * a4 := ratio_trans ha4 haM34 haq H34b Hqb
  have hle : wp * aq ≤ wq * ap := ratio_trans hap ha4 haq hp4 hq4
  have hlt : wp * aq < wq * ap := by
    by_cases heq : wp * aq = wq * ap
    · have h4a := Int.mul_le_mul_of_nonneg_right hp4 (show 0 ≤ aq by omega)
      have h4b := Int.mul_le_mul_of_nonneg_right hq4 (show 0 ≤ ap by omega)
      have h4z1 : w4 * ap * aq = 0 := by rw [hw4]; simp
      have h4z2 : w4 * aq * ap = 0 := by rw [hw4]; simp
      have h4e : wq * a4 * ap = wp * a4 * aq := by
        rw [Int.mul_right_comm wq a4 ap, ← heq, Int.mul_right_comm wp aq a4]
      have h4eq : (wp * a4) * aq = 0 := by omega
      have hwp0 : wp = 0 := by
        rcases Int.mul_eq_zero.1 h4eq with h | h
        · rcases Int.mul_eq_zero.1 h with h' | h' <;> omega
        · omega
      have h3a := Int.mul_le_mul_of_nonneg_right hp3 (show 0 ≤ aq by omega)
      have h3b := Int.mul_le_mul_of_nonneg_right hq3 (show 0 ≤ ap by omega)
      have h3e1 : wp * a3 * aq = 0 := by rw [hwp0]; simp
      have h3e2 : wq * a3 * ap = 0 := by
        rw [Int.mul_right_comm wq a3 ap, ← heq, hwp0]; simp
      have h3c : w3 * aq * ap = w3 * ap * aq := Int.mul_right_comm w3 aq ap
      have h3eq : w3 * ap * aq = 0 := by omega
      rcases Int.mul_eq_zero.1 h3eq with h | h
      · rcases Int.mul_eq_zero.1 h with h' | h'
        · exact False.elim (hw3 h')
        · omega
      · omega
    · omega
  refine ⟨wp, ap, wq, aq, ?_, ?_, hap, haq, hlt, hp1, hp2, hp3, hp4, hq1, hq2, hq3, hq4⟩
  · rcases hwp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hm12 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hm34 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · rcases hwq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hM12 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hM34 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))

/-! #### 3.3: Extreme-ray reduction, cone pigeonhole, and exact upper bound `D^(4)(R) ≤ D^(3)(R) - 1` -/

theorem sub_minimal_4_bound {m n D3 x1 y1 x2 y2 x3 y3 x4 y4 c1 c2 c3 c4 : Int}
    (hm : 2 ≤ m) (hn : m ≤ n)
    (hD3_gt : 4 * m * n - 2 * m < D3)
    (hD3_max : ∀ k, MinZeroSum3 m n k → k ≤ D3)
    (hr1 : InRect m n x1 y1) (hr2 : InRect m n x2 y2)
    (hr3 : InRect m n x3 y3) (hr4 : InRect m n x4 y4)
    (hnz1 : x1 ≠ 0 ∨ y1 ≠ 0) (hnz2 : x2 ≠ 0 ∨ y2 ≠ 0)
    (hnz3 : x3 ≠ 0 ∨ y3 ≠ 0) (hnz4 : x4 ≠ 0 ∨ y4 ≠ 0)
    (hne12 : (x1, y1) ≠ (x2, y2)) (hne13 : (x1, y1) ≠ (x3, y3)) (hne14 : (x1, y1) ≠ (x4, y4))
    (hne23 : (x2, y2) ≠ (x3, y3)) (hne24 : (x2, y2) ≠ (x4, y4)) (hne34 : (x3, y3) ≠ (x4, y4))
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (hpos : 0 < c1 + c2 + c3 + c4)
    (hzero : c1 = 0 ∨ c2 = 0 ∨ c3 = 0 ∨ c4 = 0)
    (hz : ZeroSum4_2D x1 y1 x2 y2 x3 y3 x4 y4 c1 c2 c3 c4)
    (hmin : Minimal4_2D x1 y1 x2 y2 x3 y3 x4 y4 c1 c2 c3 c4) :
    c1 + c2 + c3 + c4 ≤ D3 ∧
    (c1 + c2 + c3 + c4 = D3 →
      (c1 = 0 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧ CornerEdgePerm m n (x2, y2) (x3, y3) (x4, y4) D3) ∨
      (c2 = 0 ∧ 0 < c1 ∧ 0 < c3 ∧ 0 < c4 ∧ CornerEdgePerm m n (x1, y1) (x3, y3) (x4, y4) D3) ∨
      (c3 = 0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c4 ∧ CornerEdgePerm m n (x1, y1) (x2, y2) (x4, y4) D3) ∨
      (c4 = 0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ CornerEdgePerm m n (x1, y1) (x2, y2) (x3, y3) D3)) := by
  -- Helper for 1 active vector: impossible
  have no1 : ∀ (x y c : Int), (x ≠ 0 ∨ y ≠ 0) → 0 < c → c * x = 0 → c * y = 0 → False := by
    intro x y c hnz hc hx hy
    rcases hnz with h | h
    · rcases Int.mul_eq_zero.1 hx with h1 | h1
      · omega
      · exact h h1
    · rcases Int.mul_eq_zero.1 hy with h1 | h1
      · omega
      · exact h h1
  -- Helper for 3 active vectors (dropping slot 1, 2, 3, or 4)
  have case3 : ∀ (xa ya xb yb xc yc ca cb cc : Int),
      InRect m n xa ya → InRect m n xb yb → InRect m n xc yc →
      (xa, ya) ≠ (xb, yb) → (xb, yb) ≠ (xc, yc) → (xc, yc) ≠ (xa, ya) →
      0 < ca → 0 < cb → 0 < cc →
      ZeroSum3 xa ya xb yb xc yc ca cb cc →
      Minimal3 xa ya xb yb xc yc ca cb cc →
      ca + cb + cc ≤ D3 ∧ (ca + cb + cc = D3 → CornerEdgePerm m n (xa, ya) (xb, yb) (xc, yc) D3) := by
    intro xa ya xb yb xc yc ca cb cc ha hb hc h1 h2 h3 hca hcb hcc hz3 hm3
    refine ⟨hD3_max _ ⟨xa, ya, xb, yb, xc, yc, ca, cb, cc, ha, hb, hc, h1, h2, h3, hca, hcb, hcc, rfl, hz3, hm3⟩, ?_⟩
    intro heq
    have hgt : 4 * m * n - 2 * m < ca + cb + cc := by omega
    rw [← heq]
    exact (min3_gt_threshold_lock hm hn ha hb hc hca hcb hcc hz3 hm3 hgt).1
  obtain ⟨hzx, hzy⟩ := hz
  -- Case split on which coordinates are 0 vs > 0
  by_cases z1 : c1 = 0 <;> by_cases z2 : c2 = 0 <;> by_cases z3 : c3 = 0 <;> by_cases z4 : c4 = 0
  · omega
  · exfalso; subst z1 z2 z3; simp at hzx hzy; exact no1 x4 y4 c4 hnz4 (by omega) hzx hzy
  · exfalso; subst z1 z2 z4; simp at hzx hzy; exact no1 x3 y3 c3 hnz3 (by omega) hzx hzy
  · -- c1=0, c2=0, c3>0, c4>0
    subst z1 z2; simp at hzx hzy
    have hle := min2_2d_le_2n (b1 := c3) (b2 := c4) hm hn hr3 hr4 hnz3 (by omega) (by omega) hzx hzy
      (fun b3 b4 h3l h3r h4l h4r hp hbx hby => by
        have hm' := hmin 0 0 b3 b4 (by omega) (by omega) (by omega) (by omega) h3l h3r h4l h4r (by omega)
          ⟨by simp [hbx], by simp [hby]⟩
        exact ⟨hm'.2.2.1, hm'.2.2.2⟩)
    exact ⟨by omega, fun heq => by omega⟩
  · exfalso; subst z1 z3 z4; simp at hzx hzy; exact no1 x2 y2 c2 hnz2 (by omega) hzx hzy
  · -- c1=0, c3=0, c2>0, c4>0
    subst z1 z3; simp at hzx hzy
    have hle := min2_2d_le_2n (b1 := c2) (b2 := c4) hm hn hr2 hr4 hnz2 (by omega) (by omega) hzx hzy
      (fun b2 b4 h2l h2r h4l h4r hp hbx hby => by
        have hm' := hmin 0 b2 0 b4 (by omega) (by omega) h2l h2r (by omega) (by omega) h4l h4r (by omega)
          ⟨by simp [hbx], by simp [hby]⟩
        exact ⟨hm'.2.1, hm'.2.2.2⟩)
    exact ⟨by omega, fun heq => by omega⟩
  · -- c1=0, c4=0, c2>0, c3>0
    subst z1 z4; simp at hzx hzy
    have hle := min2_2d_le_2n (b1 := c2) (b2 := c3) hm hn hr2 hr3 hnz2 (by omega) (by omega) hzx hzy
      (fun b2 b3 h2l h2r h3l h3r hp hbx hby => by
        have hm' := hmin 0 b2 b3 0 (by omega) (by omega) h2l h2r h3l h3r (by omega) (by omega) (by omega)
          ⟨by simp [hbx], by simp [hby]⟩
        exact ⟨hm'.2.1, hm'.2.2.1⟩)
    exact ⟨by omega, fun heq => by omega⟩
  · -- c1=0, c2,c3,c4 > 0
    subst z1; simp at hzx hzy
    have hc := case3 x2 y2 x3 y3 x4 y4 c2 c3 c4 hr2 hr3 hr4 hne23 hne34 hne24.symm
      (by omega) (by omega) (by omega) ⟨hzx, hzy⟩
      (fun b2 b3 b4 h2l h2r h3l h3r h4l h4r hp ⟨hbx, hby⟩ => by
        have hm' := hmin 0 b2 b3 b4 (by omega) (by omega) h2l h2r h3l h3r h4l h4r (by omega)
          ⟨by simp [hbx], by simp [hby]⟩
        exact ⟨hm'.2.1, hm'.2.2.1, hm'.2.2.2⟩)
    exact ⟨by omega, fun heq => Or.inl ⟨rfl, by omega, by omega, by omega, hc.2 (by omega)⟩⟩
  · exfalso; subst z2 z3 z4; simp at hzx hzy; exact no1 x1 y1 c1 hnz1 (by omega) hzx hzy
  · -- c2=0, c3=0, c1>0, c4>0
    subst z2 z3; simp at hzx hzy
    have hle := min2_2d_le_2n (b1 := c1) (b2 := c4) hm hn hr1 hr4 hnz1 (by omega) (by omega) hzx hzy
      (fun b1 b4 h1l h1r h4l h4r hp hbx hby => by
        have hm' := hmin b1 0 0 b4 h1l h1r (by omega) (by omega) (by omega) (by omega) h4l h4r (by omega)
          ⟨by simp [hbx], by simp [hby]⟩
        exact ⟨hm'.1, hm'.2.2.2⟩)
    exact ⟨by omega, fun heq => by omega⟩
  · -- c2=0, c4=0, c1>0, c3>0
    subst z2 z4; simp at hzx hzy
    have hle := min2_2d_le_2n (b1 := c1) (b2 := c3) hm hn hr1 hr3 hnz1 (by omega) (by omega) hzx hzy
      (fun b1 b3 h1l h1r h3l h3r hp hbx hby => by
        have hm' := hmin b1 0 b3 0 h1l h1r (by omega) (by omega) h3l h3r (by omega) (by omega) (by omega)
          ⟨by simp [hbx], by simp [hby]⟩
        exact ⟨hm'.1, hm'.2.2.1⟩)
    exact ⟨by omega, fun heq => by omega⟩
  · -- c2=0, c1,c3,c4 > 0
    subst z2; simp at hzx hzy
    have hc := case3 x1 y1 x3 y3 x4 y4 c1 c3 c4 hr1 hr3 hr4 hne13 hne34 hne14.symm
      (by omega) (by omega) (by omega) ⟨hzx, hzy⟩
      (fun b1 b3 b4 h1l h1r h3l h3r h4l h4r hp ⟨hbx, hby⟩ => by
        have hm' := hmin b1 0 b3 b4 h1l h1r (by omega) (by omega) h3l h3r h4l h4r (by omega)
          ⟨by simp [hbx], by simp [hby]⟩
        exact ⟨hm'.1, hm'.2.2.1, hm'.2.2.2⟩)
    exact ⟨by omega, fun heq => Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega, hc.2 (by omega)⟩)⟩
  · -- c3=0, c4=0, c1>0, c2>0
    subst z3 z4; simp at hzx hzy
    have hle := min2_2d_le_2n (b1 := c1) (b2 := c2) hm hn hr1 hr2 hnz1 (by omega) (by omega) hzx hzy
      (fun b1 b2 h1l h1r h2l h2r hp hbx hby => by
        have hm' := hmin b1 b2 0 0 h1l h1r h2l h2r (by omega) (by omega) (by omega) (by omega) (by omega)
          ⟨by simp [hbx], by simp [hby]⟩
        exact ⟨hm'.1, hm'.2.1⟩)
    exact ⟨by omega, fun heq => by omega⟩
  · -- c3=0, c1,c2,c4 > 0
    subst z3; simp at hzx hzy
    have hc := case3 x1 y1 x2 y2 x4 y4 c1 c2 c4 hr1 hr2 hr4 hne12 hne24 hne14.symm
      (by omega) (by omega) (by omega) ⟨hzx, hzy⟩
      (fun b1 b2 b4 h1l h1r h2l h2r h4l h4r hp ⟨hbx, hby⟩ => by
        have hm' := hmin b1 b2 0 b4 h1l h1r h2l h2r (by omega) (by omega) h4l h4r (by omega)
          ⟨by simp [hbx], by simp [hby]⟩
        exact ⟨hm'.1, hm'.2.1, hm'.2.2.2⟩)
    exact ⟨by omega, fun heq => Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega, hc.2 (by omega)⟩))⟩
  · -- c4=0, c1,c2,c3 > 0
    subst z4; simp at hzx hzy
    have hc := case3 x1 y1 x2 y2 x3 y3 c1 c2 c3 hr1 hr2 hr3 hne12 hne23 hne13.symm
      (by omega) (by omega) (by omega) ⟨hzx, hzy⟩
      (fun b1 b2 b3 h1l h1r h2l h2r h3l h3r hp ⟨hbx, hby⟩ => by
        have hm' := hmin b1 b2 b3 0 h1l h1r h2l h2r h3l h3r (by omega) (by omega) (by omega)
          ⟨by simp [hbx], by simp [hby]⟩
        exact ⟨hm'.1, hm'.2.1, hm'.2.2.1⟩)
    exact ⟨by omega, fun heq => Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, hc.2 (by omega)⟩))⟩
  · rcases hzero with h | h | h | h <;> contradiction

theorem cornerEdgePerm_symm12 {m n l : Int} {p1 p2 p3 : Int × Int}
    (h : CornerEdgePerm m n p1 p2 p3 l) : CornerEdgePerm m n p2 p1 p3 l := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem cornerEdgePerm_symm23 {m n l : Int} {p1 p2 p3 : Int × Int}
    (h : CornerEdgePerm m n p1 p2 p3 l) : CornerEdgePerm m n p1 p3 p2 l := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem alg_lin_comb_zero4 {ap wp a1 a2 a3 a4 w1 w2 w3 w4 x1 x2 x3 x4 g r1 r2 r3 r4 : Int}
    (ha : a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 = 0)
    (hw : w1 * x1 + w2 * x2 + w3 * x3 + w4 * x4 = 0)
    (h1 : ap * w1 - wp * a1 = g * r1) (h2 : ap * w2 - wp * a2 = g * r2)
    (h3 : ap * w3 - wp * a3 = g * r3) (h4 : ap * w4 - wp * a4 = g * r4) :
    g * (r1 * x1 + r2 * x2 + r3 * x3 + r4 * x4) = 0 := by grind

theorem alg_lin_comb_zero4_sub {wq aq a1 a2 a3 a4 w1 w2 w3 w4 x1 x2 x3 x4 g r1 r2 r3 r4 : Int}
    (ha : a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 = 0)
    (hw : w1 * x1 + w2 * x2 + w3 * x3 + w4 * x4 = 0)
    (h1 : wq * a1 - aq * w1 = g * r1) (h2 : wq * a2 - aq * w2 = g * r2)
    (h3 : wq * a3 - aq * w3 = g * r3) (h4 : wq * a4 - aq * w4 = g * r4) :
    g * (r1 * x1 + r2 * x2 + r3 * x3 + r4 * x4) = 0 := by grind

theorem alg_decomp_step {G d u v wq ap wp aq g1 g2 a w r1 r2 : Int}
    (hD : wq * ap - wp * aq = G * d) (hU : aq * g1 = G * u) (hV : ap * g2 = G * v)
    (h1 : ap * w - wp * a = g1 * r1) (h2 : wq * a - aq * w = g2 * r2) :
    G * (d * a - (u * r1 + v * r2)) = 0 := by grind

theorem alg_coprime_step {pd pu pv d u v c1 c2 c3 c4 a1 a2 a3 a4 r11 r12 r13 r14 r21 r22 r23 r24 : Int}
    (hbez : pd * d + pu * u + pv * v = 1)
    (hc : c1 * r21 + c2 * r22 + c3 * r23 + c4 * r24 = 1)
    (h1 : d * a1 = u * r11 + v * r21) (h2 : d * a2 = u * r12 + v * r22)
    (h3 : d * a3 = u * r13 + v * r23) (h4 : d * a4 = u * r14 + v * r24) :
    (pu - pv * (c1 * r11 + c2 * r12 + c3 * r13 + c4 * r14)) * u +
    (pd + pv * (c1 * a1 + c2 * a2 + c3 * a3 + c4 * a4)) * d = 1 := by grind

theorem alg_cone_b_step {d u v k qu qv u' v' a r1 r2 : Int}
    (hd : d * a = u * r1 + v * r2) (hku : k * u = qu * d + u') (hkv : k * v = qv * d + v') :
    d * (k * a - qu * r1 - qv * r2) = u' * r1 + v' * r2 := by grind

theorem alg_ker_span_step {x1 y1 x2 y2 x3 y3 x4 y4 a1 a2 a3 a4 b1 b2 b3 b4 : Int}
    (hzx : a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 = 0)
    (hzy : a1 * y1 + a2 * y2 + a3 * y3 + a4 * y4 = 0)
    (hbx : b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4 = 0)
    (hby : b1 * y1 + b2 * y2 + b3 * y3 + b4 * y4 = 0) :
    (x1 * y2 - x2 * y1) * ((x1 * y2 - x2 * y1) * a4 * b1 -
      ((x1 * y2 - x2 * y1) * b4 * a1 + (a4 * b3 - a3 * b4) * (x2 * y3 - x3 * y2))) = 0 ∧
    (x1 * y2 - x2 * y1) * ((x1 * y2 - x2 * y1) * a4 * b2 -
      ((x1 * y2 - x2 * y1) * b4 * a2 + (a4 * b3 - a3 * b4) * (x3 * y1 - x1 * y3))) = 0 := by
  constructor <;> grind

theorem alg_prop_r1 {Δ a4 ap b4 b3 a3 wp g1 b w a r : Int}
    (hs : Δ * a4 * b = Δ * b4 * a + (a4 * b3 - a3 * b4) * w)
    (hbp : Δ * b4 * ap + (a4 * b3 - a3 * b4) * wp = 0)
    (he : ap * w - wp * a = g1 * r) :
    (Δ * a4 * ap) * b = ((a4 * b3 - a3 * b4) * g1) * r := by grind

theorem alg_prop_r2 {Δ a4 aq b4 b3 a3 wq g2 b w a r : Int}
    (hs : Δ * a4 * b = Δ * b4 * a + (a4 * b3 - a3 * b4) * w)
    (hbq : Δ * b4 * aq + (a4 * b3 - a3 * b4) * wq = 0)
    (he : wq * a - aq * w = g2 * r) :
    (Δ * a4 * aq) * b = (-(a4 * b3 - a3 * b4) * g2) * r := by grind

theorem alg_bez_prop4 {M K c1 c2 c3 c4 b1 b2 b3 b4 r1 r2 r3 r4 : Int}
    (h1 : M * b1 = K * r1) (h2 : M * b2 = K * r2) (h3 : M * b3 = K * r3) (h4 : M * b4 = K * r4)
    (hbez : c1 * r1 + c2 * r2 + c3 * r3 + c4 * r4 = 1) :
    M * (c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4) = K := by grind

theorem alg_mul_eq_of_Mt {M K t b r : Int} (hp : M * b = K * r) (ht : M * t = K) :
    M * (b - t * r) = 0 := by grind

theorem rank2_min4_det12_le_d3_sub_one {m n D3 x1 y1 x2 y2 x3 y3 x4 y4 a1 a2 a3 a4 : Int}
    (hm : 2 ≤ m) (hn : m ≤ n)
    (hD3_gt : 4 * m * n - 2 * m < D3)
    (hD3_max : ∀ k, MinZeroSum3 m n k → k ≤ D3)
    (hr1 : InRect m n x1 y1) (hr2 : InRect m n x2 y2)
    (hr3 : InRect m n x3 y3) (hr4 : InRect m n x4 y4)
    (hne12 : (x1, y1) ≠ (x2, y2)) (hne13 : (x1, y1) ≠ (x3, y3)) (hne14 : (x1, y1) ≠ (x4, y4))
    (hne23 : (x2, y2) ≠ (x3, y3)) (hne24 : (x2, y2) ≠ (x4, y4)) (hne34 : (x3, y3) ≠ (x4, y4))
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hz : ZeroSum4_2D x1 y1 x2 y2 x3 y3 x4 y4 a1 a2 a3 a4)
    (hmin : Minimal4_2D x1 y1 x2 y2 x3 y3 x4 y4 a1 a2 a3 a4)
    (hdet : x1 * y2 - x2 * y1 ≠ 0) :
    a1 + a2 + a3 + a4 ≤ D3 - 1 := by
  have hnz1 : x1 ≠ 0 ∨ y1 ≠ 0 := by
    by_cases hx : x1 = 0
    · by_cases hy : y1 = 0
      · have := hmin 1 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) ⟨by simp [hx], by simp [hy]⟩; omega
      · exact Or.inr hy
    · exact Or.inl hx
  have hnz2 : x2 ≠ 0 ∨ y2 ≠ 0 := by
    by_cases hx : x2 = 0
    · by_cases hy : y2 = 0
      · have := hmin 0 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) ⟨by simp [hx], by simp [hy]⟩; omega
      · exact Or.inr hy
    · exact Or.inl hx
  have hnz3 : x3 ≠ 0 ∨ y3 ≠ 0 := by
    by_cases hx : x3 = 0
    · by_cases hy : y3 = 0
      · have := hmin 0 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) ⟨by simp [hx], by simp [hy]⟩; omega
      · exact Or.inr hy
    · exact Or.inl hx
  have hnz4 : x4 ≠ 0 ∨ y4 ≠ 0 := by
    by_cases hx : x4 = 0
    · by_cases hy : y4 = 0
      · have := hmin 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) ⟨by simp [hx], by simp [hy]⟩; omega
      · exact Or.inr hy
    · exact Or.inl hx
  let Δ := x1 * y2 - x2 * y1
  let w1 := x2 * y3 - x3 * y2
  let w2 := x3 * y1 - x1 * y3
  let w3 := Δ
  let w4 : Int := 0
  have hwx : w1 * x1 + w2 * x2 + w3 * x3 + w4 * x4 = 0 := by
    dsimp [w1, w2, w3, w4, Δ]; clear hmin hD3_max; grind
  have hwy : w1 * y1 + w2 * y2 + w3 * y3 + w4 * y4 = 0 := by
    dsimp [w1, w2, w3, w4, Δ]; clear hmin hD3_max; grind
  obtain ⟨wp, ap, wq, aq, hpmem, hqmem, hap, haq, hlt_pq,
    hp1, hp2, hp3, hp4, hq1, hq2, hq3, hq4⟩ :=
    min_max_ratio4 (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) ha1 ha2 ha3 ha4 hdet rfl
  let R11 := ap * w1 - wp * a1
  let R12 := ap * w2 - wp * a2
  let R13 := ap * w3 - wp * a3
  let R14 := ap * w4 - wp * a4
  let R21 := wq * a1 - aq * w1
  let R22 := wq * a2 - aq * w2
  let R23 := wq * a3 - aq * w3
  let R24 := wq * a4 - aq * w4
  have hR11 : 0 ≤ R11 := by dsimp [R11]; rw [Int.mul_comm ap w1]; omega
  have hR12 : 0 ≤ R12 := by dsimp [R12]; rw [Int.mul_comm ap w2]; omega
  have hR13 : 0 ≤ R13 := by dsimp [R13]; rw [Int.mul_comm ap w3]; omega
  have hR14 : 0 ≤ R14 := by dsimp [R14]; rw [Int.mul_comm ap w4]; omega
  have hR21 : 0 ≤ R21 := by dsimp [R21]; rw [Int.mul_comm aq w1]; omega
  have hR22 : 0 ≤ R22 := by dsimp [R22]; rw [Int.mul_comm aq w2]; omega
  have hR23 : 0 ≤ R23 := by dsimp [R23]; rw [Int.mul_comm aq w3]; omega
  have hR24 : 0 ≤ R24 := by dsimp [R24]; rw [Int.mul_comm aq w4]; omega
  have hR1_pos : 0 < R11 + R12 + R13 + R14 := by
    rcases hqmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : 0 < R11 := by dsimp [R11]; rw [Int.mul_comm ap w1]; omega
      omega
    · have : 0 < R12 := by dsimp [R12]; rw [Int.mul_comm ap w2]; omega
      omega
    · have : 0 < R13 := by dsimp [R13]; rw [Int.mul_comm ap w3]; omega
      omega
    · have : 0 < R14 := by dsimp [R14]; rw [Int.mul_comm ap w4]; omega
      omega
  have hR2_pos : 0 < R21 + R22 + R23 + R24 := by
    rcases hpmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : 0 < R21 := by dsimp [R21]; rw [Int.mul_comm aq w1]; omega
      omega
    · have : 0 < R22 := by dsimp [R22]; rw [Int.mul_comm aq w2]; omega
      omega
    · have : 0 < R23 := by dsimp [R23]; rw [Int.mul_comm aq w3]; omega
      omega
    · have : 0 < R24 := by dsimp [R24]; rw [Int.mul_comm aq w4]; omega
      omega
  obtain ⟨g1, r11, r12, r13, r14, c11, c12, c13, c14, hg1, hr11, hr12, hr13, hr14,
    he11, he12, he13, he14, hbez1⟩ := int_prim4 hR11 hR12 hR13 hR14 hR1_pos
  obtain ⟨g2, r21, r22, r23, r24, c21, c22, c23, c24, hg2, hr21, hr22, hr23, hr24,
    he21, he22, he23, he24, hbez2⟩ := int_prim4 hR21 hR22 hR23 hR24 hR2_pos
  have hr1_pos : 0 < r11 + r12 + r13 + r14 := by
    have hmul : g1 * (r11 + r12 + r13 + r14) = R11 + R12 + R13 + R14 := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add, ← he11, ← he12, ← he13, ← he14]
    exact Int.pos_of_mul_pos_right (by omega) hg1
  have hr2_pos : 0 < r21 + r22 + r23 + r24 := by
    have hmul : g2 * (r21 + r22 + r23 + r24) = R21 + R22 + R23 + R24 := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add, ← he21, ← he22, ← he23, ← he24]
    exact Int.pos_of_mul_pos_right (by omega) hg2
  -- Zero-sum of r1 and r2
  have hzr1 : ZeroSum4_2D x1 y1 x2 y2 x3 y3 x4 y4 r11 r12 r13 r14 := by
    obtain ⟨hzx, hzy⟩ := hz
    constructor
    · rcases Int.mul_eq_zero.1 (alg_lin_comb_zero4 hzx hwx he11 he12 he13 he14) with h | h
      · omega
      · exact h
    · rcases Int.mul_eq_zero.1 (alg_lin_comb_zero4 hzy hwy he11 he12 he13 he14) with h | h
      · omega
      · exact h
  have hzr2 : ZeroSum4_2D x1 y1 x2 y2 x3 y3 x4 y4 r21 r22 r23 r24 := by
    obtain ⟨hzx, hzy⟩ := hz
    constructor
    · rcases Int.mul_eq_zero.1 (alg_lin_comb_zero4_sub hzx hwx he21 he22 he23 he24) with h | h
      · omega
      · exact h
    · rcases Int.mul_eq_zero.1 (alg_lin_comb_zero4_sub hzy hwy he21 he22 he23 he24) with h | h
      · omega
      · exact h
  -- Exact decomposition d * a = u * r1 + v * r2
  let D0 := wq * ap - wp * aq
  let U0 := aq * g1
  let V0 := ap * g2
  have hD0p : 0 < D0 := by dsimp [D0]; omega
  have hU0p : 0 < U0 := Int.mul_pos haq hg1
  have hV0p : 0 < V0 := Int.mul_pos hap hg2
  obtain ⟨G, d, u, v, pd, pu, pv, hGp, hdp, hup, hvp, hDeq, hUeq, hVeq, hbez_duv⟩ :=
    int_prim3 hD0p hU0p hV0p
  have hd1 : d * a1 = u * r11 + v * r21 := by
    rcases Int.mul_eq_zero.1 (alg_decomp_step hDeq hUeq hVeq he11 he21) with h | h <;> omega
  have hd2 : d * a2 = u * r12 + v * r22 := by
    rcases Int.mul_eq_zero.1 (alg_decomp_step hDeq hUeq hVeq he12 he22) with h | h <;> omega
  have hd3 : d * a3 = u * r13 + v * r23 := by
    rcases Int.mul_eq_zero.1 (alg_decomp_step hDeq hUeq hVeq he13 he23) with h | h <;> omega
  have hd4 : d * a4 = u * r14 + v * r24 := by
    rcases Int.mul_eq_zero.1 (alg_decomp_step hDeq hUeq hVeq he14 he24) with h | h <;> omega
  -- Helper: r1 has a zero coordinate, r2 has a zero coordinate
  have hr1_zero_mem : (r11 = 0 ∧ wp = w1 ∧ ap = a1) ∨ (r12 = 0 ∧ wp = w2 ∧ ap = a2) ∨
                      (r13 = 0 ∧ wp = w3 ∧ ap = a3) ∨ (r14 = 0 ∧ wp = w4 ∧ ap = a4) := by
    rcases hpmem with ⟨hwp, hap'⟩ | ⟨hwp, hap'⟩ | ⟨hwp, hap'⟩ | ⟨hwp, hap'⟩
    · left; refine ⟨?_, hwp, hap'⟩
      have : g1 * r11 = 0 := by rw [← he11]; dsimp [R11]; rw [hwp, hap', Int.mul_comm]; omega
      rcases Int.mul_eq_zero.1 this with h | h <;> omega
    · right; left; refine ⟨?_, hwp, hap'⟩
      have : g1 * r12 = 0 := by rw [← he12]; dsimp [R12]; rw [hwp, hap', Int.mul_comm]; omega
      rcases Int.mul_eq_zero.1 this with h | h <;> omega
    · right; right; left; refine ⟨?_, hwp, hap'⟩
      have : g1 * r13 = 0 := by rw [← he13]; dsimp [R13]; rw [hwp, hap', Int.mul_comm]; omega
      rcases Int.mul_eq_zero.1 this with h | h <;> omega
    · right; right; right; refine ⟨?_, hwp, hap'⟩
      have : g1 * r14 = 0 := by rw [← he14]; dsimp [R14]; rw [hwp, hap', Int.mul_comm]; omega
      rcases Int.mul_eq_zero.1 this with h | h <;> omega
  have hr2_zero_mem : (r21 = 0 ∧ wq = w1 ∧ aq = a1) ∨ (r22 = 0 ∧ wq = w2 ∧ aq = a2) ∨
                      (r23 = 0 ∧ wq = w3 ∧ aq = a3) ∨ (r24 = 0 ∧ wq = w4 ∧ aq = a4) := by
    rcases hqmem with ⟨hwq, haq'⟩ | ⟨hwq, haq'⟩ | ⟨hwq, haq'⟩ | ⟨hwq, haq'⟩
    · left; refine ⟨?_, hwq, haq'⟩
      have : g2 * r21 = 0 := by rw [← he21]; dsimp [R21]; rw [hwq, haq', Int.mul_comm]; omega
      rcases Int.mul_eq_zero.1 this with h | h <;> omega
    · right; left; refine ⟨?_, hwq, haq'⟩
      have : g2 * r22 = 0 := by rw [← he22]; dsimp [R22]; rw [hwq, haq', Int.mul_comm]; omega
      rcases Int.mul_eq_zero.1 this with h | h <;> omega
    · right; right; left; refine ⟨?_, hwq, haq'⟩
      have : g2 * r23 = 0 := by rw [← he23]; dsimp [R23]; rw [hwq, haq', Int.mul_comm]; omega
      rcases Int.mul_eq_zero.1 this with h | h <;> omega
    · right; right; right; refine ⟨?_, hwq, haq'⟩
      have : g2 * r24 = 0 := by rw [← he24]; dsimp [R24]; rw [hwq, haq', Int.mul_comm]; omega
      rcases Int.mul_eq_zero.1 this with h | h <;> omega
  -- Show u < d and v < d by minimality of a
  have hud : u < d := by
    by_cases h : d ≤ u
    · have hb1 : r11 ≤ a1 := Int.le_of_mul_le_mul_left (by
        have := Int.mul_le_mul_of_nonneg_right h hr11
        have := Int.mul_nonneg (show 0 ≤ v by omega) hr21; omega) hdp
      have hb2 : r12 ≤ a2 := Int.le_of_mul_le_mul_left (by
        have := Int.mul_le_mul_of_nonneg_right h hr12
        have := Int.mul_nonneg (show 0 ≤ v by omega) hr22; omega) hdp
      have hb3 : r13 ≤ a3 := Int.le_of_mul_le_mul_left (by
        have := Int.mul_le_mul_of_nonneg_right h hr13
        have := Int.mul_nonneg (show 0 ≤ v by omega) hr23; omega) hdp
      have hb4 : r14 ≤ a4 := Int.le_of_mul_le_mul_left (by
        have := Int.mul_le_mul_of_nonneg_right h hr14
        have := Int.mul_nonneg (show 0 ≤ v by omega) hr24; omega) hdp
      have hm := hmin r11 r12 r13 r14 hr11 hb1 hr12 hb2 hr13 hb3 hr14 hb4 hr1_pos hzr1
      rcases hr1_zero_mem with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> omega
    · omega
  have hvd : v < d := by
    by_cases h : d ≤ v
    · have hb1 : r21 ≤ a1 := Int.le_of_mul_le_mul_left (by
        have := Int.mul_le_mul_of_nonneg_right h hr21
        have := Int.mul_nonneg (show 0 ≤ u by omega) hr11; omega) hdp
      have hb2 : r22 ≤ a2 := Int.le_of_mul_le_mul_left (by
        have := Int.mul_le_mul_of_nonneg_right h hr22
        have := Int.mul_nonneg (show 0 ≤ u by omega) hr12; omega) hdp
      have hb3 : r23 ≤ a3 := Int.le_of_mul_le_mul_left (by
        have := Int.mul_le_mul_of_nonneg_right h hr23
        have := Int.mul_nonneg (show 0 ≤ u by omega) hr13; omega) hdp
      have hb4 : r24 ≤ a4 := Int.le_of_mul_le_mul_left (by
        have := Int.mul_le_mul_of_nonneg_right h hr24
        have := Int.mul_nonneg (show 0 ≤ u by omega) hr14; omega) hdp
      have hm := hmin r21 r22 r23 r24 hr21 hb1 hr22 hb2 hr23 hb3 hr24 hb4 hr2_pos hzr2
      rcases hr2_zero_mem with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> omega
    · omega
  -- Coprimality gcd(u, d) = 1 and gcd(v, d) = 1
  have hgu : Int.gcd u d = 1 :=
    (int_gcd_eq_one_iff u d).2 ⟨_, _, alg_coprime_step hbez_duv hbez2 hd1 hd2 hd3 hd4⟩
  have hgv : Int.gcd v d = 1 := by
    have hbez_swap : pd * d + pv * v + pu * u = 1 := by omega
    have hd1' : d * a1 = v * r21 + u * r11 := by omega
    have hd2' : d * a2 = v * r22 + u * r12 := by omega
    have hd3' : d * a3 = v * r23 + u * r13 := by omega
    have hd4' : d * a4 = v * r24 + u * r14 := by omega
    exact (int_gcd_eq_one_iff v d).2 ⟨_, _, alg_coprime_step hbez_swap hbez1 hd1' hd2' hd3' hd4'⟩
  -- Pigeonhole cone triangle inequality: u + v ≤ d!
  have huv_le_d : u + v ≤ d := by
    by_cases hgt : d < u + v
    · obtain ⟨k, qu, qv, u', v', _hk2, _hkd, hu'0, hu'lt, hv'0, hv'lt, hku, hkv⟩ :=
        int_cone_pigeonhole (by omega) hup hud hvp hvd hgu hgv hgt
      let b1 := k * a1 - qu * r11 - qv * r21
      let b2 := k * a2 - qu * r12 - qv * r22
      let b3 := k * a3 - qu * r13 - qv * r23
      let b4 := k * a4 - qu * r14 - qv * r24
      have hdb1 : d * b1 = u' * r11 + v' * r21 := alg_cone_b_step hd1 hku hkv
      have hdb2 : d * b2 = u' * r12 + v' * r22 := alg_cone_b_step hd2 hku hkv
      have hdb3 : d * b3 = u' * r13 + v' * r23 := alg_cone_b_step hd3 hku hkv
      have hdb4 : d * b4 = u' * r14 + v' * r24 := alg_cone_b_step hd4 hku hkv
      have hb1l : 0 ≤ b1 := Int.nonneg_of_mul_nonneg_right
        (by rw [hdb1]; have := Int.mul_nonneg (show 0 ≤ u' by omega) hr11; have := Int.mul_nonneg (show 0 ≤ v' by omega) hr21; omega) hdp
      have hb2l : 0 ≤ b2 := Int.nonneg_of_mul_nonneg_right
        (by rw [hdb2]; have := Int.mul_nonneg (show 0 ≤ u' by omega) hr12; have := Int.mul_nonneg (show 0 ≤ v' by omega) hr22; omega) hdp
      have hb3l : 0 ≤ b3 := Int.nonneg_of_mul_nonneg_right
        (by rw [hdb3]; have := Int.mul_nonneg (show 0 ≤ u' by omega) hr13; have := Int.mul_nonneg (show 0 ≤ v' by omega) hr23; omega) hdp
      have hb4l : 0 ≤ b4 := Int.nonneg_of_mul_nonneg_right
        (by rw [hdb4]; have := Int.mul_nonneg (show 0 ≤ u' by omega) hr14; have := Int.mul_nonneg (show 0 ≤ v' by omega) hr24; omega) hdp
      have hb1r : b1 ≤ a1 := by
        have h1 : 0 ≤ d * (a1 - b1) := by
          rw [Int.mul_sub, hd1, hdb1]
          have : (u - u') * r11 + (v - v') * r21 = u * r11 + v * r21 - (u' * r11 + v' * r21) := by
            rw [Int.sub_mul, Int.sub_mul]; omega
          rw [← this]
          have := Int.mul_nonneg (show 0 ≤ u - u' by omega) hr11
          have := Int.mul_nonneg (show 0 ≤ v - v' by omega) hr21; omega
        have := Int.nonneg_of_mul_nonneg_right h1 hdp; omega
      have hb2r : b2 ≤ a2 := by
        have h1 : 0 ≤ d * (a2 - b2) := by
          rw [Int.mul_sub, hd2, hdb2]
          have : (u - u') * r12 + (v - v') * r22 = u * r12 + v * r22 - (u' * r12 + v' * r22) := by
            rw [Int.sub_mul, Int.sub_mul]; omega
          rw [← this]
          have := Int.mul_nonneg (show 0 ≤ u - u' by omega) hr12
          have := Int.mul_nonneg (show 0 ≤ v - v' by omega) hr22; omega
        have := Int.nonneg_of_mul_nonneg_right h1 hdp; omega
      have hb3r : b3 ≤ a3 := by
        have h1 : 0 ≤ d * (a3 - b3) := by
          rw [Int.mul_sub, hd3, hdb3]
          have : (u - u') * r13 + (v - v') * r23 = u * r13 + v * r23 - (u' * r13 + v' * r23) := by
            rw [Int.sub_mul, Int.sub_mul]; omega
          rw [← this]
          have := Int.mul_nonneg (show 0 ≤ u - u' by omega) hr13
          have := Int.mul_nonneg (show 0 ≤ v - v' by omega) hr23; omega
        have := Int.nonneg_of_mul_nonneg_right h1 hdp; omega
      have hb4r : b4 ≤ a4 := by
        have h1 : 0 ≤ d * (a4 - b4) := by
          rw [Int.mul_sub, hd4, hdb4]
          have : (u - u') * r14 + (v - v') * r24 = u * r14 + v * r24 - (u' * r14 + v' * r24) := by
            rw [Int.sub_mul, Int.sub_mul]; omega
          rw [← this]
          have := Int.mul_nonneg (show 0 ≤ u - u' by omega) hr14
          have := Int.mul_nonneg (show 0 ≤ v - v' by omega) hr24; omega
        have := Int.nonneg_of_mul_nonneg_right h1 hdp; omega
      have hbpos : 0 < b1 + b2 + b3 + b4 := by
        have h1 : 0 < d * (b1 + b2 + b3 + b4) := by
          rw [Int.mul_add, Int.mul_add, Int.mul_add, hdb1, hdb2, hdb3, hdb4]
          have p1 : 0 < u' * (r11 + r12 + r13 + r14) := Int.mul_pos hu'0 hr1_pos
          have p2 : 0 < v' * (r21 + r22 + r23 + r24) := Int.mul_pos hv'0 hr2_pos
          rw [Int.mul_add, Int.mul_add, Int.mul_add] at p1 p2; omega
        exact Int.pos_of_mul_pos_right h1 hdp
      have hblt : b1 + b2 + b3 + b4 < a1 + a2 + a3 + a4 := by
        have h1 : 0 < d * ((a1 + a2 + a3 + a4) - (b1 + b2 + b3 + b4)) := by
          rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
              hd1, hd2, hd3, hd4, hdb1, hdb2, hdb3, hdb4]
          have p1 : 0 < (u - u') * (r11 + r12 + r13 + r14) := Int.mul_pos (by omega) hr1_pos
          have p2 : 0 < (v - v') * (r21 + r22 + r23 + r24) := Int.mul_pos (by omega) hr2_pos
          rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul] at p1 p2
          omega
        have := Int.pos_of_mul_pos_right h1 hdp; omega
      have hzb : ZeroSum4_2D x1 y1 x2 y2 x3 y3 x4 y4 b1 b2 b3 b4 := by
        obtain ⟨hzx, hzy⟩ := hz; obtain ⟨hr1x, hr1y⟩ := hzr1; obtain ⟨hr2x, hr2y⟩ := hzr2
        constructor
        · dsimp [b1, b2, b3, b4]
          have h1 : (k * a1 - qu * r11 - qv * r21) * x1 + (k * a2 - qu * r12 - qv * r22) * x2 +
                    (k * a3 - qu * r13 - qv * r23) * x3 + (k * a4 - qu * r14 - qv * r24) * x4 =
                    k * (a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4) -
                    qu * (r11 * x1 + r12 * x2 + r13 * x3 + r14 * x4) -
                    qv * (r21 * x1 + r22 * x2 + r23 * x3 + r24 * x4) := by
            clear hmin hD3_max; grind
          rw [h1, hzx, hr1x, hr2x]; simp
        · dsimp [b1, b2, b3, b4]
          have h1 : (k * a1 - qu * r11 - qv * r21) * y1 + (k * a2 - qu * r12 - qv * r22) * y2 +
                    (k * a3 - qu * r13 - qv * r23) * y3 + (k * a4 - qu * r14 - qv * r24) * y4 =
                    k * (a1 * y1 + a2 * y2 + a3 * y3 + a4 * y4) -
                    qu * (r11 * y1 + r12 * y2 + r13 * y3 + r14 * y4) -
                    qv * (r21 * y1 + r22 * y2 + r23 * y3 + r24 * y4) := by
            clear hmin hD3_max; grind
          rw [h1, hzy, hr1y, hr2y]; simp
      have hm := hmin b1 b2 b3 b4 hb1l hb1r hb2l hb2r hb3l hb3r hb4l hb4r hbpos hzb
      omega
    · omega
  -- Helper: any b in ker(V) obeys Δ * a4 * b = (Δ * b4) * a + (a4 * b3 - a3 * b4) * w
  have ker_span : ∀ (b1 b2 b3 b4 : Int), ZeroSum4_2D x1 y1 x2 y2 x3 y3 x4 y4 b1 b2 b3 b4 →
      Δ * a4 * b1 = Δ * b4 * a1 + (a4 * b3 - a3 * b4) * w1 ∧
      Δ * a4 * b2 = Δ * b4 * a2 + (a4 * b3 - a3 * b4) * w2 ∧
      Δ * a4 * b3 = Δ * b4 * a3 + (a4 * b3 - a3 * b4) * w3 ∧
      Δ * a4 * b4 = Δ * b4 * a4 + (a4 * b3 - a3 * b4) * w4 := by
    intro b1 b2 b3 b4 ⟨hbx, hby⟩
    obtain ⟨hzx, hzy⟩ := hz
    obtain ⟨hs1, hs2⟩ := alg_ker_span_step hzx hzy hbx hby
    have e1 : Δ * a4 * b1 = Δ * b4 * a1 + (a4 * b3 - a3 * b4) * w1 := by
      rcases Int.mul_eq_zero.1 hs1 with h | h
      · exact False.elim (hdet h)
      · dsimp [Δ, w1]; omega
    have e2 : Δ * a4 * b2 = Δ * b4 * a2 + (a4 * b3 - a3 * b4) * w2 := by
      rcases Int.mul_eq_zero.1 hs2 with h | h
      · exact False.elim (hdet h)
      · dsimp [Δ, w2]; omega
    have e3 : Δ * a4 * b3 = Δ * b4 * a3 + (a4 * b3 - a3 * b4) * w3 := by
      dsimp [w3]; rw [Int.sub_mul]; have := Int.mul_comm Δ a4; have := Int.mul_comm Δ b4
      clear hmin hD3_max; grind
    have e4 : Δ * a4 * b4 = Δ * b4 * a4 + (a4 * b3 - a3 * b4) * w4 := by
      dsimp [w4]; rw [Int.mul_zero, Int.add_zero, Int.mul_assoc, Int.mul_assoc, Int.mul_comm a4 b4]
    exact ⟨e1, e2, e3, e4⟩
  -- Prove minimality of r1
  have hmin_r1 : Minimal4_2D x1 y1 x2 y2 x3 y3 x4 y4 r11 r12 r13 r14 := by
    intro b1 b2 b3 b4 hb1l hb1r hb2l hb2r hb3l hb3r hb4l hb4r hbpos hzb
    obtain ⟨s1, s2, s3, s4⟩ := ker_span b1 b2 b3 b4 hzb
    have hbp0 : Δ * b4 * ap + (a4 * b3 - a3 * b4) * wp = 0 := by
      rcases hr1_zero_mem with ⟨h0, hwp, hap'⟩ | ⟨h0, hwp, hap'⟩ | ⟨h0, hwp, hap'⟩ | ⟨h0, hwp, hap'⟩
      · have hb0 : b1 = 0 := by omega
        rw [hwp, hap', ← s1, hb0, Int.mul_zero]
      · have hb0 : b2 = 0 := by omega
        rw [hwp, hap', ← s2, hb0, Int.mul_zero]
      · have hb0 : b3 = 0 := by omega
        rw [hwp, hap', ← s3, hb0, Int.mul_zero]
      · have hb0 : b4 = 0 := by omega
        rw [hwp, hap', ← s4, hb0, Int.mul_zero]
    let M := Δ * a4 * ap
    let K := (a4 * b3 - a3 * b4) * g1
    have hMne : M ≠ 0 := by
      intro h0
      rcases Int.mul_eq_zero.1 h0 with h | h
      · rcases Int.mul_eq_zero.1 h with h' | h'
        · exact hdet h'
        · omega
      · omega
    have hprop1 : M * b1 = K * r11 := alg_prop_r1 s1 hbp0 he11
    have hprop2 : M * b2 = K * r12 := alg_prop_r1 s2 hbp0 he12
    have hprop3 : M * b3 = K * r13 := alg_prop_r1 s3 hbp0 he13
    have hprop4 : M * b4 = K * r14 := alg_prop_r1 s4 hbp0 he14
    let t := c11 * b1 + c12 * b2 + c13 * b3 + c14 * b4
    have hMt : M * t = K := alg_bez_prop4 hprop1 hprop2 hprop3 hprop4 hbez1
    have ht1 : b1 = t * r11 := by
      rcases Int.mul_eq_zero.1 (alg_mul_eq_of_Mt hprop1 hMt) with h | h
      · exact False.elim (hMne h)
      · omega
    have ht2 : b2 = t * r12 := by
      rcases Int.mul_eq_zero.1 (alg_mul_eq_of_Mt hprop2 hMt) with h | h
      · exact False.elim (hMne h)
      · omega
    have ht3 : b3 = t * r13 := by
      rcases Int.mul_eq_zero.1 (alg_mul_eq_of_Mt hprop3 hMt) with h | h
      · exact False.elim (hMne h)
      · omega
    have ht4 : b4 = t * r14 := by
      rcases Int.mul_eq_zero.1 (alg_mul_eq_of_Mt hprop4 hMt) with h | h
      · exact False.elim (hMne h)
      · omega
    have hsum_t : t * (r11 + r12 + r13 + r14) = b1 + b2 + b3 + b4 := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add, ← ht1, ← ht2, ← ht3, ← ht4]
    have ht_pos : 0 < t := Int.pos_of_mul_pos_left (by omega) hr1_pos
    have ht_le : t ≤ 1 := by
      by_cases h2 : 2 ≤ t
      · have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ r11 + r12 + r13 + r14 by omega)
        omega
      · omega
    have hteq : t = 1 := by omega
    rw [hteq, Int.one_mul] at ht1 ht2 ht3 ht4; exact ⟨ht1, ht2, ht3, ht4⟩
  -- Prove minimality of r2
  have hmin_r2 : Minimal4_2D x1 y1 x2 y2 x3 y3 x4 y4 r21 r22 r23 r24 := by
    intro b1 b2 b3 b4 hb1l hb1r hb2l hb2r hb3l hb3r hb4l hb4r hbpos hzb
    obtain ⟨s1, s2, s3, s4⟩ := ker_span b1 b2 b3 b4 hzb
    have hbq0 : Δ * b4 * aq + (a4 * b3 - a3 * b4) * wq = 0 := by
      rcases hr2_zero_mem with ⟨h0, hwq, haq'⟩ | ⟨h0, hwq, haq'⟩ | ⟨h0, hwq, haq'⟩ | ⟨h0, hwq, haq'⟩
      · have hb0 : b1 = 0 := by omega
        rw [hwq, haq', ← s1, hb0, Int.mul_zero]
      · have hb0 : b2 = 0 := by omega
        rw [hwq, haq', ← s2, hb0, Int.mul_zero]
      · have hb0 : b3 = 0 := by omega
        rw [hwq, haq', ← s3, hb0, Int.mul_zero]
      · have hb0 : b4 = 0 := by omega
        rw [hwq, haq', ← s4, hb0, Int.mul_zero]
    let M := Δ * a4 * aq
    let K := -(a4 * b3 - a3 * b4) * g2
    have hMne : M ≠ 0 := by
      intro h0
      rcases Int.mul_eq_zero.1 h0 with h | h
      · rcases Int.mul_eq_zero.1 h with h' | h'
        · exact hdet h'
        · omega
      · omega
    have hprop1 : M * b1 = K * r21 := alg_prop_r2 s1 hbq0 he21
    have hprop2 : M * b2 = K * r22 := alg_prop_r2 s2 hbq0 he22
    have hprop3 : M * b3 = K * r23 := alg_prop_r2 s3 hbq0 he23
    have hprop4 : M * b4 = K * r24 := alg_prop_r2 s4 hbq0 he24
    let t := c21 * b1 + c22 * b2 + c23 * b3 + c24 * b4
    have hMt : M * t = K := alg_bez_prop4 hprop1 hprop2 hprop3 hprop4 hbez2
    have ht1 : b1 = t * r21 := by
      rcases Int.mul_eq_zero.1 (alg_mul_eq_of_Mt hprop1 hMt) with h | h
      · exact False.elim (hMne h)
      · omega
    have ht2 : b2 = t * r22 := by
      rcases Int.mul_eq_zero.1 (alg_mul_eq_of_Mt hprop2 hMt) with h | h
      · exact False.elim (hMne h)
      · omega
    have ht3 : b3 = t * r23 := by
      rcases Int.mul_eq_zero.1 (alg_mul_eq_of_Mt hprop3 hMt) with h | h
      · exact False.elim (hMne h)
      · omega
    have ht4 : b4 = t * r24 := by
      rcases Int.mul_eq_zero.1 (alg_mul_eq_of_Mt hprop4 hMt) with h | h
      · exact False.elim (hMne h)
      · omega
    have hsum_t : t * (r21 + r22 + r23 + r24) = b1 + b2 + b3 + b4 := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add, ← ht1, ← ht2, ← ht3, ← ht4]
    have ht_pos : 0 < t := Int.pos_of_mul_pos_left (by omega) hr2_pos
    have ht_le : t ≤ 1 := by
      by_cases h2 : 2 ≤ t
      · have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ r21 + r22 + r23 + r24 by omega)
        omega
      · omega
    have hteq : t = 1 := by omega
    rw [hteq, Int.one_mul] at ht1 ht2 ht3 ht4; exact ⟨ht1, ht2, ht3, ht4⟩
  -- Apply sub_minimal_4_bound to both r1 and r2!
  have hr1_zero : r11 = 0 ∨ r12 = 0 ∨ r13 = 0 ∨ r14 = 0 := by
    rcases hr1_zero_mem with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr h0))
  have hr2_zero : r21 = 0 ∨ r22 = 0 ∨ r23 = 0 ∨ r24 = 0 := by
    rcases hr2_zero_mem with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr h0))
  obtain ⟨hL1_le, hL1_eq⟩ := sub_minimal_4_bound hm hn hD3_gt hD3_max hr1 hr2 hr3 hr4
    hnz1 hnz2 hnz3 hnz4 hne12 hne13 hne14 hne23 hne24 hne34
    hr11 hr12 hr13 hr14 hr1_pos hr1_zero hzr1 hmin_r1
  obtain ⟨hL2_le, hL2_eq⟩ := sub_minimal_4_bound hm hn hD3_gt hD3_max hr1 hr2 hr3 hr4
    hnz1 hnz2 hnz3 hnz4 hne12 hne13 hne14 hne23 hne24 hne34
    hr21 hr22 hr23 hr24 hr2_pos hr2_zero hzr2 hmin_r2
  -- Show they cannot BOTH achieve D3!
  have hnot_both : ¬ (r11 + r12 + r13 + r14 = D3 ∧ r21 + r22 + r23 + r24 = D3) := by
    rintro ⟨e1, e2⟩
    have hdiff_zero : ¬ (r11 = 0 ∧ r21 = 0) ∧ ¬ (r12 = 0 ∧ r22 = 0) ∧
                      ¬ (r13 = 0 ∧ r23 = 0) ∧ ¬ (r14 = 0 ∧ r24 = 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨z1, z2⟩; rw [z1, z2] at hd1; simp at hd1; have := Int.mul_pos hdp ha1; omega
      · rintro ⟨z1, z2⟩; rw [z1, z2] at hd2; simp at hd2; have := Int.mul_pos hdp ha2; omega
      · rintro ⟨z1, z2⟩; rw [z1, z2] at hd3; simp at hd3; have := Int.mul_pos hdp ha3; omega
      · rintro ⟨z1, z2⟩; rw [z1, z2] at hd4; simp at hd4; have := Int.mul_pos hdp ha4; omega
    rcases hL1_eq e1 with ⟨z1, _, _, _, lock1⟩ | ⟨z1, _, _, _, lock1⟩ | ⟨z1, _, _, _, lock1⟩ | ⟨z1, _, _, _, lock1⟩ <;>
    rcases hL2_eq e2 with ⟨z2, _, _, _, lock2⟩ | ⟨z2, _, _, _, lock2⟩ | ⟨z2, _, _, _, lock2⟩ | ⟨z2, _, _, _, lock2⟩
    · exact hdiff_zero.1 ⟨z1, z2⟩
    · exact two_cornerEdgePerm_sharing_two_ne_length hm hn hne12.symm
        (cornerEdgePerm_symm23 (cornerEdgePerm_symm12 lock1))
        (cornerEdgePerm_symm23 (cornerEdgePerm_symm12 lock2)) rfl
    · exact two_cornerEdgePerm_sharing_two_ne_length hm hn hne13.symm
        (cornerEdgePerm_symm23 lock1)
        (cornerEdgePerm_symm23 (cornerEdgePerm_symm12 lock2)) rfl
    · exact two_cornerEdgePerm_sharing_two_ne_length hm hn hne14.symm
        lock1
        (cornerEdgePerm_symm23 (cornerEdgePerm_symm12 lock2)) rfl
    · exact two_cornerEdgePerm_sharing_two_ne_length hm hn hne12
        (cornerEdgePerm_symm23 (cornerEdgePerm_symm12 lock1))
        (cornerEdgePerm_symm23 (cornerEdgePerm_symm12 lock2)) rfl
    · exact hdiff_zero.2.1 ⟨z1, z2⟩
    · exact two_cornerEdgePerm_sharing_two_ne_length hm hn hne23.symm
        (cornerEdgePerm_symm23 lock1)
        (cornerEdgePerm_symm23 lock2) rfl
    · exact two_cornerEdgePerm_sharing_two_ne_length hm hn hne24.symm
        lock1
        (cornerEdgePerm_symm23 lock2) rfl
    · exact two_cornerEdgePerm_sharing_two_ne_length hm hn hne13
        (cornerEdgePerm_symm23 (cornerEdgePerm_symm12 lock1))
        (cornerEdgePerm_symm23 lock2) rfl
    · exact two_cornerEdgePerm_sharing_two_ne_length hm hn hne23
        (cornerEdgePerm_symm23 lock1)
        (cornerEdgePerm_symm23 lock2) rfl
    · exact hdiff_zero.2.2.1 ⟨z1, z2⟩
    · exact two_cornerEdgePerm_sharing_two_ne_length hm hn hne34.symm
        lock1 lock2 rfl
    · exact two_cornerEdgePerm_sharing_two_ne_length hm hn hne14
        (cornerEdgePerm_symm23 (cornerEdgePerm_symm12 lock1))
        lock2 rfl
    · exact two_cornerEdgePerm_sharing_two_ne_length hm hn hne24
        (cornerEdgePerm_symm23 lock1) lock2 rfl
    · exact two_cornerEdgePerm_sharing_two_ne_length hm hn hne34
        lock1 lock2 rfl
    · exact hdiff_zero.2.2.2 ⟨z1, z2⟩
  -- Finish: d * L = u * L1 + v * L2 < d * D3
  let L := a1 + a2 + a3 + a4
  let L1 := r11 + r12 + r13 + r14
  let L2 := r21 + r22 + r23 + r24
  have hdL : d * L = u * L1 + v * L2 := by
    dsimp [L, L1, L2]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, hd1, hd2, hd3, hd4,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  have hlt : d * L < d * D3 := by
    have hD3_pos : 0 ≤ D3 := by
      have p := Int.mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) (show 0 ≤ 2 * n - 1 by omega)
      have h4 : m * (2 * n - 1) = 2 * m * n - m := by clear hmin hD3_max; grind
      omega
    have hp_d : (u + v) * D3 ≤ d * D3 := Int.mul_le_mul_of_nonneg_right huv_le_d hD3_pos
    rw [Int.add_mul] at hp_d
    by_cases h1 : L1 = D3
    · have h2 : L2 ≤ D3 - 1 := by omega
      have p1 : v * L2 ≤ v * (D3 - 1) := Int.mul_le_mul_of_nonneg_left h2 (show 0 ≤ v by omega)
      rw [Int.mul_sub, Int.mul_one] at p1
      rw [h1] at hdL
      omega
    · have h1' : L1 ≤ D3 - 1 := by omega
      have p1 : u * L1 ≤ u * (D3 - 1) := Int.mul_le_mul_of_nonneg_left h1' (show 0 ≤ u by omega)
      have p2 : v * L2 ≤ v * D3 := Int.mul_le_mul_of_nonneg_left hL2_le (show 0 ≤ v by omega)
      rw [Int.mul_sub, Int.mul_one] at p1
      omega
  have hL_lt : L < D3 := Int.lt_of_mul_lt_mul_left hlt (by omega)
  omega

/-- Full upper bound: every 4-support minimal zero-sum sequence in R has length ≤ D^(3)(R) - 1. -/
theorem minZeroSum4_2d_le_d3_sub_one {m n D3 L : Int}
    (hm : 2 ≤ m) (hn : m ≤ n)
    (hD3_gt : 4 * m * n - 2 * m < D3)
    (hD3_max : ∀ k, MinZeroSum3 m n k → k ≤ D3)
    (h4 : MinZeroSum4_2D m n L) :
    L ≤ D3 - 1 := by
  rcases h4 with ⟨x1, y1, x2, y2, x3, y3, x4, y4, a1, a2, a3, a4,
    hr1, hr2, hr3, hr4, hne12, hne13, hne14, hne23, hne24, hne34,
    ha1, ha2, ha3, ha4, hLeq, hz, hmin⟩
  obtain ⟨hzx, hzy⟩ := hz
  rw [hLeq]
  by_cases d12 : x1 * y2 - x2 * y1 ≠ 0
  · exact rank2_min4_det12_le_d3_sub_one hm hn hD3_gt hD3_max hr1 hr2 hr3 hr4
      hne12 hne13 hne14 hne23 hne24 hne34 ha1 ha2 ha3 ha4 ⟨hzx, hzy⟩ hmin d12
  · by_cases d13 : x1 * y3 - x3 * y1 ≠ 0
    · have h := rank2_min4_det12_le_d3_sub_one hm hn hD3_gt hD3_max hr1 hr3 hr2 hr4
        hne13 hne12 hne14 hne23.symm hne34 hne24 ha1 ha3 ha2 ha4
        ⟨by grind (instances := 0), by grind (instances := 0)⟩
        (fun b1 b3 b2 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hy⟩ => by
          have hm' := hmin b1 b2 b3 b4 h1 h2 h5 h6 h3 h4 h7 h8 (by omega) ⟨by grind (instances := 0), by grind (instances := 0)⟩
          exact ⟨hm'.1, hm'.2.2.1, hm'.2.1, hm'.2.2.2⟩)
        d13
      omega
    · by_cases d14 : x1 * y4 - x4 * y1 ≠ 0
      · have h := rank2_min4_det12_le_d3_sub_one hm hn hD3_gt hD3_max hr1 hr4 hr2 hr3
          hne14 hne12 hne13 hne24.symm hne34.symm hne23 ha1 ha4 ha2 ha3
          ⟨by grind (instances := 0), by grind (instances := 0)⟩
          (fun b1 b4 b2 b3 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hy⟩ => by
            have hm' := hmin b1 b2 b3 b4 h1 h2 h5 h6 h7 h8 h3 h4 (by omega) ⟨by grind (instances := 0), by grind (instances := 0)⟩
            exact ⟨hm'.1, hm'.2.2.2, hm'.2.1, hm'.2.2.1⟩)
          d14
        omega
      · have hcol := collinear4_2d_le_threshold hm hn hr1 hr2 hr3 hr4 ha1 ha2 ha3 ha4 ⟨hzx, hzy⟩ hmin
          (by omega) (by omega) (by omega)
        omega

/-! #### 3.4: Sum-contraction witness (`D^(4)(R) ≥ D^(3)(R) - 1`) and Main Theorem 1 -/

theorem sum_contraction_min4 {m n x1 y1 x2 y2 x3 y3 a1 a2 a3 : Int}
    (hr1 : InRect m n x1 y1) (hr2 : InRect m n x2 y2) (hr3 : InRect m n x3 y3)
    (hr4 : InRect m n (x1 + x2) (y1 + y2))
    (hne12 : (x1, y1) ≠ (x2, y2)) (hne23 : (x2, y2) ≠ (x3, y3)) (hne31 : (x3, y3) ≠ (x1, y1))
    (hne14 : (x1, y1) ≠ (x1 + x2, y1 + y2))
    (hne24 : (x2, y2) ≠ (x1 + x2, y1 + y2))
    (hne34 : (x3, y3) ≠ (x1 + x2, y1 + y2))
    (ha1 : 2 ≤ a1) (ha2 : 2 ≤ a2) (ha3 : 0 < a3)
    (hz : ZeroSum3 x1 y1 x2 y2 x3 y3 a1 a2 a3)
    (hmin : Minimal3 x1 y1 x2 y2 x3 y3 a1 a2 a3) :
    MinZeroSum4_2D m n (a1 + a2 + a3 - 1) := by
  refine ⟨x1, y1, x2, y2, x3, y3, x1 + x2, y1 + y2, a1 - 1, a2 - 1, a3, 1,
    hr1, hr2, hr3, hr4, hne12, hne31.symm, hne14, hne23, hne24, hne34,
    by omega, by omega, ha3, by omega, by omega,
    ⟨by obtain ⟨hx, _⟩ := hz; grind, by obtain ⟨_, hy⟩ := hz; grind⟩, ?_⟩
  intro b1 b2 b3 b4 h1l h1r h2l h2r h3l h3r h4l h4r hpos ⟨hbx, hby⟩
  have hsum : ZeroSum3 x1 y1 x2 y2 x3 y3 (b1 + b4) (b2 + b4) b3 := ⟨by grind, by grind⟩
  have hm := hmin (b1 + b4) (b2 + b4) b3 (by omega) (by omega) (by omega) (by omega) h3l h3r
    (by omega) hsum
  omega

theorem minZeroSum4_2d_exists_of_test {m n l : Int} (hm : 2 ≤ m) (hn : m ≤ n)
    (hl : 4 * m * n - 2 * m < l) (ht : Test m n l) :
    MinZeroSum4_2D m n (l - 1) := by
  obtain ⟨i, j, a, b, c, hi, hj, hi2m, hj2n, hij, heq, ha, hb, hc, ha0, hb0, hc0,
    hr1, hr2, hr3, hne12, hne23, hne31, hz, hmin⟩ := test_to_minZeroSum3_witness hm hn hl ht
  have hl_abc : l = a + b + c := by grind
  have ha2 : 2 ≤ a := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * m - i by omega) (show 0 ≤ n by omega)
    omega
  have hb2 : 2 ≤ b := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * n - j by omega) (show 0 ≤ m by omega)
    omega
  by_cases him : i ≤ m
  · by_cases hjn : j ≤ n
    · -- Contract v1 + v2 = (-i, -j)
      have hr4 : InRect m n (-m + (m - i)) ((n - j) + (-n)) := ⟨by omega, by omega, by omega, by omega⟩
      have h := sum_contraction_min4 hr1 hr2 hr3 hr4 hne12 hne23 hne31
        (by intro h'; have := congrArg Prod.snd h'; omega)
        (by intro h'; have := congrArg Prod.fst h'; omega)
        (by intro h'; have := congrArg Prod.fst h'; omega)
        ha2 hb2 hc0 hz hmin
      simpa [hl_abc] using h
    · -- j > n: since i*j < 2m ≤ 2n, we must have i = 1, and c ≥ mn ≥ 4 ≥ 2; contract v1 + v3 = (0, 2n - j)
      have hi1 : i = 1 := by
        by_cases h2 : 2 ≤ i
        · have := Int.mul_le_mul h2 (show n + 1 ≤ j by omega) (by omega) (by omega)
          omega
        · omega
      have hc2 : 2 ≤ c := by
        have : c = n + m * j - j := by grind
        have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) (show 0 ≤ j by omega)
        omega
      have hr4 : InRect m n (-m + m) ((n - j) + n) := ⟨by omega, by omega, by omega, by omega⟩
      have h := sum_contraction_min4 hr1 hr3 hr2 hr4 hne31.symm hne23.symm hne12.symm
        (by intro h'; have := congrArg Prod.fst h'; omega)
        (by intro h'; have := congrArg Prod.fst h'; omega)
        (by intro h'; have := congrArg Prod.snd h'; omega)
        ha2 hc2 hb0 ⟨by obtain ⟨hx, _⟩ := hz; grind, by obtain ⟨_, hy⟩ := hz; grind⟩
        (fun b1 b3 b2 h1l h1r h3l h3r h2l h2r hp ⟨hx, hy⟩ => by
          have hm' := hmin b1 b2 b3 h1l h1r h2l h2r h3l h3r (by omega) ⟨by grind, by grind⟩
          exact ⟨hm'.1, hm'.2.2, hm'.2.1⟩)
      simpa [show a + c + b - 1 = l - 1 by omega] using h
  · -- i > m: since i*j < 2m, we must have j = 1, and c ≥ mn ≥ 4 ≥ 2; contract v2 + v3 = (2m - i, 0)
    have hj1 : j = 1 := by
      by_cases h2 : 2 ≤ j
      · have := Int.mul_le_mul (show m + 1 ≤ i by omega) h2 (by omega) (by omega)
        omega
      · omega
    have hc2 : 2 ≤ c := by
      have : c = n * i + m - i := by grind
      have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ n by omega) (show 0 ≤ i by omega)
      omega
    have hr4 : InRect m n ((m - i) + m) (-n + n) := ⟨by omega, by omega, by omega, by omega⟩
    have h := sum_contraction_min4 hr2 hr3 hr1 hr4 hne23 hne31 hne12
      (by intro h'; have := congrArg Prod.snd h'; omega)
      (by intro h'; have := congrArg Prod.snd h'; omega)
      (by intro h'; have := congrArg Prod.fst h'; omega)
      hb2 hc2 ha0 ⟨by obtain ⟨hx, _⟩ := hz; grind, by obtain ⟨_, hy⟩ := hz; grind⟩
      (fun b2 b3 b1 h2l h2r h3l h3r h1l h1r hp ⟨hx, hy⟩ => by
        have hm' := hmin b1 b2 b3 h1l h1r h2l h2r h3l h3r (by omega) ⟨by grind, by grind⟩
        exact ⟨hm'.2.1, hm'.2.2, hm'.1⟩)
    simpa [show b + c + a - 1 = l - 1 by omega] using h

/-- Main Theorem 1: Exact Support-4 Rectangular Davenport Constant.
    For every centered rectangle `[-m, m] × [-n, n] \ {(0,0)}` with `2 ≤ m ≤ n`,
    `D^(4)(R) = D^(3)(R) - 1 = 4*m*n - δ(m, n) - 1`. -/
theorem exact_davenport_four_support_rect {m n : Int} (hm : 2 ≤ m) (hn : m ≤ n) :
    ∃ L i0 j0 : Int,
      4 * m * n - 2 * m < L ∧
      AdmissiblePair m n i0 j0 ∧
      L = 4 * m * n - i0 * j0 ∧
      MinZeroSum3 m n L ∧
      (∀ k, MinZeroSum3 m n k → k ≤ L) ∧
      MinZeroSum4_2D m n (L - 1) ∧
      (∀ k, MinZeroSum4_2D m n k → k ≤ L - 1) ∧
      (∀ i j, AdmissiblePair m n i j → i0 * j0 ≤ i * j) := by
  obtain ⟨L, i0, j0, hLgt, hadm, hLeq, hT, hM3, hmax3, hmin_ij⟩ := sharp_davenport3 hm hn
  refine ⟨L, i0, j0, hLgt, hadm, hLeq, hM3, hmax3,
    minZeroSum4_2d_exists_of_test hm hn hLgt hT,
    fun k hk => minZeroSum4_2d_le_d3_sub_one hm hn hLgt hmax3 hk,
    hmin_ij⟩

/-- Corollary used in 3D rank-2 coplanar exclusion: `D^(4)([-m, m] × [-n, n]) ≤ 4*m*n - 2`
    for all `2 ≤ m ≤ n` (and symmetric in `m, n`). -/
theorem minZeroSum4_2d_le_4mn_sub_2 {m n L : Int} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h4 : MinZeroSum4_2D m n L) : L ≤ 4 * m * n - 2 := by
  by_cases hmn : m ≤ n
  · obtain ⟨L3, i0, j0, _, hadm, hLeq, _, _, _, hmax4, _⟩ := exact_davenport_four_support_rect hm hmn
    have h1 := hmax4 L h4
    have hpos := Int.mul_pos hadm.1 hadm.2.1
    omega
  · have h4' : MinZeroSum4_2D n m L := by
      rcases h4 with ⟨x1, y1, x2, y2, x3, y3, x4, y4, a1, a2, a3, a4,
        hr1, hr2, hr3, hr4, hne12, hne13, hne14, hne23, hne24, hne34,
        ha1, ha2, ha3, ha4, hLeq, ⟨hzx, hzy⟩, hmin⟩
      refine ⟨y1, x1, y2, x2, y3, x3, y4, x4, a1, a2, a3, a4,
        ⟨hr1.2.2.1, hr1.2.2.2, hr1.1, hr1.2.1⟩,
        ⟨hr2.2.2.1, hr2.2.2.2, hr2.1, hr2.2.1⟩,
        ⟨hr3.2.2.1, hr3.2.2.2, hr3.1, hr3.2.1⟩,
        ⟨hr4.2.2.1, hr4.2.2.2, hr4.1, hr4.2.1⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ha1, ha2, ha3, ha4, hLeq, ⟨hzy, hzx⟩,
        fun b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hy, hx⟩ =>
          hmin b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hy⟩⟩
      · intro h; apply hne12; cases h; rfl
      · intro h; apply hne13; cases h; rfl
      · intro h; apply hne14; cases h; rfl
      · intro h; apply hne23; cases h; rfl
      · intro h; apply hne24; cases h; rfl
      · intro h; apply hne34; cases h; rfl
    obtain ⟨L3, i0, j0, _, hadm, hLeq, _, _, _, hmax4, _⟩ :=
      exact_davenport_four_support_rect hn (show n ≤ m by omega)
    have h1 := hmax4 L h4'
    have hpos := Int.mul_pos hadm.1 hadm.2.1
    have hcomm : 4 * n * m = 4 * m * n := by grind
    omega

end Part3_2D_Support4

end DavenportSupport4And3DBox



