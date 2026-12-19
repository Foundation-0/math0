import Init

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

namespace HigherOrderBessel

/-! # Wall B (`#215` Escalation): Higher-Order Bessel–Vandermonde Determinants (`d = 3, 4` and General `d`)

Pure-`Init` Lean 4.36.0 formalization resolving the Wall B escalation from `#215` directly for
actual Bessel polynomials `B_n(x) = y_n(2x)` and the general triangular Newton basis `P_j(t)`:
1. **Universal Parity-Count Cutoff (`universal_same_parity_cutoff`):**
   For every order `d`, modulus `2^m`, and same-parity `(d+1)`-tuple `us`,
   `2^m ∣ P_j[u_0, ..., u_d]` for all `j ≥ 2(d + m)`, with sharp witnesses at `j = 2(d + m) - 1`
   (`d=2,m=2 → 7`; `d=3,m=4 → 13`; `d=4,m=3 → 13`).
2. **Exact Bessel-to-Triangular-Newton Expansion (`bessel_newton_eq`):**
   Proves Legendre's formula `v₂(n!) + s₂(n) = n` and the exact integral expansion
   `oddFact N * B_n(x) = oddFact N + 2*x * ev (besselCoeff N) x (DD [T_n]) N` for all `n ≤ N`,
   plus exact determinant factorizations `oddFact N * Δ_d = 2*x * V_d * W_d` (`d = 3, 4`).
3. **Complete Order-`d = 4` Global Rigidity (`bessel_d4_complete_rigidity`):**
   For all distinct `n_0, ..., n_4 ∈ ℕ` and all `x ≠ 0`,
   `v₂(Δ_4) - v₂(V_4) = 1 + 4 v₂(x)` (`2 ∣ x`), `1` (`2 ∤ x`, mixed parity), `3` (`2 ∤ x`, same parity).
4. **General-`d` Even-`x` Rigidity Threshold (`bessel_general_d_even_rigidity`):**
   Whenever `v₂(x) ≥ s₂(d)` (in particular for EVERY power-of-2 order `d = 2^m` and EVERY even `x`),
   `v₂(2x * W_d) = s₂(d) + d * v₂(x)` universally with zero cancellation.
5. **Complete Order-`d = 3` 6-Regime Rigidity / Hensel-Cancellation Dichotomy (`bessel_d3_*`):**
   - Exact rigidity on 5 regimes (`4 ∣ x`: `2 + 3 v₂(x)`; `v₂(x) = 1`, even `#odd`: `5`;
     odd `x`, `#odd ∈ {1,3}`: `1`; odd `x`, `#odd = 2`, `∑ T ≡ 2 (mod 4)`: `2`;
     odd `x`, same parity, `∑ T ≡ x - 1 (mod 4)`: `4`).
   - On ALL 3 complementary walls — (a) odd `x`, same parity, `∑ T ≡ x + 1 (mod 4)`;
     (b) odd `x`, `#odd = 2`, `∑ T ≡ 0 (mod 4)`; (c) `v₂(x) = 1`, `#odd ∈ {1,3}` —
     order-4 rigidity turns `W_3` into an exact 2-adic isometry with unique Hensel lifting at every
     depth `k`, and triangular surjectivity `T_n mod 2^k` produces actual Bessel indices
     `n_3 > max(n_0, n_1, n_2)` achieving `2^(v_0 + k) * V_3 ∣ Δ_3` (`v_0 = 4, 2, 6`) for EVERY `k : Nat`.
-/

/-! ## Section 1: Triangular Numbers & General-Order Divided Differences -/

def t (i : Nat) : Int := ((i * (i + 1) / 2 : Nat) : Int)

def P (u : Int) : Nat → Int
  | 0 => 1
  | j + 1 => P u j * (u - t j)

def DD : List Int → Nat → Int
  | [], _ => 0
  | [u], j => P u j
  | _ :: _ :: _, 0 => 0
  | u :: v :: us, j + 1 => DD (v :: us) j + DD (u :: v :: us) j * (u - t j)

theorem DD_step (u v : Int) (us : List Int) (j : Nat) :
    DD (u :: us) j - DD (v :: us) j = (u - v) * DD (u :: v :: us) j := by
  induction j with
  | zero =>
    cases us with
    | nil => simp [DD, P]
    | cons w ws => simp [DD]
  | succ j ih =>
    cases us with
    | nil =>
      simp only [DD, P] at ih ⊢
      grind only
    | cons w ws =>
      simp only [DD] at ih ⊢
      grind only

theorem DD_swap (u v : Int) (us : List Int) (j : Nat) :
    DD (u :: v :: us) j = DD (v :: u :: us) j := by
  induction j with
  | zero => simp [DD]
  | succ j ih =>
    simp only [DD]
    have hs := DD_step u v us j
    rw [ih]
    grind only

theorem DD_lt_zero (us : List Int) (j : Nat) (h : j + 1 < us.length) :
    DD us j = 0 := by
  induction j generalizing us with
  | zero =>
    cases us with
    | nil => simp [DD]
    | cons a r =>
      cases r with
      | nil => simp at h
      | cons b s => simp [DD]
  | succ j ih =>
    cases us with
    | nil => simp [DD]
    | cons a r =>
      cases r with
      | nil => simp at h
      | cons b s =>
        simp only [DD]
        have h1 : DD (b :: s) j = 0 := ih (b :: s) (by simp at h ⊢; omega)
        have h2 : DD (a :: b :: s) j = 0 := ih (a :: b :: s) (by simp at h ⊢; omega)
        rw [h1, h2]; simp

theorem DD_diag (us : List Int) (hne : us ≠ []) :
    DD us (us.length - 1) = 1 := by
  induction us with
  | nil => exact absurd rfl hne
  | cons a r ih =>
    cases r with
    | nil => simp [DD, P]
    | cons b s =>
      simp only [List.length_cons, Nat.add_sub_cancel]
      change DD (a :: b :: s) ((b :: s).length - 1 + 1) = 1
      simp only [DD]
      have h1 := ih (by simp)
      have h2 := DD_lt_zero (a :: b :: s) ((b :: s).length - 1) (by simp)
      rw [h1, h2]; simp

theorem P_zero_of_lt (n j : Nat) (h : n < j) : P (t n) j = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [P]
    by_cases hnj : n = j
    · subst hnj; grind only
    · rw [ih (by omega)]; simp

theorem DD_P_eq (u : Int) (j : Nat) : DD [u] j = P u j := by
  cases j <;> rfl

inductive ListModEq (m : Int) : List Int → List Int → Prop
  | nil : ListModEq m [] []
  | cons {a b : Int} {r s : List Int} :
      a % m = b % m → ListModEq m r s → ListModEq m (a :: r) (b :: s)

theorem DD_mod_eq (m : Int) :
    ∀ (us vs : List Int), ListModEq m us vs →
    ∀ j : Nat, DD us j % m = DD vs j % m := by
  intro us vs h
  induction h with
  | nil => intro j; simp [DD]
  | @cons a b r s hab hrs ih =>
    intro j
    cases hrs with
    | nil =>
      induction j with
      | zero => simp [DD, P]
      | succ j ihj =>
        simp only [DD, P] at ihj ⊢
        rw [Int.mul_emod, Int.mul_emod (P b j), ihj]
        have hsub : (a - t j) % m = (b - t j) % m := by
          rw [Int.sub_emod, Int.sub_emod b, hab]
        rw [hsub]
    | @cons c d r' s' hcd hrs' =>
      induction j with
      | zero => simp [DD]
      | succ j ihj =>
        simp only [DD]
        have htail := ih j
        rw [Int.add_emod, Int.add_emod (DD (d :: s') j), htail,
            Int.mul_emod, Int.mul_emod (DD (b :: d :: s') j), ihj]
        have hsub : (a - t j) % m = (b - t j) % m := by
          rw [Int.sub_emod, Int.sub_emod b, hab]
        rw [hsub]

/-! ## Section 2: Universal Parity-Count Zero-Tail Theorem & Exact Sharpness -/

def cnt (p : Int) : Nat → Nat
  | 0 => 0
  | j + 1 => cnt p j + if t j % 2 = p then 1 else 0

theorem t_mod2_pair (k : Nat) :
    (t (2 * k) % 2 = 0 ∧ t (2 * k + 1) % 2 = 1) ∨
    (t (2 * k) % 2 = 1 ∧ t (2 * k + 1) % 2 = 0) := by
  unfold t
  have h1 : 2 * k * (2 * k + 1) / 2 = k * (2 * k + 1) := by
    rw [show 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) by grind only,
        Nat.mul_div_cancel_left _ (by decide)]
  have h2 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
    rw [show (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) by grind only,
        Nat.mul_div_cancel_left _ (by decide)]
  rw [h1, h2]
  have hodd1 : (2 * k + 1) % 2 = 1 := by omega
  by_cases hk : k % 2 = 0
  · left
    have ha : (k * (2 * k + 1)) % 2 = 0 := by rw [Nat.mul_mod, hk]; simp
    have hk1 : (k + 1) % 2 = 1 := by omega
    have hb : ((2 * k + 1) * (k + 1)) % 2 = 1 := by rw [Nat.mul_mod, hodd1, hk1]
    omega
  · right
    have hk1 : k % 2 = 1 := by omega
    have hk2 : (k + 1) % 2 = 0 := by omega
    have ha : (k * (2 * k + 1)) % 2 = 1 := by rw [Nat.mul_mod, hk1, hodd1]
    have hb : ((2 * k + 1) * (k + 1)) % 2 = 0 := by rw [Nat.mul_mod, hk2]; simp
    omega

theorem cnt_two_mul (k : Nat) : cnt 0 (2 * k) = k ∧ cnt 1 (2 * k) = k := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp only [cnt]
    rcases t_mod2_pair k with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; simp; omega
    · rw [h0, h1]; simp; omega

theorem cnt_mono (p : Int) : ∀ {a b : Nat}, a ≤ b → cnt p a ≤ cnt p b := by
  intro a b h
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · have := ih hab; simp only [cnt]; omega
    · have ha : a = b + 1 := by omega
      subst ha; exact Nat.le_refl _

def AllPar (p : Int) : List Int → Prop
  | [] => True
  | u :: us => u % 2 = p ∧ AllPar p us

theorem DD_same_parity_dvd (p : Int) (_hp : p = 0 ∨ p = 1) :
    ∀ (j : Nat) (us : List Int), us ≠ [] → AllPar p us →
      (2 : Int) ^ (cnt p j - (us.length - 1)) ∣ DD us j := by
  intro j
  induction j with
  | zero =>
    intro us _ _
    simp [cnt]
  | succ j ih =>
    intro us hne hu
    cases us with
    | nil => exact absurd rfl hne
    | cons a r =>
      cases r with
      | nil =>
        simp only [DD, P, List.length_cons, List.length_nil, Nat.sub_self, Nat.sub_zero, cnt]
        have h1 := ih [a] (by simp) hu
        simp only [DD, List.length_cons, List.length_nil, Nat.sub_self, Nat.sub_zero] at h1
        by_cases htp : t j % 2 = p
        · simp only [htp, ite_true]
          have hev : (2 : Int) ∣ (a - t j) := by
            have ha := hu.1
            exact Int.dvd_of_emod_eq_zero (by omega)
          rw [Int.pow_succ]
          exact Int.mul_dvd_mul h1 hev
        · simp only [htp, ite_false, Nat.add_zero]
          exact Int.dvd_mul_of_dvd_left h1
      | cons b s =>
        simp only [DD, cnt]
        have htail := ih (b :: s) (by simp) hu.2
        have hself := ih (a :: b :: s) (by simp) hu
        have hlen : (a :: b :: s).length - 1 = (b :: s).length - 1 + 1 := by simp
        by_cases htp : t j % 2 = p
        · simp only [htp, ite_true]
          have h1 : (2 : Int) ^ (cnt p j + 1 - ((a :: b :: s).length - 1)) ∣ DD (b :: s) j := by
            have hle : cnt p j + 1 - ((a :: b :: s).length - 1) ≤ cnt p j - ((b :: s).length - 1) := by
              rw [hlen]; omega
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
            rw [he, Int.pow_add] at htail
            exact Int.dvd_trans (Int.dvd_mul_right _ _) htail
          have hev : (2 : Int) ∣ (a - t j) := by
            have ha := hu.1
            exact Int.dvd_of_emod_eq_zero (by omega)
          have h2 : (2 : Int) ^ (cnt p j + 1 - ((a :: b :: s).length - 1)) ∣
              DD (a :: b :: s) j * (a - t j) := by
            by_cases hge : (a :: b :: s).length - 1 ≤ cnt p j
            · rw [show cnt p j + 1 - ((a :: b :: s).length - 1) =
                  (cnt p j - ((a :: b :: s).length - 1)) + 1 by omega, Int.pow_succ]
              exact Int.mul_dvd_mul hself hev
            · have hz : cnt p j + 1 - ((a :: b :: s).length - 1) = 0 := by omega
              rw [hz, Int.pow_zero]; exact Int.one_dvd _
          exact Int.dvd_add h1 h2
        · simp only [htp, ite_false, Nat.add_zero]
          have h1 : (2 : Int) ^ (cnt p j - ((a :: b :: s).length - 1)) ∣ DD (b :: s) j := by
            have hle : cnt p j - ((a :: b :: s).length - 1) ≤ cnt p j - ((b :: s).length - 1) := by
              rw [hlen]; omega
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
            rw [he, Int.pow_add] at htail
            exact Int.dvd_trans (Int.dvd_mul_right _ _) htail
          exact Int.dvd_add h1 (Int.dvd_mul_of_dvd_left hself)

/-- **Theorem B1 (Universal Order-`d`, Modulus-`2^m` Same-Parity Zero-Tail Cutoff):**
    For every `d, m, k : Nat` and every same-parity `(d+1)`-tuple `us`,
    `2^m ∣ DD us (2*(d + m) + k)`. -/
theorem universal_same_parity_cutoff (d m k : Nat) (us : List Int)
    (hlen : us.length = d + 1) (hu : AllPar 0 us ∨ AllPar 1 us) :
    (2 : Int) ^ m ∣ DD us (2 * (d + m) + k) := by
  have hne : us ≠ [] := by cases us <;> simp at hlen ⊢
  rcases hu with h0 | h1
  · have hd := DD_same_parity_dvd 0 (.inl rfl) (2 * (d + m) + k) us hne h0
    have hc : d + m ≤ cnt 0 (2 * (d + m) + k) :=
      Nat.le_trans (by rw [(cnt_two_mul (d + m)).1]; exact Nat.le_refl _)
        (cnt_mono 0 (Nat.le_add_right (2 * (d + m)) k))
    have hle : m ≤ cnt 0 (2 * (d + m) + k) - (us.length - 1) := by omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    rw [he, Int.pow_add] at hd
    exact Int.dvd_trans (Int.dvd_mul_right _ _) hd
  · have hd := DD_same_parity_dvd 1 (.inr rfl) (2 * (d + m) + k) us hne h1
    have hc : d + m ≤ cnt 1 (2 * (d + m) + k) :=
      Nat.le_trans (by rw [(cnt_two_mul (d + m)).2]; exact Nat.le_refl _)
        (cnt_mono 1 (Nat.le_add_right (2 * (d + m)) k))
    have hle : m ≤ cnt 1 (2 * (d + m) + k) - (us.length - 1) := by omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    rw [he, Int.pow_add] at hd
    exact Int.dvd_trans (Int.dvd_mul_right _ _) hd

/-- Sharpness witnesses at `j = 2*(d + m) - 1` for `(d,m) = (2,2), (3,4), (4,3)`. -/
theorem cutoff_sharp_d2_m2 : DD [2, 0, 0] 7 % 4 = 2 := by decide
theorem cutoff_sharp_d3_m4 : DD [1, 1, 1, 1] 13 % 16 = 8 := by decide
theorem cutoff_sharp_d4_m3 : DD [1, 1, 1, 1, 1] 13 % 8 = 4 := by decide

/-! ### Mixed-Parity Zero-Tail Cutoffs (`d = 3, 4`) -/

private def r2 (u : Int) : Fin 2 := ⟨(u % 2).toNat, by omega⟩
private def r4 (u : Int) : Fin 4 := ⟨(u % 4).toNat, by omega⟩
private def z2 (i : Fin 2) : Int := (i.val : Int)
private def z4 (i : Fin 4) : Int := (i.val : Int)

private theorem mod_r2 (u : Int) : u % 2 = z2 (r2 u) % 2 := by
  unfold z2 r2; dsimp; omega

private theorem mod_r4 (u : Int) : u % 4 = z4 (r4 u) % 4 := by
  unfold z4 r4; dsimp; omega

theorem ztail3_mod2 (u0 u1 u2 u3 : Int) (k : Nat) :
    DD [u0] (8 + k) % 2 = 0 ∧ DD [u1, u0] (8 + k) % 2 = 0 ∧
    DD [u2, u1, u0] (8 + k) % 2 = 0 ∧ DD [u3, u2, u1, u0] (8 + k) % 2 = 0 := by
  induction k with
  | zero =>
    have tab : ∀ a b c d : Fin 2,
        DD [z2 a] 8 % 2 = 0 ∧ DD [z2 b, z2 a] 8 % 2 = 0 ∧
        DD [z2 c, z2 b, z2 a] 8 % 2 = 0 ∧ DD [z2 d, z2 c, z2 b, z2 a] 8 % 2 = 0 := by
      decide +kernel
    have h0 := DD_mod_eq 2 [u0] [z2 (r2 u0)] (.cons (mod_r2 u0) .nil) 8
    have h1 := DD_mod_eq 2 [u1, u0] [z2 (r2 u1), z2 (r2 u0)]
      (.cons (mod_r2 u1) (.cons (mod_r2 u0) .nil)) 8
    have h2 := DD_mod_eq 2 [u2, u1, u0] [z2 (r2 u2), z2 (r2 u1), z2 (r2 u0)]
      (.cons (mod_r2 u2) (.cons (mod_r2 u1) (.cons (mod_r2 u0) .nil))) 8
    have h3 := DD_mod_eq 2 [u3, u2, u1, u0] [z2 (r2 u3), z2 (r2 u2), z2 (r2 u1), z2 (r2 u0)]
      (.cons (mod_r2 u3) (.cons (mod_r2 u2) (.cons (mod_r2 u1) (.cons (mod_r2 u0) .nil)))) 8
    have ht := tab (r2 u0) (r2 u1) (r2 u2) (r2 u3)
    simp only [Nat.add_zero]
    rw [h0, h1, h2, h3]; exact ht
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have az {r : Int} (hr : r % 2 = 0) (s : Int) : (r * s) % 2 = 0 := by
      rw [Int.mul_emod, hr]; simp
    have bz {r s : Int} (hr : r % 2 = 0) (hs : s % 2 = 0) : (r + s) % 2 = 0 := by
      rw [Int.add_emod, hr, hs]; simp
    simp only [DD, P] at h0 h1 h2 h3 ⊢
    exact ⟨az h0 _, bz h0 (az h1 _), bz h1 (az h2 _), bz h2 (az h3 _)⟩

theorem ztail4_mod2 (u0 u1 u2 u3 u4 : Int) (k : Nat) :
    DD [u0] (10 + k) % 2 = 0 ∧ DD [u1, u0] (10 + k) % 2 = 0 ∧
    DD [u2, u1, u0] (10 + k) % 2 = 0 ∧ DD [u3, u2, u1, u0] (10 + k) % 2 = 0 ∧
    DD [u4, u3, u2, u1, u0] (10 + k) % 2 = 0 := by
  induction k with
  | zero =>
    have tab : ∀ a b c d e : Fin 2,
        DD [z2 a] 10 % 2 = 0 ∧ DD [z2 b, z2 a] 10 % 2 = 0 ∧
        DD [z2 c, z2 b, z2 a] 10 % 2 = 0 ∧ DD [z2 d, z2 c, z2 b, z2 a] 10 % 2 = 0 ∧
        DD [z2 e, z2 d, z2 c, z2 b, z2 a] 10 % 2 = 0 := by
      decide +kernel
    have h0 := DD_mod_eq 2 [u0] [z2 (r2 u0)] (.cons (mod_r2 u0) .nil) 10
    have h1 := DD_mod_eq 2 [u1, u0] [z2 (r2 u1), z2 (r2 u0)]
      (.cons (mod_r2 u1) (.cons (mod_r2 u0) .nil)) 10
    have h2 := DD_mod_eq 2 [u2, u1, u0] [z2 (r2 u2), z2 (r2 u1), z2 (r2 u0)]
      (.cons (mod_r2 u2) (.cons (mod_r2 u1) (.cons (mod_r2 u0) .nil))) 10
    have h3 := DD_mod_eq 2 [u3, u2, u1, u0] [z2 (r2 u3), z2 (r2 u2), z2 (r2 u1), z2 (r2 u0)]
      (.cons (mod_r2 u3) (.cons (mod_r2 u2) (.cons (mod_r2 u1) (.cons (mod_r2 u0) .nil)))) 10
    have h4 := DD_mod_eq 2 [u4, u3, u2, u1, u0]
      [z2 (r2 u4), z2 (r2 u3), z2 (r2 u2), z2 (r2 u1), z2 (r2 u0)]
      (.cons (mod_r2 u4) (.cons (mod_r2 u3) (.cons (mod_r2 u2) (.cons (mod_r2 u1) (.cons (mod_r2 u0) .nil))))) 10
    have ht := tab (r2 u0) (r2 u1) (r2 u2) (r2 u3) (r2 u4)
    simp only [Nat.add_zero]
    rw [h0, h1, h2, h3, h4]; exact ht
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih
    have az {r : Int} (hr : r % 2 = 0) (s : Int) : (r * s) % 2 = 0 := by
      rw [Int.mul_emod, hr]; simp
    have bz {r s : Int} (hr : r % 2 = 0) (hs : s % 2 = 0) : (r + s) % 2 = 0 := by
      rw [Int.add_emod, hr, hs]; simp
    simp only [DD, P] at h0 h1 h2 h3 h4 ⊢
    exact ⟨az h0 _, bz h0 (az h1 _), bz h1 (az h2 _), bz h2 (az h3 _), bz h3 (az h4 _)⟩

theorem ztail3_mod4_22 (u0 u1 u2 u3 : Int)
    (h22 : u0 % 2 + u1 % 2 + u2 % 2 + u3 % 2 = 2) (k : Nat) :
    DD [u0] (6 + k) % 4 = 0 ∧ DD [u1, u0] (6 + k) % 4 = 0 ∧
    DD [u2, u1, u0] (6 + k) % 4 = 0 ∧ DD [u3, u2, u1, u0] (6 + k) % 4 = 0 := by
  induction k with
  | zero =>
    have tab : ∀ a b c d : Fin 4,
        z4 a % 2 + z4 b % 2 + z4 c % 2 + z4 d % 2 = 2 →
        DD [z4 a] 6 % 4 = 0 ∧ DD [z4 b, z4 a] 6 % 4 = 0 ∧
        DD [z4 c, z4 b, z4 a] 6 % 4 = 0 ∧ DD [z4 d, z4 c, z4 b, z4 a] 6 % 4 = 0 := by
      decide +kernel
    have h0 := DD_mod_eq 4 [u0] [z4 (r4 u0)] (.cons (mod_r4 u0) .nil) 6
    have h1 := DD_mod_eq 4 [u1, u0] [z4 (r4 u1), z4 (r4 u0)]
      (.cons (mod_r4 u1) (.cons (mod_r4 u0) .nil)) 6
    have h2 := DD_mod_eq 4 [u2, u1, u0] [z4 (r4 u2), z4 (r4 u1), z4 (r4 u0)]
      (.cons (mod_r4 u2) (.cons (mod_r4 u1) (.cons (mod_r4 u0) .nil))) 6
    have h3 := DD_mod_eq 4 [u3, u2, u1, u0] [z4 (r4 u3), z4 (r4 u2), z4 (r4 u1), z4 (r4 u0)]
      (.cons (mod_r4 u3) (.cons (mod_r4 u2) (.cons (mod_r4 u1) (.cons (mod_r4 u0) .nil)))) 6
    have hp : ∀ u : Int, z4 (r4 u) % 2 = u % 2 := fun u => by unfold z4 r4; dsimp; omega
    have h22' : z4 (r4 u0) % 2 + z4 (r4 u1) % 2 + z4 (r4 u2) % 2 + z4 (r4 u3) % 2 = 2 := by
      rw [hp, hp, hp, hp]; exact h22
    simp only [Nat.add_zero]
    rw [h0, h1, h2, h3]
    exact tab (r4 u0) (r4 u1) (r4 u2) (r4 u3) h22'
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have az {r : Int} (hr : r % 4 = 0) (s : Int) : (r * s) % 4 = 0 := by
      rw [Int.mul_emod, hr]; simp
    have bz {r s : Int} (hr : r % 4 = 0) (hs : s % 4 = 0) : (r + s) % 4 = 0 := by
      rw [Int.add_emod, hr, hs]; simp
    simp only [DD, P] at h0 h1 h2 h3 ⊢
    exact ⟨az h0 _, bz h0 (az h1 _), bz h1 (az h2 _), bz h2 (az h3 _)⟩

/-! ## Section 3: Actual Bessel Polynomials, Legendre's Formula & Exact Newton Expansion -/

def Bessel : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 1 + 2 * x
  | n + 2, x => (4 * (n : Int) + 6) * x * Bessel (n + 1) x + Bessel n x

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [fact]; exact Nat.mul_pos (Nat.succ_pos _) ih

def v2NatAux : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | k + 1, n => if n % 2 = 0 then 1 + v2NatAux k (n / 2) else 0

def v2Nat (n : Nat) : Nat := v2NatAux n n

def oddPartAux : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | k + 1, n => if n % 2 = 0 then oddPartAux k (n / 2) else n

def oddPart (n : Nat) : Nat := oddPartAux n n

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | k + 1, n => (n % 2) + popcountAux k (n / 2)

def popcount (n : Nat) : Nat := popcountAux n n

private theorem v2NatAux_eq : ∀ k1 k2 n : Nat, n ≤ k1 → n ≤ k2 → v2NatAux k1 n = v2NatAux k2 n := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 n h1 _
    have hn : n = 0 := by omega
    subst hn; cases k2 <;> rfl
  | succ k1 ih =>
    intro k2 n h1 h2
    cases n with
    | zero => cases k2 <;> rfl
    | succ n =>
      cases k2 with
      | zero => omega
      | succ k2 =>
        simp only [v2NatAux]
        split
        · rw [ih k2 ((n + 1) / 2) (by omega) (by omega)]
        · rfl

private theorem oddPartAux_eq : ∀ k1 k2 n : Nat, n ≤ k1 → n ≤ k2 → oddPartAux k1 n = oddPartAux k2 n := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 n h1 _
    have hn : n = 0 := by omega
    subst hn; cases k2 <;> rfl
  | succ k1 ih =>
    intro k2 n h1 h2
    cases n with
    | zero => cases k2 <;> rfl
    | succ n =>
      cases k2 with
      | zero => omega
      | succ k2 =>
        simp only [oddPartAux]
        split
        · rw [ih k2 ((n + 1) / 2) (by omega) (by omega)]
        · rfl

private theorem popcountAux_eq : ∀ k1 k2 n : Nat, n ≤ k1 → n ≤ k2 → popcountAux k1 n = popcountAux k2 n := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 n h1 _
    have hn : n = 0 := by omega
    subst hn; cases k2 <;> rfl
  | succ k1 ih =>
    intro k2 n h1 h2
    cases n with
    | zero => cases k2 <;> rfl
    | succ n =>
      cases k2 with
      | zero => omega
      | succ k2 =>
        simp only [popcountAux]
        rw [ih k2 ((n + 1) / 2) (by omega) (by omega)]

theorem v2Nat_unfold (n : Nat) (h : 0 < n) :
    v2Nat n = if n % 2 = 0 then 1 + v2Nat (n / 2) else 0 := by
  cases n with
  | zero => omega
  | succ n =>
    unfold v2Nat
    simp only [v2NatAux]
    split
    · rw [v2NatAux_eq n ((n + 1) / 2) ((n + 1) / 2) (by omega) (Nat.le_refl _)]
    · rfl

theorem oddPart_unfold (n : Nat) (h : 0 < n) :
    oddPart n = if n % 2 = 0 then oddPart (n / 2) else n := by
  cases n with
  | zero => omega
  | succ n =>
    unfold oddPart
    simp only [oddPartAux]
    split
    · rw [oddPartAux_eq n ((n + 1) / 2) ((n + 1) / 2) (by omega) (Nat.le_refl _)]
    · rfl

theorem popcount_unfold (n : Nat) (h : 0 < n) :
    popcount n = (n % 2) + popcount (n / 2) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold popcount
    simp only [popcountAux]
    rw [popcountAux_eq n ((n + 1) / 2) ((n + 1) / 2) (by omega) (Nat.le_refl _)]

theorem v2Nat_oddPart (n : Nat) (h : 0 < n) :
    2 ^ v2Nat n * oddPart n = n ∧ oddPart n % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [v2Nat_unfold n h, oddPart_unfold n h]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]
      have ⟨h1, h2⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨?_, h2⟩
      rw [Nat.add_comm 1, Nat.pow_succ', Nat.mul_assoc, h1]; omega
    · simp only [hev, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
      exact ⟨trivial, by omega⟩

theorem v2Nat_mul (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    v2Nat (a * b) = v2Nat a + v2Nat b ∧ oddPart (a * b) = oddPart a * oddPart b := by
  obtain ⟨ha1, ha2⟩ := v2Nat_oddPart a ha
  obtain ⟨hb1, hb2⟩ := v2Nat_oddPart b hb
  obtain ⟨hc1, hc2⟩ := v2Nat_oddPart (a * b) (Nat.mul_pos ha hb)
  have hprod : 2 ^ (v2Nat a + v2Nat b) * (oddPart a * oddPart b) = 2 ^ v2Nat (a * b) * oddPart (a * b) := by
    rw [hc1, Nat.pow_add]
    calc 2 ^ v2Nat a * 2 ^ v2Nat b * (oddPart a * oddPart b)
        = (2 ^ v2Nat a * oddPart a) * (2 ^ v2Nat b * oddPart b) := by grind only
      _ = a * b := by rw [ha1, hb1]
  have hodd_prod : (oddPart a * oddPart b) % 2 = 1 := by
    rw [Nat.mul_mod, ha2, hb2]
  -- Cancel powers of 2
  have uniq : ∀ e1 e2 o1 o2 : Nat, o1 % 2 = 1 → o2 % 2 = 1 →
      2 ^ e1 * o1 = 2 ^ e2 * o2 → e1 = e2 ∧ o1 = o2 := by
    intro e1
    induction e1 with
    | zero =>
      intro e2 o1 o2 ho1 ho2 heq
      cases e2 with
      | zero => simp at heq; exact ⟨rfl, heq⟩
      | succ e2 =>
        rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at heq
        omega
    | succ e1 ih =>
      intro e2 o1 o2 ho1 ho2 heq
      cases e2 with
      | zero =>
        rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at heq
        omega
      | succ e2 =>
        rw [Nat.pow_succ', Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc] at heq
        have ⟨he, ho⟩ := ih e2 o1 o2 ho1 ho2 (by omega)
        exact ⟨by omega, ho⟩
  obtain ⟨he, ho⟩ := uniq _ _ _ _ hodd_prod hc2 hprod
  exact ⟨he.symm, ho.symm⟩

theorem popcount_succ (n : Nat) :
    popcount (n + 1) + v2Nat (n + 1) = popcount n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · have hv : v2Nat (n + 1) = 0 := by
        rw [v2Nat_unfold (n + 1) (Nat.succ_pos n)]
        have hodd : (n + 1) % 2 ≠ 0 := by omega
        simp [hodd]
      have hp : popcount (n + 1) = 1 + popcount (n / 2) := by
        rw [popcount_unfold (n + 1) (Nat.succ_pos n)]
        have hmod : (n + 1) % 2 = 1 := by omega
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        rw [hmod, hdiv]
      have hpn : popcount n = popcount (n / 2) := by
        cases n with
        | zero => rfl
        | succ n' =>
          rw [popcount_unfold (n' + 1) (Nat.succ_pos n'), hev, Nat.zero_add]
      omega
    · have hodd : n % 2 = 1 := by omega
      let m := n / 2
      have hv : v2Nat (n + 1) = 1 + v2Nat (m + 1) := by
        rw [v2Nat_unfold (n + 1) (Nat.succ_pos n)]
        have h2 : (n + 1) % 2 = 0 := by omega
        have hdiv : (n + 1) / 2 = m + 1 := by omega
        simp [h2, hdiv]
      have hp1 : popcount (n + 1) = popcount (m + 1) := by
        rw [popcount_unfold (n + 1) (Nat.succ_pos n)]
        have h2 : (n + 1) % 2 = 0 := by omega
        have hdiv : (n + 1) / 2 = m + 1 := by omega
        rw [h2, hdiv, Nat.zero_add]
      have hp0 : popcount n = 1 + popcount m := by
        rw [popcount_unfold n (by omega), hodd]
      have hih := ih m (by omega)
      omega

theorem popcount_pos (n : Nat) (h : 1 ≤ n) : 1 ≤ popcount n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [popcount_unfold n (by omega)]
    by_cases hmod : n % 2 = 1
    · omega
    · have := ih (n / 2) (by omega) (by omega); omega

/-- **Legendre's Formula:** `v₂(n!) + s₂(n) = n` for all `n : Nat`. -/
theorem legendre (n : Nat) : v2Nat (fact n) + popcount n = n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fact, (v2Nat_mul (n + 1) (fact n) (Nat.succ_pos _) (fact_pos n)).1]
    have hp := popcount_succ n
    omega

theorem oddPart_fact_dvd (j N : Nat) (h : j ≤ N) :
    oddPart (fact j) ∣ oddPart (fact N) := by
  induction N with
  | zero =>
    have hj : j = 0 := by omega
    subst hj; exact Nat.dvd_refl _
  | succ N ih =>
    by_cases hj : j = N + 1
    · subst hj; exact Nat.dvd_refl _
    · rw [fact, (v2Nat_mul (N + 1) (fact N) (Nat.succ_pos _) (fact_pos N)).2]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

def oddFact (N : Nat) : Int := (oddPart (fact N) : Int)

theorem oddFact_odd (N : Nat) : oddFact N % 2 = 1 := by
  unfold oddFact
  have h := (v2Nat_oddPart (fact N) (fact_pos N)).2
  omega

theorem oddFact_ne_zero (N : Nat) : oddFact N ≠ 0 := by
  have := oddFact_odd N; omega

def besselCoeff (N j : Nat) : Int :=
  if 1 ≤ j ∧ j ≤ N then
    ((oddPart (fact N) / oddPart (fact j) : Nat) : Int) * (2 : Int) ^ (popcount j - 1)
  else 0

theorem besselCoeff_mul_oddFact (N j : Nat) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    besselCoeff N j * (oddPart (fact j) : Int) = oddFact N * (2 : Int) ^ (popcount j - 1) := by
  simp only [besselCoeff, hj1, hjN, and_self, ↓reduceIte, oddFact]
  have hdvd := oddPart_fact_dvd j N hjN
  have hmul : (oddPart (fact N) / oddPart (fact j)) * oddPart (fact j) = oddPart (fact N) :=
    Nat.div_mul_cancel hdvd
  have hmulI : ((oddPart (fact N) / oddPart (fact j) : Nat) : Int) * (oddPart (fact j) : Int) =
      (oddPart (fact N) : Int) := by exact_mod_cast hmul
  grind only

theorem besselCoeff_mul_fact (N j : Nat) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    besselCoeff N j * (fact j : Int) = oddFact N * (2 : Int) ^ (j - 1) := by
  have hv := (v2Nat_oddPart (fact j) (fact_pos j)).1
  have hvI : (2 : Int) ^ v2Nat (fact j) * (oddPart (fact j) : Int) = (fact j : Int) := by
    exact_mod_cast hv
  have hleg := legendre j
  have hpos := popcount_pos j hj1
  have hm := besselCoeff_mul_oddFact N j hj1 hjN
  calc besselCoeff N j * (fact j : Int)
      = besselCoeff N j * ((2 : Int) ^ v2Nat (fact j) * (oddPart (fact j) : Int)) := by rw [hvI]
    _ = (2 : Int) ^ v2Nat (fact j) * (besselCoeff N j * (oddPart (fact j) : Int)) := by grind only
    _ = (2 : Int) ^ v2Nat (fact j) * (oddFact N * (2 : Int) ^ (popcount j - 1)) := by rw [hm]
    _ = oddFact N * ((2 : Int) ^ v2Nat (fact j) * (2 : Int) ^ (popcount j - 1)) := by grind only
    _ = oddFact N * (2 : Int) ^ (v2Nat (fact j) + (popcount j - 1)) := by rw [Int.pow_add]
    _ = oddFact N * (2 : Int) ^ (j - 1) := by rw [show v2Nat (fact j) + (popcount j - 1) = j - 1 by omega]

theorem besselCoeff_succ_rel (N j : Nat) (hj1 : 1 ≤ j) (hjN : j + 1 ≤ N) :
    besselCoeff N (j + 1) * ((j + 1 : Nat) : Int) = 2 * besselCoeff N j := by
  have h1 := besselCoeff_mul_fact N (j + 1) (by omega) hjN
  have h2 := besselCoeff_mul_fact N j hj1 (by omega)
  have hf : (fact (j + 1) : Int) = ((j + 1 : Nat) : Int) * (fact j : Int) := by
    simp only [fact]; push_cast; rfl
  have hfpos : (fact j : Int) ≠ 0 := by have := fact_pos j; omega
  have hpow : (2 : Int) ^ (j + 1 - 1) = 2 * (2 : Int) ^ (j - 1) := by
    rw [show j + 1 - 1 = (j - 1) + 1 by omega, Int.pow_succ']
  have hmul : (besselCoeff N (j + 1) * ((j + 1 : Nat) : Int)) * (fact j : Int) =
      (2 * besselCoeff N j) * (fact j : Int) := by
    calc (besselCoeff N (j + 1) * ((j + 1 : Nat) : Int)) * (fact j : Int)
        = besselCoeff N (j + 1) * (fact (j + 1) : Int) := by rw [hf]; grind only
      _ = oddFact N * (2 : Int) ^ (j + 1 - 1) := h1
      _ = 2 * (oddFact N * (2 : Int) ^ (j - 1)) := by rw [hpow]; grind only
      _ = 2 * (besselCoeff N j * (fact j : Int)) := by rw [← h2]
      _ = (2 * besselCoeff N j) * (fact j : Int) := by grind only
  exact Int.eq_of_mul_eq_mul_right hfpos hmul

/-- Triangular Newton evaluation `ev c x f N = ∑_{j=1}^N c(j) * f(j) * x^(j-1)`. -/
def ev (c : Nat → Int) (x : Int) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i + 1 => ev c x f i + c (i + 1) * (f (i + 1) * x ^ i)

def W (c : Nat → Int) (x : Int) (us : List Int) (N : Nat) : Int :=
  ev c x (DD us) N

theorem ev_linear (c f g h : Nat → Int) (x d : Int)
    (he : ∀ i, f i - g i = d * h i) (N : Nat) :
    ev c x f N - ev c x g N = d * ev c x h N := by
  induction N with
  | zero => simp [ev]
  | succ i ih =>
    simp only [ev]
    have hi := he (i + 1)
    grind only

theorem W_step (c : Nat → Int) (x u v : Int) (us : List Int) (N : Nat) :
    W c x (u :: us) N - W c x (v :: us) N = (u - v) * W c x (u :: v :: us) N :=
  ev_linear c (DD (u :: us)) (DD (v :: us)) (DD (u :: v :: us)) x (u - v) (DD_step u v us) N

theorem W_swap (c : Nat → Int) (x u v : Int) (us : List Int) (N : Nat) :
    W c x (u :: v :: us) N = W c x (v :: u :: us) N := by
  unfold W
  induction N with
  | zero => rfl
  | succ i ih => simp only [ev, ih, DD_swap]

theorem P_two_diff (n j : Nat) :
    2 * (t n - t j) = ((n : Int) - (j : Int)) * ((n : Int) + (j : Int) + 1) := by
  unfold t
  have heven : ∀ m : Nat, 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    intro m
    have hd : 2 ∣ m * (m + 1) := by
      apply Nat.dvd_of_mod_eq_zero
      by_cases h : m % 2 = 0
      · rw [Nat.mul_mod, h]; simp
      · have h1 : (m + 1) % 2 = 0 := by omega
        rw [Nat.mul_mod, h1]; simp
    exact Nat.mul_div_cancel' hd
  have h1I : 2 * ((n * (n + 1) / 2 : Nat) : Int) = (n : Int) * ((n : Int) + 1) := by
    exact_mod_cast heven n
  have h2I : 2 * ((j * (j + 1) / 2 : Nat) : Int) = (j : Int) * ((j : Int) + 1) := by
    exact_mod_cast heven j
  grind only

theorem P_step_diff (n j : Nat) :
    P (t (n + 2)) (j + 1) - P (t n) (j + 1) =
      ((j + 1 : Nat) : Int) * (2 * (n : Int) + 3) * P (t (n + 1)) j := by
  -- Prove simultaneously:
  -- 2^(j+1) * P (t (n+2)) (j+1) = (n+j+2)*(n+j+3) * (2^j * P (t (n+1)) j)
  -- 2^(j+1) * P (t n) (j+1)     = (n-j)*(n-j+1)   * (2^j * P (t (n+1)) j)
  have hup : ∀ k : Nat, (2 : Int) ^ (k + 1) * P (t (n + 2)) (k + 1) =
      ((n : Int) + (k : Int) + 2) * ((n : Int) + (k : Int) + 3) * ((2 : Int) ^ k * P (t (n + 1)) k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, Int.pow_one, Int.pow_zero, Int.one_mul, P, Int.one_mul]
      have h := P_two_diff (n + 2) 0
      simp only [t, Nat.zero_mul, Nat.zero_div] at h ⊢
      grind only
    | succ k ih =>
      rw [P, Int.pow_succ, show (2 : Int) ^ (k + 1) * 2 * (P (t (n + 2)) (k + 1) * (t (n + 2) - t (k + 1))) =
          ((2 : Int) ^ (k + 1) * P (t (n + 2)) (k + 1)) * (2 * (t (n + 2) - t (k + 1))) by grind only]
      rw [ih, P_two_diff (n + 2) (k + 1)]
      rw [P, Int.pow_succ, show (2 : Int) ^ k * 2 * (P (t (n + 1)) k * (t (n + 1) - t k)) =
          ((2 : Int) ^ k * P (t (n + 1)) k) * (2 * (t (n + 1) - t k)) by grind only]
      rw [P_two_diff (n + 1) k]
      push_cast
      grind only
  have hdn : ∀ k : Nat, (2 : Int) ^ (k + 1) * P (t n) (k + 1) =
      ((n : Int) - (k : Int)) * ((n : Int) - (k : Int) + 1) * ((2 : Int) ^ k * P (t (n + 1)) k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, Int.pow_one, Int.pow_zero, Int.one_mul, P]
      have h := P_two_diff n 0
      simp only [t, Nat.zero_mul, Nat.zero_div] at h ⊢
      grind only
    | succ k ih =>
      rw [P, Int.pow_succ, show (2 : Int) ^ (k + 1) * 2 * (P (t n) (k + 1) * (t n - t (k + 1))) =
          ((2 : Int) ^ (k + 1) * P (t n) (k + 1)) * (2 * (t n - t (k + 1))) by grind only]
      rw [ih, P_two_diff n (k + 1)]
      rw [P, Int.pow_succ, show (2 : Int) ^ k * 2 * (P (t (n + 1)) k * (t (n + 1) - t k)) =
          ((2 : Int) ^ k * P (t (n + 1)) k) * (2 * (t (n + 1) - t k)) by grind only]
      rw [P_two_diff (n + 1) k]
      push_cast
      grind only
  have h2pow : (2 : Int) ^ (j + 1) ≠ 0 := by
    induction (j + 1) with
    | zero => decide
    | succ m ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih (by decide)
  apply Int.eq_of_mul_eq_mul_left h2pow
  have hu := hup j
  have hd := hdn j
  rw [Int.mul_sub, hu, hd, Int.pow_succ]
  push_cast
  grind only

/-- **Exact Integral Triangular-Newton Expansion of Actual Bessel Polynomials `B_n(x) = y_n(2x)`:**
    For every `N` and every `n ≤ N`,
    `oddFact N * Bessel n x = oddFact N + 2 * x * ev (besselCoeff N) x (DD [t n]) N`. -/
theorem bessel_newton_eq (N : Nat) :
    ∀ n : Nat, n ≤ N → ∀ x : Int,
      oddFact N * Bessel n x = oddFact N + 2 * x * ev (besselCoeff N) x (DD [t n]) N := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn x
    match n with
    | 0 =>
      have hz : ∀ m : Nat, ev (besselCoeff N) x (DD [t 0]) m = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [ev, ihm, DD_P_eq, P_zero_of_lt 0 (m + 1) (Nat.succ_pos m)]
          simp
      rw [Bessel, hz N]; grind only
    | 1 =>
      have h1 : ∀ m : Nat, 1 ≤ m → m ≤ N → ev (besselCoeff N) x (DD [t 1]) m = oddFact N := by
        intro m hm1 hmN
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero =>
            simp only [ev, Int.zero_add, Int.pow_zero, Int.mul_one, DD_P_eq]
            have hp1 : P (t 1) 1 = 1 := by decide
            rw [hp1, Int.mul_one]
            have hc1 := besselCoeff_mul_fact N 1 (by omega) hmN
            simp only [fact] at hc1
            grind only
          | succ m =>
            rw [ev, ihm (by omega) (by omega), DD_P_eq, P_zero_of_lt 1 (m + 2) (by omega)]
            simp
      rw [Bessel, h1 N (by omega) (Nat.le_refl N)]; grind only
    | n + 2 =>
      have h0 := ih n (by omega) (by omega) x
      have h1 := ih (n + 1) (by omega) (by omega) x
      rw [Bessel]
      have hdiff : ∀ m : Nat, 1 ≤ m → m ≤ N →
          ev (besselCoeff N) x (DD [t (n + 2)]) m - ev (besselCoeff N) x (DD [t n]) m =
            (2 * (n : Int) + 3) * (oddFact N + 2 * x * ev (besselCoeff N) x (DD [t (n + 1)]) (m - 1)) := by
        intro m hm1 hmN
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero =>
            simp only [ev, Nat.sub_self, Int.zero_add, Int.pow_zero, Int.mul_one, DD_P_eq]
            have hd := P_step_diff n 0
            have hp0 : P (t (n + 1)) 0 = 1 := rfl
            rw [hp0, Int.mul_one] at hd
            have hc1 := besselCoeff_mul_fact N 1 (by omega) hmN
            simp only [fact] at hc1
            have hc1' : besselCoeff N 1 = oddFact N := by grind only
            rw [hc1']
            calc oddFact N * P (t (n + 2)) 1 - oddFact N * P (t n) 1
                = oddFact N * (P (t (n + 2)) 1 - P (t n) 1) := by grind only
              _ = oddFact N * (((0 + 1 : Nat) : Int) * (2 * (n : Int) + 3)) := by rw [hd]
              _ = (2 * (n : Int) + 3) * (oddFact N + 2 * x * 0) := by grind only
          | succ m =>
            have hstep := ihm (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at hstep ⊢
            have hd := P_step_diff n (m + 1)
            have hc := besselCoeff_succ_rel N (m + 1) (by omega) hmN
            have hpow : x ^ (m + 1) = x ^ m * x := Int.pow_succ x m
            have hterm : besselCoeff N (m + 2) * (P (t (n + 2)) (m + 2) * x ^ (m + 1)) -
                besselCoeff N (m + 2) * (P (t n) (m + 2) * x ^ (m + 1)) =
                (2 * (n : Int) + 3) * (2 * x * (besselCoeff N (m + 1) * (P (t (n + 1)) (m + 1) * x ^ m))) := by
              calc besselCoeff N (m + 2) * (P (t (n + 2)) (m + 2) * x ^ (m + 1)) -
                    besselCoeff N (m + 2) * (P (t n) (m + 2) * x ^ (m + 1))
                  = besselCoeff N (m + 2) * (P (t (n + 2)) (m + 2) - P (t n) (m + 2)) * x ^ (m + 1) := by grind only
                _ = besselCoeff N (m + 2) * (((m + 2 : Nat) : Int) * (2 * (n : Int) + 3) * P (t (n + 1)) (m + 1)) * (x ^ m * x) := by
                    rw [hd, hpow]
                _ = (besselCoeff N (m + 2) * ((m + 2 : Nat) : Int)) * ((2 * (n : Int) + 3) * P (t (n + 1)) (m + 1) * (x ^ m * x)) := by grind only
                _ = (2 * besselCoeff N (m + 1)) * ((2 * (n : Int) + 3) * P (t (n + 1)) (m + 1) * (x ^ m * x)) := by rw [hc]
                _ = (2 * (n : Int) + 3) * (2 * x * (besselCoeff N (m + 1) * (P (t (n + 1)) (m + 1) * x ^ m))) := by grind only
            have hev_l : ev (besselCoeff N) x (DD [t (n + 2)]) (m + 2) =
                ev (besselCoeff N) x (DD [t (n + 2)]) (m + 1) +
                  besselCoeff N (m + 2) * (P (t (n + 2)) (m + 2) * x ^ (m + 1)) := by
              rw [ev, DD_P_eq]
            have hev_r : ev (besselCoeff N) x (DD [t n]) (m + 2) =
                ev (besselCoeff N) x (DD [t n]) (m + 1) +
                  besselCoeff N (m + 2) * (P (t n) (m + 2) * x ^ (m + 1)) := by
              rw [ev, DD_P_eq]
            have hev_m : ev (besselCoeff N) x (DD [t (n + 1)]) (m + 1) =
                ev (besselCoeff N) x (DD [t (n + 1)]) m +
                  besselCoeff N (m + 1) * (P (t (n + 1)) (m + 1) * x ^ m) := by
              rw [ev, DD_P_eq]
            rw [hev_l, hev_r, hev_m]
            grind only
      have htop : ev (besselCoeff N) x (DD [t (n + 1)]) N =
          ev (besselCoeff N) x (DD [t (n + 1)]) (N - 1) := by
        cases hN : N with
        | zero => omega
        | succ N' =>
          simp only [Nat.add_sub_cancel, ev, DD_P_eq]
          rw [P_zero_of_lt (n + 1) (N' + 1) (by omega)]; simp
      have hD := hdiff N (by omega) (Nat.le_refl N)
      rw [← htop] at hD
      grind only

/-! ## Section 4: The 4-Stage Same-Parity Cascade (`W₆ → W₅ → W₄ → W₃`) & All `d = 3, 4` Laws -/

def besselA16 : Nat → Int
  | 1 => 1 | 2 => 1 | 3 => 6 | 4 => 11 | 5 => 14 | 6 => 10 | 7 => 12
  | 8 => 3 | 9 => 6 | 10 => 14 | 11 => 4 | 12 => 14 | 13 => 12
  | _ => 0

private def oddInv16 : Nat → Int
  | 1 => 1 | 2 => 1 | 3 => 11 | 4 => 11 | 5 => 15 | 6 => 5 | 7 => 3
  | 8 => 3 | 9 => 11 | 10 => 15 | 11 => 13 | 12 => 15 | 13 => 11
  | _ => 1

private theorem oddPart_fact_inv16 :
    ∀ j : Fin 14, 1 ≤ j.val →
      ((oddPart (fact j.val) : Int) * oddInv16 j.val) % 16 = 1 ∧
      ((2 : Int) ^ (popcount j.val - 1) * oddInv16 j.val) % 16 = besselA16 j.val := by
  decide +kernel

theorem besselCoeff_mod16 (N j : Nat) (hj1 : 1 ≤ j) (hj13 : j ≤ 13) (hN : 13 ≤ N) :
    besselCoeff N j % 16 = (oddFact N * besselA16 j) % 16 := by
  have ⟨hinv, ha⟩ := oddPart_fact_inv16 ⟨j, by omega⟩ hj1
  have hm := besselCoeff_mul_oddFact N j hj1 (by omega)
  have h1 : (besselCoeff N j * ((oddPart (fact j) : Int) * oddInv16 j)) % 16 =
      (oddFact N * ((2 : Int) ^ (popcount j - 1) * oddInv16 j)) % 16 := by
    have heq : besselCoeff N j * ((oddPart (fact j) : Int) * oddInv16 j) =
        oddFact N * ((2 : Int) ^ (popcount j - 1) * oddInv16 j) := by
      calc besselCoeff N j * ((oddPart (fact j) : Int) * oddInv16 j)
          = (besselCoeff N j * (oddPart (fact j) : Int)) * oddInv16 j := by grind only
        _ = (oddFact N * (2 : Int) ^ (popcount j - 1)) * oddInv16 j := by rw [hm]
        _ = oddFact N * ((2 : Int) ^ (popcount j - 1) * oddInv16 j) := by grind only
    rw [heq]
  rw [Int.mul_emod (besselCoeff N j), hinv, Int.mul_one, Int.emod_emod] at h1
  rw [Int.mul_emod (oddFact N), ha] at h1
  have hb_mod : besselA16 j % 16 = besselA16 j := by rw [← ha, Int.emod_emod]
  rw [h1, Int.mul_emod (oddFact N), hb_mod]

theorem ev_cut_mod (c : Nat → Int) (x : Int) (f : Nat → Int) (m : Int) (K : Nat)
    (hzero : ∀ k : Nat, f (K + 1 + k) % m = 0) (r : Nat) :
    ev c x f (K + r) % m = ev c x f K % m := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, ev, Int.add_emod, ih, Int.mul_emod, Int.mul_emod (f _)]
    have hz := hzero r
    rw [show K + 1 + r = K + r + 1 by omega] at hz
    rw [hz]; simp

theorem ev_bessel_to_A16 (N K : Nat) (hK : K ≤ 13) (hN : 13 ≤ N) (x : Int) (f : Nat → Int)
    (m : Int) (hm : m ∣ 16) :
    ev (besselCoeff N) x f K % m = (oddFact N * ev besselA16 x f K) % m := by
  obtain ⟨q, hq⟩ := hm
  have hmod : ∀ a b : Int, a % 16 = b % 16 → a % m = b % m := by
    intro a b hab
    have hd : (16 : Int) ∣ a - b := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hab]; simp)
    have hdm : m ∣ a - b := Int.dvd_trans ⟨q, hq⟩ hd
    have h0 : (a - b) % m = 0 := Int.emod_eq_zero_of_dvd hdm
    rw [Int.sub_emod] at h0
    by_cases hm0 : m = 0
    · subst hm0; simp at hq
    · have ha := Int.emod_nonneg a hm0
      have hb := Int.emod_nonneg b hm0
      have ha' := Int.emod_lt a hm0
      have hb' := Int.emod_lt b hm0
      have : (a % m - b % m) % m = 0 := h0
      obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero this
      have hmpos : 0 < m.natAbs := by omega
      -- Since |a%m - b%m| < |m|, w = 0
      have hlt : (a % m - b % m).natAbs < m.natAbs := by omega
      have hnat : (a % m - b % m).natAbs = m.natAbs * w.natAbs := by
        have := congrArg Int.natAbs hw; simpa [Int.natAbs_mul] using this
      cases hw0 : w.natAbs with
      | zero => rw [hw0, Nat.mul_zero] at hnat; omega
      | succ t =>
        have : m.natAbs ≤ m.natAbs * (t + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        rw [hw0] at hnat; omega
  induction K with
  | zero => simp [ev]
  | succ i ih =>
    simp only [ev]
    have hi := ih (by omega)
    have hc := hmod (besselCoeff N (i + 1)) (oddFact N * besselA16 (i + 1))
      (besselCoeff_mod16 N (i + 1) (by omega) hK hN)
    rw [Int.add_emod, hi, Int.mul_emod (besselCoeff N (i + 1)), hc,
        show oddFact N * (ev besselA16 x f i + besselA16 (i + 1) * (f (i + 1) * x ^ i)) =
          oddFact N * ev besselA16 x f i + (oddFact N * besselA16 (i + 1)) * (f (i + 1) * x ^ i) by grind only,
        Int.add_emod (oddFact N * ev besselA16 x f i), Int.mul_emod (oddFact N * besselA16 (i + 1))]

theorem ev_x_mod (c : Nat → Int) (f : Nat → Int) (m : Int) {x y : Int}
    (hx : x % m = y % m) (K : Nat) :
    ev c x f K % m = ev c y f K % m := by
  have hpow : ∀ i : Nat, x ^ i % m = y ^ i % m := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, Int.mul_emod (y ^ i), ih, hx]
  induction K with
  | zero => rfl
  | succ i ih =>
    simp only [ev]
    rw [Int.add_emod, Int.add_emod (ev c y f i), ih,
        Int.mul_emod, Int.mul_emod (c (i + 1)),
        Int.mul_emod (f (i + 1)), Int.mul_emod (f (i + 1)) (y ^ i), hpow i]

/-! ### Stage 0–3: The Exact Same-Parity Cascade (`W₆ → W₅ → W₄ → W₃`) -/

private theorem cascade_base_check :
    (∀ p : Fin 2, W besselA16 1 [z2 p, z2 p, z2 p, z2 p, z2 p, z2 p, z2 p] 13 % 2 = 0) ∧
    (∀ p : Fin 2, ∀ x : Fin 4, z4 x % 2 = 1 →
      W besselA16 (z4 x) [z2 p, z2 p, z2 p, z2 p, z2 p, z2 p] 13 % 4 = 0) ∧
    (∀ p : Fin 2, ∀ x : Fin 8, (x.val : Int) % 2 = 1 →
      W besselA16 (x.val : Int) [z2 p, z2 p, z2 p, z2 p, z2 p] 13 % 8 = 4) ∧
    (∀ p : Fin 2, ∀ x : Fin 16, (x.val : Int) % 2 = 1 →
      W besselA16 (x.val : Int) [z2 p, z2 p, z2 p, z2 p] 13 % 16 =
        if (x.val : Int) % 4 = 1 then 8 else 0) := by
  decide +kernel

/-- **Stage 0 (`W₆ ≡ 0 mod 2`):** On every same-parity 7-tuple and odd `x`, `2 ∣ W₆`. -/
theorem W6_same_mod2 (N : Nat) (hN : 13 ≤ N) (x : Int) (hx : x % 2 = 1)
    (u0 u1 u2 u3 u4 u5 u6 : Int) (hp : AllPar 0 [u6, u5, u4, u3, u2, u1, u0] ∨
      AllPar 1 [u6, u5, u4, u3, u2, u1, u0]) :
    W (besselCoeff N) x [u6, u5, u4, u3, u2, u1, u0] N % 2 = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  unfold W
  rw [ev_cut_mod _ _ _ 2 13 (fun k =>
    Int.emod_eq_zero_of_dvd (universal_same_parity_cutoff 6 1 k _ rfl hp)) r]
  rw [ev_bessel_to_A16 (13 + r) 13 (Nat.le_refl 13) (by omega) x _ 2 (by decide)]
  rw [Int.mul_emod]
  have hred : ev besselA16 x (DD [u6, u5, u4, u3, u2, u1, u0]) 13 % 2 = 0 := by
    rw [ev_x_mod besselA16 _ 2 (y := 1) (by omega)]
    rcases hp with h0 | h1
    · have hfl : ListModEq 2
          [u6, u5, u4, u3, u2, u1, u0] [0, 0, 0, 0, 0, 0, 0] := by
        simp only [AllPar] at h0
        exact .cons h0.1 (.cons h0.2.1 (.cons h0.2.2.1 (.cons h0.2.2.2.1
          (.cons h0.2.2.2.2.1 (.cons h0.2.2.2.2.2.1 (.cons h0.2.2.2.2.2.2.1 .nil))))))
      have hdd : ∀ K, ev besselA16 1 (DD [u6, u5, u4, u3, u2, u1, u0]) K % 2 =
          ev besselA16 1 (DD [0, 0, 0, 0, 0, 0, 0]) K % 2 := by
        intro K; induction K with
        | zero => rfl
        | succ i ih =>
          simp only [ev]
          rw [Int.add_emod, Int.add_emod (ev _ _ _ i), ih,
              Int.mul_emod, Int.mul_emod (besselA16 _),
              Int.mul_emod (DD _ _), Int.mul_emod (DD [0,0,0,0,0,0,0] _),
              DD_mod_eq 2 _ _ hfl (i + 1)]
      rw [hdd 13]
      exact cascade_base_check.1 ⟨0, by decide⟩
    · have hfl : ListModEq 2
          [u6, u5, u4, u3, u2, u1, u0] [1, 1, 1, 1, 1, 1, 1] := by
        simp only [AllPar] at h1
        exact .cons h1.1 (.cons h1.2.1 (.cons h1.2.2.1 (.cons h1.2.2.2.1
          (.cons h1.2.2.2.2.1 (.cons h1.2.2.2.2.2.1 (.cons h1.2.2.2.2.2.2.1 .nil))))))
      have hdd : ∀ K, ev besselA16 1 (DD [u6, u5, u4, u3, u2, u1, u0]) K % 2 =
          ev besselA16 1 (DD [1, 1, 1, 1, 1, 1, 1]) K % 2 := by
        intro K; induction K with
        | zero => rfl
        | succ i ih =>
          simp only [ev]
          rw [Int.add_emod, Int.add_emod (ev _ _ _ i), ih,
              Int.mul_emod, Int.mul_emod (besselA16 _),
              Int.mul_emod (DD _ _), Int.mul_emod (DD [1,1,1,1,1,1,1] _),
              DD_mod_eq 2 _ _ hfl (i + 1)]
      rw [hdd 13]
      exact cascade_base_check.1 ⟨1, by decide⟩
  rw [hred]; simp

/-- Helper: shifting ANY coordinate of a same-parity list preserves same-parity and steps `W` by `W_{d+1}`. -/
private theorem W_shift_head_mod {m : Int} {c : Nat → Int} {x : Int} {N : Nat}
    {u v : Int} {us : List Int} (heven : (u - v) % 2 = 0)
    (hnext : (2 * W c x (u :: v :: us) N) % m = 0) :
    W c x (u :: us) N % m = W c x (v :: us) N % m := by
  have hs := W_step c x u v us N
  have h2 : u - v = 2 * ((u - v) / 2) := by omega
  have hd : m ∣ (W c x (u :: us) N - W c x (v :: us) N) := by
    rw [hs, h2]
    have hdm : m ∣ 2 * W c x (u :: v :: us) N := Int.dvd_of_emod_eq_zero hnext
    obtain ⟨k, hk⟩ := hdm
    exact ⟨((u - v) / 2) * k, by grind only⟩
  have h0 := Int.emod_eq_zero_of_dvd hd
  rw [Int.sub_emod] at h0
  by_cases hm0 : m = 0
  · subst hm0; simp at hd; omega
  · obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero h0
    have ha := Int.emod_nonneg (W c x (u :: us) N) hm0
    have hb := Int.emod_nonneg (W c x (v :: us) N) hm0
    have ha' := Int.emod_lt (W c x (u :: us) N) hm0
    have hb' := Int.emod_lt (W c x (v :: us) N) hm0
    have hlt : (W c x (u :: us) N % m - W c x (v :: us) N % m).natAbs < m.natAbs := by omega
    have hnat : (W c x (u :: us) N % m - W c x (v :: us) N % m).natAbs = m.natAbs * w.natAbs := by
      have := congrArg Int.natAbs hw; simpa [Int.natAbs_mul] using this
    cases hw0 : w.natAbs with
    | zero => rw [hw0, Nat.mul_zero] at hnat; omega
    | succ t =>
      have : m.natAbs ≤ m.natAbs * (t + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      rw [hw0] at hnat; omega

private theorem W_congr_DD (c : Nat → Int) (x : Int) (us vs : List Int) (N : Nat)
    (h : ∀ j, DD us j = DD vs j) : W c x us N = W c x vs N := by
  unfold W
  induction N with
  | zero => rfl
  | succ i ih => simp only [ev, h, ih]

private theorem DD_swap1 (u v w : Int) (l : List Int) (j : Nat) :
    DD (u :: v :: w :: l) j = DD (u :: w :: v :: l) j := by
  induction j with
  | zero => simp [DD]
  | succ j ih => simp only [DD, DD_swap v w l j, ih]

private theorem DD_swap2 (u v w s : Int) (l : List Int) (j : Nat) :
    DD (u :: v :: w :: s :: l) j = DD (u :: v :: s :: w :: l) j := by
  induction j with
  | zero => simp [DD]
  | succ j ih => simp only [DD, DD_swap1 v w s l j, ih]

private theorem DD_swap3 (u v w s q : Int) (l : List Int) (j : Nat) :
    DD (u :: v :: w :: s :: q :: l) j = DD (u :: v :: w :: q :: s :: l) j := by
  induction j with
  | zero => simp [DD]
  | succ j ih => simp only [DD, DD_swap2 v w s q l j, ih]

private theorem DD_swap4 (u v w s q r : Int) (l : List Int) (j : Nat) :
    DD (u :: v :: w :: s :: q :: r :: l) j = DD (u :: v :: w :: s :: r :: q :: l) j := by
  induction j with
  | zero => simp [DD]
  | succ j ih => simp only [DD, DD_swap3 v w s q r l j, ih]

/-- Helper: move element `i` of a list to the front via `W_swap` (concrete swap lemmas for 4, 5, 6 coords). -/
private theorem W_rot6 (c : Nat → Int) (x a b d e f g : Int) (N : Nat) :
    W c x [a, b, d, e, f, g] N = W c x [b, d, e, f, g, a] N := by
  rw [W_swap,
      W_congr_DD c x _ _ N (DD_swap1 b a d [e, f, g]),
      W_congr_DD c x _ _ N (DD_swap2 b d a e [f, g]),
      W_congr_DD c x _ _ N (DD_swap3 b d e a f [g]),
      W_congr_DD c x _ _ N (DD_swap4 b d e f a g [])]

private theorem W_rot5 (c : Nat → Int) (x a b d e f : Int) (N : Nat) :
    W c x [a, b, d, e, f] N = W c x [b, d, e, f, a] N := by
  rw [W_swap,
      W_congr_DD c x _ _ N (DD_swap1 b a d [e, f]),
      W_congr_DD c x _ _ N (DD_swap2 b d a e [f]),
      W_congr_DD c x _ _ N (DD_swap3 b d e a f [])]

private theorem W_rot4 (c : Nat → Int) (x a b d e : Int) (N : Nat) :
    W c x [a, b, d, e] N = W c x [b, d, e, a] N := by
  rw [W_swap,
      W_congr_DD c x _ _ N (DD_swap1 b a d [e]),
      W_congr_DD c x _ _ N (DD_swap2 b d a e [])]

/-- **Stage 1 (`W₅ ≡ 0 mod 4`):** On every same-parity 6-tuple and odd `x`, `4 ∣ W₅`. -/
theorem W5_same_mod4 (N : Nat) (hN : 13 ≤ N) (x : Int) (hx : x % 2 = 1)
    (u0 u1 u2 u3 u4 u5 : Int)
    (hp : AllPar 0 [u5, u4, u3, u2, u1, u0] ∨ AllPar 1 [u5, u4, u3, u2, u1, u0]) :
    W (besselCoeff N) x [u5, u4, u3, u2, u1, u0] N % 4 = 0 := by
  have hstep : ∀ (p : Int), (p = 0 ∨ p = 1) →
      ∀ (a b d e f g : Int), AllPar p [a, b, d, e, f, g] →
      W (besselCoeff N) x [a, b, d, e, f, g] N % 4 =
      W (besselCoeff N) x [p, b, d, e, f, g] N % 4 := by
    intro p hpp a b d e f g hall
    apply W_shift_head_mod (by simp only [AllPar] at hall; omega)
    have h6 : AllPar 0 [a, p, b, d, e, f, g] ∨ AllPar 1 [a, p, b, d, e, f, g] := by
      rcases hpp with rfl | rfl
      · left; exact ⟨hall.1, rfl, hall.2⟩
      · right; exact ⟨hall.1, rfl, hall.2⟩
    have hw6 := W6_same_mod2 N hN x hx g f e d b p a h6
    omega
  have hbase : ∀ (p : Fin 2), W (besselCoeff N) x [z2 p, z2 p, z2 p, z2 p, z2 p, z2 p] N % 4 = 0 := by
    intro p
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
    unfold W
    have hall : AllPar 0 [z2 p, z2 p, z2 p, z2 p, z2 p, z2 p] ∨
        AllPar 1 [z2 p, z2 p, z2 p, z2 p, z2 p, z2 p] := by
      rcases p with ⟨v, hv⟩; match v, hv with
      | 0, _ => left; simp [AllPar, z2]
      | 1, _ => right; simp [AllPar, z2]
    rw [ev_cut_mod _ _ _ 4 13 (fun k =>
      Int.emod_eq_zero_of_dvd (universal_same_parity_cutoff 5 2 k _ rfl hall)) r]
    rw [ev_bessel_to_A16 (13 + r) 13 (Nat.le_refl 13) (by omega) x _ 4 (by decide)]
    rw [Int.mul_emod, ev_x_mod besselA16 _ 4 (mod_r4 x)]
    have hchk := cascade_base_check.2.1 p (r4 x) (by unfold z4 r4; dsimp; omega)
    unfold W at hchk
    rw [hchk]; simp
  rcases hp with h0 | h1
  · have ha : AllPar 0 [0, u4, u3, u2, u1, u0] := ⟨rfl, h0.2⟩
    have hb : AllPar 0 [u4, u3, u2, u1, u0, 0] := ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, rfl, trivial⟩
    have hc : AllPar 0 [u3, u2, u1, u0, 0, 0] := ⟨h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, rfl, rfl, trivial⟩
    have hd : AllPar 0 [u2, u1, u0, 0, 0, 0] := ⟨h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, rfl, rfl, rfl, trivial⟩
    have he : AllPar 0 [u1, u0, 0, 0, 0, 0] := ⟨h0.2.2.2.2.1, h0.2.2.2.2.2.1, rfl, rfl, rfl, rfl, trivial⟩
    have hf : AllPar 0 [u0, 0, 0, 0, 0, 0] := ⟨h0.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, trivial⟩
    rw [hstep 0 (.inl rfl) _ _ _ _ _ _ h0, W_rot6,
        hstep 0 (.inl rfl) _ _ _ _ _ _ hb, W_rot6,
        hstep 0 (.inl rfl) _ _ _ _ _ _ hc, W_rot6,
        hstep 0 (.inl rfl) _ _ _ _ _ _ hd, W_rot6,
        hstep 0 (.inl rfl) _ _ _ _ _ _ he, W_rot6,
        hstep 0 (.inl rfl) _ _ _ _ _ _ hf]
    exact hbase ⟨0, by decide⟩
  · have hb : AllPar 1 [u4, u3, u2, u1, u0, 1] := ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, rfl, trivial⟩
    have hc : AllPar 1 [u3, u2, u1, u0, 1, 1] := ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, rfl, rfl, trivial⟩
    have hd : AllPar 1 [u2, u1, u0, 1, 1, 1] := ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, rfl, rfl, rfl, trivial⟩
    have he : AllPar 1 [u1, u0, 1, 1, 1, 1] := ⟨h1.2.2.2.2.1, h1.2.2.2.2.2.1, rfl, rfl, rfl, rfl, trivial⟩
    have hf : AllPar 1 [u0, 1, 1, 1, 1, 1] := ⟨h1.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, trivial⟩
    rw [hstep 1 (.inr rfl) _ _ _ _ _ _ h1, W_rot6,
        hstep 1 (.inr rfl) _ _ _ _ _ _ hb, W_rot6,
        hstep 1 (.inr rfl) _ _ _ _ _ _ hc, W_rot6,
        hstep 1 (.inr rfl) _ _ _ _ _ _ hd, W_rot6,
        hstep 1 (.inr rfl) _ _ _ _ _ _ he, W_rot6,
        hstep 1 (.inr rfl) _ _ _ _ _ _ hf]
    exact hbase ⟨1, by decide⟩

/-- **Stage 2 (`W₄ ≡ 4 mod 8`):** On every same-parity 5-tuple and odd `x`, `W₄ ≡ 4 (mod 8)`! -/
theorem W4_same_mod8 (N : Nat) (hN : 13 ≤ N) (x : Int) (hx : x % 2 = 1)
    (u0 u1 u2 u3 u4 : Int)
    (hp : AllPar 0 [u4, u3, u2, u1, u0] ∨ AllPar 1 [u4, u3, u2, u1, u0]) :
    W (besselCoeff N) x [u4, u3, u2, u1, u0] N % 8 = 4 := by
  have hstep : ∀ (p : Int), (p = 0 ∨ p = 1) →
      ∀ (a b d e f : Int), AllPar p [a, b, d, e, f] →
      W (besselCoeff N) x [a, b, d, e, f] N % 8 =
      W (besselCoeff N) x [p, b, d, e, f] N % 8 := by
    intro p hpp a b d e f hall
    apply W_shift_head_mod (by simp only [AllPar] at hall; omega)
    have h5 : AllPar 0 [a, p, b, d, e, f] ∨ AllPar 1 [a, p, b, d, e, f] := by
      rcases hpp with rfl | rfl
      · left; exact ⟨hall.1, rfl, hall.2⟩
      · right; exact ⟨hall.1, rfl, hall.2⟩
    have hw5 := W5_same_mod4 N hN x hx f e d b p a h5
    omega
  have hbase : ∀ (p : Fin 2), W (besselCoeff N) x [z2 p, z2 p, z2 p, z2 p, z2 p] N % 8 = 4 := by
    intro p
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
    unfold W
    have hall : AllPar 0 [z2 p, z2 p, z2 p, z2 p, z2 p] ∨
        AllPar 1 [z2 p, z2 p, z2 p, z2 p, z2 p] := by
      rcases p with ⟨v, hv⟩; match v, hv with
      | 0, _ => left; simp [AllPar, z2]
      | 1, _ => right; simp [AllPar, z2]
    rw [ev_cut_mod _ _ _ 8 13 (fun k =>
      Int.emod_eq_zero_of_dvd (universal_same_parity_cutoff 4 3 k _ rfl hall)) r]
    rw [ev_bessel_to_A16 (13 + r) 13 (Nat.le_refl 13) (by omega) x _ 8 (by decide)]
    let x8 : Fin 8 := ⟨(x % 8).toNat, by omega⟩
    have hx8 : x % 8 = (x8.val : Int) % 8 := by simp [x8]; omega
    rw [Int.mul_emod, ev_x_mod besselA16 _ 8 hx8]
    have hchk := cascade_base_check.2.2.1 p x8 (by simp [x8]; omega)
    unfold W at hchk
    have hodd := oddFact_odd (13 + r)
    rw [hchk]
    omega
  rcases hp with h0 | h1
  · have hb : AllPar 0 [u3, u2, u1, u0, 0] := ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, rfl, trivial⟩
    have hc : AllPar 0 [u2, u1, u0, 0, 0] := ⟨h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, rfl, rfl, trivial⟩
    have hd : AllPar 0 [u1, u0, 0, 0, 0] := ⟨h0.2.2.2.1, h0.2.2.2.2.1, rfl, rfl, rfl, trivial⟩
    have he : AllPar 0 [u0, 0, 0, 0, 0] := ⟨h0.2.2.2.2.1, rfl, rfl, rfl, rfl, trivial⟩
    rw [hstep 0 (.inl rfl) _ _ _ _ _ h0, W_rot5,
        hstep 0 (.inl rfl) _ _ _ _ _ hb, W_rot5,
        hstep 0 (.inl rfl) _ _ _ _ _ hc, W_rot5,
        hstep 0 (.inl rfl) _ _ _ _ _ hd, W_rot5,
        hstep 0 (.inl rfl) _ _ _ _ _ he]
    exact hbase ⟨0, by decide⟩
  · have hb : AllPar 1 [u3, u2, u1, u0, 1] := ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, rfl, trivial⟩
    have hc : AllPar 1 [u2, u1, u0, 1, 1] := ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, rfl, rfl, trivial⟩
    have hd : AllPar 1 [u1, u0, 1, 1, 1] := ⟨h1.2.2.2.1, h1.2.2.2.2.1, rfl, rfl, rfl, trivial⟩
    have he : AllPar 1 [u0, 1, 1, 1, 1] := ⟨h1.2.2.2.2.1, rfl, rfl, rfl, rfl, trivial⟩
    rw [hstep 1 (.inr rfl) _ _ _ _ _ h1, W_rot5,
        hstep 1 (.inr rfl) _ _ _ _ _ hb, W_rot5,
        hstep 1 (.inr rfl) _ _ _ _ _ hc, W_rot5,
        hstep 1 (.inr rfl) _ _ _ _ _ hd, W_rot5,
        hstep 1 (.inr rfl) _ _ _ _ _ he]
    exact hbase ⟨1, by decide⟩

/-- **Stage 3 (`W₃ mod 16` Exact Dichotomy on Same-Parity 4-Tuples):**
    On every same-parity 4-tuple `(u0, u1, u2, u3)` and odd `x`:
    `W₃ ≡ 8 (mod 16)` iff `u0 + u1 + u2 + u3 ≡ x - 1 (mod 4)`,
    `W₃ ≡ 0 (mod 16)` iff `u0 + u1 + u2 + u3 ≡ x + 1 (mod 4)`. -/
theorem W3_same_mod16 (N : Nat) (hN : 13 ≤ N) (x : Int) (hx : x % 2 = 1)
    (u0 u1 u2 u3 : Int)
    (hp : AllPar 0 [u3, u2, u1, u0] ∨ AllPar 1 [u3, u2, u1, u0]) :
    W (besselCoeff N) x [u3, u2, u1, u0] N % 16 =
      if (u0 + u1 + u2 + u3) % 4 = (x - 1) % 4 then 8 else 0 := by
  have hshift : ∀ (p : Int), (p = 0 ∨ p = 1) →
      ∀ (a b d e : Int), AllPar p [a, b, d, e] →
      (W (besselCoeff N) x [a, b, d, e] N - W (besselCoeff N) x [p, b, d, e] N) % 16 =
        (4 * (a - p)) % 16 := by
    intro p hpp a b d e hall
    rw [W_step]
    have h4 : AllPar 0 [a, p, b, d, e] ∨ AllPar 1 [a, p, b, d, e] := by
      rcases hpp with rfl | rfl
      · left; exact ⟨hall.1, rfl, hall.2⟩
      · right; exact ⟨hall.1, rfl, hall.2⟩
    have hw4 := W4_same_mod8 N hN x hx e d b p a h4
    have ha2 : (a - p) % 2 = 0 := by simp only [AllPar] at hall; omega
    have hq : a - p = 2 * ((a - p) / 2) := by omega
    have hw : W (besselCoeff N) x [a, p, b, d, e] N = 4 + 8 * (W (besselCoeff N) x [a, p, b, d, e] N / 8) := by
      omega
    rw [hq, hw]
    have : 2 * ((a - p) / 2) * (4 + 8 * (W (besselCoeff N) x [a, p, b, d, e] N / 8)) =
        8 * ((a - p) / 2) + 16 * (((a - p) / 2) * (W (besselCoeff N) x [a, p, b, d, e] N / 8)) := by
      grind only
    rw [this]
    omega
  have hbase : ∀ (p : Fin 2), W (besselCoeff N) x [z2 p, z2 p, z2 p, z2 p] N % 16 =
      if x % 4 = 1 then 8 else 0 := by
    intro p
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
    unfold W
    have hall : AllPar 0 [z2 p, z2 p, z2 p, z2 p] ∨ AllPar 1 [z2 p, z2 p, z2 p, z2 p] := by
      rcases p with ⟨v, hv⟩; match v, hv with
      | 0, _ => left; simp [AllPar, z2]
      | 1, _ => right; simp [AllPar, z2]
    rw [ev_cut_mod _ _ _ 16 13 (fun k =>
      Int.emod_eq_zero_of_dvd (universal_same_parity_cutoff 3 4 k _ rfl hall)) r]
    rw [ev_bessel_to_A16 (13 + r) 13 (Nat.le_refl 13) (by omega) x _ 16 (by decide)]
    let x16 : Fin 16 := ⟨(x % 16).toNat, by omega⟩
    have hx16 : x % 16 = (x16.val : Int) % 16 := by simp [x16]; omega
    rw [Int.mul_emod, ev_x_mod besselA16 _ 16 hx16]
    have hchk := cascade_base_check.2.2.2 p x16 (by simp [x16]; omega)
    unfold W at hchk
    have hodd := oddFact_odd (13 + r)
    have hx4 : (x16.val : Int) % 4 = x % 4 := by simp [x16]; omega
    rw [hchk, hx4]
    split <;> omega
  have hcomb : ∀ (p : Fin 2), AllPar (z2 p) [u3, u2, u1, u0] →
      W (besselCoeff N) x [u3, u2, u1, u0] N % 16 =
        if (u0 + u1 + u2 + u3) % 4 = (x - 1) % 4 then 8 else 0 := by
    intro p hall
    have hpv : z2 p = 0 ∨ z2 p = 1 := by
      rcases p with ⟨v, hv⟩; match v, hv with
      | 0, _ => left; rfl
      | 1, _ => right; rfl
    have hzp : z2 p % 2 = z2 p := by
      rcases hpv with h | h <;> (rw [h]; decide)
    have s1 := hshift (z2 p) hpv u3 u2 u1 u0 hall
    have hall1 : AllPar (z2 p) [u2, u1, u0, z2 p] := ⟨hall.2.1, hall.2.2.1, hall.2.2.2.1, hzp, trivial⟩
    have s2 := hshift (z2 p) hpv u2 u1 u0 (z2 p) hall1
    have hall2 : AllPar (z2 p) [u1, u0, z2 p, z2 p] := ⟨hall.2.2.1, hall.2.2.2.1, hzp, hzp, trivial⟩
    have s3 := hshift (z2 p) hpv u1 u0 (z2 p) (z2 p) hall2
    have hall3 : AllPar (z2 p) [u0, z2 p, z2 p, z2 p] := ⟨hall.2.2.2.1, hzp, hzp, hzp, trivial⟩
    have s4 := hshift (z2 p) hpv u0 (z2 p) (z2 p) (z2 p) hall3
    rw [W_rot4 (besselCoeff N) x (z2 p) u2 u1 u0 N] at s1
    rw [W_rot4 (besselCoeff N) x (z2 p) u1 u0 (z2 p) N] at s2
    rw [W_rot4 (besselCoeff N) x (z2 p) u0 (z2 p) (z2 p) N] at s3
    have hb := hbase p
    have hsum_even : (u0 + u1 + u2 + u3) % 2 = 0 := by simp only [AllPar] at hall; omega
    have hp4 : (4 * z2 p) % 4 = 0 := by omega
    omega
  rcases hp with h0 | h1
  · exact hcomb ⟨0, by decide⟩ h0
  · exact hcomb ⟨1, by decide⟩ h1

/-! ### Mixed-Parity Congruence Laws (`d = 3, 4`, Odd `x`) -/

private theorem mixed_base_check :
    (∀ a b c d e : Fin 2,
      (z2 a + z2 b + z2 c + z2 d + z2 e) ≠ 0 →
      (z2 a + z2 b + z2 c + z2 d + z2 e) ≠ 5 →
      W besselA16 1 [z2 e, z2 d, z2 c, z2 b, z2 a] 9 % 2 = 1) ∧
    (∀ a b c d : Fin 2,
      (z2 a + z2 b + z2 c + z2 d) % 2 = 1 →
      W besselA16 1 [z2 d, z2 c, z2 b, z2 a] 7 % 2 = 1) ∧
    (∀ a b c d x : Fin 4,
      z4 x % 2 = 1 →
      z4 a % 2 + z4 b % 2 + z4 c % 2 + z4 d % 2 = 2 →
      W besselA16 (z4 x) [z4 d, z4 c, z4 b, z4 a] 5 % 4 =
        (z4 a + z4 b + z4 c + z4 d) % 4) := by
  decide +kernel

theorem W4_mixed_mod2 (N : Nat) (hN : 13 ≤ N) (x : Int) (hx : x % 2 = 1)
    (u0 u1 u2 u3 u4 : Int)
    (hmix : ¬ (AllPar 0 [u4, u3, u2, u1, u0] ∨ AllPar 1 [u4, u3, u2, u1, u0])) :
    W (besselCoeff N) x [u4, u3, u2, u1, u0] N % 2 = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ N by omega)
  unfold W
  rw [ev_cut_mod _ _ _ 2 9 (fun k => (ztail4_mod2 u0 u1 u2 u3 u4 k).2.2.2.2) r]
  rw [ev_bessel_to_A16 (9 + r) 9 (by decide) (by omega) x _ 2 (by decide)]
  rw [Int.mul_emod, ev_x_mod besselA16 _ 2 (y := 1) (by omega)]
  have hfl : ListModEq 2
      [u4, u3, u2, u1, u0] [z2 (r2 u4), z2 (r2 u3), z2 (r2 u2), z2 (r2 u1), z2 (r2 u0)] :=
    .cons (mod_r2 u4) (.cons (mod_r2 u3) (.cons (mod_r2 u2) (.cons (mod_r2 u1) (.cons (mod_r2 u0) .nil))))
  have hdd : ∀ K, ev besselA16 1 (DD [u4, u3, u2, u1, u0]) K % 2 =
      ev besselA16 1 (DD [z2 (r2 u4), z2 (r2 u3), z2 (r2 u2), z2 (r2 u1), z2 (r2 u0)]) K % 2 := by
    intro K; induction K with
    | zero => rfl
    | succ i ih =>
      simp only [ev]
      rw [Int.add_emod, Int.add_emod (ev _ _ _ i), ih,
          Int.mul_emod, Int.mul_emod (besselA16 _),
          Int.mul_emod (DD _ _), Int.mul_emod (DD [z2 _, _, _, _, _] _),
          DD_mod_eq 2 _ _ hfl (i + 1)]
  rw [hdd 9]
  have hz2 : ∀ u : Int, z2 (r2 u) = u % 2 := fun u => by unfold z2 r2; dsimp; omega
  have hne0 : z2 (r2 u0) + z2 (r2 u1) + z2 (r2 u2) + z2 (r2 u3) + z2 (r2 u4) ≠ 0 := by
    rw [hz2, hz2, hz2, hz2, hz2]
    intro h0; apply hmix; left
    exact ⟨by omega, by omega, by omega, by omega, by omega, trivial⟩
  have hne5 : z2 (r2 u0) + z2 (r2 u1) + z2 (r2 u2) + z2 (r2 u3) + z2 (r2 u4) ≠ 5 := by
    rw [hz2, hz2, hz2, hz2, hz2]
    intro h5; apply hmix; right
    exact ⟨by omega, by omega, by omega, by omega, by omega, trivial⟩
  have hchk := mixed_base_check.1 (r2 u0) (r2 u1) (r2 u2) (r2 u3) (r2 u4) hne0 hne5
  unfold W at hchk
  have hodd := oddFact_odd (9 + r)
  rw [hchk]; omega

theorem W3_odd13_mod2 (N : Nat) (hN : 13 ≤ N) (x : Int) (hx : x % 2 = 1)
    (u0 u1 u2 u3 : Int) (hsum : (u0 + u1 + u2 + u3) % 2 = 1) :
    W (besselCoeff N) x [u3, u2, u1, u0] N % 2 = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ N by omega)
  unfold W
  rw [ev_cut_mod _ _ _ 2 7 (fun k => (ztail3_mod2 u0 u1 u2 u3 k).2.2.2) r]
  rw [ev_bessel_to_A16 (7 + r) 7 (by decide) (by omega) x _ 2 (by decide)]
  rw [Int.mul_emod, ev_x_mod besselA16 _ 2 (y := 1) (by omega)]
  have hfl : ListModEq 2
      [u3, u2, u1, u0] [z2 (r2 u3), z2 (r2 u2), z2 (r2 u1), z2 (r2 u0)] :=
    .cons (mod_r2 u3) (.cons (mod_r2 u2) (.cons (mod_r2 u1) (.cons (mod_r2 u0) .nil)))
  have hdd : ∀ K, ev besselA16 1 (DD [u3, u2, u1, u0]) K % 2 =
      ev besselA16 1 (DD [z2 (r2 u3), z2 (r2 u2), z2 (r2 u1), z2 (r2 u0)]) K % 2 := by
    intro K; induction K with
    | zero => rfl
    | succ i ih =>
      simp only [ev]
      rw [Int.add_emod, Int.add_emod (ev _ _ _ i), ih,
          Int.mul_emod, Int.mul_emod (besselA16 _),
          Int.mul_emod (DD _ _), Int.mul_emod (DD [z2 _, _, _, _] _),
          DD_mod_eq 2 _ _ hfl (i + 1)]
  rw [hdd 7]
  have hchk := mixed_base_check.2.1 (r2 u0) (r2 u1) (r2 u2) (r2 u3) (by simp [z2, r2]; omega)
  unfold W at hchk
  have hodd := oddFact_odd (7 + r)
  rw [hchk]; omega

theorem W3_two_two_mod4 (N : Nat) (hN : 13 ≤ N) (x : Int) (hx : x % 2 = 1)
    (u0 u1 u2 u3 : Int) (h22 : u0 % 2 + u1 % 2 + u2 % 2 + u3 % 2 = 2) :
    W (besselCoeff N) x [u3, u2, u1, u0] N % 4 = (u0 + u1 + u2 + u3) % 4 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ N by omega)
  unfold W
  rw [ev_cut_mod _ _ _ 4 5 (fun k => (ztail3_mod4_22 u0 u1 u2 u3 h22 k).2.2.2) r]
  rw [ev_bessel_to_A16 (5 + r) 5 (by decide) (by omega) x _ 4 (by decide)]
  rw [Int.mul_emod, ev_x_mod besselA16 _ 4 (mod_r4 x)]
  have hfl : ListModEq 4
      [u3, u2, u1, u0] [z4 (r4 u3), z4 (r4 u2), z4 (r4 u1), z4 (r4 u0)] :=
    .cons (mod_r4 u3) (.cons (mod_r4 u2) (.cons (mod_r4 u1) (.cons (mod_r4 u0) .nil)))
  have hdd : ∀ K, ev besselA16 (z4 (r4 x)) (DD [u3, u2, u1, u0]) K % 4 =
      ev besselA16 (z4 (r4 x)) (DD [z4 (r4 u3), z4 (r4 u2), z4 (r4 u1), z4 (r4 u0)]) K % 4 := by
    intro K; induction K with
    | zero => rfl
    | succ i ih =>
      simp only [ev]
      rw [Int.add_emod, Int.add_emod (ev _ _ _ i), ih,
          Int.mul_emod, Int.mul_emod (besselA16 _),
          Int.mul_emod (DD _ _), Int.mul_emod (DD [z4 _, _, _, _] _),
          DD_mod_eq 4 _ _ hfl (i + 1)]
  rw [hdd 5]
  have hchk := mixed_base_check.2.2 (r4 u0) (r4 u1) (r4 u2) (r4 u3) (r4 x)
    (by simp [z4, r4]; omega) (by simp [z4, r4]; omega)
  unfold W at hchk
  have hodd := oddFact_odd (5 + r)
  have hsum_even : (u0 + u1 + u2 + u3) % 2 = 0 := by omega
  have hsum_eq : (z4 (r4 u0) + z4 (r4 u1) + z4 (r4 u2) + z4 (r4 u3)) % 4 =
      (u0 + u1 + u2 + u3) % 4 := by simp [z4, r4]; omega
  rw [hchk, hsum_eq]
  have hm_odd : oddFact (5 + r) % 4 = 1 ∨ oddFact (5 + r) % 4 = 3 := by omega
  have hs_ev : (u0 + u1 + u2 + u3) % 4 = 0 ∨ (u0 + u1 + u2 + u3) % 4 = 2 := by omega
  rcases hm_odd with h1 | h1 <;> rcases hs_ev with s0 | s0 <;> (rw [h1, s0]; decide)

/-! ## Section 5: General-`d` Even-`x` Rigidity Threshold & `v₂(x) = 1` Wall -/

private theorem two_pow_ne_zero (k : Nat) : (2 : Int) ^ k ≠ 0 := by
  induction k with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih (by decide)

/-- Helper: cancel an odd integer factor `m` from `2^e ∣ m * D`. -/
theorem dvd_pow2_cancel_odd {e : Nat} {m D : Int} (hm : m % 2 = 1)
    (h : (2 : Int) ^ e ∣ m * D) : (2 : Int) ^ e ∣ D := by
  induction e generalizing D with
  | zero => exact Int.one_dvd D
  | succ e ih =>
    obtain ⟨q, hq⟩ := h
    rw [Int.pow_succ] at hq
    have hD2 : D % 2 = 0 := by
      have hmD : (m * D) % 2 = 0 := by
        rw [hq, Int.mul_emod, Int.mul_emod ((2 : Int) ^ e) 2]; simp
      rw [Int.mul_emod, hm] at hmD; omega
    have hDq : D = 2 * (D / 2) := by omega
    have h2 : (2 : Int) ≠ 0 := by decide
    have hq' : m * (D / 2) = (2 : Int) ^ e * q :=
      Int.eq_of_mul_eq_mul_left h2 (by grind only)
    obtain ⟨w, hw⟩ := ih ⟨q, hq'⟩
    exact ⟨w, by rw [hDq, hw, Int.pow_succ]; grind only⟩

def ExactPow2 (k : Nat) (x : Int) : Prop :=
  (2 : Int) ^ k ∣ x ∧ ¬ (2 : Int) ^ (k + 1) ∣ x

theorem exactPow2_iff_odd_mul (k : Nat) (x : Int) :
    ExactPow2 k x ↔ ∃ u : Int, u % 2 = 1 ∧ x = (2 : Int) ^ k * u := by
  constructor
  · rintro ⟨⟨u, rfl⟩, hnd⟩
    refine ⟨u, ?_, rfl⟩
    by_cases hu : u % 2 = 0
    · exfalso
      apply hnd
      refine ⟨u / 2, ?_⟩
      have hu2 : u = 2 * (u / 2) := by omega
      rw [Int.pow_succ]; grind only
    · omega
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u, rfl⟩, ?_⟩
    intro ⟨w, hw⟩
    rw [Int.pow_succ] at hw
    have heq : u = 2 * w := Int.eq_of_mul_eq_mul_left (two_pow_ne_zero k) (by grind only)
    omega

theorem exactPow2_mul {a b : Nat} {x y : Int} (hx : ExactPow2 a x) (hy : ExactPow2 b y) :
    ExactPow2 (a + b) (x * y) := by
  obtain ⟨ux, hux, rfl⟩ := (exactPow2_iff_odd_mul a x).mp hx
  obtain ⟨uy, huy, rfl⟩ := (exactPow2_iff_odd_mul b y).mp hy
  apply (exactPow2_iff_odd_mul (a + b) _).mpr
  refine ⟨ux * uy, ?_, ?_⟩
  · rw [Int.mul_emod, hux, huy]; decide
  · rw [Int.pow_add]; grind only

theorem exactPow2_pow {a : Nat} {x : Int} (hx : ExactPow2 a x) (n : Nat) :
    ExactPow2 (n * a) (x ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul, Int.pow_zero]
    exact (exactPow2_iff_odd_mul 0 1).mpr ⟨1, rfl, by simp⟩
  | succ n ih =>
    rw [Int.pow_succ, Nat.add_one_mul]
    exact exactPow2_mul ih hx

theorem exactPow2_of_add_higher {k : Nat} {a b : Int}
    (ha : ExactPow2 k a) (hb : (2 : Int) ^ (k + 1) ∣ b) :
    ExactPow2 k (a + b) := by
  obtain ⟨u, hu, rfl⟩ := (exactPow2_iff_odd_mul k a).mp ha
  obtain ⟨w, rfl⟩ := hb
  apply (exactPow2_iff_odd_mul k _).mpr
  refine ⟨u + 2 * w, by omega, ?_⟩
  rw [Int.pow_succ]; grind only

theorem exactPow2_cancel_odd {k : Nat} {m x : Int} (hm : m % 2 = 1)
    (h : ExactPow2 k (m * x)) : ExactPow2 k x := by
  obtain ⟨u, hu, heq⟩ := (exactPow2_iff_odd_mul k (m * x)).mp h
  have hdvd : (2 : Int) ^ k ∣ x := dvd_pow2_cancel_odd hm h.1
  obtain ⟨v, rfl⟩ := hdvd
  apply (exactPow2_iff_odd_mul k _).mpr
  refine ⟨v, ?_, rfl⟩
  have hmv : m * v = u := Int.eq_of_mul_eq_mul_left (two_pow_ne_zero k) (by grind only)
  have hmod : (m * v) % 2 = 1 := by rw [hmv]; exact hu
  rw [Int.mul_emod, hm] at hmod
  omega

theorem besselCoeff_exactPow2 (N j : Nat) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    ExactPow2 (popcount j - 1) (besselCoeff N j) := by
  have hm := besselCoeff_mul_oddFact N j hj1 hjN
  have hoddj : (oddPart (fact j) : Int) % 2 = 1 := by
    have := (v2Nat_oddPart (fact j) (fact_pos j)).2; omega
  have hoddN := oddFact_odd N
  apply exactPow2_cancel_odd hoddj
  rw [Int.mul_comm, hm]
  exact (exactPow2_iff_odd_mul _ _).mpr ⟨oddFact N, hoddN, by grind only⟩

/-- **Theorem B4 (General-`d` Even-`x` Rigidity Threshold):**
    For EVERY order `d ≥ 1`, EVERY `N ≥ d`, EVERY `(d+1)`-tuple `us`, and EVERY `x` with
    `v₂(x) = e ≥ s₂(d)` (in particular for EVERY power-of-2 order `d = 2^m` and EVERY even `x`),
    `v₂(W_d) = s₂(d) - 1 + (d - 1)*e`, hence `v₂(2x * W_d) = s₂(d) + d*e` universally! -/
theorem bessel_general_d_even_rigidity (d N e : Nat) (hd : 1 ≤ d) (hN : d ≤ N)
    (he : popcount d ≤ e) (x : Int) (hx : ExactPow2 e x)
    (us : List Int) (hlen : us.length = d + 1) :
    ExactPow2 (popcount d - 1 + (d - 1) * e) (W (besselCoeff N) x us N) := by
  have hne : us ≠ [] := by cases us <;> simp at hlen ⊢
  have hbelow : ∀ m : Nat, m < d → ev (besselCoeff N) x (DD us) m = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [ev, ihm (by omega), DD_lt_zero us (m + 1) (by omega)]
      simp
  have hat_d : ev (besselCoeff N) x (DD us) d = besselCoeff N d * x ^ (d - 1) := by
    cases hd' : d with
    | zero => omega
    | succ d' =>
      simp only [ev, hbelow d' (by omega), Int.zero_add]
      have hdiag : DD us (d' + 1) = 1 := by
        have := DD_diag us hne
        rw [hlen, hd'] at this
        simpa using this
      simp only [Nat.add_sub_cancel]
      rw [hdiag, Int.one_mul]
  have hterm_d : ExactPow2 (popcount d - 1 + (d - 1) * e) (ev (besselCoeff N) x (DD us) d) := by
    rw [hat_d]
    exact exactPow2_mul (besselCoeff_exactPow2 N d hd hN) (exactPow2_pow hx (d - 1))
  have hstep : ∀ K : Nat, d ≤ K → K ≤ N →
      ExactPow2 (popcount d - 1 + (d - 1) * e) (ev (besselCoeff N) x (DD us) K) := by
    intro K hKd hKN
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hKd
    induction r with
    | zero => simpa using hterm_d
    | succ r ih =>
      rw [Nat.add_succ, ev]
      apply exactPow2_of_add_higher (ih (by omega) (by omega))
      have hc := (besselCoeff_exactPow2 N (d + r + 1) (by omega) hKN).1
      have hxp := (exactPow2_pow hx (d + r)).1
      have hprod : (2 : Int) ^ (popcount (d + r + 1) - 1 + (d + r) * e) ∣
          besselCoeff N (d + r + 1) * (DD us (d + r + 1) * x ^ (d + r)) := by
        rw [Int.pow_add]
        exact Int.mul_dvd_mul hc (Int.dvd_mul_of_dvd_right hxp)
      have hpos := popcount_pos d hd
      have hle : (popcount d - 1 + (d - 1) * e) + 1 ≤ popcount (d + r + 1) - 1 + (d + r) * e := by
        have h1 : (d - 1) * e + e = d * e := by
          rw [← Nat.add_one_mul, show d - 1 + 1 = d by omega]
        have h2 : d * e ≤ (d + r) * e := Nat.mul_le_mul_right e (Nat.le_add_right d r)
        omega
      obtain ⟨gap, hgap⟩ := Nat.exists_eq_add_of_le hle
      rw [hgap, Int.pow_add] at hprod
      exact Int.dvd_trans (Int.dvd_mul_right _ _) hprod
  exact hstep N hN (Nat.le_refl N)

/-- Power-of-2 corollary of Theorem B4: for EVERY `m ≥ 0`, `popcount (2^m) = 1`, so EVERY even `x`
    is globally rigid at order `d = 2^m`. -/
theorem popcount_two_pow (m : Nat) : popcount (2 ^ m) = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hpos : 0 < 2 ^ (m + 1) := Nat.pow_pos (by decide)
    rw [popcount_unfold (2 ^ (m + 1)) hpos]
    have hmod : 2 ^ (m + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    have hdiv : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [hmod, hdiv, Nat.zero_add, ih]

/-- Exact `v₂(x) = 1` collision wall for `d = 3`:
    - When `u0 + u1 + u2 + u3` is even, `W₃` has exact 2-adic valuation `3` (so `v₂(2x * W₃) = 5`, RIGID);
    - When `u0 + u1 + u2 + u3` is odd, `16 ∣ W₃` (so `2^6 ∣ 2x * W₃`, CANCELS!). -/
theorem W3_v2_eq1 (N : Nat) (hN : 13 ≤ N) (x : Int) (hx : ExactPow2 1 x)
    (u0 u1 u2 u3 : Int) :
    ((u0 + u1 + u2 + u3) % 2 = 0 → ExactPow2 3 (W (besselCoeff N) x [u3, u2, u1, u0] N)) ∧
    ((u0 + u1 + u2 + u3) % 2 = 1 → (16 : Int) ∣ W (besselCoeff N) x [u3, u2, u1, u0] N) := by
  obtain ⟨u, hu, rfl⟩ := (exactPow2_iff_odd_mul 1 x).mp hx
  -- Every term j ≥ 5 has 16 ∣ besselCoeff N j * x^(j-1)!
  have htail : ∀ K : Nat, 4 ≤ K → K ≤ N →
      (16 : Int) ∣ (ev (besselCoeff N) ((2 : Int) ^ 1 * u) (DD [u3, u2, u1, u0]) K -
        ev (besselCoeff N) ((2 : Int) ^ 1 * u) (DD [u3, u2, u1, u0]) 4) := by
    intro K h4K hKN
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h4K
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.add_succ, ev]
      have h1 := ih (by omega) (by omega)
      have hterm : (16 : Int) ∣ besselCoeff N (4 + r + 1) *
          (DD [u3, u2, u1, u0] (4 + r + 1) * ((2 : Int) ^ 1 * u) ^ (4 + r)) := by
        have hxp : (2 : Int) ^ (4 + r) ∣ ((2 : Int) ^ 1 * u) ^ (4 + r) := by
          have := (exactPow2_pow ((exactPow2_iff_odd_mul 1 _).mpr ⟨u, hu, rfl⟩) (4 + r)).1
          simpa using this
        have h16 : (16 : Int) ∣ (2 : Int) ^ (4 + r) := by
          rw [Int.pow_add]; exact Int.dvd_mul_right _ _
        exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right (Int.dvd_trans h16 hxp))
      have hsub : ev (besselCoeff N) (2 ^ 1 * u) (DD [u3, u2, u1, u0]) (4 + r) +
          besselCoeff N (4 + r + 1) * (DD [u3, u2, u1, u0] (4 + r + 1) * (2 ^ 1 * u) ^ (4 + r)) -
          ev (besselCoeff N) (2 ^ 1 * u) (DD [u3, u2, u1, u0]) 4 =
          (ev (besselCoeff N) (2 ^ 1 * u) (DD [u3, u2, u1, u0]) (4 + r) -
            ev (besselCoeff N) (2 ^ 1 * u) (DD [u3, u2, u1, u0]) 4) +
          besselCoeff N (4 + r + 1) * (DD [u3, u2, u1, u0] (4 + r + 1) * (2 ^ 1 * u) ^ (4 + r)) := by
        grind only
      rw [hsub]
      exact Int.dvd_add h1 hterm
  have hDD4 : DD [u3, u2, u1, u0] 4 = u0 + u1 + u2 + u3 - 10 := by
    simp only [DD, P, t]
    grind only
  have hDD3 : DD [u3, u2, u1, u0] 3 = 1 := DD_diag [u3, u2, u1, u0] (by simp)
  have hDD2 : DD [u3, u2, u1, u0] 2 = 0 := DD_lt_zero [u3, u2, u1, u0] 2 (by simp)
  have hDD1 : DD [u3, u2, u1, u0] 1 = 0 := DD_lt_zero [u3, u2, u1, u0] 1 (by simp)
  have hev4 : ev (besselCoeff N) ((2 : Int) ^ 1 * u) (DD [u3, u2, u1, u0]) 4 =
      besselCoeff N 3 * (4 * u ^ 2) + besselCoeff N 4 * ((u0 + u1 + u2 + u3 - 10) * (8 * u ^ 3)) := by
    simp only [ev, hDD1, hDD2, hDD3, hDD4]
    grind only
  have hc3 := besselCoeff_mod16 N 3 (by decide) (by decide) hN
  have hc4 := besselCoeff_mod16 N 4 (by decide) (by decide) hN
  have hoddN := oddFact_odd N
  have hmod16 : W (besselCoeff N) ((2 : Int) ^ 1 * u) [u3, u2, u1, u0] N % 16 =
      if (u0 + u1 + u2 + u3) % 2 = 0 then 8 else 0 := by
    obtain ⟨q, hq⟩ := htail N (by omega) (Nat.le_refl N)
    unfold W
    have hW : ev (besselCoeff N) ((2 : Int) ^ 1 * u) (DD [u3, u2, u1, u0]) N =
        ev (besselCoeff N) ((2 : Int) ^ 1 * u) (DD [u3, u2, u1, u0]) 4 + 16 * q := by grind only
    rw [hW, hev4]
    have h3 : (besselCoeff N 3 * (4 * u ^ 2)) % 16 = 8 := by
      have h3m : besselCoeff N 3 % 4 = 2 := by
        have : besselA16 3 = 6 := rfl
        rw [this] at hc3; omega
      have hu2 : (u ^ 2) % 4 = 1 := by
        have hpar : u % 4 = 1 ∨ u % 4 = 3 := by omega
        rw [show u ^ 2 = u * u by grind only, Int.mul_emod]
        rcases hpar with h1 | h1 <;> (rw [h1]; decide)
      have hb3 : besselCoeff N 3 = 2 + 4 * (besselCoeff N 3 / 4) := by omega
      have hu2' : u ^ 2 = 1 + 4 * (u ^ 2 / 4) := by omega
      have hform : besselCoeff N 3 * (4 * u ^ 2) =
          8 + 16 * (besselCoeff N 3 / 4 + 2 * (u ^ 2 / 4) + 4 * (besselCoeff N 3 / 4 * (u ^ 2 / 4))) := by
        rw [hb3, hu2']; grind only
      rw [hform]; omega
    have h4 : (besselCoeff N 4 * ((u0 + u1 + u2 + u3 - 10) * (8 * u ^ 3))) % 16 =
        if (u0 + u1 + u2 + u3) % 2 = 0 then 0 else 8 := by
      have h4m : besselCoeff N 4 % 2 = 1 := by
        have : besselA16 4 = 11 := rfl
        rw [this] at hc4; omega
      have hu3 : (u ^ 3) % 2 = 1 := by
        rw [show u ^ 3 = u * u * u by grind only, Int.mul_emod, Int.mul_emod u u, hu]; decide
      have hc4' : besselCoeff N 4 = 1 + 2 * (besselCoeff N 4 / 2) := by omega
      have hu3' : u ^ 3 = 1 + 2 * (u ^ 3 / 2) := by omega
      by_cases hsum : (u0 + u1 + u2 + u3) % 2 = 0
      · simp only [hsum, ↓reduceIte]
        have hs : u0 + u1 + u2 + u3 - 10 = 2 * ((u0 + u1 + u2 + u3 - 10) / 2) := by omega
        have hform : besselCoeff N 4 * ((u0 + u1 + u2 + u3 - 10) * (8 * u ^ 3)) =
            16 * (besselCoeff N 4 * (((u0 + u1 + u2 + u3 - 10) / 2) * u ^ 3)) := by
          rw [hs]; grind only
        rw [hform]; omega
      · simp only [hsum, ↓reduceIte]
        have hs : u0 + u1 + u2 + u3 - 10 = 1 + 2 * ((u0 + u1 + u2 + u3 - 10) / 2) := by omega
        rw [hc4', hu3', hs]
        have hexp : (1 + 2 * (besselCoeff N 4 / 2)) *
            ((1 + 2 * ((u0 + u1 + u2 + u3 - 10) / 2)) * (8 * (1 + 2 * (u ^ 3 / 2)))) =
            8 + 16 * (besselCoeff N 4 / 2 + (u0 + u1 + u2 + u3 - 10) / 2 + u ^ 3 / 2 +
              2 * (besselCoeff N 4 / 2 * ((u0 + u1 + u2 + u3 - 10) / 2) +
                besselCoeff N 4 / 2 * (u ^ 3 / 2) +
                (u0 + u1 + u2 + u3 - 10) / 2 * (u ^ 3 / 2)) +
              4 * (besselCoeff N 4 / 2 * ((u0 + u1 + u2 + u3 - 10) / 2) * (u ^ 3 / 2))) := by
          grind only
        rw [hexp]; omega
    rw [Int.add_emod, Int.add_emod (besselCoeff N 3 * _), h3, h4]
    split <;> omega
  constructor
  · intro hev
    simp only [hev, ↓reduceIte] at hmod16
    apply (exactPow2_iff_odd_mul 3 _).mpr
    refine ⟨W (besselCoeff N) ((2 : Int) ^ 1 * u) [u3, u2, u1, u0] N / 8, ?_, ?_⟩ <;> omega
  · intro hodd
    have hne : (u0 + u1 + u2 + u3) % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hmod16
    exact Int.dvd_of_emod_eq_zero hmod16

/-! ## Section 6: Exact Bessel–Vandermonde Determinants `Δ₃, Δ₄`, Hensel Lifting & Triangular Surjectivity -/

def V2 (u0 u1 u2 : Int) : Int := (u1 - u0) * (u2 - u0) * (u2 - u1)

def V3 (u0 u1 u2 u3 : Int) : Int :=
  (u1 - u0) * (u2 - u0) * (u3 - u0) * (u2 - u1) * (u3 - u1) * (u3 - u2)

def V4 (u0 u1 u2 u3 u4 : Int) : Int :=
  (u1 - u0) * (u2 - u0) * (u3 - u0) * (u4 - u0) *
  (u2 - u1) * (u3 - u1) * (u4 - u1) *
  (u3 - u2) * (u4 - u2) * (u4 - u3)

/-- Order-3 Bessel–Vandermonde determinant `Δ₃ = det(1, u_i, u_i², b_i)` via exact cofactor expansion. -/
def det3 (u0 u1 u2 u3 b0 b1 b2 b3 : Int) : Int :=
  -b0 * V2 u1 u2 u3 + b1 * V2 u0 u2 u3 - b2 * V2 u0 u1 u3 + b3 * V2 u0 u1 u2

/-- Order-4 Bessel–Vandermonde determinant `Δ₄ = det(1, u_i, u_i², u_i³, b_i)` via exact cofactor expansion. -/
def det4 (u0 u1 u2 u3 u4 b0 b1 b2 b3 b4 : Int) : Int :=
  b0 * V3 u1 u2 u3 u4 - b1 * V3 u0 u2 u3 u4 + b2 * V3 u0 u1 u3 u4 -
  b3 * V3 u0 u1 u2 u4 + b4 * V3 u0 u1 u2 u3

/-- Verification that `det3` equals the raw 4×4 matrix determinant of `[1, u_i, u_i^2, b_i]`. -/
def rawDet4 (r0 r1 r2 r3 : Int × Int × Int × Int) : Int :=
  let det3m (a b c : Int × Int × Int) : Int :=
    a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) -
    a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
    a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)
  r0.1 * det3m r1.2 r2.2 r3.2 - r1.1 * det3m r0.2 r2.2 r3.2 +
  r2.1 * det3m r0.2 r1.2 r3.2 - r3.1 * det3m r0.2 r1.2 r2.2

theorem det3_eq_rawDet4 (u0 u1 u2 u3 b0 b1 b2 b3 : Int) :
    det3 u0 u1 u2 u3 b0 b1 b2 b3 =
      rawDet4 (1, u0, u0 ^ 2, b0) (1, u1, u1 ^ 2, b1)
              (1, u2, u2 ^ 2, b2) (1, u3, u3 ^ 2, b3) := by
  unfold det3 rawDet4 V2
  dsimp only
  grind only

theorem det3_const (u0 u1 u2 u3 c : Int) :
    det3 u0 u1 u2 u3 c c c c = 0 := by
  unfold det3 V2; grind only

theorem det4_const (u0 u1 u2 u3 u4 c : Int) :
    det4 u0 u1 u2 u3 u4 c c c c c = 0 := by
  unfold det4 V3; grind only

theorem det3_linear (u0 u1 u2 u3 a b0 b1 b2 b3 c0 c1 c2 c3 : Int) :
    det3 u0 u1 u2 u3 (b0 + a * c0) (b1 + a * c1) (b2 + a * c2) (b3 + a * c3) =
      det3 u0 u1 u2 u3 b0 b1 b2 b3 + a * det3 u0 u1 u2 u3 c0 c1 c2 c3 := by
  unfold det3; grind only

theorem det4_linear (u0 u1 u2 u3 u4 a b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 : Int) :
    det4 u0 u1 u2 u3 u4 (b0 + a * c0) (b1 + a * c1) (b2 + a * c2) (b3 + a * c3) (b4 + a * c4) =
      det4 u0 u1 u2 u3 u4 b0 b1 b2 b3 b4 + a * det4 u0 u1 u2 u3 u4 c0 c1 c2 c3 c4 := by
  unfold det4; grind only

theorem det3_P_eq (u0 u1 u2 u3 : Int) (j : Nat) :
    det3 u0 u1 u2 u3 (P u0 j) (P u1 j) (P u2 j) (P u3 j) =
      V3 u0 u1 u2 u3 * DD [u3, u2, u1, u0] j := by
  have h1 := DD_step u1 u0 [] j
  have h2 := DD_step u2 u0 [] j
  have h3 := DD_step u3 u0 [] j
  have h12 := DD_step u2 u1 [u0] j
  have h13 := DD_step u3 u1 [u0] j
  have h23 := DD_step u3 u2 [u1, u0] j
  simp only [DD_P_eq] at h1 h2 h3
  unfold det3 V3 V2
  grind only

theorem det4_P_eq (u0 u1 u2 u3 u4 : Int) (j : Nat) :
    det4 u0 u1 u2 u3 u4 (P u0 j) (P u1 j) (P u2 j) (P u3 j) (P u4 j) =
      V4 u0 u1 u2 u3 u4 * DD [u4, u3, u2, u1, u0] j := by
  have h1 := DD_step u1 u0 [] j
  have h2 := DD_step u2 u0 [] j
  have h3 := DD_step u3 u0 [] j
  have h4 := DD_step u4 u0 [] j
  have h12 := DD_step u2 u1 [u0] j
  have h13 := DD_step u3 u1 [u0] j
  have h14 := DD_step u4 u1 [u0] j
  have h23 := DD_step u3 u2 [u1, u0] j
  have h24 := DD_step u4 u2 [u1, u0] j
  have h34 := DD_step u4 u3 [u2, u1, u0] j
  simp only [DD_P_eq] at h1 h2 h3 h4
  have hV3_split : ∀ a b c d : Int, V3 a b c d = (b - a) * (c - a) * (d - a) * V2 b c d := by
    intro a b c d; unfold V3 V2; grind only
  have hV4_split : V4 u0 u1 u2 u3 u4 =
      (u1 - u0) * (u2 - u0) * (u3 - u0) * (u4 - u0) * V3 u1 u2 u3 u4 := by
    unfold V4 V3; grind only
  have step1 : det4 u0 u1 u2 u3 u4 (P u0 j) (P u1 j) (P u2 j) (P u3 j) (P u4 j) =
      (u1 - u0) * (u2 - u0) * (u3 - u0) * (u4 - u0) *
        det3 u1 u2 u3 u4 (DD [u1, u0] j) (DD [u2, u0] j) (DD [u3, u0] j) (DD [u4, u0] j) := by
    have p1 : P u1 j = P u0 j + 1 * ((u1 - u0) * DD [u1, u0] j) := by grind only
    have p2 : P u2 j = P u0 j + 1 * ((u2 - u0) * DD [u2, u0] j) := by grind only
    have p3 : P u3 j = P u0 j + 1 * ((u3 - u0) * DD [u3, u0] j) := by grind only
    have p4 : P u4 j = P u0 j + 1 * ((u4 - u0) * DD [u4, u0] j) := by grind only
    have p0 : P u0 j = P u0 j + 1 * 0 := by grind only
    have hlin : det4 u0 u1 u2 u3 u4 (P u0 j) (P u1 j) (P u2 j) (P u3 j) (P u4 j) =
        det4 u0 u1 u2 u3 u4 (P u0 j + 1 * 0)
          (P u0 j + 1 * ((u1 - u0) * DD [u1, u0] j))
          (P u0 j + 1 * ((u2 - u0) * DD [u2, u0] j))
          (P u0 j + 1 * ((u3 - u0) * DD [u3, u0] j))
          (P u0 j + 1 * ((u4 - u0) * DD [u4, u0] j)) := by
      rw [← p0, ← p1, ← p2, ← p3, ← p4]
    rw [hlin, det4_linear, det4_const, Int.zero_add, Int.one_mul]
    unfold det4 det3
    rw [hV3_split u0 u2 u3 u4, hV3_split u0 u1 u3 u4,
        hV3_split u0 u1 u2 u4, hV3_split u0 u1 u2 u3]
    grind only
  have step2 : det3 u1 u2 u3 u4 (DD [u1, u0] j) (DD [u2, u0] j) (DD [u3, u0] j) (DD [u4, u0] j) =
      V3 u1 u2 u3 u4 * DD [u4, u3, u2, u1, u0] j := by
    have q1 : DD [u1, u0] j = DD [u1, u0] j + 1 * 0 := by grind only
    have q2 : DD [u2, u0] j = DD [u1, u0] j + 1 * ((u2 - u1) * DD [u2, u1, u0] j) := by grind only
    have q3 : DD [u3, u0] j = DD [u1, u0] j + 1 * ((u3 - u1) * DD [u3, u1, u0] j) := by grind only
    have q4 : DD [u4, u0] j = DD [u1, u0] j + 1 * ((u4 - u1) * DD [u4, u1, u0] j) := by grind only
    have r3 : DD [u3, u1, u0] j = DD [u2, u1, u0] j + (u3 - u2) * DD [u3, u2, u1, u0] j := by grind only
    have r4 : DD [u4, u1, u0] j = DD [u2, u1, u0] j + (u4 - u2) * DD [u4, u2, u1, u0] j := by grind only
    have s4 : DD [u4, u2, u1, u0] j = DD [u3, u2, u1, u0] j + (u4 - u3) * DD [u4, u3, u2, u1, u0] j := by
      have hsw := DD_swap u3 u2 [u1, u0] j
      have hsw2 := DD_swap u4 u2 [u1, u0] j
      grind only
    have hlin2 : det3 u1 u2 u3 u4 (DD [u1, u0] j) (DD [u2, u0] j) (DD [u3, u0] j) (DD [u4, u0] j) =
        det3 u1 u2 u3 u4 (DD [u1, u0] j + 1 * 0)
          (DD [u1, u0] j + 1 * ((u2 - u1) * DD [u2, u1, u0] j))
          (DD [u1, u0] j + 1 * ((u3 - u1) * DD [u3, u1, u0] j))
          (DD [u1, u0] j + 1 * ((u4 - u1) * DD [u4, u1, u0] j)) := by
      rw [← q1, ← q2, ← q3, ← q4]
    rw [hlin2, det3_linear, det3_const, Int.zero_add, Int.one_mul, r3, r4, s4]
    unfold det3 V3 V2
    grind only
  rw [step1, step2, hV4_split]
  grind only

theorem det3_ev_eq (c : Nat → Int) (x u0 u1 u2 u3 : Int) (N : Nat) :
    det3 u0 u1 u2 u3 (ev c x (DD [u0]) N) (ev c x (DD [u1]) N)
                     (ev c x (DD [u2]) N) (ev c x (DD [u3]) N) =
      V3 u0 u1 u2 u3 * W c x [u3, u2, u1, u0] N := by
  unfold W
  induction N with
  | zero => simp [ev, det3]
  | succ i ih =>
    simp only [ev]
    have hl := det3_linear u0 u1 u2 u3 (c (i + 1) * x ^ i)
      (ev c x (DD [u0]) i) (ev c x (DD [u1]) i) (ev c x (DD [u2]) i) (ev c x (DD [u3]) i)
      (DD [u0] (i + 1)) (DD [u1] (i + 1)) (DD [u2] (i + 1)) (DD [u3] (i + 1))
    have hmul : ∀ z, c (i + 1) * (z * x ^ i) = (c (i + 1) * x ^ i) * z := fun _ => by grind only
    simp only [hmul]
    rw [hl, ih, DD_P_eq, DD_P_eq, DD_P_eq, DD_P_eq, det3_P_eq]
    grind only

theorem det4_ev_eq (c : Nat → Int) (x u0 u1 u2 u3 u4 : Int) (N : Nat) :
    det4 u0 u1 u2 u3 u4 (ev c x (DD [u0]) N) (ev c x (DD [u1]) N)
                        (ev c x (DD [u2]) N) (ev c x (DD [u3]) N) (ev c x (DD [u4]) N) =
      V4 u0 u1 u2 u3 u4 * W c x [u4, u3, u2, u1, u0] N := by
  unfold W
  induction N with
  | zero => simp [ev, det4]
  | succ i ih =>
    simp only [ev]
    have hl := det4_linear u0 u1 u2 u3 u4 (c (i + 1) * x ^ i)
      (ev c x (DD [u0]) i) (ev c x (DD [u1]) i) (ev c x (DD [u2]) i)
      (ev c x (DD [u3]) i) (ev c x (DD [u4]) i)
      (DD [u0] (i + 1)) (DD [u1] (i + 1)) (DD [u2] (i + 1))
      (DD [u3] (i + 1)) (DD [u4] (i + 1))
    have hmul : ∀ z, c (i + 1) * (z * x ^ i) = (c (i + 1) * x ^ i) * z := fun _ => by grind only
    simp only [hmul]
    rw [hl, ih, DD_P_eq, DD_P_eq, DD_P_eq, DD_P_eq, DD_P_eq, det4_P_eq]
    grind only

/-- Exact determinant-to-divided-difference identity for ACTUAL Bessel polynomials (`d = 3`). -/
theorem oddFact_mul_det3 (N n0 n1 n2 n3 : Nat) (h0 : n0 ≤ N) (h1 : n1 ≤ N)
    (h2 : n2 ≤ N) (h3 : n3 ≤ N) (x : Int) :
    oddFact N * det3 (t n0) (t n1) (t n2) (t n3)
        (Bessel n0 x) (Bessel n1 x) (Bessel n2 x) (Bessel n3 x) =
      2 * x * V3 (t n0) (t n1) (t n2) (t n3) *
        W (besselCoeff N) x [t n3, t n2, t n1, t n0] N := by
  have hscale : oddFact N * det3 (t n0) (t n1) (t n2) (t n3)
      (Bessel n0 x) (Bessel n1 x) (Bessel n2 x) (Bessel n3 x) =
      det3 (t n0) (t n1) (t n2) (t n3)
        (oddFact N * Bessel n0 x) (oddFact N * Bessel n1 x)
        (oddFact N * Bessel n2 x) (oddFact N * Bessel n3 x) := by
    unfold det3; grind only
  rw [hscale, bessel_newton_eq N n0 h0 x, bessel_newton_eq N n1 h1 x,
      bessel_newton_eq N n2 h2 x, bessel_newton_eq N n3 h3 x,
      det3_linear, det3_const, Int.zero_add, det3_ev_eq]
  grind only

/-- Exact determinant-to-divided-difference identity for ACTUAL Bessel polynomials (`d = 4`). -/
theorem oddFact_mul_det4 (N n0 n1 n2 n3 n4 : Nat) (h0 : n0 ≤ N) (h1 : n1 ≤ N)
    (h2 : n2 ≤ N) (h3 : n3 ≤ N) (h4 : n4 ≤ N) (x : Int) :
    oddFact N * det4 (t n0) (t n1) (t n2) (t n3) (t n4)
        (Bessel n0 x) (Bessel n1 x) (Bessel n2 x) (Bessel n3 x) (Bessel n4 x) =
      2 * x * V4 (t n0) (t n1) (t n2) (t n3) (t n4) *
        W (besselCoeff N) x [t n4, t n3, t n2, t n1, t n0] N := by
  have hscale : oddFact N * det4 (t n0) (t n1) (t n2) (t n3) (t n4)
      (Bessel n0 x) (Bessel n1 x) (Bessel n2 x) (Bessel n3 x) (Bessel n4 x) =
      det4 (t n0) (t n1) (t n2) (t n3) (t n4)
        (oddFact N * Bessel n0 x) (oddFact N * Bessel n1 x)
        (oddFact N * Bessel n2 x) (oddFact N * Bessel n3 x) (oddFact N * Bessel n4 x) := by
    unfold det4; grind only
  rw [hscale, bessel_newton_eq N n0 h0 x, bessel_newton_eq N n1 h1 x,
      bessel_newton_eq N n2 h2 x, bessel_newton_eq N n3 h3 x, bessel_newton_eq N n4 h4 x,
      det4_linear, det4_const, Int.zero_add, det4_ev_eq]
  grind only

/-- **Theorem B3 (Complete Global Rigidity for Actual Order-4 Bessel–Vandermonde Determinants):**
    For ALL `n0, n1, n2, n3, n4 ∈ ℕ` and ALL `x ∈ ℤ` with `v₂(V4) = vV`:
    - If `v₂(x) = e ≥ 1`: `v₂(Δ₄) = vV + 1 + 4*e`;
    - If `x` is odd and `(T_{n0}..T_{n4})` has mixed parity: `v₂(Δ₄) = vV + 1`;
    - If `x` is odd and `(T_{n0}..T_{n4})` has common parity: `v₂(Δ₄) = vV + 3`. -/
theorem bessel_d4_complete_rigidity (n0 n1 n2 n3 n4 : Nat) (x : Int) (vV : Nat)
    (hV : ExactPow2 vV (V4 (t n0) (t n1) (t n2) (t n3) (t n4))) :
    let Δ4 := det4 (t n0) (t n1) (t n2) (t n3) (t n4)
                (Bessel n0 x) (Bessel n1 x) (Bessel n2 x) (Bessel n3 x) (Bessel n4 x)
    (∀ e : Nat, 1 ≤ e → ExactPow2 e x → ExactPow2 (vV + (1 + 4 * e)) Δ4) ∧
    (x % 2 = 1 → ¬ (AllPar 0 [t n4, t n3, t n2, t n1, t n0] ∨
                     AllPar 1 [t n4, t n3, t n2, t n1, t n0]) →
      ExactPow2 (vV + 1) Δ4) ∧
    (x % 2 = 1 → (AllPar 0 [t n4, t n3, t n2, t n1, t n0] ∨
                   AllPar 1 [t n4, t n3, t n2, t n1, t n0]) →
      ExactPow2 (vV + 3) Δ4) := by
  intro Δ4
  let N := max 13 (max n0 (max n1 (max n2 (max n3 n4))))
  have hN13 : 13 ≤ N := Nat.le_max_left _ _
  have h0 : n0 ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h1 : n1 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have h2 : n2 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have h3 : n3 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have h4 : n4 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have hdet := oddFact_mul_det4 N n0 n1 n2 n3 n4 h0 h1 h2 h3 h4 x
  have h2 : ExactPow2 1 2 := (exactPow2_iff_odd_mul 1 2).mpr ⟨1, rfl, by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e he hx
    apply exactPow2_cancel_odd (oddFact_odd N)
    rw [hdet]
    have hpc : popcount 4 = 1 := by decide
    have hW := bessel_general_d_even_rigidity 4 N e (by decide) (by omega)
      (by omega) x hx [t n4, t n3, t n2, t n1, t n0] rfl
    rw [hpc] at hW
    have hm := exactPow2_mul (exactPow2_mul (exactPow2_mul h2 hx) hV) hW
    have heq : 1 + e + vV + (1 - 1 + (4 - 1) * e) = vV + (1 + 4 * e) := by omega
    rwa [heq] at hm
  · intro hx hmix
    apply exactPow2_cancel_odd (oddFact_odd N)
    rw [hdet]
    have hx0 : ExactPow2 0 x := (exactPow2_iff_odd_mul 0 x).mpr ⟨x, hx, by simp⟩
    have hW0 : ExactPow2 0 (W (besselCoeff N) x [t n4, t n3, t n2, t n1, t n0] N) :=
      (exactPow2_iff_odd_mul 0 _).mpr ⟨_, W4_mixed_mod2 N hN13 x hx _ _ _ _ _ hmix, by simp⟩
    have hm := exactPow2_mul (exactPow2_mul (exactPow2_mul h2 hx0) hV) hW0
    simpa [show 1 + 0 + vV + 0 = vV + 1 by omega] using hm
  · intro hx hsame
    apply exactPow2_cancel_odd (oddFact_odd N)
    rw [hdet]
    have hx0 : ExactPow2 0 x := (exactPow2_iff_odd_mul 0 x).mpr ⟨x, hx, by simp⟩
    have hw4 := W4_same_mod8 N hN13 x hx (t n0) (t n1) (t n2) (t n3) (t n4) hsame
    have hW2 : ExactPow2 2 (W (besselCoeff N) x [t n4, t n3, t n2, t n1, t n0] N) :=
      (exactPow2_iff_odd_mul 2 _).mpr ⟨W (besselCoeff N) x [t n4, t n3, t n2, t n1, t n0] N / 4,
        by omega, by omega⟩
    have hm := exactPow2_mul (exactPow2_mul (exactPow2_mul h2 hx0) hV) hW2
    simpa [show 1 + 0 + vV + 2 = vV + 3 by omega] using hm

/-! ### Generalized 2-Adic Isometry Hensel Lifting & Triangular Surjectivity -/

private theorem cancel_pow2 (k : Nat) (d b m : Int) (h : d * (1 + 2 * b) = 2 ^ k * m) :
    ∃ q : Int, d = 2 ^ k * q := by
  induction k generalizing m with
  | zero => exact ⟨d, by simp⟩
  | succ k ih =>
    rw [Int.pow_succ] at h
    obtain ⟨q, hq⟩ := ih (2 * m) (by grind only)
    refine ⟨m - q * b, ?_⟩
    rw [Int.pow_succ]
    grind only

/-- **Generalized 2-Adic Isometry Hensel Lifting at Arbitrary Step `2^s`:**
    Whenever `2^s ∣ (f 0 - y)` and `f z - f r = 2^s * (z - r) * (1 + 2*b)` globally,
    at every depth `k : Nat` there exists a UNIQUE residue class `r_k (mod 2^k)` satisfying
    `2^(s + k) ∣ (f z - y) ↔ 2^k ∣ (z - r_k)`. -/
theorem hensel_lift_pow2 (f : Int → Int) (s : Nat) (y : Int)
    (hstart : (2 : Int) ^ s ∣ (f 0 - y))
    (hstep : ∀ z r : Int, ∃ b : Int, f z - f r = (2 : Int) ^ s * ((z - r) * (1 + 2 * b)))
    (k : Nat) :
    ∃ r : Int, ∀ z : Int, (2 : Int) ^ (s + k) ∣ (f z - y) ↔ ∃ q : Int, z - r = (2 : Int) ^ k * q := by
  have hroot : ∀ i : Nat, ∃ r : Int, (2 : Int) ^ (s + i) ∣ (f r - y) := by
    intro i
    induction i with
    | zero => exact ⟨0, by simpa using hstart⟩
    | succ i ih =>
      obtain ⟨r, q, hq⟩ := ih
      obtain ⟨b, hb⟩ := hstep (r + (2 : Int) ^ i * q) r
      refine ⟨r + (2 : Int) ^ i * q, q + q * b, ?_⟩
      have hpow : (2 : Int) ^ (s + (i + 1)) = (2 : Int) ^ (s + i) * 2 := by
        rw [show s + (i + 1) = (s + i) + 1 by omega, Int.pow_succ]
      have hpow2 : (2 : Int) ^ (s + i) = (2 : Int) ^ s * (2 : Int) ^ i := Int.pow_add 2 s i
      rw [hpow]
      grind only
  obtain ⟨r, q, hq⟩ := hroot k
  refine ⟨r, fun z => ?_⟩
  obtain ⟨b, hb⟩ := hstep z r
  have hpow : (2 : Int) ^ (s + k) = (2 : Int) ^ s * (2 : Int) ^ k := Int.pow_add 2 s k
  constructor
  · rintro ⟨m, hm⟩
    have hmul : (2 : Int) ^ s * ((z - r) * (1 + 2 * b)) = (2 : Int) ^ s * ((2 : Int) ^ k * (m - q)) := by
      grind only
    have hcancel := Int.eq_of_mul_eq_mul_left (two_pow_ne_zero s) hmul
    exact cancel_pow2 k (z - r) b (m - q) hcancel
  · rintro ⟨w, hw⟩
    refine ⟨q + w * (1 + 2 * b), ?_⟩
    grind only

/-- Exact triangular shift identity:
    `T(n + 2^(k+1)) - T(n) = 2^k * (2*n + 1 + 2^(k+1))`. -/
theorem t_shift_pow2 (n k : Nat) :
    t (n + 2 ^ (k + 1)) - t n = (2 : Int) ^ k * (2 * (n : Int) + 1 + (2 : Int) ^ (k + 1)) := by
  have h := P_two_diff (n + 2 ^ (k + 1)) n
  have h2 : (2 : Int) ≠ 0 := by decide
  apply Int.eq_of_mul_eq_mul_left h2
  rw [h]
  push_cast
  rw [Int.pow_succ]
  grind only

/-- **Triangular Surjectivity Modulo Every Power of 2 (`triangular_surj_mod_pow2`):**
    For EVERY `k : Nat`, lower bound `M : Nat`, and target `r : Int`, there exists an actual
    index `n ∈ (M, M + 2^(k+1)]` such that `2^k ∣ (T_n - r)`. -/
theorem triangular_surj_mod_pow2 (k M : Nat) (r : Int) :
    ∃ n : Nat, M < n ∧ n ≤ M + 2 ^ (k + 1) ∧ (2 : Int) ^ k ∣ (t n - r) := by
  -- First prove existence of SOME n0 : Nat with 2^k ∣ (t n0 - r) by induction on k!
  have hex : ∀ j : Nat, ∃ n0 : Nat, (2 : Int) ^ j ∣ (t n0 - r) := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨n0, q, hq⟩ := ih
      by_cases hqev : q % 2 = 0
      · refine ⟨n0, q / 2, ?_⟩
        have hq2 : q = 2 * (q / 2) := by omega
        rw [hq, Int.pow_succ]; grind only
      · refine ⟨n0 + 2 ^ (j + 1), (q + (2 * (n0 : Int) + 1 + (2 : Int) ^ (j + 1))) / 2, ?_⟩
        have hs := t_shift_pow2 n0 j
        have h2p : ((2 : Int) ^ (j + 1)) % 2 = 0 := by rw [Int.pow_succ]; omega
        have hsum_ev : (q + (2 * (n0 : Int) + 1 + (2 : Int) ^ (j + 1))) % 2 = 0 := by omega
        have hse : q + (2 * (n0 : Int) + 1 + (2 : Int) ^ (j + 1)) =
            2 * ((q + (2 * (n0 : Int) + 1 + (2 : Int) ^ (j + 1))) / 2) := by omega
        have hdiff : t (n0 + 2 ^ (j + 1)) - r =
            (2 : Int) ^ j * (q + (2 * (n0 : Int) + 1 + (2 : Int) ^ (j + 1))) := by grind only
        rw [hdiff, Int.pow_succ]
        grind only
  obtain ⟨n0, hn0⟩ := hex k
  -- Notice t (n + 2^(k+1)) ≡ t n (mod 2^k), so shifting n0 by multiples of 2^(k+1) preserves mod 2^k!
  have hper : ∀ m a : Nat, (2 : Int) ^ k ∣ (t (a + m * 2 ^ (k + 1)) - t a) := by
    intro m
    induction m with
    | zero => intro a; simp
    | succ m ih =>
      intro a
      have h1 := ih a
      have h2 := t_shift_pow2 (a + m * 2 ^ (k + 1)) k
      have h3 : a + (m + 1) * 2 ^ (k + 1) = (a + m * 2 ^ (k + 1)) + 2 ^ (k + 1) := by
        rw [Nat.succ_mul]; omega
      rw [h3]
      obtain ⟨c1, hc1⟩ := h1
      exact ⟨c1 + (2 * ((a + m * 2 ^ (k + 1) : Nat) : Int) + 1 + (2 : Int) ^ (k + 1)), by grind only⟩
  let P2 := 2 ^ (k + 1)
  have hP2pos : 0 < P2 := Nat.pow_pos (by decide)
  -- Pick unique n in (M, M + P2] with n ≡ n0 (mod P2)!
  -- Specifically: n = M + 1 + ((n0 + P2 - (M + 1) % P2) % P2) -- wait, even simpler:
  -- Let d = (n0 % P2); if (M + 1) % P2 ≤ d then step = d - (M + 1) % P2 else step = P2 + d - (M + 1) % P2.
  let a := n0 % P2
  let b := (M + 1) % P2
  let step := if b ≤ a then a - b else P2 + a - b
  let n := M + 1 + step
  have hstep_lt : step < P2 := by
    have ha : a < P2 := Nat.mod_lt n0 hP2pos
    have hb : b < P2 := Nat.mod_lt (M + 1) hP2pos
    simp only [step]; split <;> omega
  have hmod_eq : n % P2 = n0 % P2 := by
    have ha : a < P2 := Nat.mod_lt n0 hP2pos
    have hb : b < P2 := Nat.mod_lt (M + 1) hP2pos
    have hM1 : M + 1 = P2 * ((M + 1) / P2) + b := (Nat.div_add_mod (M + 1) P2).symm
    simp only [n, step]
    split
    · have hEq : M + 1 + (a - b) = a + P2 * ((M + 1) / P2) := by omega
      rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · have hEq : M + 1 + (P2 + a - b) = a + P2 * ((M + 1) / P2 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  -- Both n and n0 equal a + q * P2, so t n ≡ t a ≡ t n0 ≡ r (mod 2^k)!
  have hn_eq : n = a + (n / P2) * P2 := by
    have := Nat.div_add_mod n P2
    rw [hmod_eq] at this
    change P2 * (n / P2) + a = n at this
    rw [Nat.mul_comm] at this; omega
  have hn0_eq : n0 = a + (n0 / P2) * P2 := by
    have := Nat.div_add_mod n0 P2
    change P2 * (n0 / P2) + a = n0 at this
    rw [Nat.mul_comm] at this; omega
  have hdn : (2 : Int) ^ k ∣ (t n - t a) := by rw [hn_eq]; exact hper (n / P2) a
  have hdn0 : (2 : Int) ^ k ∣ (t n0 - t a) := by rw [hn0_eq]; exact hper (n0 / P2) a
  refine ⟨n, by omega, by omega, ?_⟩
  obtain ⟨u1, hu1⟩ := hdn
  obtain ⟨u2, hu2⟩ := hdn0
  obtain ⟨u3, hu3⟩ := hn0
  exact ⟨u1 - u2 + u3, by grind only⟩

/-! ## Section 7: Theorem B5 — Complete Order-`d = 3` 6-Regime Rigidity & 3-Wall Hensel-Cancellation Dichotomy -/

/-- **Theorem B5a (All 5 Rigid Exact-Valuation Regimes for Actual Order-3 Bessel Determinants `Δ₃`):**
    For all `n0, n1, n2, n3 ∈ ℕ` with `v₂(V3) = vV`:
    1. `v₂(x) = e ≥ 2` ⟹ `v₂(Δ₃) = vV + 2 + 3*e`;
    2. `v₂(x) = 1` and `∑ T_{ni}` even ⟹ `v₂(Δ₃) = vV + 5`;
    3. `x` odd and `∑ T_{ni}` odd (`#odd ∈ {1,3}`) ⟹ `v₂(Δ₃) = vV + 1`;
    4. `x` odd, `#odd = 2`, and `∑ T_{ni} ≡ 2 (mod 4)` ⟹ `v₂(Δ₃) = vV + 2`;
    5. `x` odd, same parity, and `∑ T_{ni} ≡ x - 1 (mod 4)` ⟹ `v₂(Δ₃) = vV + 4`. -/
theorem bessel_d3_five_rigid_regimes (n0 n1 n2 n3 : Nat) (x : Int) (vV : Nat)
    (hV : ExactPow2 vV (V3 (t n0) (t n1) (t n2) (t n3))) :
    let Δ3 := det3 (t n0) (t n1) (t n2) (t n3)
                (Bessel n0 x) (Bessel n1 x) (Bessel n2 x) (Bessel n3 x)
    (∀ e : Nat, 2 ≤ e → ExactPow2 e x → ExactPow2 (vV + (2 + 3 * e)) Δ3) ∧
    (ExactPow2 1 x → (t n0 + t n1 + t n2 + t n3) % 2 = 0 → ExactPow2 (vV + 5) Δ3) ∧
    (x % 2 = 1 → (t n0 + t n1 + t n2 + t n3) % 2 = 1 → ExactPow2 (vV + 1) Δ3) ∧
    (x % 2 = 1 → t n0 % 2 + t n1 % 2 + t n2 % 2 + t n3 % 2 = 2 →
      (t n0 + t n1 + t n2 + t n3) % 4 = 2 → ExactPow2 (vV + 2) Δ3) ∧
    (x % 2 = 1 → (AllPar 0 [t n3, t n2, t n1, t n0] ∨ AllPar 1 [t n3, t n2, t n1, t n0]) →
      (t n0 + t n1 + t n2 + t n3) % 4 = (x - 1) % 4 → ExactPow2 (vV + 4) Δ3) := by
  intro Δ3
  let N := max 13 (max n0 (max n1 (max n2 n3)))
  have hN13 : 13 ≤ N := Nat.le_max_left _ _
  have h0 : n0 ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h1 : n1 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have h2 : n2 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have h3 : n3 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have hdet := oddFact_mul_det3 N n0 n1 n2 n3 h0 h1 h2 h3 x
  have h2pow : ExactPow2 1 2 := (exactPow2_iff_odd_mul 1 2).mpr ⟨1, rfl, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he hx
    apply exactPow2_cancel_odd (oddFact_odd N)
    rw [hdet]
    have hpc : popcount 3 = 2 := by decide
    have hW := bessel_general_d_even_rigidity 3 N e (by decide) (by omega)
      (by omega) x hx [t n3, t n2, t n1, t n0] rfl
    rw [hpc] at hW
    have hm := exactPow2_mul (exactPow2_mul (exactPow2_mul h2pow hx) hV) hW
    have heq : 1 + e + vV + (2 - 1 + (3 - 1) * e) = vV + (2 + 3 * e) := by omega
    rwa [heq] at hm
  · intro hx hev
    apply exactPow2_cancel_odd (oddFact_odd N)
    rw [hdet]
    have hW := (W3_v2_eq1 N hN13 x hx (t n0) (t n1) (t n2) (t n3)).1 hev
    have hm := exactPow2_mul (exactPow2_mul (exactPow2_mul h2pow hx) hV) hW
    simpa [show 1 + 1 + vV + 3 = vV + 5 by omega] using hm
  · intro hx hsum
    apply exactPow2_cancel_odd (oddFact_odd N)
    rw [hdet]
    have hx0 : ExactPow2 0 x := (exactPow2_iff_odd_mul 0 x).mpr ⟨x, hx, by simp⟩
    have hW0 : ExactPow2 0 (W (besselCoeff N) x [t n3, t n2, t n1, t n0] N) :=
      (exactPow2_iff_odd_mul 0 _).mpr ⟨_, W3_odd13_mod2 N hN13 x hx _ _ _ _ hsum, by simp⟩
    have hm := exactPow2_mul (exactPow2_mul (exactPow2_mul h2pow hx0) hV) hW0
    simpa [show 1 + 0 + vV + 0 = vV + 1 by omega] using hm
  · intro hx h22 hsum2
    apply exactPow2_cancel_odd (oddFact_odd N)
    rw [hdet]
    have hx0 : ExactPow2 0 x := (exactPow2_iff_odd_mul 0 x).mpr ⟨x, hx, by simp⟩
    have hw3 := W3_two_two_mod4 N hN13 x hx (t n0) (t n1) (t n2) (t n3) h22
    rw [hsum2] at hw3
    have hW1 : ExactPow2 1 (W (besselCoeff N) x [t n3, t n2, t n1, t n0] N) :=
      (exactPow2_iff_odd_mul 1 _).mpr ⟨W (besselCoeff N) x [t n3, t n2, t n1, t n0] N / 2,
        by omega, by omega⟩
    have hm := exactPow2_mul (exactPow2_mul (exactPow2_mul h2pow hx0) hV) hW1
    simpa [show 1 + 0 + vV + 1 = vV + 2 by omega] using hm
  · intro hx hsame hsum
    apply exactPow2_cancel_odd (oddFact_odd N)
    rw [hdet]
    have hx0 : ExactPow2 0 x := (exactPow2_iff_odd_mul 0 x).mpr ⟨x, hx, by simp⟩
    have hw3 := W3_same_mod16 N hN13 x hx (t n0) (t n1) (t n2) (t n3) hsame
    rw [hsum] at hw3
    simp only [↓reduceIte] at hw3
    have hW3 : ExactPow2 3 (W (besselCoeff N) x [t n3, t n2, t n1, t n0] N) :=
      (exactPow2_iff_odd_mul 3 _).mpr ⟨W (besselCoeff N) x [t n3, t n2, t n1, t n0] N / 8,
        by omega, by omega⟩
    have hm := exactPow2_mul (exactPow2_mul (exactPow2_mul h2pow hx0) hV) hW3
    simpa [show 1 + 0 + vV + 3 = vV + 4 by omega] using hm

/-- **Theorem B5b (All 3 Cancellation Walls — Unique All-Depth Hensel Lifting on `W₃`):**
    1. **Same-parity wall (`x` odd):** fixing same-parity `(u0, u1, u2)`, `z ↦ W₃(u0, u1, u2, u2 + 2z)`
       is a 2-adic isometry of step `8`: for every target `y ≡ 0 (mod 8)` and depth `k`,
       `2^(3 + k) ∣ (W₃ - y)` holds iff `z ≡ r_k (mod 2^k)` for a UNIQUE residue class `r_k`.
    2. **Balanced 2-even/2-odd wall (`x` odd):** fixing `(u0, u1, u2)` with 2 of one parity and 1 of
       the other, and `u3` of the minority parity, `z ↦ W₃(u0, u1, u2, u3 + 2z)` is a 2-adic isometry
       of step `2`: for every even target `y` and depth `k`, `2^(1 + k) ∣ (W₃ - y)` iff `z ≡ r_k (mod 2^k)`.
    3. **Dyadic collision wall (`v₂(x) = 1`):** fixing `(u0, u1, u2)` and `u3` with `∑ u_i` odd,
       `z ↦ W₃(u0, u1, u2, u3 + 2z)` is a 2-adic isometry of step `16`: for every target `16 ∣ y`
       and depth `k`, `2^(4 + k) ∣ (W₃ - y)` iff `z ≡ r_k (mod 2^k)`. -/
theorem bessel_d3_hensel_wall_same_parity (N : Nat) (hN : 13 ≤ N) (x : Int) (hx : x % 2 = 1)
    (u0 u1 u2 : Int) (hp : AllPar 0 [u2, u1, u0] ∨ AllPar 1 [u2, u1, u0])
    (y : Int) (hy : y % 8 = 0) (k : Nat) :
    ∃ r : Int, ∀ z : Int,
      (2 : Int) ^ (3 + k) ∣ (W (besselCoeff N) x [u2 + 2 * z, u2, u1, u0] N - y) ↔
        ∃ q : Int, z - r = (2 : Int) ^ k * q := by
  have hsame : ∀ a : Int, AllPar 0 [u2 + 2 * a, u2, u1, u0] ∨ AllPar 1 [u2 + 2 * a, u2, u1, u0] := by
    intro a
    rcases hp with h0 | h1
    · left; exact ⟨by have := h0.1; omega, h0⟩
    · right; exact ⟨by have := h1.1; omega, h1⟩
  have hsame5 : ∀ a b : Int,
      AllPar 0 [u2 + 2 * a, u2 + 2 * b, u2, u1, u0] ∨
      AllPar 1 [u2 + 2 * a, u2 + 2 * b, u2, u1, u0] := by
    intro a b
    rcases hp with h0 | h1
    · left; exact ⟨by have := h0.1; omega, by have := h0.1; omega, h0⟩
    · right; exact ⟨by have := h1.1; omega, by have := h1.1; omega, h1⟩
  apply hensel_lift_pow2 (fun z => W (besselCoeff N) x [u2 + 2 * z, u2, u1, u0] N) 3 y
  · have h0 := W3_same_mod16 N hN x hx u0 u1 u2 (u2 + 2 * 0) (hsame 0)
    have hd8 : W (besselCoeff N) x [u2 + 2 * 0, u2, u1, u0] N % 8 = 0 := by
      split at h0 <;> omega
    exact Int.dvd_of_emod_eq_zero (by change (_ - y) % 8 = 0; omega)
  · intro z r
    have hstep := W_step (besselCoeff N) x (u2 + 2 * z) (u2 + 2 * r) [u2, u1, u0] N
    have hw4 := W4_same_mod8 N hN x hx u0 u1 u2 (u2 + 2 * r) (u2 + 2 * z) (hsame5 z r)
    refine ⟨W (besselCoeff N) x [u2 + 2 * z, u2 + 2 * r, u2, u1, u0] N / 8, ?_⟩
    have h4 : W (besselCoeff N) x [u2 + 2 * z, u2 + 2 * r, u2, u1, u0] N =
        4 + 8 * (W (besselCoeff N) x [u2 + 2 * z, u2 + 2 * r, u2, u1, u0] N / 8) := by omega
    rw [hstep, h4]
    grind only

theorem bessel_d3_hensel_wall_two_two (N : Nat) (hN : 13 ≤ N) (x : Int) (hx : x % 2 = 1)
    (u0 u1 u2 u3 : Int) (h22 : u0 % 2 + u1 % 2 + u2 % 2 + u3 % 2 = 2)
    (y : Int) (hy : y % 2 = 0) (k : Nat) :
    ∃ r : Int, ∀ z : Int,
      (2 : Int) ^ (1 + k) ∣ (W (besselCoeff N) x [u3 + 2 * z, u2, u1, u0] N - y) ↔
        ∃ q : Int, z - r = (2 : Int) ^ k * q := by
  have hmix5 : ∀ a b : Int,
      ¬ (AllPar 0 [u3 + 2 * a, u3 + 2 * b, u2, u1, u0] ∨
         AllPar 1 [u3 + 2 * a, u3 + 2 * b, u2, u1, u0]) := by
    intro a b h
    rcases h with h0 | h1
    · simp only [AllPar] at h0; omega
    · simp only [AllPar] at h1; omega
  apply hensel_lift_pow2 (fun z => W (besselCoeff N) x [u3 + 2 * z, u2, u1, u0] N) 1 y
  · have h0 := W3_two_two_mod4 N hN x hx u0 u1 u2 (u3 + 2 * 0) (by omega)
    exact Int.dvd_of_emod_eq_zero (by change (_ - y) % 2 = 0; omega)
  · intro z r
    have hstep := W_step (besselCoeff N) x (u3 + 2 * z) (u3 + 2 * r) [u2, u1, u0] N
    have hw4 := W4_mixed_mod2 N hN x hx u0 u1 u2 (u3 + 2 * r) (u3 + 2 * z) (hmix5 z r)
    refine ⟨W (besselCoeff N) x [u3 + 2 * z, u3 + 2 * r, u2, u1, u0] N / 2, ?_⟩
    have h1 : W (besselCoeff N) x [u3 + 2 * z, u3 + 2 * r, u2, u1, u0] N =
        1 + 2 * (W (besselCoeff N) x [u3 + 2 * z, u3 + 2 * r, u2, u1, u0] N / 2) := by omega
    rw [hstep, h1]
    grind only

theorem bessel_d3_hensel_wall_dyadic (N : Nat) (hN : 13 ≤ N) (x : Int) (hx : ExactPow2 1 x)
    (u0 u1 u2 u3 : Int) (hodd : (u0 + u1 + u2 + u3) % 2 = 1)
    (y : Int) (hy : (16 : Int) ∣ y) (k : Nat) :
    ∃ r : Int, ∀ z : Int,
      (2 : Int) ^ (4 + k) ∣ (W (besselCoeff N) x [u3 + 2 * z, u2, u1, u0] N - y) ↔
        ∃ q : Int, z - r = (2 : Int) ^ k * q := by
  apply hensel_lift_pow2 (fun z => W (besselCoeff N) x [u3 + 2 * z, u2, u1, u0] N) 4 y
  · have h0 := (W3_v2_eq1 N hN x hx u0 u1 u2 (u3 + 2 * 0)).2 (by omega)
    exact Int.dvd_sub h0 hy
  · intro z r
    have hstep := W_step (besselCoeff N) x (u3 + 2 * z) (u3 + 2 * r) [u2, u1, u0] N
    have hpc : popcount 4 = 1 := by decide
    have hw4 := bessel_general_d_even_rigidity 4 N 1 (by decide) (by omega)
      (by omega) x hx [u3 + 2 * z, u3 + 2 * r, u2, u1, u0] rfl
    rw [hpc] at hw4
    obtain ⟨u, hu, hu_eq⟩ := (exactPow2_iff_odd_mul _ _).mp hw4
    refine ⟨u / 2, ?_⟩
    have hu1 : u = 1 + 2 * (u / 2) := by omega
    rw [hstep, hu_eq, hu1]
    have h8 : (2 : Int) ^ (1 - 1 + (4 - 1) * 1) = 8 := by decide
    rw [h8]
    grind only

/-- **Theorem B5c (Unbounded 2-Adic Valuation Excess for Actual Bessel Determinants `Δ₃` Across ALL 3 Cancellation Walls):**
    In every one of the 3 cancellation regimes — fixing ANY valid base triple `(n0, n1, n2)` and
    ANY target excess depth `k : Nat` — there exists an ACTUAL Bessel index `n3 > max n0 (max n1 n2)`
    such that `2^(vV + v0 + k) ∣ Δ₃(n0, n1, n2, n3; x)` whenever `2^vV ∣ V3(T_{n0}, T_{n1}, T_{n2}, T_{n3})`,
    where `v0 = 5` (same-parity wall, above rigid `vV+4`), `v0 = 3` (2-even/2-odd wall, above rigid `vV+2`),
    and `v0 = 6` (`v₂(x) = 1` wall, above rigid `vV+5`).
    Thus exact valuation rigidity is unconditionally defeated to arbitrary depth on all 3 walls! -/
theorem bessel_d3_unbounded_same_parity (n0 n1 n2 : Nat) (x : Int) (hx : x % 2 = 1)
    (hp : AllPar 0 [t n2, t n1, t n0] ∨ AllPar 1 [t n2, t n1, t n0]) (k : Nat) :
    ∃ n3 : Nat, max n0 (max n1 n2) < n3 ∧
      (AllPar 0 [t n3, t n2, t n1, t n0] ∨ AllPar 1 [t n3, t n2, t n1, t n0]) ∧
      (t n0 + t n1 + t n2 + t n3) % 4 = (x + 1) % 4 ∧
      ∀ vV : Nat, (2 : Int) ^ vV ∣ V3 (t n0) (t n1) (t n2) (t n3) →
        (2 : Int) ^ (vV + 5 + k) ∣
          det3 (t n0) (t n1) (t n2) (t n3)
            (Bessel n0 x) (Bessel n1 x) (Bessel n2 x) (Bessel n3 x) := by
  let M := max 13 (max n0 (max n1 n2))
  let N := M + 2 ^ (k + 3)
  have hN13 : 13 ≤ N := Nat.le_trans (Nat.le_max_left 13 _) (Nat.le_add_right M _)
  obtain ⟨r, hr⟩ := bessel_d3_hensel_wall_same_parity N hN13 x hx (t n0) (t n1) (t n2) hp 0 rfl (k + 1)
  obtain ⟨n3, hn3_gt, hn3_le, hdvd⟩ := triangular_surj_mod_pow2 (k + 2) M (t n2 + 2 * r)
  have hn3_N : n3 ≤ N := hn3_le
  have h0 : n0 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_add_right M _)
  have h1 : n1 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_add_right M _)
  have h2 : n2 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_add_right M _)
  obtain ⟨q, hq⟩ := hdvd
  let z := r + (2 : Int) ^ (k + 1) * q
  have htn3 : t n3 = t n2 + 2 * z := by
    have hpow : (2 : Int) ^ (k + 2) = 2 * (2 : Int) ^ (k + 1) := by rw [Int.pow_succ']
    rw [hpow] at hq
    grind only
  have hsame4 : AllPar 0 [t n3, t n2, t n1, t n0] ∨ AllPar 1 [t n3, t n2, t n1, t n0] := by
    rcases hp with h0' | h1'
    · left; exact ⟨by rw [htn3]; have := h0'.1; omega, h0'⟩
    · right; exact ⟨by rw [htn3]; have := h1'.1; omega, h1'⟩
  have hW_dvd : (2 : Int) ^ (3 + (k + 1)) ∣ W (besselCoeff N) x [t n3, t n2, t n1, t n0] N := by
    rw [htn3]
    have hiff := (hr z).mpr ⟨q, by simp only [z]; grind only⟩
    simpa using hiff
  have hsum_cancel : (t n0 + t n1 + t n2 + t n3) % 4 = (x + 1) % 4 := by
    have hm16 := W3_same_mod16 N hN13 x hx (t n0) (t n1) (t n2) (t n3) hsame4
    have h16 : (16 : Int) ∣ W (besselCoeff N) x [t n3, t n2, t n1, t n0] N := by
      have hle : 4 ≤ 3 + (k + 1) := by omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
      rw [he, Int.pow_add] at hW_dvd
      exact Int.dvd_trans (Int.dvd_mul_right _ _) hW_dvd
    have h0mod := Int.emod_eq_zero_of_dvd h16
    have hev_sum : (t n0 + t n1 + t n2 + t n3) % 2 = 0 := by
      rcases hsame4 with h' | h' <;> simp only [AllPar] at h' <;> omega
    split at hm16 <;> omega
  refine ⟨n3, Nat.lt_of_le_of_lt (Nat.le_max_right 13 _) hn3_gt, hsame4, hsum_cancel, fun vV hV => ?_⟩
  apply dvd_pow2_cancel_odd (oddFact_odd N)
  rw [oddFact_mul_det3 N n0 n1 n2 n3 h0 h1 h2 hn3_N x]
  have h2_dvd : (2 : Int) ^ 1 ∣ 2 * x := ⟨x, by simp⟩
  have hprod : (2 : Int) ^ 1 * (2 : Int) ^ vV * (2 : Int) ^ (3 + (k + 1)) ∣
      2 * x * V3 (t n0) (t n1) (t n2) (t n3) *
        W (besselCoeff N) x [t n3, t n2, t n1, t n0] N :=
    Int.mul_dvd_mul (Int.mul_dvd_mul h2_dvd hV) hW_dvd
  have hexp : (2 : Int) ^ (vV + 5 + k) =
      (2 : Int) ^ 1 * (2 : Int) ^ vV * (2 : Int) ^ (3 + (k + 1)) := by
    rw [show vV + 5 + k = (1 + vV) + (3 + (k + 1)) by omega, Int.pow_add, Int.pow_add]
  rw [hexp]; exact hprod

theorem bessel_d3_unbounded_two_two (n0 n1 n2 : Nat) (x : Int) (hx : x % 2 = 1)
    (u3_0 : Int) (h22 : t n0 % 2 + t n1 % 2 + t n2 % 2 + u3_0 % 2 = 2) (k : Nat) :
    ∃ n3 : Nat, max n0 (max n1 n2) < n3 ∧
      t n0 % 2 + t n1 % 2 + t n2 % 2 + t n3 % 2 = 2 ∧
      (t n0 + t n1 + t n2 + t n3) % 4 = 0 ∧
      ∀ vV : Nat, (2 : Int) ^ vV ∣ V3 (t n0) (t n1) (t n2) (t n3) →
        (2 : Int) ^ (vV + 3 + k) ∣
          det3 (t n0) (t n1) (t n2) (t n3)
            (Bessel n0 x) (Bessel n1 x) (Bessel n2 x) (Bessel n3 x) := by
  let M := max 13 (max n0 (max n1 n2))
  let N := M + 2 ^ (k + 3)
  have hN13 : 13 ≤ N := Nat.le_trans (Nat.le_max_left 13 _) (Nat.le_add_right M _)
  obtain ⟨r, hr⟩ := bessel_d3_hensel_wall_two_two N hN13 x hx (t n0) (t n1) (t n2) u3_0 h22 0 rfl (k + 1)
  obtain ⟨n3, hn3_gt, hn3_le, hdvd⟩ := triangular_surj_mod_pow2 (k + 2) M (u3_0 + 2 * r)
  have hn3_N : n3 ≤ N := hn3_le
  have h0 : n0 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_add_right M _)
  have h1 : n1 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_add_right M _)
  have h2 : n2 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_add_right M _)
  obtain ⟨q, hq⟩ := hdvd
  let z := r + (2 : Int) ^ (k + 1) * q
  have htn3 : t n3 = u3_0 + 2 * z := by
    have hpow : (2 : Int) ^ (k + 2) = 2 * (2 : Int) ^ (k + 1) := by rw [Int.pow_succ']
    rw [hpow] at hq
    grind only
  have h22' : t n0 % 2 + t n1 % 2 + t n2 % 2 + t n3 % 2 = 2 := by rw [htn3]; omega
  have hW_dvd : (2 : Int) ^ (1 + (k + 1)) ∣ W (besselCoeff N) x [t n3, t n2, t n1, t n0] N := by
    rw [htn3]
    have hiff := (hr z).mpr ⟨q, by simp only [z]; grind only⟩
    simpa using hiff
  have hsum0 : (t n0 + t n1 + t n2 + t n3) % 4 = 0 := by
    have hm4 := W3_two_two_mod4 N hN13 x hx (t n0) (t n1) (t n2) (t n3) h22'
    have h4 : (4 : Int) ∣ W (besselCoeff N) x [t n3, t n2, t n1, t n0] N := by
      have hle : 2 ≤ 1 + (k + 1) := by omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
      rw [he, Int.pow_add] at hW_dvd
      exact Int.dvd_trans (Int.dvd_mul_right _ _) hW_dvd
    have h0mod := Int.emod_eq_zero_of_dvd h4
    omega
  refine ⟨n3, Nat.lt_of_le_of_lt (Nat.le_max_right 13 _) hn3_gt, h22', hsum0, fun vV hV => ?_⟩
  apply dvd_pow2_cancel_odd (oddFact_odd N)
  rw [oddFact_mul_det3 N n0 n1 n2 n3 h0 h1 h2 hn3_N x]
  have h2_dvd : (2 : Int) ^ 1 ∣ 2 * x := ⟨x, by simp⟩
  have hprod := Int.mul_dvd_mul (Int.mul_dvd_mul h2_dvd hV) hW_dvd
  have hexp : (2 : Int) ^ (vV + 3 + k) =
      (2 : Int) ^ 1 * (2 : Int) ^ vV * (2 : Int) ^ (1 + (k + 1)) := by
    rw [show vV + 3 + k = (1 + vV) + (1 + (k + 1)) by omega, Int.pow_add, Int.pow_add]
  rw [hexp]; exact hprod

theorem bessel_d3_unbounded_dyadic (n0 n1 n2 : Nat) (x : Int) (hx : ExactPow2 1 x)
    (u3_0 : Int) (hodd : (t n0 + t n1 + t n2 + u3_0) % 2 = 1) (k : Nat) :
    ∃ n3 : Nat, max n0 (max n1 n2) < n3 ∧
      (t n0 + t n1 + t n2 + t n3) % 2 = 1 ∧
      ∀ vV : Nat, (2 : Int) ^ vV ∣ V3 (t n0) (t n1) (t n2) (t n3) →
        (2 : Int) ^ (vV + 6 + k) ∣
          det3 (t n0) (t n1) (t n2) (t n3)
            (Bessel n0 x) (Bessel n1 x) (Bessel n2 x) (Bessel n3 x) := by
  let M := max 13 (max n0 (max n1 n2))
  let N := M + 2 ^ (k + 2)
  have hN13 : 13 ≤ N := Nat.le_trans (Nat.le_max_left 13 _) (Nat.le_add_right M _)
  obtain ⟨r, hr⟩ := bessel_d3_hensel_wall_dyadic N hN13 x hx (t n0) (t n1) (t n2) u3_0 hodd 0 (Int.dvd_zero 16) k
  obtain ⟨n3, hn3_gt, hn3_le, hdvd⟩ := triangular_surj_mod_pow2 (k + 1) M (u3_0 + 2 * r)
  have hn3_N : n3 ≤ N := hn3_le
  have h0 : n0 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_add_right M _)
  have h1 : n1 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_add_right M _)
  have h2 : n2 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_add_right M _)
  obtain ⟨q, hq⟩ := hdvd
  let z := r + (2 : Int) ^ k * q
  have htn3 : t n3 = u3_0 + 2 * z := by
    have hpow : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by rw [Int.pow_succ']
    rw [hpow] at hq
    grind only
  have hodd' : (t n0 + t n1 + t n2 + t n3) % 2 = 1 := by rw [htn3]; omega
  have hW_dvd : (2 : Int) ^ (4 + k) ∣ W (besselCoeff N) x [t n3, t n2, t n1, t n0] N := by
    rw [htn3]
    have hiff := (hr z).mpr ⟨q, by simp only [z]; grind only⟩
    simpa using hiff
  refine ⟨n3, Nat.lt_of_le_of_lt (Nat.le_max_right 13 _) hn3_gt, hodd', fun vV hV => ?_⟩
  apply dvd_pow2_cancel_odd (oddFact_odd N)
  rw [oddFact_mul_det3 N n0 n1 n2 n3 h0 h1 h2 hn3_N x]
  have h4_dvd : (2 : Int) ^ 2 ∣ 2 * x := by
    obtain ⟨u, _, rfl⟩ := (exactPow2_iff_odd_mul 1 x).mp hx
    exact ⟨u, by grind only⟩
  have hprod := Int.mul_dvd_mul (Int.mul_dvd_mul h4_dvd hV) hW_dvd
  have hexp : (2 : Int) ^ (vV + 6 + k) =
      (2 : Int) ^ 2 * (2 : Int) ^ vV * (2 : Int) ^ (4 + k) := by
    rw [show vV + 6 + k = (2 + vV) + (4 + k) by omega, Int.pow_add, Int.pow_add]
  rw [hexp]; exact hprod

end HigherOrderBessel

