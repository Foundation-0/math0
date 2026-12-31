import VojtaRadical
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Settlement of Erdős Problem 208 (Part I): Squarefree gaps `s(n + 1) - s(n) = O(s(n)^ε)`

Erdős Problem 208 Part I (Granville 1998, Erdős 1979) asks whether the consecutive gaps of the
sequence of squarefree positive integers `s := Nat.nth Squarefree` satisfy
`s (n + 1) - s n = O(s(n)^ε)` for every `ε > 0`.

We prove `Erdos208.erdos_208.parts.i` **unconditionally**, using the `ℙ¹` truncated Vojta radical
bound `PostAbcErdos.vojta_radical_linear_factors` together with a residue-class sieve and block
pigeonhole argument:
1. For `ε' = min ε (1 / 2)`, choose `m := ⌈2 / ε'⌉₊ + 2`, `Y := 4 * m`, and `Q := Y.factorial`.
2. In any gap `(N, N + L)` (`L ≤ N`) containing no squarefree integers, the arithmetic progression
   `x_j = x₀ + j * Q` (`x₀ ≡ 1 mod Q`) consists entirely of non-squarefree integers coprime to all
   primes `p ≤ Y`, so each `x_j` is divisible by `p²` for some prime `p > Y`.
3. Every prime `p ∈ (Y, M]` (`M = J / (4 m)`) divides at most `J / p² + 1` terms of the
   progression; summing via the elementary telescoping bound `∑_{d > Y} 1 / d² ≤ 1 / Y` shows at
   most `J / (2 m)` indices are hit by primes `p ≤ M`.
4. Partitioning `{0, ..., J - 1}` into `⌊J / m⌋` consecutive blocks of length `m` yields a clean
   block `n₀ + i * Q` (`i : Fin m`) in which every term is divisible by `p_i²` for some `p_i > M`.
   Then `(∏ p_i)² ∣ P := ∏ (n₀ + i * Q)`, so `M^m * radical P ≤ P ≤ (m Q + 1)^m * n₀^m`.
5. Comparing against `PostAbcErdos.vojta_radical_linear_factors` (`n₀^(m - 3/2) ≤ C * radical P`)
   gives `M^m ≤ C (m Q + 1)^m (2 N)^(3/2)`, whence `L ≪ N^(3 / (2 m)) ≤ N^ε'`.
6. Taking `L = min (s (n + 1) - s n) (s n)` forces `L = s (n + 1) - s n` for all large `n`,
   proving `(fun n => (s (n + 1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ) ^ ε)`.

We also prove two sharp boundary controls:
- `PostAbcErdos.exists_large_squarefree_gap`: via the Chinese Remainder Theorem on `K` distinct
  prime squares, squarefree gaps are unbounded (`∀ K, ∃ n, K ≤ s (n + 1) - s n`), so the `ε > 0`
  growth cannot be replaced by `O(1)`.
- `PostAbcErdos.squarefree_initial_values`: explicit verification of `s 0 = 1`, `s 1 = 2`,
  `s 2 = 3`, `s 3 = 5`, `s 4 = 6`, `s 5 = 7`, `s 6 = 10` (witnessing gap `s 6 - s 5 = 3`).
-/

open Filter Real UniqueFactorizationMonoid

namespace Erdos208

/-- The sequence of squarefree numbers, denoted by `s` as in Erdős problem 208. -/
noncomputable def erdos208.s : ℕ → ℕ := Nat.nth Squarefree

end Erdos208

namespace PostAbcErdos

open Erdos208 Erdos208.erdos208

/-! ### Basic properties of the squarefree sequence `s = Nat.nth Squarefree` -/

lemma infinite_squarefree : {n : ℕ | Squarefree n}.Infinite :=
  Set.Infinite.mono (s := {p : ℕ | p.Prime}) (fun _ hp => hp.squarefree)
    Nat.infinite_setOfPred_prime

lemma squarefree_s (n : ℕ) : Squarefree (s n) :=
  Nat.nth_mem_of_infinite infinite_squarefree n

lemma strictMono_s : StrictMono s :=
  Nat.nth_strictMono infinite_squarefree

lemma s_zero : s 0 = 1 := by
  have h1 : Squarefree (1 : ℕ) := squarefree_one
  have hle : s 0 ≤ 1 := by
    have hmem : 1 ∈ {n : ℕ | Squarefree n} := h1
    have hcount := Nat.nth_count h1
    have h0 : 0 ≤ Nat.count Squarefree 1 := Nat.zero_le _
    exact (strictMono_s.monotone h0).trans_eq hcount
  have hpos : 0 < s 0 := by
    by_contra h0
    have hz : s 0 = 0 := by omega
    have hsq0 : Squarefree (0 : ℕ) := hz ▸ squarefree_s 0
    exact not_squarefree_zero hsq0
  omega

lemma succ_le_s (n : ℕ) : n + 1 ≤ s n := by
  induction n with
  | zero => simp [s_zero]
  | succ k ih =>
    have hlt : s k < s (k + 1) := strictMono_s (Nat.lt_succ_self k)
    omega

lemma s_pos (n : ℕ) : 0 < s n := by
  have := succ_le_s n
  omega

lemma not_squarefree_between {n x : ℕ} (hlo : s n < x) (hhi : x < s (n + 1)) :
    ¬ Squarefree x := by
  intro hx
  have hcount : s (Nat.count Squarefree x) = x := Nat.nth_count hx
  have h1 : n < Nat.count Squarefree x := strictMono_s.lt_iff_lt.mp (hcount.symm ▸ hlo)
  have h2 : Nat.count Squarefree x < n + 1 := strictMono_s.lt_iff_lt.mp (hcount.symm ▸ hhi)
  omega

lemma exists_prime_sq_dvd_of_not_squarefree {x : ℕ} (_hx : 0 < x) (hns : ¬ Squarefree x) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ x := by
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  obtain ⟨p, hp, hdvd⟩ := hns
  exact ⟨p, hp, by simpa [sq] using hdvd⟩

/-! ### Elementary telescoping bound and arithmetic-progression prime-square sieve -/

private lemma sum_inv_sq_Ioc_le_sub (Y K : ℕ) (hY : 1 ≤ Y) :
    ∑ d ∈ Finset.Ioc Y K, (1 / (d : ℝ) ^ 2) ≤ 1 / (Y : ℝ) - 1 / ((max Y K : ℕ) : ℝ) := by
  induction K with
  | zero =>
    have hIoc : Finset.Ioc Y 0 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hIoc, Finset.sum_empty, max_eq_left (Nat.zero_le Y), sub_self]
  | succ K ih =>
    by_cases hle : K + 1 ≤ Y
    · have hIoc : Finset.Ioc Y (K + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hIoc, Finset.sum_empty, max_eq_left hle, sub_self]
    · have hYK : Y ≤ K := by omega
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hIoc : Finset.Ioc Y (K + 1) = insert (K + 1) (Finset.Ioc Y K) := by
        ext d
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      have hnotmem : K + 1 ∉ Finset.Ioc Y K := by simp
      rw [max_eq_right hYK] at ih
      rw [hIoc, Finset.sum_insert hnotmem, max_eq_right (by omega : Y ≤ K + 1)]
      have hstep : 1 / ((K + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hKpos.ne' hK1pos.ne', one_mul, mul_one]
        have hnum : ((K + 1 : ℕ) : ℝ) - (K : ℝ) = 1 := by push_cast; ring
        rw [hnum, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      linarith

private lemma sum_inv_sq_Ioc_le (Y K : ℕ) (hY : 1 ≤ Y) :
    ∑ d ∈ Finset.Ioc Y K, (1 / (d : ℝ) ^ 2) ≤ 1 / (Y : ℝ) := by
  have h1 := sum_inv_sq_Ioc_le_sub Y K hY
  have hpos : (0 : ℝ) ≤ 1 / ((max Y K : ℕ) : ℝ) := by positivity
  linarith

/-- In an arithmetic progression `x₀ + j * Q` (`0 ≤ j < J`) with `Nat.Coprime Q d` and `0 < d`,
at most `J / d + 1` indices are divisible by `d`. -/
private lemma card_filter_dvd_ap_le (x₀ Q J d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime Q d) :
    ((Finset.range J).filter (fun j => d ∣ x₀ + j * Q)).card ≤ J / d + 1 := by
  have hinj : Set.InjOn (fun j : ℕ => j / d)
      ↑((Finset.range J).filter (fun j => d ∣ x₀ + j * Q)) := by
    intro j₁ hj₁ j₂ hj₂ hq
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj₁ hj₂
    have hdiff_dvd (a b : ℕ) (hab : a ≤ b) (ha : d ∣ x₀ + a * Q) (hb : d ∣ x₀ + b * Q)
        (hdiv : a / d = b / d) : a = b := by
      have hsub : d ∣ (x₀ + b * Q) - (x₀ + a * Q) := Nat.dvd_sub hb ha
      have heq : (x₀ + b * Q) - (x₀ + a * Q) = (b - a) * Q := by
        rw [Nat.sub_mul]
        omega
      rw [heq] at hsub
      have hdba : d ∣ b - a := hcop.symm.dvd_of_dvd_mul_right hsub
      have hlt : b - a < d := by
        have h1 := Nat.div_add_mod a d
        have h2 := Nat.div_add_mod b d
        have hma := Nat.mod_lt a hd
        have hmb := Nat.mod_lt b hd
        rw [hdiv] at h1
        omega
      have hz : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdba hlt
      omega
    rcases le_total j₁ j₂ with hle | hle
    · exact hdiff_dvd j₁ j₂ hle hj₁.2 hj₂.2 hq
    · exact (hdiff_dvd j₂ j₁ hle hj₂.2 hj₁.2 hq.symm).symm
  have hmaps : Set.MapsTo (fun j : ℕ => j / d)
      ↑((Finset.range J).filter (fun j => d ∣ x₀ + j * Q))
      ↑(Finset.range (J / d + 1)) := by
    intro j hj
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_range, Set.mem_ofPred_eq] at hj ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hj.1.le)
  calc ((Finset.range J).filter (fun j => d ∣ x₀ + j * Q)).card
      ≤ (Finset.range (J / d + 1)).card :=
        Finset.card_le_card_of_injOn (fun j => j / d) hmaps hinj
    _ = J / d + 1 := Finset.card_range _

/-- Product-square radical reduction: if `q ^ 2 ∣ P` with `0 < P`, then `q * radical P ≤ P`. -/
private lemma mul_radical_le_of_sq_dvd {q P : ℕ} (hP : 0 < P) (hdvd : q ^ 2 ∣ P) :
    q * radical P ≤ P := by
  obtain ⟨R, hPR⟩ := hdvd
  have hqR_pos : 0 < q * R := by
    by_contra h0
    have : q * R = 0 := by omega
    have hP0 : P = 0 := by rw [hPR, sq, mul_assoc, this, mul_zero]
    omega
  have hP_eq : P = q * (q * R) := by rw [hPR, sq, mul_assoc]
  have hrad_eq : radical P = radical (q * R) := by
    rw [hP_eq]
    exact radical_mul_of_dvd (dvd_mul_right q R)
  have hrad_le : radical (q * R) ≤ q * R :=
    Nat.le_of_dvd hqR_pos radical_dvd_self
  calc q * radical P = q * radical (q * R) := by rw [hrad_eq]
    _ ≤ q * (q * R) := Nat.mul_le_mul_left q hrad_le
    _ = P := hP_eq.symm

/-- Sieve and block-pigeonhole step: inside a squarefree-free interval `(N, N + L)` with
`8 * m * Q ≤ L` (`Q = (4 m)!`), find `n₀` with `N < n₀` and `n₀ + (m - 1) * Q < N + L` such that
every `n₀ + i * Q` (`i : Fin m`) is divisible by `p_i²` for some prime `p_i > M := ((L - Q - 1) / Q) / (4 m)`. -/
private lemma exists_clean_block_primes {m N L : ℕ} (hm2 : 2 ≤ m)
    (hL_ge : 8 * m * (4 * m).factorial ≤ L)
    (hno_sqf : ∀ x : ℕ, N < x → x < N + L → ¬ Squarefree x) :
    let Y : ℕ := 4 * m
    let Q : ℕ := Y.factorial
    let J : ℕ := (L - Q - 1) / Q
    let M : ℕ := J / (4 * m)
    ∃ (n₀ : ℕ) (pf : Fin m → ℕ),
      N < n₀ ∧ n₀ < N + L ∧
      (∀ i : Fin m, (pf i).Prime ∧ M < pf i ∧ (pf i) ^ 2 ∣ n₀ + i.1 * Q) := by
  classical
  intro Y Q J M
  have hm_pos : 0 < m := by omega
  have hY_ge1 : 1 ≤ Y := by omega
  have hQ_pos : 0 < Q := Nat.factorial_pos Y
  let x₀ : ℕ := (N / Q + 1) * Q + 1
  have hx₀_gt : N < x₀ := by
    have hdiv := Nat.div_add_mod N Q
    have hmod := Nat.mod_lt N hQ_pos
    have : (N / Q + 1) * Q = Q * (N / Q) + Q := by ring
    omega
  have hx₀_le : x₀ ≤ N + Q + 1 := by
    have hdiv := Nat.div_add_mod N Q
    have : (N / Q + 1) * Q = Q * (N / Q) + Q := by ring
    omega
  have hJ_ge : 4 * m ≤ J := by
    have hL_ge' : 8 * m * Q ≤ L := hL_ge
    have hstep : 4 * m * Q ≤ L - Q - 1 := by
      have h8 : 8 * m * Q = 4 * m * Q + 4 * m * Q := by ring
      have h2Q : 2 * Q ≤ 4 * m * Q := Nat.mul_le_mul_right Q (by omega)
      have hQ1 : Q + 1 ≤ 4 * m * Q := by omega
      omega
    exact (Nat.le_div_iff_mul_le hQ_pos).mpr hstep
  have hx_lt_end (j : ℕ) (hj : j < J) : x₀ + j * Q < N + L := by
    have hJQ : J * Q ≤ L - Q - 1 := Nat.div_mul_le_self _ _
    have hj1 : (j + 1) * Q ≤ J * Q := Nat.mul_le_mul_right Q hj
    have h1 : j * Q + Q = (j + 1) * Q := by ring
    omega
  let B : Finset ℕ := (Finset.range J).filter fun j =>
    ∃ p : ℕ, p.Prime ∧ Y < p ∧ p ≤ M ∧ p ^ 2 ∣ x₀ + j * Q
  have hB_card_real : (B.card : ℝ) ≤ (J : ℝ) / (2 * (m : ℝ)) := by
    let P_set : Finset ℕ := (Finset.Ioc Y M).filter Nat.Prime
    have hB_sub : B ⊆ P_set.biUnion (fun p => (Finset.range J).filter (fun j => p ^ 2 ∣ x₀ + j * Q)) := by
      intro j hj
      simp only [B, Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hjJ, p, hp, hYp, hpM, hdvd⟩ := hj
      rw [Finset.mem_biUnion]
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hYp, hpM⟩, hp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjJ, hdvd⟩⟩
    have hcard_le : B.card ≤ ∑ p ∈ P_set, ((Finset.range J).filter (fun j => p ^ 2 ∣ x₀ + j * Q)).card :=
      (Finset.card_le_card hB_sub).trans Finset.card_biUnion_le
    have hterm_le (p : ℕ) (hp_mem : p ∈ P_set) :
        (((Finset.range J).filter (fun j => p ^ 2 ∣ x₀ + j * Q)).card : ℝ) ≤
          (J : ℝ) / (p : ℝ) ^ 2 + 1 := by
      simp only [P_set, Finset.mem_filter, Finset.mem_Ioc] at hp_mem
      obtain ⟨⟨hYp, _⟩, hp⟩ := hp_mem
      have hndvd : ¬ p ∣ Q := fun h => by
        have hle := (hp.dvd_factorial).mp h
        omega
      have hcop_p : Nat.Coprime p Q := (hp.coprime_iff_not_dvd).mpr hndvd
      have hcop_sq : Nat.Coprime Q (p ^ 2) := (hcop_p.symm).pow_right 2
      have hc := card_filter_dvd_ap_le x₀ Q J (p ^ 2) (pow_pos hp.pos 2) hcop_sq
      have hdiv_le : ((J / p ^ 2 : ℕ) : ℝ) ≤ (J : ℝ) / (p : ℝ) ^ 2 := by
        have h1 : (J / p ^ 2) * p ^ 2 ≤ J := Nat.div_mul_le_self J (p ^ 2)
        have h1' : ((J / p ^ 2 : ℕ) : ℝ) * ((p : ℝ) ^ 2) ≤ (J : ℝ) := by exact_mod_cast h1
        exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hp.pos) 2)).mpr h1'
      have hc' : (((Finset.range J).filter (fun j => p ^ 2 ∣ x₀ + j * Q)).card : ℝ) ≤
          ((J / p ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hc
      linarith
    have hsum1 : (B.card : ℝ) ≤ ∑ p ∈ P_set, ((J : ℝ) / (p : ℝ) ^ 2 + 1) := by
      calc (B.card : ℝ) ≤ ∑ p ∈ P_set, (((Finset.range J).filter (fun j => p ^ 2 ∣ x₀ + j * Q)).card : ℝ) := by
            exact_mod_cast hcard_le
        _ ≤ ∑ p ∈ P_set, ((J : ℝ) / (p : ℝ) ^ 2 + 1) := Finset.sum_le_sum hterm_le
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum1
    have hsum_inv : ∑ p ∈ P_set, (J : ℝ) / (p : ℝ) ^ 2 ≤ (J : ℝ) / (4 * (m : ℝ)) := by
      have hsub_sum : ∑ p ∈ P_set, (J : ℝ) / (p : ℝ) ^ 2 ≤
          ∑ d ∈ Finset.Ioc Y M, (J : ℝ) / (d : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have hfac : ∑ d ∈ Finset.Ioc Y M, (J : ℝ) / (d : ℝ) ^ 2 =
          (J : ℝ) * ∑ d ∈ Finset.Ioc Y M, (1 / (d : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      calc ∑ p ∈ P_set, (J : ℝ) / (p : ℝ) ^ 2
          ≤ (J : ℝ) * ∑ d ∈ Finset.Ioc Y M, (1 / (d : ℝ) ^ 2) := hfac ▸ hsub_sum
        _ ≤ (J : ℝ) * (1 / (Y : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le Y M hY_ge1) (Nat.cast_nonneg J)
        _ = (J : ℝ) / (4 * (m : ℝ)) := by simp [Y, div_eq_mul_inv]
    have hcard_P : (P_set.card : ℝ) ≤ (J : ℝ) / (4 * (m : ℝ)) := by
      have h1 : P_set.card ≤ M := by
        calc P_set.card ≤ (Finset.Ioc Y M).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = M - Y := Nat.card_Ioc Y M
          _ ≤ M := Nat.sub_le M Y
      have h2 : M * (4 * m) ≤ J := Nat.div_mul_le_self J (4 * m)
      have h2' : (M : ℝ) * (4 * (m : ℝ)) ≤ (J : ℝ) := by exact_mod_cast h2
      have h3 : (M : ℝ) ≤ (J : ℝ) / (4 * (m : ℝ)) := (le_div_iff₀ (by positivity)).mpr h2'
      exact (Nat.cast_le.mpr h1).trans h3
    have hhalf : (J : ℝ) / (4 * (m : ℝ)) + (J : ℝ) / (4 * (m : ℝ)) = (J : ℝ) / (2 * (m : ℝ)) := by
      ring
    linarith
  let K_blk : ℕ := J / m
  have hK_blk_pos : 1 ≤ K_blk := (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
  have hB_lt_K : B.card < K_blk := by
    have h2mB : 2 * m * B.card ≤ J := by
      have h1 : (B.card : ℝ) * (2 * (m : ℝ)) ≤ (J : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hB_card_real
      exact_mod_cast (by linarith : (2 * m * B.card : ℝ) ≤ (J : ℝ))
    have hJ_lt : J < m * (K_blk + 1) := by
      have hlt := Nat.lt_div_mul_add (a := J) hm_pos
      have heq : m * (K_blk + 1) = J / m * m + m := by simp only [K_blk]; ring
      omega
    have : 2 * B.card < K_blk + 1 := by nlinarith
    omega
  have hclean_blk : ∃ b : ℕ, b < K_blk ∧ ∀ i : Fin m, b * m + i.1 ∉ B := by
    by_contra hall
    push Not at hall
    have hsub : Finset.range K_blk ⊆ B.image (fun j => j / m) := by
      intro b hb
      rw [Finset.mem_range] at hb
      obtain ⟨i, hiB⟩ := hall b hb
      rw [Finset.mem_image]
      refine ⟨b * m + i.1, hiB, ?_⟩
      rw [mul_comm b m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt i.2, add_zero]
    have hle : K_blk ≤ B.card := by
      calc K_blk = (Finset.range K_blk).card := (Finset.card_range _).symm
        _ ≤ (B.image (fun j => j / m)).card := Finset.card_le_card hsub
        _ ≤ B.card := Finset.card_image_le
    omega
  obtain ⟨b, hb_lt, hb_clean⟩ := hclean_blk
  let n₀ : ℕ := x₀ + (b * m) * Q
  have hterm_eq (i : Fin m) : n₀ + i.1 * Q = x₀ + (b * m + i.1) * Q := by
    simp only [n₀]; ring
  have hterm_idx_lt (i : Fin m) : b * m + i.1 < J := by
    have h1 : b * m + m ≤ K_blk * m := by
      have : b + 1 ≤ K_blk := hb_lt
      nlinarith
    have h2 : K_blk * m ≤ J := Nat.div_mul_le_self J m
    omega
  have hterm_prime (i : Fin m) : ∃ p : ℕ, p.Prime ∧ M < p ∧ p ^ 2 ∣ n₀ + i.1 * Q := by
    have hgt : N < n₀ + i.1 * Q := by omega
    have hlt : n₀ + i.1 * Q < N + L := by
      rw [hterm_eq i]
      exact hx_lt_end (b * m + i.1) (hterm_idx_lt i)
    have hns : ¬ Squarefree (n₀ + i.1 * Q) := hno_sqf _ hgt hlt
    obtain ⟨p, hp, hdvd⟩ := exists_prime_sq_dvd_of_not_squarefree (by omega) hns
    have hgtY : Y < p := by
      by_contra hleY
      have hpQ : p ∣ Q := hp.dvd_factorial.mpr (not_lt.mp hleY)
      have hp_dvd_term : p ∣ n₀ + i.1 * Q := dvd_trans (dvd_pow_self p two_ne_zero) hdvd
      have hterm_mod : n₀ + i.1 * Q = (N / Q + 1 + b * m + i.1) * Q + 1 := by
        simp only [n₀, x₀]; ring
      rw [hterm_mod] at hp_dvd_term
      have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpQ _)).mp hp_dvd_term
      exact hp.not_dvd_one hp1
    have hgtM : M < p := by
      by_contra hleM
      have hmemB : b * m + i.1 ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_range]
        refine ⟨hterm_idx_lt i, p, hp, hgtY, not_lt.mp hleM, ?_⟩
        rwa [← hterm_eq i]
      exact hb_clean i hmemB
    exact ⟨p, hp, hgtM, hdvd⟩
  choose pf hpf using hterm_prime
  have hn₀_lt : n₀ < N + L := by
    have h0 := hx_lt_end (b * m + (⟨0, hm_pos⟩ : Fin m).1) (hterm_idx_lt ⟨0, hm_pos⟩)
    simpa [n₀] using h0
  exact ⟨n₀, pf, by omega, hn₀_lt, hpf⟩

/-- Core gap bound: for every `ε > 0`, there is `C_gap > 0` such that any squarefree-free open
interval `(N, N + L)` with `1 ≤ N` and `L ≤ N` satisfies `L ≤ C_gap * N ^ ε`. -/
theorem squarefree_free_interval_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C_gap : ℝ, 0 < C_gap ∧ ∀ N L : ℕ, 1 ≤ N → L ≤ N →
      (∀ x : ℕ, N < x → x < N + L → ¬ Squarefree x) →
      (L : ℝ) ≤ C_gap * (N : ℝ) ^ ε := by
  let m : ℕ := Nat.ceil (2 / ε) + 2
  have hm2 : 2 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hexp_le : (3 : ℝ) / (2 * (m : ℝ)) ≤ ε := by
    have hceil : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
    have hm_gt : 2 / ε < (m : ℝ) := by
      have : (Nat.ceil (2 / ε) : ℝ) + 2 = (m : ℝ) := by simp [m]
      linarith
    have h2 : (2 : ℝ) < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm_gt
    rw [div_le_iff₀ (by positivity)]
    linarith
  let Y : ℕ := 4 * m
  let Q : ℕ := Y.factorial
  have hQ_pos : 0 < Q := Nat.factorial_pos Y
  let a : Fin m → ℤ := fun i => (i : ℤ) * (Q : ℤ)
  have ha_inj : Function.Injective a := by
    intro i j hij
    have hQ_ne : (Q : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hQ_pos.ne'
    have h1 : (i : ℤ) = (j : ℤ) := mul_right_cancel₀ hQ_ne hij
    exact Fin.ext (Int.ofNat.inj h1)
  obtain ⟨CV, hCV_pos, hVojta⟩ :=
    vojta_radical_linear_factors hm2 a ha_inj (ε := (1 / 2 : ℝ)) (by norm_num)
  let K₀ : ℝ := CV * ((m * Q + 1 : ℕ) : ℝ) ^ m * (2 : ℝ) ^ (3 / 2 : ℝ)
  have hK₀_pos : 0 < K₀ := by positivity
  let C_gap : ℝ := max (8 * (m : ℝ) * (Q : ℝ))
    (4 * (m : ℝ) * (Q : ℝ) * (K₀ ^ ((m : ℝ)⁻¹)) + 8 * (m : ℝ) * (Q : ℝ))
  have hC_gap_pos : 0 < C_gap := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_gap, hC_gap_pos, fun N L hN1 hLN hno_sqf => ?_⟩
  have hN_ge1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN_ge1_real hε.le
  by_cases hL_small : L < 8 * m * Q
  · have h1 : (L : ℝ) ≤ 8 * (m : ℝ) * (Q : ℝ) := by exact_mod_cast hL_small.le
    calc (L : ℝ) ≤ 8 * (m : ℝ) * (Q : ℝ) := h1
      _ ≤ C_gap := le_max_left _ _
      _ = C_gap * 1 := (mul_one _).symm
      _ ≤ C_gap * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left hN_pow_ge1 hC_gap_pos.le
  have hL_ge : 8 * m * Q ≤ L := not_lt.mp hL_small
  let J : ℕ := (L - Q - 1) / Q
  let M : ℕ := J / (4 * m)
  obtain ⟨n₀, pf, hn₀_gt, hn₀_lt, hpf⟩ := exists_clean_block_primes hm2 hL_ge hno_sqf
  have hn₀_ge1 : 1 ≤ n₀ := by omega
  have hpf_gt (i : Fin m) : M < pf i := (hpf i).2.1
  have hpf_dvd (i : Fin m) : (pf i) ^ 2 ∣ n₀ + i.1 * Q := (hpf i).2.2
  -- Radical upper bound from `(∏ pf i)² ∣ ∏ (n₀ + i * Q)`.
  let P_prod : ℕ := ∏ i : Fin m, (n₀ + i.1 * Q)
  let q_prod : ℕ := ∏ i : Fin m, pf i
  have hP_pos : 0 < P_prod := Finset.prod_pos fun i _ => by omega
  have hq_sq_dvd : q_prod ^ 2 ∣ P_prod := by
    have hsq : q_prod ^ 2 = ∏ i : Fin m, (pf i) ^ 2 := (Finset.prod_pow _ _ _).symm
    rw [hsq]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hpf_dvd i
  have hM_le_q : M ^ m ≤ q_prod := by
    have h1 : M ^ m = ∏ _i : Fin m, M := by simp
    rw [h1]
    exact Finset.prod_le_prod fun i _ => (hpf_gt i).le
  have hP_le : P_prod ≤ (m * Q + 1) ^ m * n₀ ^ m := by
    have h1 : (m * Q + 1) ^ m * n₀ ^ m = ∏ _i : Fin m, ((m * Q + 1) * n₀) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    rw [h1]
    refine Finset.prod_le_prod fun i _ => ?_
    have hi : i.1 ≤ m := i.2.le
    have hmul : i.1 * Q ≤ m * Q * n₀ := by
      have h2 : i.1 * Q ≤ m * Q := Nat.mul_le_mul_right Q hi
      have h3 : m * Q ≤ m * Q * n₀ := Nat.le_mul_of_pos_right _ hn₀_ge1
      omega
    have hexpand : (m * Q + 1) * n₀ = m * Q * n₀ + n₀ := by ring
    omega
  have hrad_upper : (M : ℝ) ^ m * ((radical P_prod : ℕ) : ℝ) ≤
      ((m * Q + 1 : ℕ) : ℝ) ^ m * (n₀ : ℝ) ^ m := by
    have hnat : M ^ m * radical P_prod ≤ (m * Q + 1) ^ m * n₀ ^ m := by
      calc M ^ m * radical P_prod
          ≤ q_prod * radical P_prod := Nat.mul_le_mul_right _ hM_le_q
        _ ≤ P_prod := mul_radical_le_of_sq_dvd hP_pos hq_sq_dvd
        _ ≤ (m * Q + 1) ^ m * n₀ ^ m := hP_le
    exact_mod_cast hnat
  -- Vojta radical lower bound at `n₀`.
  have hfn₀ (i : Fin m) : (n₀ : ℤ) + a i ≠ 0 := by
    have hpos : (0 : ℤ) < (n₀ : ℤ) + (i : ℤ) * (Q : ℤ) := by positivity
    exact hpos.ne'
  have hV := hVojta n₀ hn₀_ge1 hfn₀
  have hnatAbs_eq : (∏ i : Fin m, ((n₀ : ℤ) + a i).natAbs) = P_prod := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (n₀ : ℤ) + a i = ((n₀ + i.1 * Q : ℕ) : ℤ) := by simp [a]
    rw [h1, Int.natAbs_natCast]
  rw [hnatAbs_eq] at hV
  -- Combine lower and upper bounds to bound `M ^ m ≤ K₀ * N ^ (3 / 2)`.
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_ge1
  have hM_pow_le : (M : ℝ) ^ m ≤ K₀ * (N : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : (M : ℝ) ^ m * (n₀ : ℝ) ^ ((m : ℝ) - 1 - 1 / 2) ≤
        CV * (((m * Q + 1 : ℕ) : ℝ) ^ m * (n₀ : ℝ) ^ m) := by
      calc (M : ℝ) ^ m * (n₀ : ℝ) ^ ((m : ℝ) - 1 - 1 / 2)
          ≤ (M : ℝ) ^ m * (CV * ((radical P_prod : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hV (by positivity)
        _ = CV * ((M : ℝ) ^ m * ((radical P_prod : ℕ) : ℝ)) := by ring
        _ ≤ CV * (((m * Q + 1 : ℕ) : ℝ) ^ m * (n₀ : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left hrad_upper hCV_pos.le
    have hpow_split : (n₀ : ℝ) ^ m =
        (n₀ : ℝ) ^ (3 / 2 : ℝ) * (n₀ : ℝ) ^ ((m : ℝ) - 1 - 1 / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn₀_pos]
      congr 1
      ring
    rw [hpow_split] at h1
    have hcancel : (M : ℝ) ^ m ≤
        CV * ((m * Q + 1 : ℕ) : ℝ) ^ m * (n₀ : ℝ) ^ (3 / 2 : ℝ) := by
      have hpos_rpow : 0 < (n₀ : ℝ) ^ ((m : ℝ) - 1 - 1 / 2) := Real.rpow_pos_of_pos hn₀_pos _
      have h1' : (M : ℝ) ^ m * (n₀ : ℝ) ^ ((m : ℝ) - 1 - 1 / 2) ≤
          (CV * ((m * Q + 1 : ℕ) : ℝ) ^ m * (n₀ : ℝ) ^ (3 / 2 : ℝ)) *
            (n₀ : ℝ) ^ ((m : ℝ) - 1 - 1 / 2) := by linarith
      exact le_of_mul_le_mul_right h1' hpos_rpow
    have hn₀_lt_2N : (n₀ : ℝ) ≤ 2 * (N : ℝ) := by
      have : n₀ ≤ 2 * N := by omega
      exact_mod_cast this
    have hn₀_rpow : (n₀ : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) := by
      calc (n₀ : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * (N : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hn₀_pos.le hn₀_lt_2N (by norm_num)
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)
    calc (M : ℝ) ^ m ≤ CV * ((m * Q + 1 : ℕ) : ℝ) ^ m * (n₀ : ℝ) ^ (3 / 2 : ℝ) := hcancel
      _ ≤ CV * ((m * Q + 1 : ℕ) : ℝ) ^ m * ((2 : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hn₀_rpow (by positivity)
      _ = K₀ * (N : ℝ) ^ (3 / 2 : ℝ) := by simp only [K₀]; ring
  -- Take `m`-th roots to bound `M`, then translate back to `L`.
  have hM_le : (M : ℝ) ≤ K₀ ^ ((m : ℝ)⁻¹) * (N : ℝ) ^ ε := by
    have hM_rpow : (M : ℝ) = ((M : ℝ) ^ m) ^ ((m : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M),
        mul_inv_cancel₀ hm_real_pos.ne', Real.rpow_one]
    rw [hM_rpow]
    calc ((M : ℝ) ^ m) ^ ((m : ℝ)⁻¹)
        ≤ (K₀ * (N : ℝ) ^ (3 / 2 : ℝ)) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hM_pow_le (by positivity)
      _ = K₀ ^ ((m : ℝ)⁻¹) * ((N : ℝ) ^ (3 / 2 : ℝ)) ^ ((m : ℝ)⁻¹) :=
          Real.mul_rpow hK₀_pos.le (by positivity)
      _ = K₀ ^ ((m : ℝ)⁻¹) * (N : ℝ) ^ ((3 : ℝ) / (2 * (m : ℝ))) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg N)]
          congr 2
          field_simp [hm_real_pos.ne']
      _ ≤ K₀ ^ ((m : ℝ)⁻¹) * (N : ℝ) ^ ε := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hN_ge1_real hexp_le
  have hL_le_M : (L : ℝ) ≤ 4 * (m : ℝ) * (Q : ℝ) * (M : ℝ) + 8 * (m : ℝ) * (Q : ℝ) := by
    have hJ_lt : J < 4 * m * (M + 1) := by
      have hlt := Nat.lt_div_mul_add (a := J) (by omega : 0 < 4 * m)
      have heq : 4 * m * (M + 1) = J / (4 * m) * (4 * m) + 4 * m := by simp only [M]; ring
      omega
    have hL_lt : L - Q - 1 < Q * (J + 1) := by
      have hlt := Nat.lt_div_mul_add (a := L - Q - 1) hQ_pos
      have heq : Q * (J + 1) = (L - Q - 1) / Q * Q + Q := by simp only [J]; ring
      omega
    have hnat_le : L ≤ 4 * m * Q * M + 8 * m * Q := by
      have h1 : Q * (J + 1) ≤ Q * (4 * m * (M + 1)) := Nat.mul_le_mul_left Q hJ_lt
      have h2 : L ≤ Q * (J + 1) + Q + 1 := by omega
      have h3 : Q + 1 ≤ 4 * m * Q := by
        have : 2 * Q ≤ 4 * m * Q := Nat.mul_le_mul_right Q (by omega)
        omega
      have h4 : Q * (4 * m * (M + 1)) = 4 * m * Q * M + 4 * m * Q := by ring
      have h5 : 4 * m * Q * M + 4 * m * Q + 4 * m * Q = 4 * m * Q * M + 8 * m * Q := by ring
      omega
    exact_mod_cast hnat_le
  calc (L : ℝ) ≤ 4 * (m : ℝ) * (Q : ℝ) * (M : ℝ) + 8 * (m : ℝ) * (Q : ℝ) := hL_le_M
    _ ≤ 4 * (m : ℝ) * (Q : ℝ) * (K₀ ^ ((m : ℝ)⁻¹) * (N : ℝ) ^ ε) +
          8 * (m : ℝ) * (Q : ℝ) * (N : ℝ) ^ ε := by
        have h1 : 4 * (m : ℝ) * (Q : ℝ) * (M : ℝ) ≤
            4 * (m : ℝ) * (Q : ℝ) * (K₀ ^ ((m : ℝ)⁻¹) * (N : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left hM_le (by positivity)
        have h2 : 8 * (m : ℝ) * (Q : ℝ) ≤ 8 * (m : ℝ) * (Q : ℝ) * (N : ℝ) ^ ε := by
          simpa using mul_le_mul_of_nonneg_left hN_pow_ge1 (by positivity : (0 : ℝ) ≤ 8 * (m : ℝ) * (Q : ℝ))
        linarith
    _ = (4 * (m : ℝ) * (Q : ℝ) * K₀ ^ ((m : ℝ)⁻¹) + 8 * (m : ℝ) * (Q : ℝ)) * (N : ℝ) ^ ε := by ring
    _ ≤ C_gap * (N : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Sharp negative and concrete controls -/

/-- **Control 1 (Unbounded squarefree gaps via CRT):** For every `K : ℕ`, there exists `n : ℕ`
such that `K ≤ s (n + 1) - s n`. Thus the exponent `ε > 0` in Erdős 208 Part I cannot be lowered
to `ε = 0` (`O(1)`). -/
theorem exists_large_squarefree_gap (K : ℕ) :
    ∃ n : ℕ, K ≤ s (n + 1) - s n := by
  let q : ℕ → ℕ := Nat.nth Nat.Prime
  have hq_prime (i : ℕ) : (q i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hq_strict : StrictMono q := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcrt : ∀ k : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ i : ℕ, i < k → (q i) ^ 2 ∣ N + i + 1 := by
    intro k
    induction k with
    | zero => exact ⟨1, le_rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨N₀, _, hN₀⟩ := ih
      let M : ℕ := ∏ i ∈ Finset.range k, (q i) ^ 2
      have hM_pos : 0 < M := Finset.prod_pos fun i _ => pow_pos (hq_prime i).pos 2
      let pk : ℕ := q k
      have hpk_pos : 0 < pk ^ 2 := pow_pos (hq_prime k).pos 2
      have hcop : Nat.Coprime M (pk ^ 2) := by
        refine Nat.Coprime.prod_left fun i hi => ?_
        have hlt : i < k := Finset.mem_range.mp hi
        have hne : q i ≠ q k := (hq_strict hlt).ne
        have hcp : Nat.Coprime (q i) pk :=
          ((hq_prime i).coprime_iff_not_dvd).mpr fun hdvd =>
            hne ((Nat.prime_dvd_prime_iff_eq (hq_prime i) (hq_prime k)).mp hdvd)
        exact (hcp.pow_left 2).pow_right 2
      let r : ℕ := (pk ^ 2 - (k + 1) % pk ^ 2) % pk ^ 2
      let x := (Nat.chineseRemainder hcop N₀ r).val
      have hx_modM : x ≡ N₀ [MOD M] := (Nat.chineseRemainder hcop N₀ r).2.1
      have hx_modP : x ≡ r [MOD pk ^ 2] := (Nat.chineseRemainder hcop N₀ r).2.2
      let N : ℕ := x + M * pk ^ 2
      have hN1 : 1 ≤ N := by
        have : 1 ≤ M * pk ^ 2 := Nat.mul_pos hM_pos hpk_pos
        omega
      refine ⟨N, hN1, fun i hi => ?_⟩
      by_cases hik : i < k
      · have hq_dvd_M : (q i) ^ 2 ∣ M :=
          Finset.dvd_prod_of_mem (fun j => (q j) ^ 2) (Finset.mem_range.mpr hik)
        have hNM : N ≡ N₀ [MOD (q i) ^ 2] := by
          have h1 : N ≡ x [MOD M] := by
            show N % M = x % M
            simp [N, Nat.add_mul_mod_self_left]
          exact (h1.trans hx_modM).of_dvd hq_dvd_M
        have hadd : N + i + 1 ≡ N₀ + i + 1 [MOD (q i) ^ 2] := by
          simpa [Nat.add_assoc] using hNM.add_right (i + 1)
        exact (Nat.ModEq.dvd_iff hadd.symm dvd_rfl).mp (hN₀ i hik)
      · have heq : i = k := by omega
        rw [heq]
        have hNP : N ≡ r [MOD pk ^ 2] := by
          have h1 : N ≡ x [MOD pk ^ 2] := by
            show N % pk ^ 2 = x % pk ^ 2
            simp [N, Nat.add_mul_mod_self_right]
          exact h1.trans hx_modP
        have hr_sum : (r + (k + 1)) % pk ^ 2 = 0 := by
          have hlt_mod : (k + 1) % pk ^ 2 < pk ^ 2 := Nat.mod_lt _ hpk_pos
          have h1 : (r + (k + 1)) % pk ^ 2 =
              ((pk ^ 2 - (k + 1) % pk ^ 2) + (k + 1) % pk ^ 2) % pk ^ 2 := by
            simp only [r, Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl]
          rw [h1, Nat.sub_add_cancel hlt_mod.le, Nat.mod_self]
        have hadd : (N + k + 1) % pk ^ 2 = (r + (k + 1)) % pk ^ 2 := by
          have := hNP.add_right (k + 1)
          simpa [Nat.ModEq, Nat.add_assoc] using this
        exact Nat.dvd_of_mod_eq_zero (hadd.trans hr_sum)
  obtain ⟨N, hN1, hN_dvd⟩ := hcrt K
  let A : Finset ℕ := (Finset.range (N + 1)).filter (fun j => s j ≤ N)
  have h0A : 0 ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [s_zero]; exact hN1⟩
  let n : ℕ := A.max' ⟨0, h0A⟩
  have hn_mem : n ∈ A := A.max'_mem ⟨0, h0A⟩
  have hsn_le : s n ≤ N := (Finset.mem_filter.mp hn_mem).2
  have hsn1_gt : N < s (n + 1) := by
    by_contra hle
    have hle' : s (n + 1) ≤ N := not_lt.mp hle
    have hsucc_lt : n + 1 < N + 1 := by
      have := succ_le_s (n + 1)
      omega
    have hmem1 : n + 1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsucc_lt, hle'⟩
    have hmax := A.le_max' (n + 1) hmem1
    omega
  have hsn1_gt_K : N + K < s (n + 1) := by
    by_contra hle
    have hle' : s (n + 1) ≤ N + K := not_lt.mp hle
    let i : ℕ := s (n + 1) - N - 1
    have hi_lt : i < K := by omega
    have hEq : N + i + 1 = s (n + 1) := by omega
    have hdvd : (q i) ^ 2 ∣ s (n + 1) := hEq ▸ hN_dvd i hi_lt
    have hsqf := squarefree_s (n + 1)
    rw [Nat.squarefree_iff_prime_squarefree] at hsqf
    exact hsqf (q i) (hq_prime i) (by simpa [sq] using hdvd)
  refine ⟨n, ?_⟩
  omega

/-- **Control 2 (Concrete initial values):** Explicit check of the first seven squarefree numbers
`1, 2, 3, 5, 6, 7, 10`, witnessing the first gap of size `3` (`s 6 - s 5 = 3`). -/
theorem squarefree_initial_values :
    s 0 = 1 ∧ s 1 = 2 ∧ s 2 = 3 ∧ s 3 = 5 ∧ s 4 = 6 ∧ s 5 = 7 ∧ s 6 = 10 := by
  have hsq1 : Squarefree (1 : ℕ) := squarefree_one
  have hsq2 : Squarefree (2 : ℕ) := (by norm_num : Nat.Prime 2).squarefree
  have hsq3 : Squarefree (3 : ℕ) := (by norm_num : Nat.Prime 3).squarefree
  have hns4 : ¬ Squarefree (4 : ℕ) := fun h => by
    have := (Nat.squarefree_iff_prime_squarefree.mp h) 2 (by norm_num)
    exact this (by norm_num)
  have hsq5 : Squarefree (5 : ℕ) := (by norm_num : Nat.Prime 5).squarefree
  have hsq6 : Squarefree (6 : ℕ) := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.squarefree_mul (by norm_num : Nat.Coprime 2 3)]
    exact ⟨hsq2, hsq3⟩
  have hsq7 : Squarefree (7 : ℕ) := (by norm_num : Nat.Prime 7).squarefree
  have hns8 : ¬ Squarefree (8 : ℕ) := fun h => by
    have := (Nat.squarefree_iff_prime_squarefree.mp h) 2 (by norm_num)
    exact this (by norm_num)
  have hns9 : ¬ Squarefree (9 : ℕ) := fun h => by
    have := (Nat.squarefree_iff_prime_squarefree.mp h) 3 (by norm_num)
    exact this (by norm_num)
  have hsq10 : Squarefree (10 : ℕ) := by
    rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.squarefree_mul (by norm_num : Nat.Coprime 2 5)]
    exact ⟨hsq2, hsq5⟩
  have hstep (k a : ℕ) (hk : s k < a) (ha : Squarefree a)
      (hmid : ∀ x, s k < x → x < a → ¬ Squarefree x) : s (k + 1) = a := by
    have hgt : s k < s (k + 1) := strictMono_s (Nat.lt_succ_self k)
    have hle : s (k + 1) ≤ a := by
      have hcnt : s (Nat.count Squarefree a) = a := Nat.nth_count ha
      have hlt : k < Nat.count Squarefree a := strictMono_s.lt_iff_lt.mp (hcnt.symm ▸ hk)
      exact (strictMono_s.monotone hlt).trans_eq hcnt
    by_contra hne
    exact hmid (s (k + 1)) hgt (lt_of_le_of_ne hle hne) (squarefree_s (k + 1))
  have hs0 : s 0 = 1 := s_zero
  have hs1 : s 1 = 2 := hstep 0 2 (by omega) hsq2 (fun x h1 h2 => by omega)
  have hs2 : s 2 = 3 := hstep 1 3 (by omega) hsq3 (fun x h1 h2 => by omega)
  have hs3 : s 3 = 5 := hstep 2 5 (by omega) hsq5 (fun x h1 h2 => by
    have : x = 4 := by omega
    subst this; exact hns4)
  have hs4 : s 4 = 6 := hstep 3 6 (by omega) hsq6 (fun x h1 h2 => by omega)
  have hs5 : s 5 = 7 := hstep 4 7 (by omega) hsq7 (fun x h1 h2 => by omega)
  have hs6 : s 6 = 10 := hstep 5 10 (by omega) hsq10 (fun x h1 h2 => by
    have : x = 8 ∨ x = 9 := by omega
    rcases this with rfl | rfl
    · exact hns8
    · exact hns9)
  exact ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6⟩

end PostAbcErdos

/-! ### Exact verbatim settlement of Erdős Problem 208 (Part I) -/

namespace Erdos208

open erdos208

/-- **Settlement of Erdős Problem 208, Part I (squarefree gaps).**
For every `ε > 0`, the consecutive squarefree gaps satisfy
`s (n + 1) - s n = O(s(n)^ε)` as `n → ∞`. -/
theorem erdos_208.parts.i :
    ∀ ε > (0 : ℝ), (fun n => (s (n + 1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ)^ε) := by
  intro ε hε
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  obtain ⟨C_gap, hC_pos, hgap⟩ := PostAbcErdos.squarefree_free_interval_le hε'_pos
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_gap, Filter.eventually_atTop.mpr ⟨Nat.ceil (C_gap ^ 2) + 1, fun n hn => ?_⟩⟩
  have hsn_ge1 : 1 ≤ s n := PostAbcErdos.s_pos n
  have hsn_real_pos : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr hsn_ge1
  have hsn_ge1_real : (1 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_ge1
  have hsn_big : C_gap * (s n : ℝ) ^ ε' < (s n : ℝ) := by
    have hsn_gt : C_gap ^ 2 < (s n : ℝ) := by
      have h1 : Nat.ceil (C_gap ^ 2) + 1 ≤ n := hn
      have h2 : n + 1 ≤ s n := PostAbcErdos.succ_le_s n
      have h3 : C_gap ^ 2 ≤ (Nat.ceil (C_gap ^ 2) : ℝ) := Nat.le_ceil _
      have h4 : (Nat.ceil (C_gap ^ 2) : ℝ) + 1 < (s n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (C_gap ^ 2) + 1 < s n)
      linarith
    have hsqrt : C_gap < (s n : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq_eq : ((s n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (s n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsn_real_pos.le]
        norm_num
      nlinarith [hC_pos, Real.rpow_pos_of_pos hsn_real_pos (1 / 2 : ℝ), hsq_eq, hsn_gt]
    have hrpow_le : (s n : ℝ) ^ ε' ≤ (s n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hsn_ge1_real hε'_le_half
    have hmul : (s n : ℝ) ^ (1 / 2 : ℝ) * (s n : ℝ) ^ (1 / 2 : ℝ) = (s n : ℝ) := by
      rw [← Real.rpow_add hsn_real_pos]
      norm_num
    calc C_gap * (s n : ℝ) ^ ε' ≤ C_gap * (s n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_le hC_pos.le
      _ < (s n : ℝ) ^ (1 / 2 : ℝ) * (s n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_lt_mul_of_pos_right hsqrt (Real.rpow_pos_of_pos hsn_real_pos _)
      _ = (s n : ℝ) := hmul
  let L : ℕ := min (s (n + 1) - s n) (s n)
  have hL_le_sn : L ≤ s n := min_le_right _ _
  have hL_bound : (L : ℝ) ≤ C_gap * (s n : ℝ) ^ ε' := by
    refine hgap (s n) L hsn_ge1 hL_le_sn fun x hlo hhi => ?_
    have hL_le_diff : L ≤ s (n + 1) - s n := min_le_left _ _
    have hsn_lt : s n < s (n + 1) := PostAbcErdos.strictMono_s (Nat.lt_succ_self n)
    exact PostAbcErdos.not_squarefree_between hlo (by omega)
  have hL_lt_sn : L < s n := by
    have : (L : ℝ) < (s n : ℝ) := lt_of_le_of_lt hL_bound hsn_big
    exact_mod_cast this
  have hL_eq : L = s (n + 1) - s n := by
    rcases le_total (s (n + 1) - s n) (s n) with hle | hle
    · exact min_eq_left hle
    · exfalso
      have : L = s n := min_eq_right hle
      omega
  have hsn_le_succ : s n ≤ s (n + 1) := (PostAbcErdos.strictMono_s (Nat.lt_succ_self n)).le
  have hdiff_nonneg : (0 : ℝ) ≤ (s (n + 1) : ℝ) - (s n : ℝ) := by
    have : (s n : ℝ) ≤ (s (n + 1) : ℝ) := Nat.cast_le.mpr hsn_le_succ
    linarith
  have hdiff_cast : ((s (n + 1) - s n : ℕ) : ℝ) = (s (n + 1) : ℝ) - (s n : ℝ) :=
    Nat.cast_sub hsn_le_succ
  rw [Real.norm_of_nonneg hdiff_nonneg, Real.norm_of_nonneg (Real.rpow_nonneg hsn_real_pos.le _),
    ← hdiff_cast, ← hL_eq]
  exact hL_bound.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hsn_ge1_real hε'_le) hC_pos.le)

end Erdos208
