import Consequences.Wave4ABC

/-! A radical estimate via iterated differences of the logarithm. -/
open Filter UniqueFactorizationMonoid Finset
namespace Wave4

noncomputable section

private def d : ℕ → ℝ → ℝ
  | 0, x => - Real.log x
  | k+1, x => d k x - d k (x+1)

private def den (k : ℕ) (x : ℝ) := ∏ i ∈ range k, (x + i)

private lemma den_pos (k : ℕ) {x : ℝ} (h : 0 < x) : 0 < den k x :=
  prod_pos fun _ _ => by positivity

private lemma diff (k : ℕ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (d k) (-(k.factorial : ℝ) / den (k+1) x) x := by
  induction k generalizing x with
  | zero =>
    simpa [d, den, one_div, neg_div, Pi.neg_def] using (Real.hasDerivAt_log h.ne').neg
  | succ k ih =>
    have h1 := ih h
    have h2 := (ih (show 0 < x+1 by positivity)).comp x ((hasDerivAt_id' x).add_const 1)
    rw [mul_one] at h2
    refine (h1.sub h2).congr_deriv ?_
    have eq : den (k+1) x = den k (x+1) * x := by
      unfold den
      rw [prod_range_succ']
      simp [add_comm,add_left_comm]
    have eq' : den (k+1) (x+1) = den k (x+1) * (x+1+k) := by
      unfold den; rw [prod_range_succ]
    have eq'' : den (k+1+1) x = den (k+1) x * (x+1+k) := by
      unfold den; rw [prod_range_succ]; push_cast; ring
    rw [eq'', eq', eq, Nat.factorial_succ]
    push_cast
    have := den_pos k (show 0 < x+1 by positivity)
    field_simp
    ring

private lemma small (k : ℕ) {x : ℝ} (h : 0 < x) :
    0 < d (k+1) x ∧ d (k+1) x * x^(k+1) ≤ k.factorial := by
  obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope (d k)
    (fun y => -(k.factorial : ℝ) / den (k+1) y) (show x < x+1 by linarith)
    (fun z hz => (diff k (h.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => diff k (h.trans hz.1))
  have p := den_pos (k+1) (h.trans hy.1)
  have s : d (k+1) x = (k.factorial : ℝ) / den (k+1) y := by
    simp only [add_sub_cancel_left, div_one, neg_div] at e
    rw [d]; linarith
  rw [s]
  refine ⟨by positivity, ?_⟩
  have l : x^(k+1) ≤ den (k+1) y := by
    unfold den
    rw [← card_range (k+1), ← prod_const]
    simp only [card_range]
    exact Finset.prod_le_prod₀ (fun _ _ => h.le) fun i _ => hy.1.le.trans (by simp)
  exact (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (k.factorial : ℝ) / den (k+1) y)).trans_eq
    (div_mul_cancel₀ _ p.ne')

end

def block (n k : ℕ) := ∏ i ∈ Icc n (n+k), i

lemma block_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < block n k :=
  prod_pos fun _i hi => hn.trans_le (mem_Icc.mp hi).1

private lemma witness (k n : ℕ) (hn : 0 < n) :
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ a*c ∣ block n k ^ (2^k) ∧
      Real.log c - Real.log a = d k n := by
  induction k generalizing n with
  | zero => exact ⟨n,1,hn,one_pos,by simp [block],by simp [d]⟩
  | succ k ih =>
    obtain ⟨a,c,pa,pc,dv,e⟩ := ih n hn
    obtain ⟨b,f,pb,pf,dw,g⟩ := ih (n+1) (by omega)
    refine ⟨a*f,c*b,by positivity,by positivity,?_,?_⟩
    · have u : block n k ∣ block n (k+1) :=
        prod_dvd_prod_of_subset _ _ _ (Icc_subset_Icc le_rfl (by omega))
      have v : block (n+1) k ∣ block n (k+1) :=
        prod_dvd_prod_of_subset _ _ _ (Icc_subset_Icc (by omega) (by omega))
      rw [show a*f*(c*b) = (a*c)*(b*f) by ring, pow_succ, pow_mul, sq]
      exact mul_dvd_mul (dv.trans (pow_dvd_pow_of_dvd u _)) (dw.trans (pow_dvd_pow_of_dvd v _))
    · push_cast at g ⊢
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), d]
      linarith

lemma block_le {n k : ℕ} (hn : k ≤ n) : block n k ≤ (2*n)^(k+1) := by
  calc
    _ ≤ ∏ _i ∈ Icc n (n+k), 2*n := Finset.prod_le_prod fun i hi => by
      have := (mem_Icc.mp hi).2
      omega
    _ = _ := by rw [prod_const,Nat.card_Icc]; congr 1; omega

/-- The ratio of a product and its radical costs at most one power of n
up to any positive loss, uniformly for all sufficiently large n at fixed k. -/
theorem block_bound (habc : FCAbc) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (block n k : ℝ) < (radical (block n k) : ℕ) * (n : ℝ) ^ (1+ε) := by
  let D : ℕ := 2 * (k+1) * 2^k
  let δ := (ε/2) / D
  have hD : (0:ℝ) < D := by unfold D; positivity
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,h⟩ := gap habc hd
  have pk : 0 < K := by linarith
  have L := (tendsto_rpow_atTop (half_pos he)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [L.eventually (eventually_gt_atTop ((2:ℝ)^(k+1)*K*k.factorial)),
    eventually_ge_atTop k, eventually_ge_atTop 2] with n large hn n2
  change (2:ℝ)^(k+1)*K*k.factorial < (n:ℝ)^(ε/2) at large
  have pn : 0 < n := by omega
  have pn' : (0:ℝ) < n := by positivity
  obtain ⟨a,c,pa,pc,dv,e⟩ := witness k n pn
  have s : 0 < d k n ∧ d k n * (n:ℝ)^k ≤ k.factorial := by
    cases k with
    | zero => omega
    | succ j =>
      exact ⟨(small j pn').1, (small j pn').2.trans (by exact_mod_cast Nat.factorial_le (Nat.le_succ j))⟩
  have ac : a < c := by
    by_contra! hc
    have := Real.log_le_log (by positivity : (0:ℝ) < c) (Nat.cast_le.mpr hc : (c:ℝ) ≤ a)
    linarith [s.1]
  have pr : 0 < radical (block n k) := Nat.radical_pos _
  have rb : radical (a*c) ≤ radical (block n k) :=
    Nat.le_of_dvd pr ((radical_dvd_radical dv (pow_ne_zero _ (block_pos pn k).ne')).trans radical_pow_dvd)
  have cb : (c:ℝ)^δ ≤ (n:ℝ)^(ε/2) := by
    have u : c ≤ n^D := calc
      _ ≤ a*c := Nat.le_mul_of_pos_left _ pa
      _ ≤ block n k ^ (2^k) := Nat.le_of_dvd (pow_pos (block_pos pn k) _) dv
      _ ≤ _ := by
        unfold D
        rw [pow_mul, pow_mul, sq]
        gcongr
        exact (block_le hn).trans (Nat.pow_le_pow_left (by gcongr) _)
    have v := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ c) (Nat.cast_le.mpr u : (c:ℝ) ≤ ↑(n^D)) hd.le
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul pn'.le, show (D:ℝ) * δ = ε/2 by
      unfold δ; field_simp] at v
    exact v
  have diffle : (↑(c-a : ℕ) : ℝ) * (n:ℝ)^k ≤ (c:ℝ) * k.factorial := by
    have t := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (a:ℝ)/c)
    rw [Real.log_div (by positivity) (by positivity)] at t
    have u : (↑(c-a : ℕ) : ℝ) ≤ c * d k n := by
      rw [Nat.cast_sub ac.le]
      have v := (le_div_iff₀ (by positivity : (0:ℝ) < c)).mp (show Real.log a - Real.log c + 1 ≤
        (a:ℝ)/c by linarith)
      rw [← e]; nlinarith
    exact (mul_le_mul_of_nonneg_right u (by positivity)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left s.2 (by positivity))
  let R : ℝ := (radical (block n k) : ℕ)
  have pR : 0 < R := by unfold R; positivity
  have main : (n:ℝ)^k ≤ K * R * k.factorial * (n:ℝ)^(ε/2) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < c by positivity)
    calc
      _ ≤ K * (radical (a*c) : ℕ) * ↑(c-a : ℕ) * (c:ℝ)^δ * (n:ℝ)^k :=
        mul_le_mul_of_nonneg_right (h a (c-a) c pa (by omega) (by omega)) (by positivity)
      _ = K * (radical (a*c) : ℕ) * (↑(c-a : ℕ) * (n:ℝ)^k) * (c:ℝ)^δ := by ring
      _ ≤ K * R * (c * (k.factorial:ℝ)) * (n:ℝ)^(ε/2) := by unfold R; gcongr
      _ = _ := by ring
  calc
    _ ≤ ((2:ℝ)*n)^(k+1) := by exact_mod_cast block_le hn
    _ = (2:ℝ)^(k+1) * (n:ℝ)^k * n := by rw [mul_pow, pow_succ (n:ℝ), mul_assoc]
    _ ≤ (2:ℝ)^(k+1) * (K * R * k.factorial * (n:ℝ)^(ε/2)) * n := by gcongr
    _ = (2:ℝ)^(k+1)*K*k.factorial * (R * (n:ℝ)^(ε/2) * n) := by ring
    _ < (n:ℝ)^(ε/2) * (R * (n:ℝ)^(ε/2) * n) := by gcongr
    _ = _ := by
      rw [show 1+ε = 1 + ε/2 + ε/2 by ring, Real.rpow_add pn', Real.rpow_add pn', Real.rpow_one]
      unfold R; ring

end Wave4
