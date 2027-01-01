/-
  Dual-cover soundness for coset flattening-rank lower bounds.

  On the box [0,d1) × [0,d2) × [0,d3), pair tensors by ip(Λ, E) = Σ Λ(i,j,k)·E(i,j,k).
  If a family Λs of dual tensors
    * annihilates the Jacobian image mod p (ip(Λ, J) ≡ 0),
    * detects the defect (ip(Λ, β) ≢ 0 mod p), and
    * covers every span of ≤ μ − 1 vectors (for any a_1..a_{μ−1} some Λ ∈ Λs has
      span(a_t) ⊆ ker flatten_1(Λ)ᵀ mod p),
  then every E ≡ β + J (mod p) has mode-1 flattening of rank ≥ μ mod p.
  Combined with the lift theorem this excludes mod-p² lifts with ≤ μ − 1 extra terms.
-/
import PrimeModP2Lifting.Lift

namespace PrimeModP2Lifting

/-! ### finite sums over `List.range` -/

/-- Σ_{i<n} f(i) -/
def rsum (n : Nat) (f : Nat → Int) : Int := ((List.range n).map f).sum

theorem rsum_zero (f : Nat → Int) : rsum 0 f = 0 := rfl

theorem rsum_succ (n : Nat) (f : Nat → Int) : rsum (n + 1) f = rsum n f + f n := by
  simp [rsum, List.range_succ, List.map_append, List.sum_append]

theorem rsum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    rsum n f = rsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rsum_succ, rsum_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem rsum_add (n : Nat) (f g : Nat → Int) :
    rsum n (fun i => f i + g i) = rsum n f + rsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; omega

theorem rsum_neg (n : Nat) (f : Nat → Int) : rsum n (fun i => -f i) = -rsum n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, rsum_succ, ih]; omega

theorem rsum_sub (n : Nat) (f g : Nat → Int) :
    rsum n (fun i => f i - g i) = rsum n f - rsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; omega

theorem rsum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    rsum n (fun i => c * f i) = c * rsum n f := by
  induction n with
  | zero => simp [rsum_zero]
  | succ n ih => rw [rsum_succ, rsum_succ, ih, Int.mul_add]

theorem rsum_const_zero (n : Nat) : rsum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, ih]; rfl

theorem rsum_comm (m n : Nat) (f : Nat → Nat → Int) :
    rsum m (fun i => rsum n (fun j => f i j)) = rsum n (fun j => rsum m (fun i => f i j)) := by
  induction m with
  | zero => rw [rsum_zero]; exact (rsum_const_zero n).symm
  | succ m ih =>
    rw [rsum_succ, ih, ← rsum_add]
    exact rsum_congr fun j _ => (rsum_succ m _).symm

theorem rsum_dvd {d : Int} {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → d ∣ f i) :
    d ∣ rsum n f := by
  induction n with
  | zero => exact Int.dvd_zero d
  | succ n ih =>
    rw [rsum_succ]
    exact Int.dvd_add (ih fun i hi => h i (by omega)) (h n (by omega))

/-! ### the box pairing -/

/-- ip(Λ, E) = Σ_{i<d1} Σ_{j<d2} Σ_{k<d3} Λ(i,j,k)·E(i,j,k) -/
def ip (d1 d2 d3 : Nat) (Λ E : Tensor) : Int :=
  rsum d1 fun i => rsum d2 fun j => rsum d3 fun k => Λ i j k * E i j k

theorem ip_add (d1 d2 d3 : Nat) (Λ E F : Tensor) :
    ip d1 d2 d3 Λ (fun i j k => E i j k + F i j k) = ip d1 d2 d3 Λ E + ip d1 d2 d3 Λ F := by
  simp only [ip, Int.mul_add, rsum_add]

theorem ip_sub (d1 d2 d3 : Nat) (Λ E F : Tensor) :
    ip d1 d2 d3 Λ (fun i j k => E i j k - F i j k) = ip d1 d2 d3 Λ E - ip d1 d2 d3 Λ F := by
  simp only [ip, Int.mul_sub, rsum_sub]

theorem ip_neg (d1 d2 d3 : Nat) (Λ E : Tensor) :
    ip d1 d2 d3 Λ (fun i j k => -E i j k) = -ip d1 d2 d3 Λ E := by
  simp only [ip, Int.mul_neg, rsum_neg]

theorem ip_zero (d1 d2 d3 : Nat) (Λ : Tensor) : ip d1 d2 d3 Λ (fun _ _ _ => 0) = 0 := by
  simp only [ip, Int.mul_zero, rsum_const_zero]

theorem ip_LS {γ : Type} (d1 d2 d3 : Nat) (Λ : Tensor) (L : List γ) (g : γ → Tensor) :
    ip d1 d2 d3 Λ (fun i j k => LS L (fun q => g q i j k)) =
      LS L (fun q => ip d1 d2 d3 Λ (g q)) := by
  induction L with
  | nil => exact ip_zero d1 d2 d3 Λ
  | cons q L ih =>
    simp only [LS_cons]
    rw [ip_add, ih]

/-- tensors congruent mod p on the box have congruent pairings -/
theorem ip_congr_box {p : Nat} (d1 d2 d3 : Nat) (Λ E F : Tensor)
    (h : ∀ i, i < d1 → ∀ j, j < d2 → ∀ k, k < d3 → (p : Int) ∣ E i j k - F i j k) :
    (p : Int) ∣ ip d1 d2 d3 Λ E - ip d1 d2 d3 Λ F := by
  rw [← ip_sub]
  exact rsum_dvd fun i hi => rsum_dvd fun j hj => rsum_dvd fun k hk =>
    Int.dvd_trans (h i hi j hj k hk) (Int.dvd_mul_left _ _)

/-- if E is congruent on the box to a sum of tensors each pairing to 0 mod p, so does E -/
theorem ip_dvd_of_decomp {p : Nat} {γ : Type} (d1 d2 d3 : Nat) (Λ E : Tensor) (L : List γ)
    (g : γ → Tensor)
    (hE : ∀ i, i < d1 → ∀ j, j < d2 → ∀ k, k < d3 →
      (p : Int) ∣ E i j k - LS L (fun q => g q i j k))
    (hg : ∀ q ∈ L, (p : Int) ∣ ip d1 d2 d3 Λ (g q)) :
    (p : Int) ∣ ip d1 d2 d3 Λ E := by
  have h1 := ip_congr_box d1 d2 d3 Λ E (fun i j k => LS L (fun q => g q i j k)) hE
  rw [ip_LS] at h1
  have h2 := LS_dvd L _ hg
  have e : ip d1 d2 d3 Λ E =
      (ip d1 d2 d3 Λ E - LS L (fun q => ip d1 d2 d3 Λ (g q))) +
        LS L (fun q => ip d1 d2 d3 Λ (g q)) := by omega
  rw [e]; exact Int.dvd_add h1 h2

/-! ### pairing against rank-one tensors (matrix form) -/

theorem ip_rank1_mode1 (d1 d2 d3 : Nat) (Λ : Tensor) (a : Nat → Int) (w : Nat × Nat → Int) :
    ip d1 d2 d3 Λ (fun i j k => a i * w (j, k)) =
      rsum d2 fun j => rsum d3 fun k => w (j, k) * rsum d1 fun i => a i * Λ i j k := by
  unfold ip
  rw [rsum_comm d1 d2]
  refine rsum_congr fun j _ => ?_
  rw [rsum_comm d1 d3]
  refine rsum_congr fun k _ => ?_
  rw [← rsum_mul_left]
  refine rsum_congr fun i _ => ?_
  grind

theorem ip_rank1_mode2 (d1 d2 d3 : Nat) (Λ : Tensor) (a : Nat → Int) (w : Nat × Nat → Int) :
    ip d1 d2 d3 Λ (fun i j k => a j * w (i, k)) =
      rsum d1 fun i => rsum d3 fun k => w (i, k) * rsum d2 fun j => a j * Λ i j k := by
  unfold ip
  refine rsum_congr fun i _ => ?_
  rw [rsum_comm d2 d3]
  refine rsum_congr fun k _ => ?_
  rw [← rsum_mul_left]
  refine rsum_congr fun j _ => ?_
  grind

theorem ip_rank1_mode3 (d1 d2 d3 : Nat) (Λ : Tensor) (a : Nat → Int) (w : Nat × Nat → Int) :
    ip d1 d2 d3 Λ (fun i j k => a k * w (i, j)) =
      rsum d1 fun i => rsum d2 fun j => w (i, j) * rsum d3 fun k => a k * Λ i j k := by
  unfold ip
  refine rsum_congr fun i _ => rsum_congr fun j _ => ?_
  rw [← rsum_mul_left]
  refine rsum_congr fun k _ => ?_
  grind

/-! ### box-restricted rank -/

/-- rank ≤ r mod p of a matrix `M`, required only on rows < n1 and columns in [0,n2) × [0,n3) -/
def PRankLeBox (p : Nat) (n1 n2 n3 : Nat) (M : Nat → Nat × Nat → Int) (r : Nat) : Prop :=
  ∃ L' : List ((Nat → Int) × (Nat × Nat → Int)), L'.length ≤ r ∧
    ∀ a, a < n1 → ∀ b, b < n2 → ∀ c, c < n3 → (p : Int) ∣ M a (b, c) - msum L' a (b, c)

theorem PRankLe.box {p : Nat} {M : Nat → Nat × Nat → Int} {r : Nat} (n1 n2 n3 : Nat)
    (h : PRankLe p M r) : PRankLeBox p n1 n2 n3 M r := by
  obtain ⟨L', hlen, hL'⟩ := h
  exact ⟨L', hlen, fun a _ b _ c _ => hL' a (b, c)⟩

/-- a dual tensor that kills J and detects β pairs nontrivially with every E ≡ β + J -/
theorem coset_ip_not_dvd {p : Nat} (d1 d2 d3 : Nat) (Λ β J E : Tensor)
    (hJ : (p : Int) ∣ ip d1 d2 d3 Λ J) (hβ : ¬ (p : Int) ∣ ip d1 d2 d3 Λ β)
    (hE : ∀ i j k, (p : Int) ∣ E i j k - (β i j k + J i j k)) :
    ¬ (p : Int) ∣ ip d1 d2 d3 Λ E := by
  intro hEΛ
  have h1 := ip_congr_box d1 d2 d3 Λ E (fun i j k => β i j k + J i j k)
    (fun i _ j _ k _ => hE i j k)
  rw [ip_add] at h1
  apply hβ
  have e : ip d1 d2 d3 Λ β =
      ip d1 d2 d3 Λ E - (ip d1 d2 d3 Λ E - (ip d1 d2 d3 Λ β + ip d1 d2 d3 Λ J)) -
        ip d1 d2 d3 Λ J := by omega
  rw [e]; exact Int.dvd_sub (Int.dvd_sub hEΛ h1) hJ

/-! ### dual-cover soundness -/

/-- **Dual-cover soundness, mode 1.** -/
theorem grassmann_dual_cover_implies_mu_ge {p : Nat} (d1 d2 d3 : Nat) (Λs : List Tensor)
    (β J E : Tensor) (μ : Nat)
    (hJ : ∀ Λ ∈ Λs, (p : Int) ∣ ip d1 d2 d3 Λ J)
    (hβ : ∀ Λ ∈ Λs, ¬ (p : Int) ∣ ip d1 d2 d3 Λ β)
    (hE : ∀ i j k, (p : Int) ∣ E i j k - (β i j k + J i j k))
    (hcover : ∀ As : List (Nat → Int), As.length ≤ μ - 1 → ∃ Λ ∈ Λs,
      ∀ a ∈ As, ∀ j, j < d2 → ∀ k, k < d3 → (p : Int) ∣ rsum d1 (fun i => a i * Λ i j k)) :
    ¬ PRankLeBox p d1 d2 d3 (flat1 E) (μ - 1) := by
  intro ⟨L', hlen, hL'⟩
  obtain ⟨Λ, hΛ, hann⟩ := hcover (L'.map Prod.fst) (by rw [List.length_map]; exact hlen)
  refine coset_ip_not_dvd d1 d2 d3 Λ β J E (hJ Λ hΛ) (hβ Λ hΛ) hE ?_
  refine ip_dvd_of_decomp d1 d2 d3 Λ E L' (fun q i j k => q.1 i * q.2 (j, k))
    (fun i hi j hj k hk => hL' i hi j hj k hk) (fun q hq => ?_)
  rw [ip_rank1_mode1]
  exact rsum_dvd fun j hj => rsum_dvd fun k hk => Int.dvd_trans
    (hann q.1 (List.mem_map_of_mem hq) j hj k hk) (Int.dvd_mul_left _ _)

/-- **Dual-cover soundness, mode 2.** -/
theorem grassmann_dual_cover_implies_mu_ge_mode2 {p : Nat} (d1 d2 d3 : Nat) (Λs : List Tensor)
    (β J E : Tensor) (μ : Nat)
    (hJ : ∀ Λ ∈ Λs, (p : Int) ∣ ip d1 d2 d3 Λ J)
    (hβ : ∀ Λ ∈ Λs, ¬ (p : Int) ∣ ip d1 d2 d3 Λ β)
    (hE : ∀ i j k, (p : Int) ∣ E i j k - (β i j k + J i j k))
    (hcover : ∀ As : List (Nat → Int), As.length ≤ μ - 1 → ∃ Λ ∈ Λs,
      ∀ a ∈ As, ∀ i, i < d1 → ∀ k, k < d3 → (p : Int) ∣ rsum d2 (fun j => a j * Λ i j k)) :
    ¬ PRankLeBox p d2 d1 d3 (flat2 E) (μ - 1) := by
  intro ⟨L', hlen, hL'⟩
  obtain ⟨Λ, hΛ, hann⟩ := hcover (L'.map Prod.fst) (by rw [List.length_map]; exact hlen)
  refine coset_ip_not_dvd d1 d2 d3 Λ β J E (hJ Λ hΛ) (hβ Λ hΛ) hE ?_
  refine ip_dvd_of_decomp d1 d2 d3 Λ E L' (fun q i j k => q.1 j * q.2 (i, k))
    (fun i hi j hj k hk => hL' j hj i hi k hk) (fun q hq => ?_)
  rw [ip_rank1_mode2]
  exact rsum_dvd fun i hi => rsum_dvd fun k hk => Int.dvd_trans
    (hann q.1 (List.mem_map_of_mem hq) i hi k hk) (Int.dvd_mul_left _ _)

/-- **Dual-cover soundness, mode 3.** -/
theorem grassmann_dual_cover_implies_mu_ge_mode3 {p : Nat} (d1 d2 d3 : Nat) (Λs : List Tensor)
    (β J E : Tensor) (μ : Nat)
    (hJ : ∀ Λ ∈ Λs, (p : Int) ∣ ip d1 d2 d3 Λ J)
    (hβ : ∀ Λ ∈ Λs, ¬ (p : Int) ∣ ip d1 d2 d3 Λ β)
    (hE : ∀ i j k, (p : Int) ∣ E i j k - (β i j k + J i j k))
    (hcover : ∀ As : List (Nat → Int), As.length ≤ μ - 1 → ∃ Λ ∈ Λs,
      ∀ a ∈ As, ∀ i, i < d1 → ∀ j, j < d2 → (p : Int) ∣ rsum d3 (fun k => a k * Λ i j k)) :
    ¬ PRankLeBox p d3 d1 d2 (flat3 E) (μ - 1) := by
  intro ⟨L', hlen, hL'⟩
  obtain ⟨Λ, hΛ, hann⟩ := hcover (L'.map Prod.fst) (by rw [List.length_map]; exact hlen)
  refine coset_ip_not_dvd d1 d2 d3 Λ β J E (hJ Λ hΛ) (hβ Λ hΛ) hE ?_
  refine ip_dvd_of_decomp d1 d2 d3 Λ E L' (fun q i j k => q.1 k * q.2 (i, j))
    (fun i hi j hj k hk => hL' k hk i hi j hj) (fun q hq => ?_)
  rw [ip_rank1_mode3]
  exact rsum_dvd fun i hi => rsum_dvd fun j hj => Int.dvd_trans
    (hann q.1 (List.mem_map_of_mem hq) i hi j hj) (Int.dvd_mul_left _ _)

/-- The unrestricted (all-indices) rank statement follows from the box version. -/
theorem grassmann_dual_cover_not_PRankLe {p : Nat} (d1 d2 d3 : Nat) (Λs : List Tensor)
    (β J E : Tensor) (μ : Nat)
    (hJ : ∀ Λ ∈ Λs, (p : Int) ∣ ip d1 d2 d3 Λ J)
    (hβ : ∀ Λ ∈ Λs, ¬ (p : Int) ∣ ip d1 d2 d3 Λ β)
    (hE : ∀ i j k, (p : Int) ∣ E i j k - (β i j k + J i j k))
    (hcover : ∀ As : List (Nat → Int), As.length ≤ μ - 1 → ∃ Λ ∈ Λs,
      ∀ a ∈ As, ∀ j, j < d2 → ∀ k, k < d3 → (p : Int) ∣ rsum d1 (fun i => a i * Λ i j k)) :
    ¬ PRankLe p (flat1 E) (μ - 1) := fun h =>
  grassmann_dual_cover_implies_mu_ge d1 d2 d3 Λs β J E μ hJ hβ hE hcover (h.box d1 d2 d3)

/-! ### the Jacobian image is annihilated by the kernel conditions -/

/-- Λ is orthogonal mod p to the tangent space of the base term t (all three directions) -/
def KerCond (p : Nat) (d1 d2 d3 : Nat) (Λ : Tensor) (t : Term) : Prop :=
  (∀ i, i < d1 → (p : Int) ∣ rsum d2 fun j => rsum d3 fun k => Λ i j k * t.v j * t.w k) ∧
  (∀ j, j < d2 → (p : Int) ∣ rsum d1 fun i => rsum d3 fun k => Λ i j k * t.u i * t.w k) ∧
  (∀ k, k < d3 → (p : Int) ∣ rsum d1 fun i => rsum d2 fun j => Λ i j k * t.u i * t.v j)

theorem ip_r1_first (d1 d2 d3 : Nat) (Λ : Tensor) (a b c : Nat → Int) :
    ip d1 d2 d3 Λ (fun i j k => a i * b j * c k) =
      rsum d1 fun i => a i * rsum d2 fun j => rsum d3 fun k => Λ i j k * b j * c k := by
  unfold ip
  refine rsum_congr fun i _ => ?_
  rw [← rsum_mul_left]
  refine rsum_congr fun j _ => ?_
  rw [← rsum_mul_left]
  refine rsum_congr fun k _ => ?_
  grind

theorem ip_r1_second (d1 d2 d3 : Nat) (Λ : Tensor) (a b c : Nat → Int) :
    ip d1 d2 d3 Λ (fun i j k => a i * b j * c k) =
      rsum d2 fun j => b j * rsum d1 fun i => rsum d3 fun k => Λ i j k * a i * c k := by
  unfold ip
  rw [rsum_comm d1 d2]
  refine rsum_congr fun j _ => ?_
  rw [← rsum_mul_left]
  refine rsum_congr fun i _ => ?_
  rw [← rsum_mul_left]
  refine rsum_congr fun k _ => ?_
  grind

theorem ip_r1_third (d1 d2 d3 : Nat) (Λ : Tensor) (a b c : Nat → Int) :
    ip d1 d2 d3 Λ (fun i j k => a i * b j * c k) =
      rsum d3 fun k => c k * rsum d1 fun i => rsum d2 fun j => Λ i j k * a i * b j := by
  unfold ip
  rw [rsum_congr fun i _ => rsum_comm d2 d3 _, rsum_comm d1 d3]
  refine rsum_congr fun k _ => ?_
  rw [← rsum_mul_left]
  refine rsum_congr fun i _ => ?_
  rw [← rsum_mul_left]
  refine rsum_congr fun j _ => ?_
  grind

theorem ip_jac_dvd {p : Nat} (d1 d2 d3 : Nat) (Λ : Tensor) (q : Pert)
    (hk : KerCond p d1 d2 d3 Λ q.base) : (p : Int) ∣ ip d1 d2 d3 Λ q.jac := by
  obtain ⟨h1, h2, h3⟩ := hk
  unfold Pert.jac
  rw [ip_add, ip_add, ip_r1_first, ip_r1_second, ip_r1_third]
  refine Int.dvd_add (Int.dvd_add ?_ ?_) ?_
  · exact rsum_dvd fun i hi => Int.dvd_trans (h1 i hi) (Int.dvd_mul_left _ _)
  · exact rsum_dvd fun j hj => Int.dvd_trans (h2 j hj) (Int.dvd_mul_left _ _)
  · exact rsum_dvd fun k hk => Int.dvd_trans (h3 k hk) (Int.dvd_mul_left _ _)

/-- **Kernel conditions annihilate the Jacobian image.** -/
theorem dual_annihilates_jac {p : Nat} (d1 d2 d3 : Nat) (Λ : Tensor) (B : List Term)
    (hker : ∀ t ∈ B, KerCond p d1 d2 d3 Λ t) (P : List Pert) (hP : baseL P = B) :
    (p : Int) ∣ ip d1 d2 d3 Λ (jacL P) := by
  unfold jacL
  rw [ip_LS d1 d2 d3 Λ P Pert.jac]
  refine LS_dvd P _ fun q hq => ip_jac_dvd d1 d2 d3 Λ q (hker q.base ?_)
  rw [← hP]; exact List.mem_map_of_mem hq

/-! ### combined corollary -/

/-- **No mod-p² lift with ≤ 2 extra terms from a mode-1 dual cover.** If every Λ ∈ Λs satisfies
the kernel conditions for all base terms and detects the defect β, and every span of ≤ 2 vectors
lies in ker flatten_1(Λ)ᵀ mod p for some Λ ∈ Λs, then the rank-R decomposition `B` has no
unrestricted mod-p² lift with at most 2 extra integer rank-one terms. -/
theorem no_mod_p2_lift_of_dual_cover {p : Nat} (hp : IsPrime p) (d1 d2 d3 : Nat)
    (B : List Term) (T β : Tensor) (Λs : List Tensor)
    (hbase : ∀ i j k, eval B i j k - T i j k = p * β i j k)
    (hker : ∀ Λ ∈ Λs, ∀ t ∈ B, KerCond p d1 d2 d3 Λ t)
    (hβ : ∀ Λ ∈ Λs, ¬ (p : Int) ∣ ip d1 d2 d3 Λ β)
    (hcover : ∀ As : List (Nat → Int), As.length ≤ 2 → ∃ Λ ∈ Λs,
      ∀ a ∈ As, ∀ j, j < d2 → ∀ k, k < d3 → (p : Int) ∣ rsum d1 (fun i => a i * Λ i j k)) :
    ¬ ∃ (P : List Pert) (X : List Term), baseL P = B ∧ X.length ≤ 2 ∧
      ∀ i j k, (p : Int) ^ 2 ∣ eval (liftedL p P ++ X) i j k - T i j k := by
  refine no_unrestricted_mod_p2_lift_R_plus_2 hp B T β 0 hbase fun P hP E hcos => ?_
  -- the coset E ≡ −(β + J) is written as E ≡ β' + J' with β' = −β, J' = −J
  refine grassmann_dual_cover_not_PRankLe d1 d2 d3 Λs (fun i j k => -β i j k)
    (fun i j k => -jacL P i j k) E 3 (fun Λ hΛ => ?_) (fun Λ hΛ => ?_)
    (fun i j k => ?_) hcover
  · rw [ip_neg]; exact Int.dvd_neg.2 (dual_annihilates_jac d1 d2 d3 Λ B (hker Λ hΛ) P hP)
  · rw [ip_neg]; exact fun h => hβ Λ hΛ (Int.dvd_neg.1 h)
  · have e : E i j k - (-β i j k + -jacL P i j k) = E i j k + (β i j k + jacL P i j k) := by
      omega
    rw [e]; exact hcos i j k

end PrimeModP2Lifting
