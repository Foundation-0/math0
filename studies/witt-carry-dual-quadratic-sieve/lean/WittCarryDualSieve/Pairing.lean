import WittCarryDualSieve.Basic

/-!
# The dual pairing with the Witt carry

For a dual tensor `Λ` and a cancelling tuple `U` with carry `κ` (`∑ t̃_s = p κ`), the
pairing `⟨Λ, κ⟩` equals `∑_s Λ(t̃_s) / p` whenever every `Λ(t̃_s)` is divisible by `p`.
This holds in particular when every term of `U` lies in the singular locus of `Λ`,
which is exactly the condition `Λ ∈ T(U)^⊥`.  So the carry pairing is a **linear**
function of the multiplicity vector, for every prime.
-/

namespace WittCarryDualSieve

/-! ## Contractions and the singular locus -/

/-- `Λ(·, y, z)`, coordinate `i`. -/
def contr1 (n2 n3 : Nat) (L : Nat → Nat → Nat → Int) (y z : Nat → Int) (i : Nat) : Int :=
  ssum (fun j => ssum (fun k => L i j k * (y j * z k)) n3) n2

/-- `Λ(x, ·, z)`, coordinate `j`. -/
def contr2 (n1 n3 : Nat) (L : Nat → Nat → Nat → Int) (x z : Nat → Int) (j : Nat) : Int :=
  ssum (fun i => ssum (fun k => L i j k * (x i * z k)) n3) n1

/-- `Λ(x, y, ·)`, coordinate `k`. -/
def contr3 (n1 n2 : Nat) (L : Nat → Nat → Nat → Int) (x y : Nat → Int) (k : Nat) : Int :=
  ssum (fun i => ssum (fun j => L i j k * (x i * y j)) n2) n1

/-- `(x, y, z)` lies in the singular locus `Σ(Λ)`: all three contractions vanish mod `p`. -/
def Singular (p : Int) (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int) (x y z : Nat → Int) :
    Prop :=
  (∀ i, i < n1 → p ∣ contr1 n2 n3 L y z i) ∧ (∀ j, j < n2 → p ∣ contr2 n1 n3 L x z j) ∧
    (∀ k, k < n3 → p ∣ contr3 n1 n2 L x y k)

theorem eval_contr1 (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int) (a y z : Nat → Int) :
    eval n1 n2 n3 L a y z = ssum (fun i => a i * contr1 n2 n3 L y z i) n1 := by
  unfold eval pair contr1
  apply ssum_congr; intro i _
  rw [← ssum_mul_left]; apply ssum_congr; intro j _
  rw [← ssum_mul_left]; apply ssum_congr; intro k _
  grind

theorem eval_contr2 (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int) (x b z : Nat → Int) :
    eval n1 n2 n3 L x b z = ssum (fun j => b j * contr2 n1 n3 L x z j) n2 := by
  unfold eval pair contr2
  have h1 : ssum (fun j => b j * ssum (fun i => ssum (fun k => L i j k * (x i * z k)) n3) n1) n2
      = ssum (fun j => ssum (fun i => ssum (fun k => b j * (L i j k * (x i * z k))) n3) n1) n2 := by
    apply ssum_congr; intro j _
    rw [← ssum_mul_left]; apply ssum_congr; intro i _
    rw [← ssum_mul_left]
  rw [h1, ssum_comm (fun j i => ssum (fun k => b j * (L i j k * (x i * z k))) n3)]
  apply ssum_congr; intro i _
  apply ssum_congr; intro j _
  apply ssum_congr; intro k _
  grind

theorem eval_contr3 (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int) (x y c : Nat → Int) :
    eval n1 n2 n3 L x y c = ssum (fun k => c k * contr3 n1 n2 L x y k) n3 := by
  unfold eval pair contr3
  have h1 : ssum (fun k => c k * ssum (fun i => ssum (fun j => L i j k * (x i * y j)) n2) n1) n3
      = ssum (fun k => ssum (fun i => ssum (fun j => c k * (L i j k * (x i * y j))) n2) n1) n3 := by
    apply ssum_congr; intro k _
    rw [← ssum_mul_left]; apply ssum_congr; intro i _
    rw [← ssum_mul_left]
  rw [h1, ssum_comm (fun k i => ssum (fun j => c k * (L i j k * (x i * y j))) n2)]
  apply ssum_congr; intro i _
  rw [ssum_comm (fun k j => c k * (L i j k * (x i * y j)))]
  apply ssum_congr; intro j _
  apply ssum_congr; intro k _
  grind

theorem eval_zero1 (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int) (y z : Nat → Int) :
    eval n1 n2 n3 L (fun _ => 0) y z = 0 := by
  rw [eval_contr1, ssum_congr (g := fun _ => 0) (fun i _ => by simp)]
  exact ssum_const_zero n1

theorem eval_zero2 (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int) (x z : Nat → Int) :
    eval n1 n2 n3 L x (fun _ => 0) z = 0 := by
  rw [eval_contr2, ssum_congr (g := fun _ => 0) (fun i _ => by simp)]
  exact ssum_const_zero n2

theorem eval_zero3 (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int) (x y : Nat → Int) :
    eval n1 n2 n3 L x y (fun _ => 0) = 0 := by
  rw [eval_contr3, ssum_congr (g := fun _ => 0) (fun i _ => by simp)]
  exact ssum_const_zero n3

/-- A singular point has `Λ(x, y, z) ≡ 0`. -/
theorem Singular.eval_dvd {p : Int} {n1 n2 n3 : Nat} {L : Nat → Nat → Nat → Int}
    {x y z : Nat → Int} (h : Singular p n1 n2 n3 L x y z) : p ∣ eval n1 n2 n3 L x y z := by
  rw [eval_contr1]
  exact ssum_dvd fun i hi => Int.dvd_trans (h.1 i hi) (Int.dvd_mul_left _ _)

/-- The pairing of `Λ` with a tangent vector, term by term. -/
theorem pair_tan (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int) (u v w a b c : Nat → Nat → Int)
    (Δ : Nat) :
    pair n1 n2 n3 L (fun i j k => tan u v w a b c Δ i j k)
      = ssum (fun s => eval n1 n2 n3 L (a s) (v s) (w s) + eval n1 n2 n3 L (u s) (b s) (w s)
          + eval n1 n2 n3 L (u s) (v s) (c s)) Δ := by
  unfold tan
  rw [pair_ssum]
  apply ssum_congr; intro s _
  unfold eval
  rw [← pair_add, ← pair_add]

/-- The pairing of `Λ` with the trilinear sum, term by term. -/
theorem pair_tri (n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int) (u v w : Nat → Nat → Int)
    (Δ : Nat) :
    pair n1 n2 n3 L (fun i j k => tri u v w Δ i j k)
      = ssum (fun s => eval n1 n2 n3 L (u s) (v s) (w s)) Δ := by
  unfold tri
  rw [pair_ssum]
  rfl

/-- `Λ ⊥ T(U)` (mod `p`). -/
def PerpTangent (p : Int) (Δ n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int)
    (u v w : Nat → Nat → Int) : Prop :=
  ∀ a b c : Nat → Nat → Int, p ∣ pair n1 n2 n3 L (fun i j k => tan u v w a b c Δ i j k)

/-- The unit vector `e_i`. -/
def unitVec (i : Nat) : Nat → Int := fun i' => if i' = i then 1 else 0

theorem ssum_unit_mul (f : Nat → Int) (i n : Nat) (h : i < n) :
    ssum (fun i' => unitVec i i' * f i') n = f i := by
  have := ssum_single f i n h
  rw [← this]
  apply ssum_congr; intro s _
  unfold unitVec
  by_cases hs : s = i <;> simp [hs]

/-- The tuple with a single nonzero vector `x` at term `s0`. -/
def single (s0 : Nat) (x : Nat → Int) : Nat → Nat → Int := fun s i => if s = s0 then x i else 0

/-- **`T(U)^⊥` is cut out by the singular locus.**  `Λ ⊥ T(U)` modulo `p` exactly when
every term of `U` lies in `Σ(Λ)`. -/
theorem perpTangent_iff_singular (p : Int) (Δ n1 n2 n3 : Nat) (L : Nat → Nat → Nat → Int)
    (u v w : Nat → Nat → Int) :
    PerpTangent p Δ n1 n2 n3 L u v w ↔
      ∀ s, s < Δ → Singular p n1 n2 n3 L (u s) (v s) (w s) := by
  constructor
  · intro h s0 hs0
    have key : ∀ (a b c : Nat → Nat → Int),
        (∀ s, s ≠ s0 → a s = (fun _ => 0) ∧ b s = (fun _ => 0) ∧ c s = (fun _ => 0)) →
        pair n1 n2 n3 L (fun i j k => tan u v w a b c Δ i j k)
          = eval n1 n2 n3 L (a s0) (v s0) (w s0) + eval n1 n2 n3 L (u s0) (b s0) (w s0)
            + eval n1 n2 n3 L (u s0) (v s0) (c s0) := by
      intro a b c hz
      rw [pair_tan]
      rw [← ssum_single (fun s => eval n1 n2 n3 L (a s) (v s) (w s)
        + eval n1 n2 n3 L (u s) (b s) (w s) + eval n1 n2 n3 L (u s) (v s) (c s)) s0 Δ hs0]
      apply ssum_congr; intro s _
      by_cases hs : s = s0
      · simp [hs]
      · simp only [hs, ite_false]
        obtain ⟨ha, hb, hc⟩ := hz s hs
        rw [ha, hb, hc, eval_zero1, eval_zero2, eval_zero3]; grind
    have zs : ∀ s, s ≠ s0 → single s0 (fun _ => 0) s = (fun _ => 0) := by
      intro s hs; funext i; simp [single, hs]
    have zt : ∀ (x : Nat → Int) s, s ≠ s0 → single s0 x s = (fun _ => 0) := by
      intro x s hs; funext i; simp [single, hs]
    have s0x : ∀ x : Nat → Int, single s0 x s0 = x := by intro x; funext i; simp [single]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have := h (single s0 (unitVec i)) (single s0 (fun _ => 0)) (single s0 (fun _ => 0))
      rw [key _ _ _ (fun s hs => ⟨zt _ s hs, zs s hs, zs s hs⟩)] at this
      simp only [s0x] at this
      rw [eval_zero2, eval_zero3, eval_contr1, ssum_unit_mul _ _ _ hi] at this
      simpa using this
    · intro j hj
      have := h (single s0 (fun _ => 0)) (single s0 (unitVec j)) (single s0 (fun _ => 0))
      rw [key _ _ _ (fun s hs => ⟨zs s hs, zt _ s hs, zs s hs⟩)] at this
      simp only [s0x] at this
      rw [eval_zero1, eval_zero3, eval_contr2, ssum_unit_mul _ _ _ hj] at this
      simpa using this
    · intro k hk
      have := h (single s0 (fun _ => 0)) (single s0 (fun _ => 0)) (single s0 (unitVec k))
      rw [key _ _ _ (fun s hs => ⟨zs s hs, zs s hs, zt _ s hs⟩)] at this
      simp only [s0x] at this
      rw [eval_zero1, eval_zero2, eval_contr3, ssum_unit_mul _ _ _ hk] at this
      simpa using this
  · intro h a b c
    rw [pair_tan]
    apply ssum_dvd; intro s hs
    obtain ⟨h1, h2, h3⟩ := h s hs
    rw [eval_contr1, eval_contr2, eval_contr3]
    refine Int.dvd_add (Int.dvd_add ?_ ?_) ?_
    · exact ssum_dvd fun i hi => Int.dvd_trans (h1 i hi) (Int.dvd_mul_left _ _)
    · exact ssum_dvd fun j hj => Int.dvd_trans (h2 j hj) (Int.dvd_mul_left _ _)
    · exact ssum_dvd fun k hk => Int.dvd_trans (h3 k hk) (Int.dvd_mul_left _ _)

/-! ## The carry pairing is linear -/

/-- **Carry pairing formula.**  If `∑_s t̃_s = p κ` and each `Λ(t̃_s) = p c_s`, then
`⟨Λ, κ⟩ = ∑_s c_s` exactly (over `ℤ`). -/
theorem pairing_carry_eq_sum (p : Int) (hp : p ≠ 0) (Δ n1 n2 n3 : Nat)
    (L : Nat → Nat → Nat → Int) (u v w : Nat → Nat → Int) (K : Nat → Nat → Nat → Int)
    (c : Nat → Int)
    (hK : AllEntries n1 n2 n3 fun i j k => tri u v w Δ i j k = p * K i j k)
    (hc : ∀ s, s < Δ → eval n1 n2 n3 L (u s) (v s) (w s) = p * c s) :
    pair n1 n2 n3 L K = ssum c Δ := by
  apply Int.eq_of_mul_eq_mul_left hp
  rw [← pair_smul, ← pair_congr _ _ _ _ _ _ (fun i hi j hj k hk => hK i hi j hj k hk),
    pair_tri, ← ssum_mul_left]
  exact ssum_congr hc

/-- **Dual soundness.**  If `Λ ⊥ T(U)` and `U` has carry `κ`, then
`⟨Λ, κ⟩ = ∑_s Λ(t̃_s) / p`, a sum of independent contributions of the terms. -/
theorem pairing_carry_of_perp (p : Int) (hp : p ≠ 0) (Δ n1 n2 n3 : Nat)
    (L : Nat → Nat → Nat → Int) (u v w : Nat → Nat → Int) (K : Nat → Nat → Nat → Int)
    (hK : AllEntries n1 n2 n3 fun i j k => tri u v w Δ i j k = p * K i j k)
    (hperp : PerpTangent p Δ n1 n2 n3 L u v w) :
    pair n1 n2 n3 L K = ssum (fun s => eval n1 n2 n3 L (u s) (v s) (w s) / p) Δ := by
  have hs := (perpTangent_iff_singular p Δ n1 n2 n3 L u v w).mp hperp
  apply pairing_carry_eq_sum p hp Δ n1 n2 n3 L u v w K _ hK
  intro s hsΔ
  exact (Int.mul_ediv_cancel' (hs s hsΔ).eval_dvd).symm

/-! ## Multiset reduction -/

/-- The tuple `U` followed by copies of the single term `x`. -/
def append (Δ : Nat) (u : Nat → Nat → Int) (x : Nat → Int) : Nat → Nat → Int :=
  fun s i => if s < Δ then u s i else x i

theorem tri_append (Δ n : Nat) (u v w : Nat → Nat → Int) (x y z : Nat → Int) (i j k : Nat) :
    tri (append Δ u x) (append Δ v y) (append Δ w z) (Δ + n) i j k
      = tri u v w Δ i j k + n * (x i * y j * z k) := by
  unfold tri
  rw [← ssum_append_const]
  apply ssum_congr; intro s _
  unfold append
  by_cases hs : s < Δ <;> simp [hs]

/-- **Multiset reduction.**  Appending `n` copies of a term `t = x ⊗ y ⊗ z` to a tuple
with carry `κ`, where `n = p`, gives a tuple with carry `κ + t`, and the pairing with
`Λ` changes by `Λ(t)`, which is `0` mod `p` for a singular point.  For `p = 2` this is
"duplicating a term adds `t` to the carry and nothing to the pairing". -/
theorem multiset_reduction (p : Int) (n : Nat) (hn : (n : Int) = p) (Δ n1 n2 n3 : Nat)
    (L : Nat → Nat → Nat → Int) (u v w : Nat → Nat → Int) (x y z : Nat → Int)
    (K : Nat → Nat → Nat → Int)
    (hK : AllEntries n1 n2 n3 fun i j k => tri u v w Δ i j k = p * K i j k)
    (hsing : Singular p n1 n2 n3 L x y z) :
    (AllEntries n1 n2 n3 fun i j k =>
      tri (append Δ u x) (append Δ v y) (append Δ w z) (Δ + n) i j k
        = p * (K i j k + x i * y j * z k)) ∧
    pair n1 n2 n3 L (fun i j k => K i j k + x i * y j * z k)
      = pair n1 n2 n3 L K + eval n1 n2 n3 L x y z ∧
    p ∣ pair n1 n2 n3 L (fun i j k => K i j k + x i * y j * z k) - pair n1 n2 n3 L K := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj k hk
    rw [tri_append, hK i hi j hj k hk, hn]; grind
  · rw [pair_add]; rfl
  · rw [pair_add]
    have : pair n1 n2 n3 L K + pair n1 n2 n3 L (fun i j k => x i * y j * z k)
        - pair n1 n2 n3 L K = eval n1 n2 n3 L x y z := by unfold eval; grind
    rw [this]; exact hsing.eval_dvd

/-! ## Multiplicity vectors and the basis criterion -/

/-- `∑_a m_a X_a ⊗ Y_a ⊗ Z_a` for points `a < M` with integer lifts and multiplicities. -/
def wtri (m : Nat → Int) (X Y Z : Nat → Nat → Int) (M i j k : Nat) : Int :=
  ssum (fun a => m a * (X a i * Y a j * Z a k)) M

theorem wtri_eq_tri (m : Nat → Int) (X Y Z : Nat → Nat → Int) (M i j k : Nat) :
    wtri m X Y Z M i j k = tri (fun a i => m a * X a i) Y Z M i j k := by
  unfold wtri tri; apply ssum_congr; intro a _; grind

/-- The linear functional `φ(m) = ∑_a m_a c_a`. -/
def phi (m c : Nat → Int) (M : Nat) : Int := ssum (fun a => m a * c a) M

/-- **The carry pairing is the linear functional `φ`.**  For points with
`Λ(X̃_a, Ỹ_a, Z̃_a) = p c_a` and any cancelling multiplicity vector `m`
(`∑ m_a t̃_a = p κ`), `⟨Λ, κ⟩ = φ(m)` exactly. -/
theorem carry_pairing_linear (p : Int) (hp : p ≠ 0) (M n1 n2 n3 : Nat)
    (L : Nat → Nat → Nat → Int) (X Y Z : Nat → Nat → Int) (c m : Nat → Int)
    (K : Nat → Nat → Nat → Int)
    (hc : ∀ a, a < M → eval n1 n2 n3 L (X a) (Y a) (Z a) = p * c a)
    (hK : AllEntries n1 n2 n3 fun i j k => wtri m X Y Z M i j k = p * K i j k) :
    pair n1 n2 n3 L K = phi m c M := by
  have hK' : AllEntries n1 n2 n3 fun i j k =>
      tri (fun a i => m a * X a i) Y Z M i j k = p * K i j k := by
    intro i hi j hj k hk; rw [← wtri_eq_tri]; exact hK i hi j hj k hk
  apply pairing_carry_eq_sum p hp M n1 n2 n3 L _ Y Z K (fun a => m a * c a) hK'
  intro a ha
  have e : eval n1 n2 n3 L (fun i => m a * X a i) (Y a) (Z a)
      = m a * eval n1 n2 n3 L (X a) (Y a) (Z a) := by
    unfold eval
    rw [← pair_smul]; apply pair_congr; intro i _ j _ k _; grind
  rw [e, hc a ha]; grind

/-- `φ` respects congruence of multiplicity vectors modulo `p`.  In particular adding
`p` copies of any point does not change `φ` mod `p` (multiset reduction). -/
theorem phi_congr (p : Int) (m m' c : Nat → Int) (M : Nat)
    (h : ∀ a, a < M → p ∣ m a - m' a) : p ∣ phi m c M - phi m' c M := by
  unfold phi
  apply ssum_dvd_sub; intro a ha
  have := h a ha
  have e : m a * c a - m' a * c a = (m a - m' a) * c a := by grind
  rw [e]; exact Int.dvd_trans this (Int.dvd_mul_right _ _)

/-- `φ` of a combination of basis vectors. -/
theorem phi_combination (B : Nat → Nat → Int) (lam c : Nat → Int) (R M : Nat) :
    phi (fun a => ssum (fun r => lam r * B r a) R) c M
      = ssum (fun r => lam r * phi (B r) c M) R := by
  unfold phi
  have h1 : ssum (fun a => ssum (fun r => lam r * B r a) R * c a) M
      = ssum (fun a => ssum (fun r => lam r * (B r a * c a)) R) M := by
    apply ssum_congr; intro a _
    rw [Int.mul_comm, ← ssum_mul_left]; apply ssum_congr; intro r _; grind
  rw [h1, ssum_comm]
  apply ssum_congr; intro r _
  rw [← ssum_mul_left]

/-- **Basis criterion (`O(m)` checks).**  Let `B_0, ..., B_{R-1}` span `K(Λ)` mod `p`.
If `φ(B_r) ≡ 0` for every `r`, then `⟨Λ, κ(m)⟩ ≡ 0` for every cancelling multiplicity
vector `m` on the same points, of any total size.  No pairwise checks are needed: the
polarization of the carry vanishes identically on `K(Λ)`. -/
theorem pairing_basis_criterion (p : Int) (hp : p ≠ 0) (M n1 n2 n3 : Nat)
    (L : Nat → Nat → Nat → Int) (X Y Z : Nat → Nat → Int) (c m : Nat → Int)
    (K : Nat → Nat → Nat → Int) (B : Nat → Nat → Int) (lam : Nat → Int) (R : Nat)
    (hc : ∀ a, a < M → eval n1 n2 n3 L (X a) (Y a) (Z a) = p * c a)
    (hK : AllEntries n1 n2 n3 fun i j k => wtri m X Y Z M i j k = p * K i j k)
    (hspan : ∀ a, a < M → p ∣ m a - ssum (fun r => lam r * B r a) R)
    (hbasis : ∀ r, r < R → p ∣ phi (B r) c M) :
    p ∣ pair n1 n2 n3 L K := by
  rw [carry_pairing_linear p hp M n1 n2 n3 L X Y Z c m K hc hK]
  have h1 := phi_congr p m (fun a => ssum (fun r => lam r * B r a) R) c M hspan
  rw [phi_combination] at h1
  have h2 : p ∣ ssum (fun r => lam r * phi (B r) c M) R :=
    ssum_dvd fun r hr => Int.dvd_trans (hbasis r hr) (Int.dvd_mul_left _ _)
  have := Int.dvd_add h1 h2
  rw [Int.sub_add_cancel] at this
  exact this

end WittCarryDualSieve
