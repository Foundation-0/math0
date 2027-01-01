/-
  Branch C gives residues outside sigma_3 ∪ (Tan + sigma_1), for every prime p.

  The mode-1 slices of ALG are I, E₀₁, E₀₂. A decomposition from sigma_3 or Tan + sigma_1 writes
  them as combinations of P, Q, R with P, R of rank ≤ 1 and Q of rank ≤ 2. Multiplying by the
  adjugate of the coefficient matrix shows that all its 2×2 minors vanish mod p, and then the
  minor 1 = I₀₀·(E₀₁)₀₁ − I₀₁·(E₀₁)₀₀ of the slices would vanish too.
-/
import Delta3Lifting.Witness

namespace Delta3Lifting

open Mat

abbrev M3 := Fin 3 → Fin 3 → Int

def det3 (X : M3) : Int :=
  Mat.det ⟨X 0 0, X 0 1, X 0 2, X 1 0, X 1 1, X 1 2, X 2 0, X 2 1, X 2 2⟩

theorem prime_dvd_of_dvd_mul_self {p : Nat} (hp : NatPrime p) {a : Int}
    (h : (p : Int) ∣ a * a) : (p : Int) ∣ a := (prime_dvd_mul hp h).elim id id

theorem det_cong {m : Int} {X Y : Mat} (h : Mat.Cong m X Y) : MEq m (Mat.det X) (Mat.det Y) := by
  have := (Mat.Cong.mul h h.adj).1
  have e : ∀ Z : Mat, (Z * adj Z).a00 = Mat.det Z := by
    intro Z; cases Z; simp only [mul_def, Mat.mul, adj, Mat.det]; grind
  rw [e, e] at this; exact this

/-- the core lemma -/
theorem ALG_not_three_slices {p : Nat} (hp : NatPrime p) (x y z : V3) (P Q R : M3)
    (hP : ∀ j k j' k', P j k * P j' k' = P j k' * P j' k)
    (hR : ∀ j k j' k', R j k * R j' k' = R j k' * R j' k)
    (hQ : det3 Q = 0)
    (H : ∀ i j k, MEq p (ALG i j k) (x i * P j k + y i * Q j k + z i * R j k)) : False := by
  let C : Mat := ⟨x 0, y 0, z 0, x 1, y 1, z 1, x 2, y 2, z 2⟩
  let c := adj C
  let d := Mat.det C
  -- row identities: (adj C)·C = det C · I applied to the slices
  have row : ∀ (c0 c1 c2 : Int) (X : M3) (j k : Fin 3),
      c0 * (x 0 * P j k + y 0 * Q j k + z 0 * R j k) + c1 * (x 1 * P j k + y 1 * Q j k +
        z 1 * R j k) + c2 * (x 2 * P j k + y 2 * Q j k + z 2 * R j k) = d * X j k →
      MEq p (c0 * ALG 0 j k + c1 * ALG 1 j k + c2 * ALG 2 j k) (d * X j k) :=
    fun c0 c1 c2 X j k e => e ▸ MEq.add (MEq.add (MEq.mul_left _ (H 0 j k))
      (MEq.mul_left _ (H 1 j k))) (MEq.mul_left _ (H 2 j k))
  have r0 : ∀ j k, MEq p (c.a00 * ALG 0 j k + c.a01 * ALG 1 j k + c.a02 * ALG 2 j k)
      (d * P j k) := fun j k => row _ _ _ P j k (by simp only [c, d, C, adj, Mat.det]; grind)
  have r1 : ∀ j k, MEq p (c.a10 * ALG 0 j k + c.a11 * ALG 1 j k + c.a12 * ALG 2 j k)
      (d * Q j k) := fun j k => row _ _ _ Q j k (by simp only [c, d, C, adj, Mat.det]; grind)
  have r2 : ∀ j k, MEq p (c.a20 * ALG 0 j k + c.a21 * ALG 1 j k + c.a22 * ALG 2 j k)
      (d * R j k) := fun j k => row _ _ _ R j k (by simp only [c, d, C, adj, Mat.det]; grind)
  have dvd_of_meq_zero : ∀ {a b : Int}, MEq p a b → (p : Int) ∣ b → (p : Int) ∣ a :=
    fun h hb => (h.dvd_iff).2 hb
  have p11 := r0 1 1
  have p22 := r0 2 2
  have p12 := r0 1 2
  have p21 := r0 2 1
  have s11 := r2 1 1
  have s22 := r2 2 2
  have s12 := r2 1 2
  have s21 := r2 2 1
  have q00 := r1 0 0
  have q01 := r1 0 1
  have q02 := r1 0 2
  have q10 := r1 1 0
  have q11 := r1 1 1
  have q12 := r1 1 2
  have q20 := r1 2 0
  have q21 := r1 2 1
  have q22 := r1 2 2
  have z0 := r0 0 2
  have z1 := r1 0 2
  have z2 := r2 0 2
  have h000 := H 0 0 0
  have h101 := H 1 0 1
  have h001 := H 0 0 1
  have h100 := H 1 0 0
  simp [ALG] at p11 p22 p12 p21 s11 s22 s12 s21
  simp [ALG] at q00 q01 q02 q10 q11 q12 q20 q21 q22
  simp [ALG] at z0 z1 z2 h000 h101 h001 h100
  -- column 0 of adj C vanishes mod p
  have hc00 : (p : Int) ∣ c.a00 := by
    have m := MEq.sub (MEq.mul p11 p22) (MEq.mul p12 p21)
    have e : d * P 1 1 * (d * P 2 2) - d * P 1 2 * (d * P 2 1) = 0 := by
      have := hP 1 1 2 2; grind
    rw [e] at m
    exact prime_dvd_of_dvd_mul_self hp (dvd_of_meq_zero m ⟨0, by grind⟩ |> fun h =>
      by obtain ⟨t, ht⟩ := h; exact ⟨t, by grind⟩)
  have hc20 : (p : Int) ∣ c.a20 := by
    have m := MEq.sub (MEq.mul s11 s22) (MEq.mul s12 s21)
    have e : d * R 1 1 * (d * R 2 2) - d * R 1 2 * (d * R 2 1) = 0 := by
      have := hR 1 1 2 2; grind
    rw [e] at m
    exact prime_dvd_of_dvd_mul_self hp (dvd_of_meq_zero m ⟨0, by grind⟩ |> fun h =>
      by obtain ⟨t, ht⟩ := h; exact ⟨t, by grind⟩)
  have hc10 : (p : Int) ∣ c.a10 := by
    have hm : Mat.Cong p ⟨c.a10, c.a11, c.a12, 0, c.a10, 0, 0, 0, c.a10⟩
        ⟨d * Q 0 0, d * Q 0 1, d * Q 0 2, d * Q 1 0, d * Q 1 1, d * Q 1 2, d * Q 2 0,
          d * Q 2 1, d * Q 2 2⟩ :=
      ⟨q00, q01, q02, q10, q11, q12, q20, q21, q22⟩
    have m := det_cong hm
    have e1 : Mat.det ⟨d * Q 0 0, d * Q 0 1, d * Q 0 2, d * Q 1 0, d * Q 1 1, d * Q 1 2,
        d * Q 2 0, d * Q 2 1, d * Q 2 2⟩ = 0 := by
      unfold det3 at hQ; simp only [Mat.det] at hQ ⊢; grind
    have e2 : Mat.det ⟨c.a10, c.a11, c.a12, 0, c.a10, 0, 0, 0, c.a10⟩ =
        c.a10 * (c.a10 * c.a10) := by simp only [Mat.det]; grind
    rw [e1, e2] at m
    have h3 : (p : Int) ∣ c.a10 * (c.a10 * c.a10) := by
      obtain ⟨t, ht⟩ := m; exact ⟨t, by grind⟩
    rcases prime_dvd_mul hp h3 with h | h
    · exact h
    · exact prime_dvd_of_dvd_mul_self hp h
  -- hence det C ≡ 0
  have hd : (p : Int) ∣ d := by
    have e : d = x 0 * c.a00 + y 0 * c.a10 + z 0 * c.a20 := by
      simp only [c, d, C, adj, Mat.det]; grind
    rw [e]
    exact Int.dvd_add (Int.dvd_add (dvd_mul_l hc00 _) (dvd_mul_l hc10 _)) (dvd_mul_l hc20 _)
  -- column 2 of adj C vanishes mod p
  have hc02 : (p : Int) ∣ c.a02 := dvd_of_meq_zero z0 (dvd_mul_r hd _)
  have hc12 : (p : Int) ∣ c.a12 := dvd_of_meq_zero z1 (dvd_mul_r hd _)
  have hc22 : (p : Int) ∣ c.a22 := dvd_of_meq_zero z2 (dvd_mul_r hd _)
  -- the slice minor 1 would vanish
  have m := MEq.sub (MEq.mul h000 h101) (MEq.mul h001 h100)
  have e : (x 0 * P 0 0 + y 0 * Q 0 0 + z 0 * R 0 0) * (x 1 * P 0 1 + y 1 * Q 0 1 + z 1 * R 0 1) -
      (x 0 * P 0 1 + y 0 * Q 0 1 + z 0 * R 0 1) * (x 1 * P 0 0 + y 1 * Q 0 0 + z 1 * R 0 0) =
      c.a22 * (P 0 0 * Q 0 1 - P 0 1 * Q 0 0) - c.a12 * (P 0 0 * R 0 1 - P 0 1 * R 0 0) +
        c.a02 * (Q 0 0 * R 0 1 - Q 0 1 * R 0 0) := by
    simp only [c, C, adj]; grind
  rw [e] at m
  have h1 := dvd_of_meq_zero m (Int.dvd_add (Int.dvd_sub (dvd_mul_r hc22 _) (dvd_mul_r hc12 _))
    (dvd_mul_r hc02 _))
  exact not_prime_dvd_one hp (by obtain ⟨t, ht⟩ := h1; exact ⟨t, by grind⟩)

theorem ALG_not_sigma3 {p : Nat} (hp : NatPrime p) : ¬ Sigma3 (p : Int) ALG := by
  intro ⟨u₁, v₁, w₁, u₂, v₂, w₂, u₃, v₃, w₃, hc⟩
  exact ALG_not_three_slices hp u₁ u₂ u₃ (fun j k => v₁ j * w₁ k) (fun j k => v₂ j * w₂ k)
    (fun j k => v₃ j * w₃ k) (fun j k j' k' => by grind) (fun j k j' k' => by grind)
    (by simp only [det3, Mat.det]; grind)
    (fun i j k => (hc i j k).trans (MEq.of_eq (by grind)))

theorem ALG_not_tanP1 {p : Nat} (hp : NatPrime p) : ¬ TanP1 (p : Int) ALG := by
  intro ⟨u, v, w, a, b, c, d, e, f, hc⟩
  exact ALG_not_three_slices hp a u d (fun j k => v j * w k) (fun j k => b j * w k + v j * c k)
    (fun j k => e j * f k) (fun j k j' k' => by grind) (fun j k j' k' => by grind)
    (by simp only [det3, Mat.det]; grind)
    (fun i j k => (hc i j k).trans (MEq.of_eq (by grind)))

/-- **Branch C is genuinely new (every prime p).** ALG is a Delta = 3 residue modulo p², but it
lies neither in sigma_3 (Branch A) nor in Tan + sigma_1 (Branch B). -/
theorem branchC_genuinely_new {p : Nat} (hp : NatPrime p) :
    Reach3 (p : Int) ALG ∧ ¬ Sigma3 (p : Int) ALG ∧ ¬ TanP1 (p : Int) ALG :=
  ⟨ALG_reach3 p, ALG_not_sigma3 hp, ALG_not_tanP1 hp⟩

end Delta3Lifting
