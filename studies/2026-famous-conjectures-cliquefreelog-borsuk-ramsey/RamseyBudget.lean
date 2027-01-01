import RamseyAverage

/- The length of a correction may be bounded by any larger budget. This
   avoids selecting a minimum cost representation of an element. -/

namespace OAI.EuclideanRamsey
variable {s : ℕ} {G H : Type} [Group G] [Group H]

structure Budget (G : Type) [Group G] where
  ok : G → ℝ → Prop
  one : ok 1 0
  mono : ∀ {x a b}, ok x a → a ≤ b → ok x b
  mul : ∀ {x y a b}, ok x a → ok y b → ok (x*y) (a+b)
  inv : ∀ {x a}, ok x a → ok x⁻¹ a
  conj : ∀ g, ∀ {x a}, ok x a → ok (g*x*g⁻¹) a

omit [Group H] in
private theorem avg_bound (K : Budget G) {x : H → G} {B : ℝ}
    (hx : ∀ h, K.ok (x h) B) (L : List H) :
    K.ok (L.map x).prod (L.length * B) := by
  induction L with
  | nil => simpa using K.one
  | cons g L ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    exact K.mul (hx _) ih

private theorem avg_diff (K : Budget G) {x : H → G} {B : ℝ}
    (hx : ∀ g h, K.ok (x g * (x h)⁻¹) B) (L : List H) (a b : H) :
    K.ok ((L.map (fun g => x (g*a))).prod * (L.map (fun g => x (g*b))).prod⁻¹)
      (L.length * B) := by
  induction L with
  | nil => simpa using K.one
  | cons g L ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    convert K.mul (K.conj (x (g*a)) ih) (hx (g*a) (g*b)) using 1
    group

private theorem avg_save (K : Budget G) {x : H → G} {B : ℝ}
    (hx : ∀ g, K.ok (x g) B) (L : List H) (a : H) (ha : a⁻¹ ∈ L) :
    K.ok ((L.map (fun g => x (g*a))).prod * (x 1)⁻¹)
      ((L.length - (1 : ℝ)) * B) := by
  obtain ⟨P,Q,rfl⟩ := List.append_of_mem ha
  rw [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one,
    List.map_append,List.map_cons,List.prod_append,List.prod_cons,inv_mul_cancel]
  have hy (g : H) := hx (g*a)
  convert K.mul (avg_bound K hy P) (K.conj (x 1) (avg_bound K hy Q)) using 1
  · group
  · ring

private def Tolerates (C : Fin s → Budget G) (W : (Fin s → H → G) → ℕ → Prop)
    (w : Fin s → H → G) (m : ℕ) (S : Finset (Fin s)) (δ : ℝ) : Prop :=
  0 < m ∧ W w m ∧ ∀ i, ∃ b : ℝ, 0 < b ∧ (i ∈ S → b ≤ δ) ∧
    ∀ g h, (C i).ok (w i g * (w i h)⁻¹) (b*m)

omit [Group H] in
private theorem avg_right (C : Fin s → Budget G) (W : (Fin s → H → G) → ℕ → Prop)
    (unitW : ∀ x : G, W (fun _ _ => x) 0)
    (mulW : ∀ w z m n, W w m → W z n → W (fun i h => w i h * z i h) (m+n))
    {w : Fin s → H → G} {m : ℕ} {S : Finset (Fin s)} {δ : ℝ}
    (hw : Tolerates C W w m S δ) (x : G) :
    Tolerates C W (fun i h => w i h * x) m S δ := by
  refine ⟨hw.1,mulW _ _ _ _ hw.2.1 (unitW x),fun i => ?_⟩
  obtain ⟨b,hb,hs,ht⟩ := hw.2.2 i
  refine ⟨b,hb,hs,fun g h => ?_⟩
  rw [mul_inv_rev, ← mul_assoc,mul_inv_cancel_right]
  exact ht g h

private theorem avg_all (C : Fin s → Budget G) (W : (Fin s → H → G) → ℕ → Prop)
    (unitW : ∀ x : G, W (fun _ _ => x) 0)
    (mulW : ∀ w z m n, W w m → W z n → W (fun i h => w i h * z i h) (m+n))
    (shiftW : ∀ w m g, W w m → W (fun i h => w i (g*h)) m)
    {w : Fin s → H → G} {m : ℕ} {S : Finset (Fin s)} {δ : ℝ}
    (hw : Tolerates C W w m S δ) (L : List H) (hL : 0 < L.length) :
    Tolerates C W (fun i h => (L.map (fun g => w i (g*h))).prod) (L.length*m) S δ := by
  refine ⟨Nat.mul_pos hL hw.1,average_product W unitW mulW shiftW hw.2.1 L,fun i => ?_⟩
  obtain ⟨b,hb,hs,ht⟩ := hw.2.2 i
  refine ⟨b,hb,hs,fun g h => ?_⟩
  convert avg_diff _ ht L g h using 1
  rw [Nat.cast_mul]
  ring

variable [Fintype H]

private theorem avg_insert (C : Fin s → Budget G) (W : (Fin s → H → G) → ℕ → Prop)
    (unitW : ∀ x : G, W (fun _ _ => x) 0)
    (mulW : ∀ w z m n, W w m → W z n → W (fun i h => w i h * z i h) (m+n))
    (shiftW : ∀ w m g, W w m → W (fun i h => w i (g*h)) m)
    {w : Fin s → H → G} {m : ℕ} {S : Finset (Fin s)} {δ : ℝ}
    (hδ : 0 < δ) (hw : Tolerates C W w m S δ) (i : Fin s) :
    ∃ z n, Tolerates C W z n (insert i S) δ := by
  let L := (Finset.univ : Finset H).toList
  have hL : 0 < L.length := by simpa [L] using (Fintype.card_pos (α := H))
  have hR : (0 : ℝ) < L.length := by exact_mod_cast hL
  let q : ℝ := (L.length - (1 : ℝ)) / L.length
  have hq : q < 1 := (div_lt_iff₀ hR).mpr (by linarith)
  obtain ⟨B,hB,_,hb⟩ := hw.2.2 i
  have contract (k : ℕ) : ∃ z n, Tolerates C W z n S δ ∧
      ∀ g, (C i).ok (z i g) (q^k * B * n) := by
    induction k with
    | zero =>
      refine ⟨_,_,avg_right C W unitW mulW hw (w i 1)⁻¹,fun g => ?_⟩
      simpa only [pow_zero,one_mul] using hb g 1
    | succ k ih =>
      obtain ⟨z,n,hz,ht⟩ := ih
      have hp := avg_all C W unitW mulW shiftW hz L hL
      refine ⟨_,_,avg_right C W unitW mulW hp (z i 1)⁻¹,fun g => ?_⟩
      convert avg_save _ ht L g (by simp [L]) using 1
      rw [Nat.cast_mul, pow_succ]
      have hmul : q * L.length = (L.length : ℝ) - 1 := div_mul_cancel₀ _ hR.ne'
      linear_combination q^k * B * n * hmul
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ/2/B by positivity) hq
  have hk' : q^k * B < δ / 2 := (lt_div_iff₀ hB).mp hk
  obtain ⟨z,n,hz,ht⟩ := contract k
  refine ⟨z,n,hz.1,hz.2.1,fun j => ?_⟩
  by_cases he : j = i
  · subst j
    refine ⟨δ,hδ,fun _ => le_rfl,fun g h => ?_⟩
    apply (C i).mono ((C i).mul (ht g) ((C i).inv (ht h)))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk']) (Nat.cast_nonneg _)
  · obtain ⟨b,hb',hs,hb''⟩ := hz.2.2 j
    exact ⟨b,hb',fun hj => hs ((Finset.mem_insert.mp hj).resolve_left he),hb''⟩

/-- Make the cost of every within-row difference at most an arbitrarily
    small positive multiple of the number of factors. -/
theorem average_budget (C : Fin s → Budget G) (W : (Fin s → H → G) → ℕ → Prop)
    (unitW : ∀ x : G, W (fun _ _ => x) 0)
    (mulW : ∀ w z m n, W w m → W z n → W (fun i h => w i h * z i h) (m+n))
    (shiftW : ∀ w m g, W w m → W (fun i h => w i (g*h)) m)
    {w : Fin s → H → G} {m : ℕ} (hm : 0 < m) (hw : W w m)
    (hb : ∀ i g h, ∃ b, (C i).ok (w i g * (w i h)⁻¹) b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z n, 0 < n ∧ W z n ∧ ∀ i g h, (C i).ok (z i g * (z i h)⁻¹) (δ*n) := by
  have build (S : Finset (Fin s)) : ∃ z n, Tolerates C W z n S δ := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨w,m,hm,hw,fun i => ?_⟩
      choose b h using fun p : H × H => hb i p.1 p.2
      obtain ⟨p,_,hp⟩ := Finset.univ.exists_max_image b Finset.univ_nonempty
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      refine ⟨(|b p| + 1)/m,by positivity,by simp,fun g k => ?_⟩
      apply (C i).mono (h (g,k))
      rw [div_mul_cancel₀ _ hm'.ne']
      exact (hp _ (Finset.mem_univ _)).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    | @insert i S _ ih =>
      obtain ⟨z,n,hz⟩ := ih
      exact avg_insert C W unitW mulW shiftW hδ hz i
  obtain ⟨z,n,hn,hz,ht⟩ := build Finset.univ
  refine ⟨z,n,hn,hz,fun i g h => ?_⟩
  obtain ⟨b,_,hs,hb'⟩ := ht i
  exact (C i).mono (hb' g h) (mul_le_mul_of_nonneg_right (hs (Finset.mem_univ _))
    (Nat.cast_nonneg _))

end OAI.EuclideanRamsey
