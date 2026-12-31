import IntegerPolynomials

/-! Formal derivatives, residue functions and top divided differences have different jobs. -/
namespace Higher

abbrev Coeff := Nat → Int

def polynomial : Nat → Coeff → Poly
  | 0, a => [a 0]
  | n+1, a => addPoly (polynomial n a) (scalePoly (a (n+1)) (polyPowX (n+1)))

abbrev value (n : Nat) (a : Coeff) (x : Int) := eval (polynomial n a) x

theorem value_zero (a : Coeff) (x : Int) : value 0 a x = a 0 := eval_const _ _

theorem value_succ (n : Nat) (a : Coeff) (x : Int) :
    value (n+1) a x = value n a x + a (n+1)*x^(n+1) := by
  simp only [value,polynomial,eval_add,eval_scale,eval_polyPowX]

def Mod (p : Nat) (x y : Int) := (p:Int) ∣ x-y

theorem Mod.refl (p : Nat) (x : Int) : Mod p x x := ⟨0,by simp⟩

theorem Mod.trans {p : Nat} {x y z : Int} (h : Mod p x y) (g : Mod p y z) :
    Mod p x z := by
  have e := Int.dvd_add h g
  rwa [show x-y+(y-z) = x-z by omega] at e

theorem Mod.add {p : Nat} {x y u v : Int} (h : Mod p x y) (g : Mod p u v) :
    Mod p (x+u) (y+v) := by
  have e := Int.dvd_add h g
  rwa [show x-y+(u-v) = x+u-(y+v) by omega] at e

theorem Mod.mul {p : Nat} {x y u v : Int} (h : Mod p x y) (g : Mod p u v) :
    Mod p (x*u) (y*v) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i*u+y*j, by grind⟩

theorem Mod.pow {p : Nat} {x y : Int} (h : Mod p x y) (d : Nat) :
    Mod p (x^d) (y^d) := by
  induction d with
  | zero => rw [Int.pow_zero,Int.pow_zero]; exact Mod.refl ..
  | succ d ih => rw [Int.pow_succ,Int.pow_succ]; exact ih.mul h

theorem Mod.dvd {p : Nat} {x y : Int} (h : Mod p x y) : (p:Int) ∣ x ↔ (p:Int) ∣ y := by
  constructor
  · intro hx
    have e := Int.dvd_sub hx h
    rwa [show x-(x-y) = y by omega] at e
  · intro hy
    have e := Int.dvd_add h hy
    rwa [show x-y+y = x by omega] at e

theorem Mod.eval_poly {p : Nat} {x y : Int} (h : Mod p x y) (f : Poly) :
    Mod p (eval f x) (eval f y) := by
  unfold Mod
  rw [eval_divDiffPoly]
  exact Int.dvd_mul_of_dvd_left h

/-- A nonzero constant formal derivative modulo p. -/
def Derivative (p d : Nat) (a : Coeff) (c : Int) :=
  1 ≤ d ∧ ¬ (p:Int) ∣ c ∧ Mod p (a 1) c ∧
    ∀ i, 2 ≤ i → i ≤ d → (p:Int) ∣ (i:Int)*a i

def Sparse (p d : Nat) (a : Coeff) :=
  ∀ i, 2 ≤ i → i ≤ d → ¬ p ∣ i → (p:Int) ∣ a i

theorem derivative_iff {p d : Nat} (hp : IsPrime p) (a : Coeff) (c : Int) :
    Derivative p d a c ↔ 1 ≤ d ∧ ¬ (p:Int) ∣ c ∧ Mod p (a 1) c ∧ Sparse p d a := by
  constructor
  · rintro ⟨hd,hc,hl,H⟩
    refine ⟨hd,hc,hl,fun i hi hid hn => ?_⟩
    exact (prime_dvd_mul_int hp (H i hi hid)).resolve_left (fun h => hn (Int.ofNat_dvd.mp h))
  · rintro ⟨hd,hc,hl,H⟩
    refine ⟨hd,hc,hl,fun i hi hid => ?_⟩
    by_cases hm : p ∣ i
    · exact Int.dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hm)
    · exact Int.dvd_mul_of_dvd_right (H i hi hid hm)

def tower (p : Nat) (a : Coeff) : Coeff := fun j => a (j*p)

def reduced (p k : Nat) (a : Coeff) (c x : Int) := value k (tower p a) x + c*x

theorem skip_terms {p l n : Nat} {a : Coeff} (hl : l ≤ n)
    (h : ∀ i, l < i → i ≤ n → (p:Int) ∣ a i) (x : Int) :
    Mod p (value n a x) (value l a x) := by
  induction n with
  | zero => obtain rfl : l = 0 := (by omega); exact Mod.refl ..
  | succ n ih =>
    by_cases e : l = n+1
    · subst l; exact Mod.refl ..
    rw [value_succ]
    apply Mod.trans _ (ih (by omega) (fun i u v => h i u (by omega)))
    unfold Mod
    rw [show ∀ u v : Int, u+v-u = v by intros; omega]
    exact Int.dvd_mul_of_dvd_left (h _ (by omega) (by omega))

theorem block_step {p k : Nat} (hp : IsPrime p) {a : Coeff}
    (hs : Sparse p ((k+1)*p) a) (x : Int) :
    Mod p (value ((k+1)*p) a x)
      (value (max 1 (k*p)) a x + tower p a (k+1)*x^(k+1)) := by
  have h₂ := hp.1
  have e : (k+1)*p = k*p+p := Nat.succ_mul _ _
  have hpos : 0 < (k+1)*p := by omega
  have hm : max 1 (k*p) ≤ (k+1)*p-1 := by omega
  have hi : ∀ i, max 1 (k*p) < i → i ≤ (k+1)*p-1 → (p:Int) ∣ a i := by
    intro i u v
    apply hs i (by omega) (by omega)
    rintro ⟨j,rfl⟩
    rcases Nat.lt_or_ge k j with hj|hj
    · have : (k+1)*p ≤ j*p := Nat.mul_le_mul_right p hj
      rw [Nat.mul_comm p j] at v
      omega
    · have : j*p ≤ k*p := Nat.mul_le_mul_right p hj
      rw [Nat.mul_comm p j] at u
      omega
  have hf : Mod p (x^((k+1)*p)) (x^(k+1)) := by
    rw [Nat.mul_comm, Int.pow_mul]
    exact Mod.pow (fermat_little_int hp x) _
  have ht : value ((k+1)*p) a x = value ((k+1)*p-1) a x +
      tower p a (k+1) * x^((k+1)*p) := by
    have H := value_succ ((k+1)*p-1) a x
    rw [Nat.sub_add_cancel hpos] at H
    exact H
  rw [ht]
  exact (skip_terms hm hi x).add ((Mod.refl ..).mul hf)

theorem reduce_value {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) {a : Coeff} {c : Int}
    (hs : Sparse p (k*p) a) (hc : Mod p (a 1) c) (x : Int) :
    Mod p (value (k*p) a x) (reduced p k a c x) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have H : Mod p (value (max 1 (k*p)) a x) (reduced p k a c x) := by
      by_cases he : k = 0
      · subst k
        simp only [Nat.zero_mul, Nat.max_eq_left (Nat.zero_le 1), reduced, value_succ,value_zero,
          Int.pow_succ,Int.pow_zero,Int.one_mul,tower]
        exact (Mod.refl ..).add (hc.mul (Mod.refl ..))
      have hkp := Nat.mul_le_mul_right p (show 1 ≤ k by omega)
      rw [Nat.one_mul] at hkp
      rw [Nat.max_eq_right (by have := hp.1; omega : 1 ≤ k*p)]
      exact ih (by omega) (fun i hi hd => hs i hi (by rw [Nat.succ_mul]; omega))
    apply (block_step hp hs x).trans
    unfold reduced at *
    rw [value_succ k,Int.add_right_comm]
    exact H.add (Mod.refl ..)


def Pass (p k : Nat) (a : Coeff) (c : Int) :=
  ∀ r : Nat, r < p → ¬ (p:Int) ∣ reduced p k a c r

theorem residue {p : Nat} (hp : 0 < p) (x : Int) :
    ∃ r : Nat, r < p ∧ Mod p x r := by
  have hn := Int.emod_nonneg x (by omega : (p:Int) ≠ 0)
  have hl := Int.emod_lt_of_pos x (by omega : (0:Int) < p)
  refine ⟨(x % (p:Int)).toNat,by omega,x/(p:Int),?_⟩
  have := Int.emod_add_mul_ediv x p
  omega

theorem classification {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) (a : Coeff) (c : Int) :
    (Derivative p (k*p) a c ∧ ∀ x : Int, ¬ (p:Int) ∣ value (k*p) a x) ↔
    (¬ (p:Int) ∣ c) ∧ Mod p (a 1) c ∧ Sparse p (k*p) a ∧ Pass p k a c := by
  rw [derivative_iff hp]
  constructor
  · rintro ⟨⟨_,hc,hl,hs⟩,h⟩
    exact ⟨hc,hl,hs,fun r _ e => h r ((reduce_value hp hk hs hl r).dvd.mpr e)⟩
  · rintro ⟨hc,hl,hs,h⟩
    refine ⟨⟨Nat.mul_pos hk (prime_pos hp),hc,hl,hs⟩,?_⟩
    intro x e
    obtain ⟨r,hr,hxr⟩ := residue (prime_pos hp) x
    exact h r hr (((hxr.eval_poly (polynomial (k*p) a)).trans (reduce_value hp hk hs hl r)).dvd.mp e)

theorem sum_constraint {p k : Nat} (hp : IsPrime p) {a : Coeff} {c : Int}
    (h : Pass p k a c) : ¬ (p:Int) ∣ a 0 + sumI k (fun i => a ((i+1)*p)) + c := by
  have e : ∀ j, value j (tower p a) 1 = a 0 + sumI j (fun i => a ((i+1)*p)) := by
    intro j
    induction j with
    | zero => simp [value_zero,tower,sumI]
    | succ j ih => simp [value_succ,ih,Int.one_pow,tower,sumI,Int.add_assoc]
  have H := h 1 hp.1
  simpa only [reduced,Int.natCast_one,e,Int.mul_one] using H

theorem sum_insufficient :
    (∀ i : Nat, i < 5 → ¬ (5:Int) ∣ 1+(i:Int)+(i:Int)^2) ∧
      (5:Int) ∣ 1+(3:Int)+3*3+(-2)*3^2 := by
  constructor
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
  · decide

theorem below_order {m d : Nat} (h : m < d) (a nodes : Coeff) :
    divDiff d nodes (polynomial m a) = 0 := by
  induction m with
  | zero => exact divDiff_of_len_le (by simp only [polynomial,List.length_cons,List.length_nil]; omega)
  | succ m ih =>
    rw [polynomial,divDiff_add,divDiff_scale,ih (by omega)]
    have len : ∀ i, (polyPowX i).length = i+1 := by
      intro i
      induction i with
      | zero => rfl
      | succ i hi => simp [polyPowX,hi]
    rw [divDiff_of_len_le (f := polyPowX (m+1)) (by rw [len]; omega)]
    simp

theorem top_difference (d : Nat) (a nodes : Coeff) :
    divDiff d nodes (polynomial d a) = a d := by
  cases d with
  | zero => exact value_zero _ _
  | succ d =>
    rw [polynomial,divDiff_add,divDiff_scale,below_order (Nat.lt_succ_self d),divDiff_polyPowX_eq]
    simp

theorem determinant_exact (d : Nat) (a nodes : Coeff) :
    det (d+1) (vandermondeMat d nodes (value d a)) = vandermondeProd d nodes * a d := by
  unfold value
  rw [vandermonde_divDiff_identity,top_difference]

theorem determinant_val {p k v e : Nat} (hp : IsPrime p) {a nodes : Coeff}
    (hv : pValDiv p v (vandermondeProd (k*p) nodes)) (he : pValDiv p e (a (k*p))) :
    pValDiv p (v+e) (det (k*p+1) (vandermondeMat (k*p) nodes (value (k*p) a))) := by
  rw [determinant_exact]
  exact pValDiv_mul hp hv he

def perturb (p W : Nat) (U : Int) (G Q : Poly) : Poly :=
  scalePoly ((p:Int)^W) (addPoly (scalePoly U G) (scalePoly p Q))

theorem perturbed_determinant (p k W : Nat) (U : Int) (a nodes : Coeff) (Q : Poly) :
    det (k*p+1) (vandermondeMat (k*p) nodes (eval (perturb p W U (polynomial (k*p) a) Q))) =
    vandermondeProd (k*p) nodes * ((p:Int)^W * (U*a (k*p) + p*divDiff (k*p) nodes Q)) := by
  simp only [vandermonde_divDiff_identity,perturb,divDiff_scale,divDiff_add,top_difference]

theorem perturbed_val_iff {p k W v : Nat} (hp : IsPrime p) {U : Int} (hu : ¬ (p:Int) ∣ U)
    {a nodes : Coeff} (Q : Poly) (hv : pValDiv p v (vandermondeProd (k*p) nodes)) :
    pValDiv p (v+W) (det (k*p+1)
      (vandermondeMat (k*p) nodes (eval (perturb p W U (polynomial (k*p) a) Q)))) ↔
    ¬ (p:Int) ∣ a (k*p) := by
  rw [perturbed_determinant]
  let s := U*a (k*p) + p*divDiff (k*p) nodes Q
  have h : Mod p s (U*a (k*p)) := ⟨divDiff (k*p) nodes Q,by unfold s; omega⟩
  constructor
  · intro H hd
    obtain ⟨u,he,hn⟩ := (pValDiv_iff_unit hp).mp hv
    obtain ⟨z,hz,nz⟩ := (pValDiv_iff_unit hp).mp H
    apply nz
    have e : u*s = z := by
      apply pow_cancel_dvd (prime_pos hp) (e := v+W)
      rw [← hz,he,Int.pow_add]
      unfold s
      grind
    rw [← e]
    exact Int.dvd_mul_of_dvd_right (h.dvd.mpr (Int.dvd_mul_of_dvd_right hd))
  · intro hd
    exact pValDiv_mul hp hv ((pValDiv_iff_unit hp).mpr
      ⟨s,rfl,fun t => prime_not_dvd_mul hp hu hd (h.dvd.mp t)⟩)

end Higher
