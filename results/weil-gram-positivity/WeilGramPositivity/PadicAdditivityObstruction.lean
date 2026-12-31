/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import Init

namespace WeilGramPositivity.Padic

abbrev Triple := Int × Int × Int

/-- Change from the basis 1, X, X(X-p) to 1, X, X². -/
def monomial (p : Int) (v : Triple) : Triple := (v.1, v.2.1-p*v.2.2, v.2.2)

def eval (p : Int) (v : Triple) : Triple :=
  let (a,b,c) := v
  (a, a+p*b+p*p*c, a+2*p*b+4*p*p*c)

def differences (v : Triple) : Triple :=
  let (a,b,c) := v
  (a, b-a, c-2*b+a)

def recover (v : Triple) : Triple :=
  let (a,b,c) := v
  (a, a+b, a+2*b+c)

theorem inverse_changes (p : Int) (v : Triple) :
    monomial (-p) (monomial p v) = v ∧ monomial p (monomial (-p) v) = v ∧
    recover (differences v) = v ∧ differences (recover v) = v := by
  obtain ⟨a,b,c⟩ := v
  simp only [monomial,differences,recover,Prod.mk.injEq]
  grind

theorem diagonal (p a b c : Int) :
    differences (eval p (monomial p (a,b,c))) = (a,p*b,2*p*p*c) := by
  simp only [monomial,differences,eval,Prod.mk.injEq]
  grind

/-- For odd p, 2 has an explicit inverse even at depth two. -/
theorem unit_two (p : Int) (odd : p%2 = 1) :
    ∃ u : Int, 2*u-1 = p*p := by
  obtain ⟨k,hk⟩ : ∃ k, p = 2*k+1 := ⟨p/2, by omega⟩
  exact ⟨2*k*k+2*k+1,by grind⟩

/-- In difference coordinates an output is in the image modulo d when
each coordinate agrees modulo d with an evaluated triple. -/
def inImage (p d : Int) (v : Triple) :=
  ∃ t : Triple, let w := differences (eval p t)
                d ∣ v.1-w.1 ∧ d ∣ v.2.1-w.2.1 ∧ d ∣ v.2.2-w.2.2

theorem image_criterion (p d : Int) (hd : p ∣ d) (hd' : d ∣ p*p) (x y z : Int) :
    inImage p d (x,y,z) ↔ p ∣ y ∧ d ∣ z := by
  constructor
  · rintro ⟨t,h⟩
    simp only [differences,eval] at h
    have hy := Int.dvd_trans hd h.2.1
    have e : t.1+p*t.2.1+p*p*t.2.2-t.1 = p*(t.2.1+p*t.2.2) := by grind
    rw [e] at hy
    have hz := h.2.2
    have f : t.1+2*p*t.2.1+4*p*p*t.2.2-2*(t.1+p*t.2.1+p*p*t.2.2)+t.1 =
        p*p*(2*t.2.2) := by grind
    rw [f] at hz
    constructor
    · simpa using Int.dvd_add hy (Int.dvd_mul_right p (t.2.1+p*t.2.2))
    · simpa using Int.dvd_add hz (Int.dvd_trans hd' (Int.dvd_mul_right (p*p) (2*t.2.2)))
  · rintro ⟨⟨b,rfl⟩,hz⟩
    refine ⟨monomial p (x,b,0),?_⟩
    simp [diagonal,hz]

theorem depth_one (p x y z : Int) :
    inImage p p (x,y,z) ↔ p ∣ y ∧ p ∣ z :=
  image_criterion p p (Int.dvd_refl _) (Int.dvd_mul_right _ _) x y z

theorem depth_two (p x y z : Int) :
    inImage p (p*p) (x,y,z) ↔ p ∣ y ∧ p*p ∣ z :=
  image_criterion p (p*p) (Int.dvd_mul_right _ _) (Int.dvd_refl _) x y z

/-- Exponent of p in the factor a, truncated at depth one or two. -/
def loss (p : Int) (n : Nat) (a : Int) :=
  if p ∣ a then if n = 1 then 1 else if p*p ∣ a then 2 else 1 else 0

def smithLoss (p : Int) (n : Nat) := loss p n 1 + loss p n p + loss p n (2*p*p)
def pairLoss (p : Int) (n : Nat) := loss p n (p-0) + loss p n (2*p-0) + loss p n (2*p-p)

theorem nonadditive (p : Int) (hp : 2 < p) :
    (loss p 2 1, loss p 2 p, loss p 2 (2*p*p)) = (0,1,2) ∧
    (smithLoss p 1, smithLoss p 2) = (2,3) ∧ (pairLoss p 1, pairLoss p 2) = (3,3) := by
  have one : ¬ p ∣ 1 := fun h => by have := Int.le_of_dvd (by decide) h; omega
  have two : ¬ p ∣ 2 := fun h => by have := Int.le_of_dvd (by decide) h; omega
  have nz : p ≠ 0 := by omega
  have a : ¬ p*p ∣ p := by
    have := (not_congr (Int.mul_dvd_mul_iff_left (c := 1) (b := p) nz)).mpr one
    simpa using this
  have b : ¬ p*p ∣ 2*p := by
    rw [Int.mul_comm 2]
    exact (not_congr (Int.mul_dvd_mul_iff_left nz)).mpr two
  have c : p*p ∣ 2*p*p := by rw [Int.mul_assoc]; exact Int.dvd_mul_left _ _
  have e : 2*p-p = p := by omega
  simp [smithLoss,pairLoss,loss,one,a,b,c,e,Int.dvd_mul_left]

/-- The two residues label cosets. Every pair in [0,p) × [0,d) occurs,
so there are p*d cosets. -/
def label (p d : Int) (v : Triple) := (v.2.1 % p, v.2.2 % d)

theorem same_label (p d : Int) (h : p ∣ d) (k : d ∣ p*p) (u v : Triple) :
    label p d u = label p d v ↔
      inImage p d (u.1-v.1,u.2.1-v.2.1,u.2.2-v.2.2) := by
  rw [image_criterion p d h k]
  simp only [label,Prod.mk.injEq,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.dvd_iff_emod_eq_zero]

theorem label_range (p d : Int) (hp : 0 < p) (hd : 0 < d) (y z : Int) :
    (∃ v, label p d v = (y,z)) ↔ (0 ≤ y ∧ y < p) ∧ (0 ≤ z ∧ z < d) := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp⟩,
      Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hd⟩
  · rintro ⟨⟨a,b⟩,c,e⟩
    exact ⟨(0,y,z),Prod.ext (Int.emod_eq_of_lt a b) (Int.emod_eq_of_lt c e)⟩

theorem separated (p d : Int) (odd : p%2 = 1) (h : d ∣ p*p) (x y z : Int) :
    inImage 1 d (x,y,z) := by
  obtain ⟨u,hu⟩ := unit_two p odd
  refine ⟨monomial 1 (x,y,u*z),?_⟩
  simp only [diagonal,Int.one_mul,Int.mul_one,Int.sub_self]
  have e : z-2*(u*z) = p*p*(-z) := by grind
  rw [e]
  exact ⟨Int.dvd_zero _,Int.dvd_zero _,Int.dvd_trans h (Int.dvd_mul_right _ _)⟩

end WeilGramPositivity.Padic
