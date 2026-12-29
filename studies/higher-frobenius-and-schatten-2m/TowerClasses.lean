import Density

namespace Higher

def entry (q : Poly) (i : Nat) : Int := q[i]?.getD 0

def expand (p : Nat) (c : Int) (q : Poly) : Coeff := fun i =>
  if i = 1 then c else if p ∣ i then entry q (i/p) else 0

theorem recover {p : Nat} (hp : IsPrime p) (c : Int) (q : Poly) :
    tower p (expand p c q) = entry q := by
  funext j
  have he : j*p ≠ 1 := by
    cases j with
    | zero => simp
    | succ j => rw [Nat.succ_mul]; have := hp.1; omega
  have hd : p ∣ j*p := ⟨j,Nat.mul_comm ..⟩
  simp only [tower,expand,he,hd,↓reduceIte,Nat.mul_div_cancel _ (prime_pos hp)]

theorem list_value {n : Nat} (q : Poly) (h : q.length = n+1) (x : Int) :
    value n (entry q) x = eval q x := by
  have step : ∀ m a (r : Poly),
      value (m+1) (entry (a::r)) x = a + x*value m (entry r) x := by
    intro m a r
    induction m with
    | zero =>
      rw [value_succ,value_zero,value_zero]
      simp [entry,Int.pow_succ,Int.mul_comm]
    | succ m ih =>
      rw [value_succ,ih,value_succ]
      have e : entry (a::r) (m+1+1) = entry r (m+1) := by simp [entry]
      rw [e,Int.pow_succ x (m+1)]
      grind
  induction n generalizing q with
  | zero =>
    cases q with
    | nil => simp at h
    | cons a r =>
      have hr : r = [] := by simpa using h
      subst r
      simp [value_zero,entry,eval]
  | succ n ih =>
    cases q with
    | nil => simp at h
    | cons a r => rw [step,ih r (by simpa using h), eval]

theorem expanded_iff {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) (q : Poly)
    (hq : q.length = k+1) {c : Int} (hc : ¬ (p:Int) ∣ c) :
    (Derivative p (k*p) (expand p c q) c ∧
      ∀ x : Int, ¬ (p:Int) ∣ value (k*p) (expand p c q) x) ↔
    safe p p (fun x => eval q x+c*x) = 1 := by
  have hl : Mod p (expand p c q 1) c := by
    rw [show expand p c q 1 = c by simp [expand]]
    exact Mod.refl ..
  have hs : Sparse p (k*p) (expand p c q) := by
    intro i hi _ hn
    simp [expand,hn,show i ≠ 1 by omega]
  rw [classification hp hk,and_iff_right hc,and_iff_right hl,and_iff_right hs,safe_iff]
  unfold Pass reduced
  simp only [recover hp,list_value q hq]

theorem strings_last (p n : Nat) (F : Poly → Int) :
    strings p (n+1) F = sumI p (fun i => strings p n (fun q => F (q++[(i:Int)]))) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [strings,ih]
    rfl

theorem pad_zero (q : Poly) (x : Int) : eval (q++[0]) x = eval q x := by
  induction q with
  | nil => simp [eval]
  | cons a q ih => simp [eval,ih]

/-- Require the last coefficient to be one of 1,...,p-1. -/
def fullDegree (p k : Nat) (c : Int) :=
  sumI (p-1) (fun i => strings p k (fun q =>
    safe p p (fun x => eval (q++[(i:Int)+1]) x + c*x)))

theorem full_degree_count {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) (c : Int) :
    fullDegree p (k+1) c = number p (k+2) p - number p (k+1) p := by
  have h : fixedSlope p (k+1) c = fixedSlope p k c + fullDegree p (k+1) c := by
    unfold fixedSlope fullDegree
    rw [strings_last]
    have hh : ∀ f : Coeff, sumI p f = f 0 + sumI (p-1) (fun i => f (i+1)) := by
      intro f
      have H := sum_head (p-1) f
      rw [Nat.sub_add_cancel (prime_pos hp)] at H
      exact H
    rw [hh]
    simp only [Int.natCast_zero,Int.natCast_succ,pad_zero]
  rw [slope_count hp (by omega),slope_count hp hk] at h
  change number p (k+2) p = number p (k+1) p + fullDegree p (k+1) c at h
  omega

theorem small_densities :
    number 2 3 2 = 2 ∧ number 3 3 3 = 8 ∧ number 5 3 5 = 44 ∧ number 5 4 5 = 204 := by
  decide +kernel

/-- At p = 3 both candidates avoid zero. Only the first has a unit at degree six. -/
theorem top_boundary :
    safe 3 3 (fun x => eval [1,1,2] x+x) = 1 ∧
    safe 3 3 (fun x => eval [1,2,3] x+x) = 1 ∧
    pValDiv 3 0 (entry [1,1,2] 2) ∧ pValDiv 3 1 (entry [1,2,3] 2) := by
  unfold pValDiv
  decide +kernel

end Higher
