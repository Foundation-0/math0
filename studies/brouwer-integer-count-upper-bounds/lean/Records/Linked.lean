import Records.Dual
namespace Bounds

/- A parent with e rows has p one-column extensions. Their sizes sum to y*e.
A quadratic bound in the parent size links the two incidence moments. -/
structure Link where
  a : Nat
  b : Nat
  u : Int
  v : Int
  z : Nat

def tangentVal (p y : Nat) (e t : Int) : Int := (2*t+1)*y*e - (p:Int)*t*(t+1)
def good (R : Link) (p y : Nat) (e t : Int) : Prop :=
  (R.b:Int)*e*e + R.u*e + R.v ≤ (R.a:Int)*tangentVal p y e t

def lawful (R : Link) (p y : Nat) : Bool :=
  let g := (R.a:Int)*y*y - (R.b:Int)*p
  decide (0 < p) && decide (0 ≤ g) && decide (R.u*p ≤ g*(2*R.z+(p:Int))) &&
  (List.range (R.z+p)).all fun e =>
    decide ((R.b:Int)*e*e + R.u*e + R.v ≤
      (R.a:Int)*tangentVal p y e ((e*y/p : Nat) : Int))

theorem extendLaw {R : Link} {p y : Nat} (h : lawful R p y = true) (m : Nat) :
    ∃ t, good R p y m t := by
  simp only [lawful,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨hp,hg⟩,hz⟩,hb⟩ := h
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < R.z+p
    · exact ⟨_,hb m hm⟩
    · let e := m-p
      obtain ⟨t,ht⟩ := ih e (by omega)
      have he : m = e+p := by omega
      have hx := Int.mul_le_mul_of_nonneg_left
        (show 2*(R.z:Int)+p ≤ 2*(e:Int)+p by omega) hg
      have hd := Int.le_trans hz hx
      have hs : 0 ≤ (p:Int)*(((R.a:Int)*y*y-(R.b:Int)*p)*(2*(e:Int)+p)-R.u*p) :=
        Int.mul_nonneg (by omega) (by omega)
      refine ⟨t+y,?_⟩
      rw [he,Int.natCast_add]
      unfold good tangentVal at ht ⊢
      grind

def pairKernel (R : Link) (k : Nat) (cs : List Col) : Mat := fun i j =>
  (R.a:Int)*contain (k+1) cs i j - (R.b:Int)*contain k cs i j

theorem splitE (L : List Nat) (a : Vec) (F G : Mat) :
    E L a (fun i j => F i j - G i j) = E L a F - E L a G := by
  simp only [E, Int.mul_sub, sminus]

theorem pairStep (R : Link) (k : Nat) (cs : List Col) (i j : Nat) :
    pairKernel R (k+1) cs i j = S (pick cs) (fun p =>
      (hit p.1 1 i * hit p.1 1 j) * pairKernel R k p.2 i j) := by
  unfold pairKernel
  rw [containStep cs i j (k+1),containStep cs i j k,← sscale,← sscale,← sminus]
  apply sc
  intro p _
  grind

theorem linked (R : Link) (k : Nat) (L : List Nat) (a : Vec) (cs : List Col) (w : Nat)
    (hk : k < w) (ha : ∀ i ∈ L, 0 ≤ a i)
    (hw : ∀ i ∈ L, a i ≠ 0 → wt cs i = w) (hr : lawful R (cs.length-k) (w-k) = true) :
    R.u * (fall w k * S L a) + R.v * fall cs.length k ≤ E L a (pairKernel R k cs) := by
  induction k generalizing a cs w with
  | zero =>
    obtain ⟨t,ht⟩ := extendLaw hr (S L a).toNat
    rw [Int.toNat_of_nonneg (unpos ha)] at ht
    have hi := incidence 1 L a t cs
    have he : S L (fun i => a i * fall (wt cs i) 1) = (w:Int)*S L a := by
      rw [← sscale]
      apply sc
      intro i hi
      by_cases hf : a i = 0
      · simp [hf]
      · simp [hw i hi hf,fall,Int.mul_comm]
    rw [he] at hi
    simp only [fall,Int.mul_one] at hi
    unfold pairKernel
    rw [splitE,escale,escale]
    change R.u * (1*S L a) + R.v*1 ≤
      (R.a:Int)*E L a (contain 1 cs) - (R.b:Int)*E L a (fun _ _ => 1)
    rw [eone]
    have hm := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ (R.a:Int) by omega)
    simp only [good,tangentVal,Nat.sub_zero] at ht
    grind
  | succ k ih =>
    let f (p : Col × List Col) := fun i => a i * hit p.1 1 i
    have mass : S (pick cs) (fun p => S L (f p)) = (w:Int)*S L a := by
      have t := containMass 0 L a cs
      simp only [fall,Int.mul_one] at t
      rw [← sscale L]
      apply t.trans
      apply sc
      intro i hi
      by_cases hf : a i = 0
      · simp [hf]
      · rw [hw i hi hf,Int.mul_comm]
    rw [ec (fun i _ j _ => pairStep R k cs i j), esum]
    have lhs : R.u * (fall w (k+1) * S L a) + R.v * fall cs.length (k+1) =
        S (pick cs) (fun p => R.u * (fall (w-1) k * S L (f p)) +
          R.v * fall (cs.length-1) k) := by
      rw [splus,sscale,sscale,mass,sconst,plen,fall,fall]
      grind
    rw [lhs]
    apply sm
    intro p hp
    rw [eprod,← restLen hp]
    apply ih (f p) p.2 (w-1) (by omega)
    · exact fun i hi => Int.mul_nonneg (ha i hi) (by simp [hit,ind]; split <;> decide)
    · intro i hi h
      have he : p.1 i = 1 := by
        by_cases e : p.1 i = 1
        · exact e
        · simp [f,hit,ind,e] at h
      have hn : a i ≠ 0 := by
        intro z
        simp [f,z] at h
      have eq := hw i hi hn
      unfold wt at eq ⊢
      rw [counts hp,eq,he]
      simp
    · rw [restLen hp,show cs.length-1-k = cs.length-(k+1) by omega,
        show w-1-k = w-(k+1) by omega]
      exact hr

def linkedVal (n w : Nat) (R : Link) (D : Cert) (x : Nat) :=
  (D.c:Int)*((R.a:Int)*fall x (D.r+1) - (R.b:Int)*fall x D.r) +
  S D.terms (fun p => (p.2:Int) * basis 2 n w p.1 x)

def linkedFloor (n w m : Nat) (R : Link) (D : Cert) : Int :=
  (D.c:Int)*(R.u * (fall w D.r * m) + R.v * fall n D.r)

theorem linkedLower {n d w L cs} (hc : Code 2 n d w L cs) (R : Link) (D : Cert)
    (hk : D.r < w) (hr : lawful R (n-D.r) (w-D.r) = true) :
    linkedFloor n w L.length R D ≤ E L one (fun i j => linkedVal n w R D (idx w cs i j)) := by
  have h : w ≠ 0 := by omega
  have hl := linked R D.r L one cs w hk (fun _ _ => by unfold one; decide)
    (fun i hi _ => hc.2.2.2.2 h i hi) (by rw [hc.1]; exact hr)
  rw [hc.1,show S L one = (L.length:Int) by unfold one; rw [sconst,Int.mul_one]] at hl
  unfold linkedVal linkedFloor
  rw [eplus,escale,esum,← Int.add_zero ((D.c:Int)*_)]
  apply Int.add_le_add
  · simp only [idx,h,ite_false]
    exact Int.mul_le_mul_of_nonneg_left hl (by omega)
  · apply unpos
    intro p _
    rw [escale]
    apply Int.mul_nonneg (by omega)
    have e := spectral hc (Or.inr rfl) (by decide) p.1
    simpa [bonus,h] using e

def linkedValid (n d w b : Nat) (R : Link) (D : Cert) : Bool :=
  decide (D.r < w) && lawful R (n-D.r) (w-D.r) &&
  (List.range (cut n d w + 1)).all (fun x => decide (linkedVal n w R D x ≤ D.limit)) &&
  decide (((b:Int)+1) * (linkedVal n w R D (top n w) + (b:Int)*D.limit) <
    linkedFloor n w (b+1) R D)

theorem certifyLinked (n d w b : Nat) (R : Link) (D : Cert)
    (hv : linkedValid n d w b R D = true) : Bound 2 n d w b := by
  simp only [linkedValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hv
  obtain ⟨⟨⟨hk,hr⟩,off⟩,bad⟩ := hv
  have hq : w = 0 ∨ 2 = 2 := Or.inr rfl
  apply subsetBound
  intro L cs hc hm
  let v := linkedVal n w R D (top n w)
  have he : E L one (fun i j => linkedVal n w R D (idx w cs i j)) ≤
      S L (fun _ => v + (b:Int)*D.limit) := by
    apply sm
    intro i hi
    have up : S L (fun j => ind (i == j) * (v - D.limit) + D.limit) =
        v + (b:Int)*D.limit := by
      rw [splus,selectOne hc.2.2.1 hi (fun _ => v - D.limit),sconst,hm]
      simp [Int.add_mul]
      <;> omega
    rw [← up]
    apply sm
    intro j hj
    obtain ⟨diag,out,_⟩ := positions hc hq hi hj
    dsimp only
    by_cases h : i = j
    · rw [diag h]
      simp [one,ind,h,v]
    · simp only [one,Int.one_mul]
      have := off (idx w cs i j) (by have := out h; omega)
      simpa [ind,h] using this
  have e := Int.le_trans (linkedLower hc R D hk hr) he
  rw [sconst,hm,Int.natCast_add,Int.natCast_one] at e
  exact Int.not_lt_of_ge e bad
end Bounds
