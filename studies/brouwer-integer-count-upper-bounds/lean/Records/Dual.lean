import Records.Parity
namespace Bounds
/- The index is the number of agreements in the unrestricted case,
and the number of common ones in the constant weight case. -/
def idx (w : Nat) (cs : List Col) (i j : Nat) :=
  if w = 0 then agree cs i j else num cs i j (true,true)
def top (n w : Nat) := if w = 0 then n else w
def cut (n d w : Nat) := if w = 0 then n-d else (2*w-d)/2
def basis (q n w k x : Nat) :=
  if w = 0 then K q k x (n-x) else J k x (n+x-2*w) (w-x) (w-x)

def bonus (q n w m k : Nat) : Int :=
  if q = 2 ∧ w = 0 ∧ m % 2 = 1 then fall n k else 0

theorem positions {q n d w L cs} (hc : Code q n d w L cs) (hq : w = 0 ∨ q = 2)
    {i j} (hi : i ∈ L) (hj : j ∈ L) :
    let x := idx w cs i j
    (i = j → x = top n w) ∧ (i ≠ j → x ≤ cut n d w) ∧
    (∀ k, basis q n w k x = if w = 0 then H q k cs i j else JJ k cs i j) := by
  obtain ⟨hn,ho,_,hd,hw⟩ := hc
  have g := hd i hi j hj
  have z : i = j → dist cs i j = 0 := fun e => e ▸ selfDist cs _
  by_cases h : w = 0
  · have a := total cs i j
    have he : n - agree cs i j = dist cs i j := by omega
    simp only [idx,top,cut,basis,h,ite_true,H,he]
    exact ⟨by omega,by omega,fun _ => trivial⟩
  · have e : q = 2 := by omega
    subst q
    have f := four cs i j (fun c hc => ho c hc i hi) (fun c hc => ho c hc j hj)
    have a := hw h i hi
    have b := hw h j hj
    simp only [idx,top,cut,basis,h,ite_false,JJ,evalJ]
    refine ⟨by omega,by omega,fun k => ?_⟩
    congr 1 <;> omega

theorem spectral {q n d w L cs} (hc : Code q n d w L cs)
    (hq : w = 0 ∨ q = 2) (hp : 0 < q) (k : Nat) :
    bonus q n w L.length k ≤ E L one (fun i j => basis q n w k (idx w cs i j)) := by
  rw [ec (fun _ hi _ hj => (positions hc hq hi hj).2.2 k)]
  unfold bonus
  by_cases h : w = 0
  · simp only [h,ite_true]
    split
    next hm =>
      obtain ⟨rfl,_,he⟩ := hm
      rw [← hc.1]
      exact oddK _ _ _ _ hc.2.1 he (fun _ _ => rfl)
    next => exact hpos q hp k L one cs hc.2.1
  · simp only [h,ite_false,and_false,false_and]
    exact jpos k L one cs

def floorVal (q n w m r : Nat) (t : Int) : Int :=
  if w = 0 then fall n r * ((2*t+1)*m-(q:Int)^r*t*(t+1))
  else (2*t+1)*((m:Int) * fall w r) - fall n r*t*(t+1)

theorem cutProof {q n d w L cs} (hc : Code q n d w L cs) (r : Nat) (t : Int) :
    floorVal q n w L.length r t ≤ E L one (fun i j => fall (idx w cs i j) r) := by
  unfold floorVal idx
  by_cases h : w = 0
  · simp only [h,ite_true,← hc.1]
    have e := project q r L one t cs hc.2.1
    rw [show S L one = (L.length:Int) by unfold one; rw [sconst,Int.mul_one]] at e
    exact e
  · simp only [h,ite_false,← hc.1]
    have ht := incidence r L one t cs
    rw [sc (g := fun _ => fall w r) (fun i hi => by
        simp only [one,Int.one_mul,hc.2.2.2.2 h i hi]),sconst] at ht
    exact ht

structure Cert where
  r : Nat
  t : Nat
  c : Nat
  terms : List (Nat × Nat)
  limit : Int

def value (q n w : Nat) (D : Cert) (x : Nat) : Int :=
  D.c * fall x D.r + S D.terms (fun p => (p.2:Int) * basis q n w p.1 x)

def lower (q n w m : Nat) (D : Cert) : Int :=
  D.c * floorVal q n w m D.r D.t + S D.terms (fun p => (p.2:Int) * bonus q n w m p.1)

theorem lowerProof {q n d w L cs} (hc : Code q n d w L cs)
    (hq : w = 0 ∨ q = 2) (hp : 0 < q) (D : Cert) :
    lower q n w L.length D ≤ E L one (fun i j => value q n w D (idx w cs i j)) := by
  unfold value lower
  rw [eplus,escale,esum]
  apply Int.add_le_add
  · exact Int.mul_le_mul_of_nonneg_left (cutProof hc _ _) (by omega)
  · apply sm
    intro p _
    rw [escale]
    exact Int.mul_le_mul_of_nonneg_left (spectral hc hq hp _) (by omega)

def valid (q n d w b : Nat) (D : Cert) : Bool :=
  decide (0 < q) && decide (w = 0 ∨ q = 2) &&
  (List.range (cut n d w + 1)).all (fun x => decide (value q n w D x ≤ D.limit)) &&
  decide (((b:Int)+1) * (value q n w D (top n w) + (b:Int)*D.limit) < lower q n w (b+1) D)

theorem certify (q n d w b : Nat) (D : Cert) (hv : valid q n d w b D = true) :
    Bound q n d w b := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hv
  obtain ⟨⟨⟨hp,hq⟩,off⟩,bad⟩ := hv
  apply subsetBound
  intro L cs hc hm
  let v := value q n w D (top n w)
  have he : E L one (fun i j => value q n w D (idx w cs i j)) ≤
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
  have e := Int.le_trans (lowerProof hc hq hp D) he
  rw [sconst,hm,Int.natCast_add,Int.natCast_one] at e
  exact Int.not_lt_of_ge e bad
end Bounds

namespace Bounds
/- Fix a column to a chosen bit and remove that column. -/
def rep (n w s : Nat) := if s = 1 then w else n-w

theorem shortenCW {n d w b s : Nat} (hw : 1 < w) (hs : s < 2)
    (hp : 0 < rep (n+1) w s) (h : Bound 2 n d (w-s) b) :
    Bound 2 (n+1) d w (((n+1)*b) / rep (n+1) w s) := by
  intro L cs hc
  obtain ⟨hn,ho,nd,hd,hw'⟩ := hc
  have g := hw' (by omega)
  have cap (p) (hp : p ∈ pick cs) : (L.filter fun i => p.1 i == s).length ≤ b := by
    obtain ⟨_,hr⟩ := picked ho hp
    apply h _ p.2
    refine ⟨by rw [restLen hp,hn]; omega,fun c hc i hi =>
      hr c hc i (List.mem_filter.mp hi).1,nd.filter _,?_,?_⟩
    · intro i hi j hj ne
      obtain ⟨hi,gi⟩ := List.mem_filter.mp hi
      obtain ⟨hj,gj⟩ := List.mem_filter.mp hj
      have e := hd i hi j hj ne
      have eq := (beq_iff_eq.mp gi).trans (beq_iff_eq.mp gj).symm
      unfold dist
      rw [counts hp]
      simpa [eq,dist] using e
    · intro _ i hi
      obtain ⟨hi,gi⟩ := List.mem_filter.mp hi
      unfold wt
      have g1 := g i hi
      unfold wt at g1
      rw [counts hp,beq_iff_eq.mp gi,g1]
      rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl <;> simp
  have mass (i) (hi : i ∈ L) : S cs (fun c => hit c s i) = (rep (n+1) w s : Int) := by
    have e := sInd cs (fun c => c i == s) 1
    rw [← hn]
    simp only [Int.mul_one] at e
    refine e.trans ?_
    have gt := g i hi
    unfold rep
    rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
    · have eq (xs : List Col) (he : ∀ c ∈ xs, c i < 2) :
          xs.countP (fun c => c i == 0) + wt xs i = xs.length := by
        unfold wt
        induction xs with
        | nil => simp
        | cons c xs ih =>
          specialize ih fun r hr => he r (by simp [hr])
          have := he c (by simp)
          rcases (show c i = 0 ∨ c i = 1 by omega) with h|h <;>
            simp only [List.countP_cons,List.length_cons,h] <;> simp <;> omega
      have := eq cs (fun c h => ho c h i hi)
      simp only [Nat.zero_ne_one,ite_false]
      omega
    · simp [← gt,wt]
  have up : S (pick cs) (fun p => S L (hit p.1 s)) ≤ S (pick cs) (fun _ => (b:Int)) := by
    apply sm
    intro p he
    have eq := sInd L (fun i => p.1 i == s) 1
    simp only [Int.mul_one,List.countP_eq_length_filter] at eq
    unfold hit
    rw [eq]
    exact Int.ofNat_le.mpr (cap p he)
  rw [psum cs (fun c => S L (hit c s)),swap,sc mass,sconst,sconst,plen,hn] at up
  apply (Nat.le_div_iff_mul_le hp).mpr
  exact Int.ofNat_le.mp (by simpa using up)
end Bounds
