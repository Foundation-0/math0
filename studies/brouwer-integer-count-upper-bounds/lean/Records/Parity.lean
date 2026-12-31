import Records.Johnson
namespace Bounds

def sign (c : Col) : Vec := fun i => if c i == 1 then -1 else 1
theorem oddMass (L : List Nat) (a : Vec) (ha : ∀ i ∈ L, a i % 2 = 1) :
    S L a % 2 = (L.length : Int) % 2 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have h := ha x (by simp)
    specialize ih fun i hi => ha i (by simp [hi])
    rw [scons,List.length_cons]
    omega

theorem oddK (L : List Nat) (a : Vec) (k : Nat) (cs : List Col)
    (ho : ok 2 L cs) (hm : L.length % 2 = 1) (ha : ∀ i ∈ L, a i % 2 = 1) :
    fall cs.length k ≤ E L a (H 2 k cs) := by
  induction k generalizing cs a with
  | zero =>
    change 1 ≤ E L a (fun _ _ => 1)
    rw [eone]
    have h := oddMass _ _ ha
    have ht := tangent (S L a) 0
    have hu := tangent (S L a) (-1)
    omega
  | succ k ih =>
    rw [ec (fun i _ j _ => stepK 2 k cs i j), esum,fall,← plen cs,← sconst]
    apply sm
    intro p hp
    obtain ⟨hc,hr⟩ := picked ho hp
    rw [plen,← restLen hp]
    have e (i) (hi : i ∈ L) (j) (hj : j ∈ L) :
        contrast 2 p.1 i j = sign p.1 i * sign p.1 j := by
      have h1 := hc i hi
      have h2 := hc j hj
      rcases (show p.1 i = 0 ∨ p.1 i = 1 by omega) with h|h <;>
        rcases (show p.1 j = 0 ∨ p.1 j = 1 by omega) with g|g <;>
        simp [contrast,ind,sign,h,g]
    rw [ec (fun i hi j hj => congrArg (· * H 2 k p.2 i j) (e i hi j hj)),eprod]
    apply ih _ _ hr
    intro i hi
    have h := ha i hi
    unfold sign
    split <;> simp <;> omega

theorem restrictCode {q n d w L cs} (h : Code q n d w L cs)
    {T : List Nat} (hs : T.Sublist L) : Code q n d w T cs := by
  obtain ⟨hn,ho,nd,hd,hw⟩ := h
  exact ⟨hn,fun c hc i hi => ho c hc i (hs.subset hi), nd.sublist hs,
    fun i hi j hj => hd i (hs.subset hi) j (hs.subset hj),
    fun g i hi => hw g i (hs.subset hi)⟩

theorem subsetBound {q n d w b} (h : ∀ L cs, Code q n d w L cs → L.length = b+1 → False) :
    Bound q n d w b := by
  intro L cs hc
  by_cases g : L.length ≤ b
  · exact g
  · have := h _ _ (restrictCode hc (List.take_sublist (b+1) L)) (by rw [List.length_take]; omega)
    contradiction

theorem shorten {q n d b : Nat} (h : Bound q n d 0 b) : Bound q (n+1) d 0 (q*b) := by
  intro L cs hc
  cases cs with
  | nil => simp [Code] at hc
  | cons c cs =>
    obtain ⟨hn,ho,nd,hd,_⟩ := hc
    let T := fun s => L.filter (fun i => c i == s)
    have he (s : Nat) : (T s).length ≤ b := by
      apply h _ cs
      refine ⟨by simpa using hn,fun r hr i hi =>
        ho r (by simp [hr]) i (List.mem_filter.mp hi).1,nd.filter _,?_,by simp⟩
      intro i hi j hj ne
      obtain ⟨hi,gi⟩ := List.mem_filter.mp hi
      obtain ⟨hj,gj⟩ := List.mem_filter.mp hj
      have e := hd i hi j hj ne
      have eq := (beq_iff_eq.mp gi).trans (beq_iff_eq.mp gj).symm
      simp only [dist,List.countP_cons,eq,bne_self_eq_false,Bool.false_eq_true,
        ↓reduceIte,Nat.add_zero] at e
      exact e
    have hi : S (List.range q) (fun s => S L (hit c s)) ≤ S (List.range q) (fun _ => (b:Int)) := by
      apply sm
      intro s _
      have eq := sInd L (fun i => c i == s) 1
      simp only [Int.mul_one,List.countP_eq_length_filter] at eq
      unfold hit
      rw [eq]
      exact Int.ofNat_le.mpr (he s)
    rw [swap,sc (g := fun _ => (1:Int)) (fun i hi => hits (ho c (by simp) i hi)),
      sconst,sconst,List.length_range,Int.mul_one] at hi
    exact Int.ofNat_le.mp (by simpa using hi)
end Bounds
