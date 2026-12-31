import Defect.Ten
namespace Defect
set_option maxHeartbeats 2500000

def down (d : Nat) := 3*(f₂ d/6)
def quadPair (d : Nat) := if d = 2 then 1 else 0
def rowPrice (d : Nat) := if d = 4 then 6 else if d = 3 then 2 else 0

theorem downStats (r a : L) :
    score r a down % 3 = 0 ∧ 2*score r a down ≤ score r a f₂ := by
  induction a with
  | nil => simp
  | cons b bs ih => simp only [sc,down]; omega

theorem capRow {l : Nat} {r a : L} (len : r.length = 9)
    (h : free l 2 r a = true) : score r a f₂ ≤ 72*l := by
  have c := capacity h
  rw [len,show fall 9 2 = 72 by decide] at c
  exact c

theorem priceBound {l : Nat} {r a : L} (len : r.length = 9)
    (h : free (2+3*l) 2 r a = true) : score r a rowPrice ≤ 66+108*l := by
  have p := capRow len h
  have u := rounding 2 3 h
  rw [len,show fall 9 1 = 9 by decide] at u
  have v : 2*((9-1)*(2+3*l))/3 ≤ 10+16*l := by omega
  have w : ∀ bs, ∃ x y : Nat, score r bs rowPrice = 2*x+6*y ∧
      6*x+12*y ≤ score r bs f₂ ∧
      3*x+8*y ≤ score r bs (iter 1 (frac 2 3)) := by
    intro bs
    induction bs with
    | nil => exact ⟨0,0,by simp,by simp,by simp⟩
    | cons b bs ih =>
      obtain ⟨x,y,t⟩ := ih
      simp only [sc]
      by_cases b3 : deg r b = 3
      · refine ⟨x+1,y,?_⟩
        rw [b3,show rowPrice 3 = 2 by decide,show f₂ 3 = 6 by decide,
            show iter 1 (frac 2 3) 3 = 3 by decide]; omega
      by_cases b4 : deg r b = 4
      · refine ⟨x,y+1,?_⟩
        rw [b4,show rowPrice 4 = 6 by decide,show f₂ 4 = 12 by decide,
            show iter 1 (frac 2 3) 4 = 8 by decide]; omega
      exact ⟨x,y,by rw [show rowPrice (deg r b) = 0 by simp [rowPrice,b3,b4]]; omega⟩
  obtain ⟨x,y,t⟩ := w a
  have v1 : x+2*y ≤ 12*(2+3*l) := by omega
  have v2 : 3*x+8*y ≤ 90+144*l := by omega
  by_cases full : x+2*y = 12*(2+3*l)
  · omega
  by_cases one : x+2*y+1 = 12*(2+3*l)
  · omega
  omega

theorem monoSum {r : L} {f g : Weight} (h : ∀ i ∈ r, f i ≤ g i) : sum r f ≤ sum r g := by
  induction r with
  | nil => simp
  | cons b bs ih =>
    rw [sm,sm]
    exact Nat.add_le_add (h b (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem tightSum {r : L} {f : Weight} {c : Nat}
    (h : ∀ i ∈ r, f i ≤ c) (v : r.length*c ≤ sum r f) (i : Nat) (hi : i ∈ r) :
    f i = c := by
  induction r with
  | nil => simp at hi
  | cons x xs ih =>
    have p := h x (by simp)
    have q : ∀ j ∈ xs, f j ≤ c := fun j hj => h j (by simp [hj])
    have z := sumBound q
    rw [sm,List.length_cons,Nat.add_mul,Nat.one_mul] at v
    rcases List.mem_cons.mp hi with e|e
    · subst x; omega
    · exact ih q (by omega) e

theorem noLarge {l : Nat} {a : L} (h : free (2+3*l) 3 R a = true)
    (n : a.length = 12*(2+3*l)+4) (small : ∀ b ∈ a, deg R b ≠ 6) :
    ones R a ≤ 60*(2+3*l)+11 := by
  have p := lift (r:=R) (a:=a) (f:=rowPrice) (v:=66+108*l)
    (fun i hi => priceBound (by rw [List.length_erase_of_mem hi];rfl) (link h i hi))
  rw [show R.length = 10 by rfl] at p
  have c := tenCap h
  apply Nat.le_of_not_gt
  intro bad
  have bound : ∀ b ∈ a, deg R b ≤ 5 := by
    intro b hb
    have t := (budget (a.erase b)).1
    have k := small b hb
    have p := List.length_erase_of_mem hb
    have v := List.length_pos_of_mem hb
    unfold ones at t bad
    rw [move hb,id_eq] at bad
    rw [move hb] at c
    have tab : ∀ k : Fin 11, 7 ≤ k.val → 36*k.val+49 ≤ 120+f₃ k.val := by decide
    by_cases s : 7 ≤ deg R b
    · have w := tab ⟨deg R b,Nat.lt_succ_of_le (deg_le R b)⟩ s
      dsimp only at w; omega
    omega
  have term : 22*ones R a ≤ 80*a.length + score R a (up rowPrice) := by
    have tab : ∀ k : Fin 6,
        22*k.val ≤ 80 + up rowPrice k.val := by decide
    clear n h p c bad small
    unfold ones
    induction a with
    | nil => simp
    | cons b bs ih =>
      have g := ih fun i hi => bound i (by simp [hi])
      have z := tab ⟨deg R b,Nat.lt_succ_of_le (bound b (by simp))⟩
      dsimp only at z
      simp only [sc,List.length_cons,id_eq]; omega
  omega

theorem pivotRows {l b : Nat} {a : L} (h : free l 3 R (b::a) = true) (size : deg R b = 6)
    (i : Nat) (hi : i ∈ R) :
    score (R.erase i) (hit a i) down + (if b.testBit i then 12 else 0) ≤ 36*l := by
  have c := capRow (by rw [List.length_erase_of_mem hi];rfl) (link h i hi)
  have t := downStats (R.erase i) (hit a i)
  cases u : b.testBit i with
  | false => simp [hit,u] at *; omega
  | true =>
    have w : deg (R.erase i) b = 5 := by have := peel hi u; omega
    simp only [hit,List.filter_cons,u,ite_true,sc,w,show f₂ 5 = 20 by decide] at *
    omega

theorem pivotEq {l b : Nat} {a : L} (h : free l 3 R (b::a) = true) (size : deg R b = 6)
    (n : a.length = 12*l+3) (big : 60*l+6 ≤ ones R a) :
    score R a oddSize = 0 ∧
    ∀ i ∈ R, b.testBit i = false → score (R.erase i) (hit a i) f₂ = 72*l := by
  have t : 18*ones R a + score R a oddSize ≤ 60*a.length + score R a (up down) := by
    have tab : ∀ k : Fin 11, 18*k.val+oddSize k.val ≤ 60+up down k.val := by decide
    clear h n big
    unfold ones
    induction a with
    | nil => simp
    | cons x xs ih =>
      have p := tab ⟨deg R x,Nat.lt_succ_of_le (deg_le R x)⟩
      dsimp only at p
      simp only [sc,id_eq,List.length_cons]; omega
  have cap := sumBound (pivotRows h size)
  rw [sumAdd,← incidence,indicator,size,show R.length = 10 by rfl] at cap
  refine ⟨by omega,?_⟩
  intro i hi out
  have v := tightSum (pivotRows h size) (by
    rw [sumAdd,← incidence,indicator,size,show R.length = 10 by rfl]; omega) i hi
  simp only [out,Bool.false_eq_true,ite_false] at v
  have c := capRow (by rw [List.length_erase_of_mem hi];rfl) (link (remove h) i hi)
  have w := downStats (R.erase i) (hit a i)
  omega
end Defect

namespace Defect
theorem pairFull {l : Nat} {r a : L} (len : r.length = 9)
    (h : free l 2 r a = true) (eq : score r a f₂ = 72*l)
    (j : Nat) (hj : j ∈ r) : score (r.erase j) (hit a j) id = 8*l := by
  have e : f₂ = up id := by funext k; simp [f₂,iter,up]
  rw [e,incidence] at eq
  apply tightSum (c:=8*l) _ _ j hj
  · intro i hi
    have u := single (link h i hi)
    rw [List.length_erase_of_mem hi,len] at u
    exact u
  · rw [eq,len]; omega

theorem pairOdd {l : Nat} {r a : L} (v : score r a (fun d => oddSize (d+2)) = 0)
    (full : score r a id = 8*(2+3*l)) : 2 ≤ score r a quadPair := by
  have z : ∀ bs : L, score r bs (fun d => oddSize (d+2)) = 0 →
      ∃ y, score r bs id = 2*score r bs quadPair+3*y := by
    intro bs
    induction bs with
    | nil => exact fun _ => ⟨0,rfl⟩
    | cons b bs ih =>
      intro p
      rw [sc,Nat.add_eq_zero_iff] at p
      obtain ⟨y,hy⟩ := ih p.2
      have u := p.1
      simp [oddSize] at u
      rw [sc,sc,id_eq]
      rcases (show deg r b = 2 ∨ deg r b = 3 by omega) with t|t
      · exact ⟨y,by rw [t,show quadPair 2 = 1 by decide]; omega⟩
      exact ⟨y+1,by rw [t,show quadPair 3 = 0 by decide]; omega⟩
  obtain ⟨y,hy⟩ := z a v
  omega

theorem interaction {l b : Nat} {a : L} (h : free (2+3*l) 3 R a = true)
    (v : score R a oddSize = 0)
    (eq : ∀ i ∈ R, b.testBit i = false →
      score (R.erase i) (hit a i) f₂ = 72*(2+3*l))
    (i : Nat) (hi : i ∈ R) (j : Nat) (hj : j ∈ R.erase i) :
    2 ≤ score ((R.erase i).erase j) (hit (hit a i) j) quadPair +
      (if b.testBit j then (if b.testBit i then 2 else 0) else 0) := by
  have vo := localCount hi a oddSize
  have vv := localCount hj (hit a i) (fun d => oddSize (d+1))
  have t : score ((R.erase i).erase j) (hit (hit a i) j) (fun d => oddSize (d+2)) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans vv (Nat.le_trans vo (Nat.le_of_eq v)))
  cases u : b.testBit i with
  | false =>
    have p := pairOdd t (pairFull (by rw [List.length_erase_of_mem hi]; rfl)
      (link h i hi) (eq i hi u) j hj)
    omega
  | true =>
    cases w : b.testBit j with
    | true => simp
    | false =>
      have hj' := List.mem_of_mem_erase hj
      have hi' : i ∈ R.erase j := List.nodup_range.mem_erase_iff.mpr
        ⟨Ne.symm (List.nodup_range.mem_erase_iff.mp hj).1,hi⟩
      have p := pairFull (by rw [List.length_erase_of_mem hj']; rfl)
        (link h j hj') (eq j hj' w) i hi'
      rw [List.erase_comm,show hit (hit a j) i = hit (hit a i) j by
        simp [hit,Bool.and_comm]] at p
      exact pairOdd t p

theorem pivotImpossible {l b : Nat} {a : L} (h : free (2+3*l) 3 R (b::a) = true)
    (size : deg R b = 6) (n : a.length = 12*(2+3*l)+3)
    (big : 60*(2+3*l)+6 ≤ ones R a) : False := by
  obtain ⟨v,eq⟩ := pivotEq h size n big
  have bound : ∀ i ∈ R, 18 ≤ score (R.erase i) (hit a i) (up quadPair) +
      (if b.testBit i then 10 else 0) := by
    intro i hi
    have p := monoSum (f:=fun _ => 2) (interaction (remove h) v eq i hi)
    rw [sumAdd,← incidence,indicator,constantSum,List.length_erase_of_mem hi,
      show R.length = 10 by rfl] at p
    cases u : b.testBit i with
    | true =>
      have e : deg (R.erase i) b = 5 := by have := peel hi u; omega
      rw [e,u] at p; exact p
    | false => rw [u] at p; simpa using p
  have s := monoSum (f:=fun _ => 18) bound
  rw [sumAdd,← incidence,indicator,constantSum,size,show R.length = 10 by rfl] at s
  have t : ∀ bs : L, score R bs oddSize = 0 →
      12*ones R bs + score R bs (up (up quadPair)) = 60*bs.length := by
    intro bs
    unfold ones
    induction bs with
    | nil => simp
    | cons x xs ih =>
      intro p
      rw [sc,Nat.add_eq_zero_iff] at p
      have g := ih p.2
      have k := p.1
      simp [oddSize] at k
      simp only [sc,id_eq,List.length_cons]
      rcases (show deg R x = 4 ∨ deg R x = 5 by omega) with e|e
      · rw [e,show up (up quadPair) 4 = 12 by decide]; omega
      · rw [e,show up (up quadPair) 5 = 0 by decide]; omega
  have p := t a v
  omega

theorem secondUpper {l : Nat} {a : L} (h : free (2+3*l) 3 R a = true)
    (n : a.length = 12*(2+3*l)+4) : ones R a ≤ 60*(2+3*l)+11 := by
  by_cases z : ∃ b ∈ a, deg R b = 6
  · obtain ⟨b,hb,s⟩ := z
    have e := List.length_erase_of_mem hb
    apply Nat.le_of_not_gt
    intro bad
    unfold ones at bad
    rw [move hb,id_eq,s] at bad
    apply pivotImpossible (transfer h (List.perm_cons_erase hb)) s (by omega)
    unfold ones; omega
  exact noLarge h n (fun b hb e => z ⟨b,hb,e⟩)
end Defect

namespace Defect
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem secondStart : Has 10 3 5 64 311 secondSeed := by
  unfold Has; decide +kernel

theorem secondFamily (j : Nat) : Exact 10 3 (5+3*j) (64+36*j) (311+180*j) := by
  refine ⟨grow secondStart 0 j,?_⟩
  intro a hn h
  rw [show 5+3*j = 2+3*(j+1) by omega] at h
  have t := secondUpper h (by omega)
  unfold R at t
  omega
end Defect
