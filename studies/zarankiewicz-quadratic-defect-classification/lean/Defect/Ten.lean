import Defect.Design
namespace Defect

theorem joinFree {r a b : L} {l t s : Nat} (h : free l s r a = true)
    (g : free t s r b = true) : free (l+t) s r (a++b) = true := by
  induction s generalizing r a b with
  | zero => simp [free] at *; omega
  | succ s ih =>
    apply List.all_eq_true.mpr
    intro i hi
    simpa [hit,List.filter_append] using ih (link h i hi) (link g i hi)

theorem add {m s l n e u v w : Nat} {a b : L}
    (h : Has m s l n e a) (g : Has m s u v w b) :
    Has m s (l+u) (n+v) (e+w) (a++b) := by
  obtain ⟨hn,he,hf⟩ := h
  obtain ⟨gn,ge,gf⟩ := g
  refine ⟨by simp [hn,gn],?_,joinFree hf gf⟩
  simp [ones,score,sum,List.sum_append] at he ge ⊢
  omega

theorem grow {l n e : Nat} {a : L} (h : Has 10 3 l n e a) (i j : Nat) :
    ∃ b, Has 10 3 (l+i+3*j) (n+30*i+36*j) (e+120*i+180*j) b := by
  induction j with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    induction i with
    | zero => exact ⟨a,h⟩
    | succ i ih =>
      obtain ⟨b,hb⟩ := ih
      exact ⟨_,by simpa only [Nat.mul_succ,Nat.add_assoc] using add hb layerFour⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨_,by simpa only [Nat.mul_succ,Nat.add_assoc] using add hb layerFive⟩

theorem family (i j : Nat) :
    Exact 10 3 (4+i+3*j) (52+30*i+36*j) (252+120*i+180*j) := by
  refine ⟨grow start i j,?_⟩
  intro a hn h
  have g := tenUpper (q:=22+18*j) h (by omega)
  unfold R at g
  omega

def adjust (d : Nat) := if d = 5 then 21 else 3*(f₂ d/3)
theorem adjustLink (r a : L) :
    score r a adjust % 3 = 0 ∧
    score r a adjust ≤ score r a f₂ + score r a (fun d => six (d+1)) := by
  induction a with
  | nil => simp
  | cons b bs ih =>
    have p : adjust (deg r b) % 3 = 0 ∧
       adjust (deg r b) ≤ f₂ (deg r b) + six (deg r b + 1) := by
      unfold adjust six
      split
      · rename_i e; rw [e]; decide
      · omega
    simp only [sc]; omega

theorem strictCap {l : Nat} {a : L} (h : free l 3 R a = true)
    (small : score R a six ≤ 2) : score R a (up adjust) ≤ 720*l := by
  rw [show 720*l = R.length * (72*l) by rw [show R.length = 10 by rfl]; omega]
  apply lift
  intro i hi
  have g := capacity (link h i hi)
  rw [List.length_erase_of_mem hi,show R.length = 10 by rfl,
      show fall (10-1) 2 = 72 by decide] at g
  change score (R.erase i) (hit a i) f₂ ≤ _ at g
  have p := localCount hi a six
  have u := adjustLink (R.erase i) (hit a i)
  omega

theorem support (a : L) :
    440*ones R a ≤ 1640*a.length + 5*score R a (up adjust) +
      13*score R a (iter 2 (frac 1 3)) ∧
    268*ones R a ≤ 940*a.length + 2*score R a (up adjust) +
      7*score R a (iter 2 (frac 2 3)) := by
  have tab : ∀ k : Fin 11,
      440*k.val ≤ 1640 + 5*up adjust k.val + 13*iter 2 (frac 1 3) k.val ∧
      268*k.val ≤ 940 + 2*up adjust k.val + 7*iter 2 (frac 2 3) k.val := by decide
  unfold ones
  induction a with
  | nil => simp
  | cons b bs ih =>
    have t := tab ⟨_,Nat.lt_succ_of_le (show deg R b ≤ 10 from deg_le _ _)⟩
    dsimp only at t
    simp only [sc,List.length_cons,id_eq]
    omega

theorem exclusion {l : Nat} {a : L} (hn : a.length = 12*l+1)
    (h : free l 3 R a = true) (bad : ¬ 3 ∣ l) : ones R a ≤ 60*l+1 := by
  apply Nat.le_of_not_gt
  intro big
  have c := tenCap h
  have u := (budget a).1
  have ad := strictCap h (by omega)
  have x := rounding 1 3 h
  have y := rounding 2 3 h
  change score R a (iter 2 (frac 1 3)) ≤ 90*(1*(8*l)/3) at x
  change score R a (iter 2 (frac 2 3)) ≤ 90*(2*(8*l)/3) at y
  have v := support a
  rcases (show l = 3*(l/3)+1 ∨ l = 3*(l/3)+2 by omega) with h1|h2
  · have j : 1*(8*l)/3 ≤ 8*(l/3)+2 := by omega
    omega
  · have j : 2*(8*l)/3 ≤ 16*(l/3)+10 := by omega
    omega

theorem classification (l : Nat) (pos : l > 0) :
    Exact 10 3 l (12*l+1) (60*l+2) ↔ 3 ∣ l := by
  constructor
  · rintro ⟨⟨a,hn,he,h⟩,_⟩
    by_cases p : 3 ∣ l
    · exact p
    have c := exclusion hn h p
    unfold R at c
    omega
  · intro d
    refine ⟨?_,?_⟩
    · obtain ⟨a,ha⟩ := grow atEnd 0 (l/3-1)
      rw [show 3+0+3*(l/3-1) = l by omega,
          show 37+30*0+36*(l/3-1) = 12*l+1 by omega,
          show 182+120*0+180*(l/3-1) = 60*l+2 by omega] at ha
      exact ⟨a,ha⟩
    · intro a hn h
      have g := tenUpper (q:=6*l-1) h (by omega)
      unfold R at g
      omega
end Defect
