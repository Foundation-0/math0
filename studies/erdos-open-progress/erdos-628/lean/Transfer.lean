prelude
import Init.Data.List.Nat
import Init.Data.List.Count
import Init.Omega
import Init.Classical
import Init.ByCases
namespace Tihany
variable {V : Type} (E : V → V → Prop)
def Small (P : V → Prop) (m : Nat) : Prop :=
  ∀ l : List V, l.Nodup → (∀ v ∈ l, P v) → l.length ≤ m
def Stable (P : V → Prop) : Prop := ∀ x y, P x → P y → ¬ E x y
def Cap (P : V → Prop) (a : Nat) : Prop :=
  ∀ S, (∀ x, S x → P x) → Stable E S → Small S a
def Col (P : V → Prop) (k : Nat) : Prop :=
  ∃ c : V → Nat, (∀ v, P v → c v < k) ∧
    ∀ x y, P x → P y → E x y → c x ≠ c y

variable {E} {P Q : V → Prop} {a b : Nat}
theorem combine (f : Col E P a) (g : Col E Q b) :
    Col E (fun v => P v ∨ Q v) (a+b) := by
  classical
  obtain ⟨c,cb,cp⟩ := f
  obtain ⟨d,db,dp⟩ := g
  refine ⟨fun v => if P v then c v else a + d v, ?_, ?_⟩
  · intro v h
    dsimp
    split
    · next hp => have := cb v hp; omega
    · next hp => have := db v (h.resolve_left hp); omega
  · intro x y hx hy e
    dsimp
    split <;> rename_i px <;> split <;> rename_i py
    · exact cp x y px py e
    · have := cb x px; omega
    · have := cb y py; omega
    · have := dp x y (hx.resolve_left px) (hy.resolve_left py) e; omega

theorem restrictCol (h : Col E Q a) (sub : ∀ v, P v → Q v) : Col E P a := by
  obtain ⟨f,b,p⟩ := h
  exact ⟨f,fun x hx => b x (sub x hx),fun x y hx hy => p x y (sub x hx) (sub y hy)⟩
theorem partSizes (l : List V) (p : V → Bool) :
    (l.filter p).length + (l.filter (fun v => !p v)).length = l.length := by
  induction l with
  | nil => rfl
  | cons v vs ih => cases h : p v <;> simp [h] <;> omega

theorem countColors (h : Col E P a) (cap : Cap E P b) : Small P (a*b) := by
  classical
  induction a generalizing P with
  | zero =>
    obtain ⟨c,cb,_⟩ := h
    intro l hl hs
    cases l with
    | nil => simp
    | cons v vs => have := cb v (hs v (by simp)); omega
  | succ a ih =>
    obtain ⟨c,cb,cp⟩ := h
    let A := fun x => P x ∧ c x = a
    let B := fun x => P x ∧ c x ≠ a
    have sa : Small A b := cap A (fun _ h => h.1) (by
      intro x y hx hy e
      exact cp x y hx.1 hy.1 e (hx.2.trans hy.2.symm))
    have sb : Small B (a*b) := ih (P:=B)
      ⟨c,fun x h => by have := cb x h.1; have := h.2; omega,
       fun x y hx hy => cp x y hx.1 hy.1⟩
      (fun S sub => cap S (fun x h => (sub x h).1))
    intro l hn hs
    let p := fun x => decide (c x = a)
    have u := sa (l.filter p) (List.filter_sublist.nodup hn) (by
      intro x hx
      obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hx
      exact ⟨hs x h₁,by simpa [p] using h₂⟩)
    have w := sb (l.filter (fun x => !p x)) (List.filter_sublist.nodup hn) (by
      intro x hx
      obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hx
      exact ⟨hs x h₁,by simpa [p] using h₂⟩)
    have := partSizes l p
    rw [Nat.succ_mul]
    omega

def Rest (P : V → Prop) (l : List V) := fun v => P v ∧ v ∉ l

theorem dropSize {m : Nat} (h : Small P m) (l : List V) (nd : l.Nodup)
    (sub : ∀ x ∈ l, P x) (big : a < l.length) : Small (Rest P l) (m-(a+1)) := by
  intro r nr hr
  have u := h (r++l) (List.nodup_append.mpr ⟨nr,nd,by
    intro x hx y hy eq
    subst y
    exact (hr x hx).2 hy⟩) (by
      intro x hx
      rcases List.mem_append.mp hx with h'|h'
      · exact (hr x h').1
      · exact sub x h')
  rw [List.length_append] at u
  omega

theorem peel {m : Nat} (h : Small P m) (bad : ¬ Cap E P a)
    (step : ∀ Q : V → Prop, Small Q (m-(a+1)) → Col E Q b) :
    Col E P (b+1) := by
  classical
  apply Classical.byContradiction
  intro high
  apply bad
  intro S sub stable l nd inside
  apply Nat.le_of_not_gt
  intro big
  have size := dropSize h l nd (fun x hx => sub x (inside x hx)) big
  have one : Col E S 1 :=
    ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,fun x y hx hy e => (stable x y hx hy e).elim⟩
  apply high
  apply restrictCol (combine (step _ size) one)
  intro x hx
  by_cases hl : x ∈ l
  · exact Or.inr (inside x hl)
  · exact Or.inl ⟨hx,hl⟩

/-- The two finite conclusions verified by the independent structural checks. -/
structure LocalData (E : V → V → Prop) : Prop where
  symm : ∀ x y, E x y → E y x
  irrefl : ∀ x, ¬ E x x
  localTwo : ∀ v, Col E (E v) 2
  eight : ∀ P, Small P 8 → Col E P 3
  eleven : ∀ P, Cap E P 3 → Small P 11
theorem alphaThree (H : LocalData E) (h : Cap E P 3) : Col E P 4 := by
  classical
  by_cases h' : Cap E P 2
  · have bound : Small P 8 := by
      intro l nd sub
      let S := fun x => x ∈ l.take 8
      have sub' : ∀ x, S x → P x := fun x hx => sub x (List.mem_of_mem_take hx)
      have nd' := (List.take_sublist 8 l).nodup nd
      have small : Small S 8 := by
        intro r nr hs
        have := nr.length_le_of_subset (show r ⊆ l.take 8 from fun {_} hx => hs _ hx)
        simp only [List.length_take] at this
        omega
      have top := countColors (H.eight S small) (b:=2)
        (fun T st => h' T (fun x hx => sub' x (st x hx))) (l.take 8) nd' (fun _ h => h)
      simp only [List.length_take] at top
      omega
    obtain ⟨c,hc,hp⟩ := H.eight _ bound
    exact ⟨c,fun x hx => Nat.lt_succ_of_lt (hc x hx),hp⟩
  · exact peel (H.eleven P h) h' H.eight

theorem alphaFour (H : LocalData E) (h : Cap E P 4) : Col E P 6 := by
  classical
  by_cases hne : ∃ v, P v
  · obtain ⟨v,hv⟩ := hne
    let R := fun x => P x ∧ x ≠ v ∧ ¬ E v x
    have cap : Cap E R 3 := by
      intro S sub stab l nd ins
      have ps : ∀ x, S x → R x := sub
      have ext : Stable E (fun x => x = v ∨ S x) := by
        intro x y hx hy e
        rcases hx with rfl|sx <;> rcases hy with rfl|sy
        · exact H.irrefl _ e
        · exact (ps _ sy).2.2 e
        · exact (ps _ sx).2.2 (H.symm _ _ e)
        · exact stab _ _ sx sy e
      have t := h _ (fun x hx => hx.elim (fun he => he.symm ▸ hv)
        (fun sx => (ps x sx).1)) ext (v::l) (List.nodup_cons.mpr
          ⟨fun hm => (ps _ (ins _ hm)).2.1 rfl,nd⟩) (by
            intro x hx
            exact (List.mem_cons.mp hx).imp_right (ins x))
      simp only [List.length_cons] at t
      omega
    obtain ⟨c,cb,cp⟩ := alphaThree H cap
    have plus : Col E (fun x => x = v ∨ R x) 4 := by
      refine ⟨fun x => if x = v then 0 else c x, ?_, ?_⟩
      · intro x hx
        dsimp
        split
        · decide
        · next hn => exact cb x (hx.resolve_left hn)
      · intro x y hx hy e
        rcases hx with rfl|rx <;> rcases hy with rfl|ry
        · exact (H.irrefl _ e).elim
        · exact (ry.2.2 e).elim
        · exact (rx.2.2 (H.symm _ _ e)).elim
        · simpa only [ite_eq_right rx.2.1,ite_eq_right ry.2.1] using cp _ _ rx ry e
    apply restrictCol (combine plus (H.localTwo v))
    intro x hx
    by_cases hxv : x = v
    · exact Or.inl (Or.inl hxv)
    by_cases edge : E v x
    · exact Or.inr edge
    exact Or.inl (Or.inr ⟨hx,hxv,edge⟩)
  · exact ⟨fun _ => 0,fun _ _ => by exact Nat.zero_lt_succ 5,fun x _ hx => (hne ⟨x,hx⟩).elim⟩

theorem orderBound (H : LocalData E) (h : Small P 21) : Col E P 6 := by
  classical
  by_cases a4 : Cap E P 4
  · exact alphaFour H a4
  apply peel h a4
  intro Q hq
  by_cases a3 : Cap E Q 3
  · obtain ⟨c,hc,hp⟩ := alphaThree H a3
    exact ⟨c,fun x hx => Nat.lt_succ_of_lt (hc x hx),hp⟩
  apply peel hq a3
  intro R hr
  by_cases cap : Cap E R 3
  · exact alphaThree H cap
  exact peel hr cap H.eight

/-- If adding an independent set blocks every k-colouring, some row sees
    the entire palette of each individual colouring. -/
theorem rainbow (symm : ∀ x y, E x y → E y x) (pos : 0 < a)
    (ind : Stable E Q) (hard : ¬ Col E (fun x => P x ∨ Q x) a)
    (c : V → Nat) (cb : ∀ x, P x → c x < a)
    (cp : ∀ x y, P x → P y → E x y → c x ≠ c y) :
    ∃ x, Q x ∧ ∀ i, i < a → ∃ y, P y ∧ E x y ∧ c y = i := by
  classical
  apply Classical.byContradiction
  intro fail
  have chooseColor : ∀ x, ∃ i, i < a ∧ (Q x → ∀ y, P y → E x y → c y ≠ i) := by
    intro x
    by_cases inQ : Q x
    · apply Classical.byContradiction
      intro bad
      apply fail
      refine ⟨x,inQ,?_⟩
      intro i hi
      apply Classical.byContradiction
      intro missing
      exact bad ⟨i,hi,fun _ y hy e he => missing ⟨y,hy,e,he⟩⟩
    · exact ⟨0,pos,fun h => (inQ h).elim⟩
  let d := fun x => Classical.choose (chooseColor x)
  have spec := fun x => Classical.choose_spec (chooseColor x)
  apply hard
  refine ⟨fun x => if P x then c x else d x, ?_, ?_⟩
  · intro x _
    dsimp
    split
    · next px => exact cb x px
    · exact (spec x).1
  · intro x y hx hy e
    dsimp
    split <;> rename_i px <;> split <;> rename_i py
    · exact cp x y px py e
    · exact (spec y).2 (hy.resolve_left py) x px (symm x y e)
    · exact Ne.symm ((spec x).2 (hx.resolve_left px) y py e)
    · exact (ind x y (hx.resolve_left px) (hy.resolve_left py) e).elim

#print axioms alphaFour
#print axioms orderBound
#print axioms rainbow
end Tihany

namespace Tihany
variable {V : Type} {E : V → V → Prop} {P : V → Prop}

/-- Apply the stronger finite lemma only at small ambient order. -/
theorem order23 (H : LocalData E) (nine : ∀ Q, Small Q 9 → Col E Q 3)
    (h : Small P 22) : Col E P 6 := by
  classical
  by_cases a4 : Cap E P 4
  · exact alphaFour H a4
  apply peel h a4
  intro Q hq
  by_cases a3 : Cap E Q 3
  · obtain ⟨c,hc,hp⟩ := alphaThree H a3
    exact ⟨c,fun x hx => Nat.lt_succ_of_lt (hc x hx),hp⟩
  apply peel hq a3
  intro R hr
  by_cases cap : Cap E R 3
  · exact alphaThree H cap
  exact peel hr cap nine

/-- Check the table against the necessary clique inequality in RANGES.md.
    c <= 2 is handled by a separate proof. -/
def validRange (s t : Nat) : Bool :=
  decide (4 ≤ s ∧ s ≤ t ∧ 2*s ≤ t+7) &&
    (List.range (t-s)).all (fun c =>
      let b := t-1-c
      let w := s+c
      decide (c ≤ 2 ∨ (2*c*w*(w-1) + (3*b-2*s)*c*(c-1) < b*w*(w-1))))

def table : List (Nat × Nat × Nat) :=
  [(4,4,7),(5,5,8),(6,6,9),(7,7,11),(8,9,12),(9,11,14),
   (10,13,15),(11,15,17),(12,17,18),(13,19,19),(14,21,21)]

theorem checkRanges : (table.all (fun (s,lo,hi) =>
    (List.range (hi+1-lo)).all (fun i => validRange s (lo+i)))) = true := by
  decide +kernel

#print axioms order23
#print axioms checkRanges
end Tihany
