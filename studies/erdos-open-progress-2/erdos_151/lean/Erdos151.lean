import Init

/-! Deterministic part of the diamond estimate. The order labels of a finite
graph may always be taken in Nat. We even allow arbitrary types with labels. -/
namespace Erdos151
variable {V : Type} (E : V → V → Prop)

def IsClique (C : V → Prop) : Prop :=
  ∀ x y, C x → C y → x ≠ y → E x y

def Blocked (C : V → Prop) : Prop :=
  ∀ z, ¬ C z → ∃ y, C y ∧ ¬ E z y

def Two (C : V → Prop) : Prop := ∃ x y, C x ∧ C y ∧ x ≠ y

def Near (z x : V) : Prop := z = x ∨ E z x

def Select (U : V → Prop) (key : V → Nat) (x y : V) : Prop :=
  U x ∧ U y ∧ x ≠ y ∧ E x y ∧
  ∃ z, U z ∧ (Near E z x ∨ Near E z y) ∧
    (∀ w, U w → (Near E w x ∨ Near E w y) → key z ≤ key w) ∧
    (z = x ∨ z = y ∨ ¬ E z x ∨ ¬ E z y)

private theorem least (key : V → Nat) (P : V → Prop) (existsP : ∃ a, P a) :
    ∃ z, P z ∧ ∀ w, P w → key z ≤ key w := by
  classical
  have aux : ∀ n : Nat, (∃ x, P x ∧ key x ≤ n) →
      ∃ z, P z ∧ ∀ w, P w → key z ≤ key w := by
    intro n
    induction n with
    | zero =>
      rintro ⟨a, ha, hk⟩
      exact ⟨a, ha, fun _ _ => Nat.le_trans hk (Nat.zero_le _)⟩
    | succ n ih =>
      rintro ⟨a, ha, hk⟩
      by_cases h : ∃ x, P x ∧ key x ≤ n
      · exact ih h
      · refine ⟨a, ha, fun w hw => ?_⟩
        have hn : ¬ key w ≤ n := fun hl => h ⟨w, hw, hl⟩
        omega
  obtain ⟨x,hx⟩ := existsP
  exact aux (key x) ⟨x,hx,Nat.le_refl _⟩

theorem edge_hit (U C : V → Prop) (key : V → Nat)
    (inside : ∀ x, C x → U x) (cl : IsClique E C)
    (maximal : ∀ z, U z → ¬ C z → ∃ y, C y ∧ ¬ E z y) (big : Two C) :
    ∃ x y, C x ∧ C y ∧ Select E U key x y := by
  classical
  obtain ⟨a,b,ha,hb,hab⟩ := big
  let P := fun z => U z ∧ ∃ x, C x ∧ Near E z x
  obtain ⟨z,⟨uz,x,hx,hzx⟩,hz⟩ :=
    least key P ⟨a,inside a ha,a,ha,Or.inl rfl⟩
  have usePair (r s : V) (cr : C r) (cs : C s) (ne : r ≠ s) (nr : Near E z r)
      (witness : z = r ∨ ¬ E z s) : Select E U key r s := by
    refine ⟨inside r cr, inside s cs, ne, cl r s cr cs ne, z, uz, Or.inl nr, ?_, ?_⟩
    · intro w hw h
      cases h with
      | inl h => exact hz w ⟨hw,r,cr,h⟩
      | inr h => exact hz w ⟨hw,s,cs,h⟩
    · exact witness.imp_right (fun h => Or.inr (Or.inr h))
  by_cases cz : C z
  · by_cases h : z = a
    · subst z
      exact ⟨a,b,ha,hb,usePair a b ha hb hab (Or.inl rfl) (Or.inl rfl)⟩
    · exact ⟨z,a,cz,ha,usePair z a cz ha h (Or.inl rfl) (Or.inl rfl)⟩
  · obtain ⟨y,hy,hyz⟩ := maximal z uz cz
    have ne : x ≠ y := by
      intro he
      subst y
      exact hzx.elim (fun h => cz (h.symm ▸ hx)) hyz
    exact ⟨x,y,hx,hy,usePair x y hx hy ne hzx (Or.inr hyz)⟩

def ChosenTriple (keys : V → V → Nat) (order : V → Nat) (v x y : V) : Prop :=
  order v < order x ∧ order v < order y ∧ Select E (E v) (keys v) x y

theorem triple_hit (C : V → Prop) (keys : V → V → Nat) (order : V → Nat)
    (inj : ∀ i j, order i = order j → i = j)
    (symm : ∀ x y, E x y → E y x) (loopless : ∀ v, ¬ E v v)
    (cl : IsClique E C) (maximal : Blocked E C)
    (big : ∃ a b c, C a ∧ C b ∧ C c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ v x y, C v ∧ C x ∧ C y ∧ ChosenTriple E keys order v x y := by
  classical
  obtain ⟨a,b,c,ca,cb,cc,ab,ac,bc⟩ := big
  obtain ⟨v,cv,minimal⟩ := least order C ⟨a,ca⟩
  let D := fun x => C x ∧ v ≠ x
  have two : Two D := by
    by_cases h : v = a
    · subst v
      exact ⟨b,c,⟨cb,ab⟩,⟨cc,ac⟩,bc⟩
    by_cases h' : v = b
    · subst v
      exact ⟨a,c,⟨ca,h⟩,⟨cc,bc⟩,ac⟩
    exact ⟨a,b,⟨ca,h⟩,⟨cb,h'⟩,ab⟩
  have maximalD : ∀ z, E v z → ¬ D z → ∃ y, D y ∧ ¬ E z y := by
    intro z vz nz
    have ne : v ≠ z := by
      intro eq
      subst z
      exact loopless v vz
    obtain ⟨y,cy,hy⟩ := maximal z (fun cz => nz ⟨cz,ne⟩)
    refine ⟨y,⟨cy,?_⟩,hy⟩
    intro eq
    subst y
    exact hy (symm _ _ vz)
  obtain ⟨x,y,dx,dy,h⟩ := edge_hit E (E v) D (keys v)
    (fun j dj => cl v j cv dj.1 dj.2) (fun i j di dj => cl i j di.1 dj.1) maximalD two
  have earlier (z : V) (dz : D z) : order v < order z :=
    Nat.lt_of_le_of_ne (minimal z dz.1) (fun eq => dz.2 (inj _ _ eq))
  exact ⟨v,x,y,cv,dx.1,dy.1,earlier x dx,earlier y dy,h⟩

#print axioms edge_hit
#print axioms triple_hit
end Erdos151
