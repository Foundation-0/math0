import AbelianWalsh.Large
import AbelianWalsh.Unsafe

/-
Excluded minors are carried by affine maps, complements and projections.
-/

namespace AbelianWalsh

/-- Some set obtained by complements and projections is excluded. -/
def Bad (k : Nat) (S : Subset k) : Prop := ∃ (m : Nat) (T : Subset m), Minor S m T ∧ Forbidden m T

theorem Minor.trans {k m n : Nat} {S : Subset k} {T : Subset m} {R : Subset n} (h : Minor S m T)
    (h' : Minor T n R) : Minor S n R := by
  induction h' with
  | refl => exact h
  | comp _ ih => exact ih.comp
  | proj a ha _ ih => exact ih.proj a ha

/-- Compose a set with an affine map. -/
def pull {k : Nat} (S : Subset k) (f : LinIso k) (b : V k) : Subset k := fun x => S (f.to x + b)

/-- The isomorphism of quotients induced by a linear isomorphism. -/
def LinIso.quot {k : Nat} (f : LinIso (k + 1)) (a : V (k + 1)) (ha : a ≠ 0) (hb : f.to a ≠ 0) : LinIso k where
  to x := quo (f.to a) (f.to (sec a x))
  inv y := quo a (f.inv (sec (f.to a) y))
  map_add x y := by rw [sec_add, f.map_add, quo_add hb]
  inv_to x := by
    rw [sec_quo hb, f.inv_add, f.inv_to]
    have : ∀ c : Bool, f.inv (smul c (f.to a)) = smul c a := fun c => by
      unfold smul; cases c
      · exact f.symm.map_zero
      · exact f.inv_to a
    rw [this, quo_add ha, quo_sec ha]
    have : ∀ c : Bool, quo a (smul c a) = 0 := fun c => by
      unfold smul; cases c
      · exact (quo_pull ha).zero
      · exact quo_self ha
    rw [this, AbelianWalsh.add_zero]
  to_inv y := by
    rw [sec_quo ha, f.map_add, f.to_inv]
    have : ∀ c : Bool, f.to (smul c a) = smul c (f.to a) := fun c => by
      unfold smul; cases c
      · exact f.map_zero
      · rfl
    rw [this, quo_add hb, quo_sec hb]
    have : ∀ c : Bool, quo (f.to a) (smul c (f.to a)) = 0 := fun c => by
      unfold smul; cases c
      · exact (quo_pull hb).zero
      · exact quo_self hb
    rw [this, AbelianWalsh.add_zero]

theorem LinIso.ne_zero {k : Nat} (f : LinIso k) {a : V k} (ha : a ≠ 0) : f.to a ≠ 0 := fun e =>
  ha (by rw [← f.inv_to a, e]; exact f.symm.map_zero)

/-- Projections commute with affine maps. -/
theorem proj_pull {k : Nat} (S : Subset (k + 1)) (f : LinIso (k + 1)) (b a : V (k + 1)) (ha : a ≠ 0) :
    proj a (pull S f b) = pull (proj (f.to a) S) (f.quot a ha (f.ne_zero ha)) (quo (f.to a) b) := by
  funext x
  show (S (f.to (sec a x) + b) || S (f.to (sec a x + a) + b)) =
    proj (f.to a) S (quo (f.to a) (f.to (sec a x)) + quo (f.to a) b)
  rw [← quo_add (f.ne_zero ha), proj_quo (f.ne_zero ha), f.map_add,
    show f.to (sec a x) + f.to a + b = f.to (sec a x) + b + f.to a by simp only [ac]]

theorem pull_inv {k : Nat} (S : Subset k) (f : LinIso k) (b : V k) :
    pull (pull S f b) f.symm (f.inv b) = S := by
  funext x
  show S (f.to (f.inv x + f.inv b) + b) = S x
  rw [← f.inv_add, f.to_inv, add_right_cancel']

/-- Minors of an affine image are affine images of minors. -/
theorem Minor.pull {k m : Nat} {S : Subset k} {T : Subset m} (h : Minor S m T) (f : LinIso k) (b : V k) :
    ∃ (g : LinIso m) (c : V m), Minor (AbelianWalsh.pull S f b) m (AbelianWalsh.pull T g c) := by
  induction h with
  | refl => exact ⟨f, b, .refl⟩
  | comp _ ih =>
    obtain ⟨g, c, h⟩ := ih
    exact ⟨g, c, h.comp⟩
  | @proj m T a ha _ ih =>
    obtain ⟨g, c, h⟩ := ih
    have h1 : g.inv a ≠ 0 := g.symm.ne_zero ha
    have h2 := h.proj (g.inv a) h1
    rw [proj_pull _ _ _ _ h1] at h2
    have e : g.to (g.inv a) = a := g.to_inv a
    generalize hh : g.quot (g.inv a) h1 (g.ne_zero h1) = q at h2
    refine ⟨q, quo a c, ?_⟩
    rw [e] at h2; exact h2

theorem Bad.pull {k : Nat} {S : Subset k} (h : Bad k S) (f : LinIso k) (b : V k) :
    Bad k (AbelianWalsh.pull S f b) := by
  obtain ⟨m, T, h1, h2⟩ := h
  obtain ⟨g, c, h3⟩ := h1.pull f b
  exact ⟨m, _, h3, h2.affine g c⟩

theorem Bad.of_minor {k m : Nat} {S : Subset k} {T : Subset m} (h : Minor S m T) (h' : Bad m T) : Bad k S := by
  obtain ⟨n, R, h1, h2⟩ := h'
  exact ⟨n, R, h.trans h1, h2⟩

theorem Bad.compl {k : Nat} {S : Subset k} (h : Bad k (comp S)) : Bad k S := h.of_minor (.comp .refl)

/-- The alternative proved for every set. -/
def Fine (k : Nat) (S : Subset k) : Prop := U k S ∨ Bad k S

theorem Fine.pull {k : Nat} {S : Subset k} (h : Fine k S) (f : LinIso k) (b : V k) :
    Fine k (AbelianWalsh.pull S f b) := h.imp (fun h => h.affine f b) (fun h => h.pull f b)

theorem Fine.compl {k : Nat} {S : Subset k} (h : Fine k (comp S)) : Fine k S := h.imp U.of_comp Bad.compl

end AbelianWalsh
