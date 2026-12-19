import Init

namespace Theta
abbrev E := Nat × Nat
abbrev C := {e : E // e.1 ≠ e.2}
abbrev T := C × C

def short (a : C) (e : E) :=
  (a.val.1 = e.1 ∨ a.val.1 = e.2) ∧ (a.val.2 = e.1 ∨ a.val.2 = e.2)
def clash (e : E) (x y : Nat) := x = e.1 ∨ x = y ∨ y = e.2
def long (t : T) (e : E) :=
  let a := t.1.val
  let b := t.2.val
  clash e a.1 b.1 ∧ clash e a.1 b.2 ∧ clash e a.2 b.1 ∧ clash e a.2 b.2

theorem two (a : C) (e : E) :
    short a e ↔ e = a.val ∨ e = a.val.swap := by
  have := a.property
  grind [short, Prod.ext, Prod.swap]

theorem unique (t : T) (e f : E) (h : long t e)
    (n : e.1 ≠ e.2) (g : long t f) : f = e := by
  have := t.1.property
  have hb := t.2.property
  grind [long, clash, Prod.ext]


def hit (A : List C) (L : List T) (e : E) :=
  (∃ a ∈ A, short a e) ∨ ∃ t ∈ L, long t e

theorem count (L : List T) :
    ∃ (X : List E) (Y : List Nat), 2*X.length + Y.length ≤ 2*L.length ∧
      ∀ t ∈ L, ∀ e, long t e → (e ∈ X ∧ e.1 ≠ e.2) ∨ (e.1 = e.2 ∧ e.1 ∈ Y) := by
  induction L with
  | nil => exact ⟨[], [], by simp⟩
  | cons t l ih =>
    obtain ⟨X,Y,h,g⟩ := ih
    by_cases q : ∃ e : E, long t e ∧ e.1 ≠ e.2
    · obtain ⟨e,b,n⟩ := q
      refine ⟨e::X,Y,by simp; omega,?_⟩
      grind [unique]
    · refine ⟨X,t.1.val.1::t.1.val.2::Y,by simp; omega,?_⟩
      have := t.1.property
      have hb := t.2.property
      grind [long,clash]

def key (e : E) := (min e.1 e.2, max e.1 e.2)
def pairs (P S : List C) := (P ++ S).map Subtype.val ++ P.map (·.val.swap)
def blocks (P S : List C) (D : List Nat) (A : List C) (L : List T) :=
  (∀ e ∈ pairs P S, hit A L e) ∧ ∀ x ∈ D, hit A L (x,x)

def need (p s d k : Nat) := (d+1)/2 + (p+s-k) + (p-k)

theorem lower (P S : List C) (D : List Nat) (A : List C) (L : List T)
    (hD : D.Nodup) (hF : (pairs P S).Nodup)
    (hK : ((P ++ S).map fun a => key a.val).Nodup)
    (h : blocks P S D A L) :
    need P.length S.length D.length A.length ≤ L.length := by
  obtain ⟨X,Y,b,g⟩ := count L
  have dy : D ⊆ Y := by
    intro x hx
    rcases h.2 x hx with ⟨a,_,ha⟩ | ⟨t,ht,ha⟩
    · have := a.property
      grind [short]
    · specialize g t ht _ ha
      grind
  have off : ∀ e ∈ pairs P S, e.1 ≠ e.2 := by
    intro e he
    simp only [pairs, List.mem_append, List.mem_map] at he
    rcases he with ⟨a,_,rfl⟩ | ⟨a,_,rfl⟩
    · exact a.property
    · exact Ne.symm a.property
  have sub : pairs P S ⊆ A.map Subtype.val ++ A.map (·.val.swap) ++ X := by
    intro e he
    rcases h.1 e he with ⟨a,ha,hb⟩ | ⟨t,ht,hl⟩
    · simp only [List.mem_append,List.mem_map]
      grind [two]
    · specialize g t ht e hl
      grind
  have ks : ((P ++ S).map fun a => key a.val) ⊆
      (A.map fun a => key a.val) ++ X.map key := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have hm : a.val ∈ pairs P S := List.mem_append.mpr (.inl (List.mem_map_of_mem ha))
    have r := sub hm
    simp only [List.mem_append, List.mem_map] at r ⊢
    rcases r with (⟨c,hc,hv⟩ | ⟨c,hc,hv⟩) | r
    · exact .inl ⟨c,hc,congrArg key hv⟩
    · exact .inl ⟨c,hc,by rw [← hv]; simp [key,Nat.min_comm,Nat.max_comm]⟩
    · exact .inr ⟨_,r,rfl⟩
  have d := hD.length_le_of_subset dy
  have f := hF.length_le_of_subset sub
  have k := hK.length_le_of_subset ks
  simp [pairs] at f k
  unfold need
  omega

def one (e : E) : T :=
  let z := e.1 + e.2 + 1
  (⟨(e.1,z),by dsimp [z]; omega⟩,⟨(e.2,z),by dsimp [z]; omega⟩)

theorem kill (e : E) : long (one e) e := by simp [one,long,clash]

theorem pack (D : List Nat) (h : D.Nodup) :
    ∃ L : List T, L.length = (D.length+1)/2 ∧
      ∀ x ∈ D, ∃ t ∈ L, long t (x,x) := by
  match D with
  | [] => exact ⟨[],by simp⟩
  | [x] =>
    refine ⟨[one (x,x)],by simp,?_⟩
    simpa using kill (x,x)
  | x::y::ys =>
    simp only [List.nodup_cons,List.mem_cons] at h
    let a : C := ⟨(x,y),fun n => h.1 (.inl n)⟩
    obtain ⟨L,b,g⟩ := pack ys h.2.2
    refine ⟨(a,a)::L,by simp; omega,?_⟩
    have c : long (a,a) (x,x) := by simp [a,long,clash]
    have d : long (a,a) (y,y) := by simp [a,long,clash]
    grind

theorem splitAt {a : C} {l : List C} (k : Nat) (h : a ∈ l) :
    a ∈ l.take k ∨ a ∈ l.drop k := by
  rw [← List.mem_append,List.take_append_drop]
  exact h

theorem sharp (P S : List C) (D : List Nat) (k : Nat) (h : D.Nodup) :
    ∃ A L, List.length A = k ∧ List.length L = need P.length S.length D.length k ∧
      blocks P S D A L := by
  obtain ⟨B,b,g⟩ := pack D h
  let U := (P ++ S).take k
  let A := U ++ List.replicate (k-U.length) (one (0,0)).1
  let R := ((P ++ S).drop k).map Subtype.val ++ (P.drop k).map (·.val.swap)
  let L := B ++ R.map one
  have left : ∀ a ∈ U, ∀ e, e = a.val ∨ e = a.val.swap → hit A L e :=
    fun a ha e he => .inl ⟨a,List.mem_append_left _ ha,(two a e).mpr he⟩
  have right : ∀ e ∈ R, hit A L e := fun e he =>
    .inr ⟨one e,List.mem_append_right _ (List.mem_map_of_mem he),kill e⟩
  refine ⟨A,L,by simp [A,U]; omega,by simp [L,R,b,need,Nat.add_assoc],?_,?_⟩
  · intro e he
    simp only [pairs,List.mem_append,List.mem_map] at he
    rcases he with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · rcases splitAt k (List.mem_append.mpr ha) with r | r
      · exact left a r _ (.inl rfl)
      · exact right _ (List.mem_append_left _ (List.mem_map_of_mem r))
    · rcases splitAt k ha with r | r
      · exact left a (by unfold U; rw [List.take_append]; exact List.mem_append_left _ r)
          _ (.inr rfl)
      · exact right _ (List.mem_append_right _ (List.mem_map_of_mem r))
  · intro x hx
    obtain ⟨t,ht,f⟩ := g x hx
    exact .inr ⟨t,List.mem_append_left _ ht,f⟩

end Theta
