import Init

/- List sums, cubic sections and a weighted lower bound for Hamming coverings. -/
namespace Cubes

private theorem distR (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

private theorem swap (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a b, assoc]

private theorem cancel {a b c : Nat} (h : a+c ≤ b+c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem minus {a b : Nat} (h : b ≤ a) : a-b+b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ a => rw [Nat.succ_sub_succ_eq_sub]; exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

variable {α β γ : Type}

def total : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + total l f

theorem const (l : List α) (k : Nat) : total l (fun _ => k) = l.length * k := by
  induction l with
  | nil => exact (Nat.zero_mul k).symm
  | cons a l ih => rw [total, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem plus (l : List α) (f g : α → Nat) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total, ih, total, total, Nat.add_assoc, Nat.add_left_comm (g a), ← Nat.add_assoc]

theorem scale (l : List α) (k : Nat) (f : α → Nat) :
    total l (fun a => k * f a) = k * total l f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [total, ih, total, Nat.mul_add]

theorem mono (l : List α) {f g : α → Nat} (h : ∀ a, a ∈ l → f a ≤ g a) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    exact Nat.add_le_add (h a (.head _)) (ih fun b hb => h b (.tail a hb))

theorem congr (l : List α) {f g : α → Nat} (h : ∀ a, f a = g a) :
    total l f = total l g :=
  Nat.le_antisymm (mono l fun a _ => Nat.le_of_eq (h a))
    (mono l fun a _ => Nat.le_of_eq (h a).symm)

theorem flip (l : List α) (r : List β) (f : α → β → Nat) :
    total l (fun x => total r (f x)) = total r (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil => exact ((const r 0).trans (Nat.mul_zero _)).symm
  | cons a l ih => rw [total, ih, ← plus]; rfl

theorem rotate (l : List α) (m : List β) (n : List γ) (f : α → β → γ → Nat) :
    total l (fun x => total m (fun y => total n (f x y))) =
      total m (fun y => total n (fun z => total l (fun x => f x y z))) := by
  rw [flip l m]
  exact congr m fun y => flip l n (fun x => f x y)

theorem oneTerm {l : List α} {a : α} (h : a ∈ l) (f : α → Nat) : f a ≤ total l f := by
  induction h with
  | head => exact Nat.le_add_right _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

def Unique : List α → Prop
  | [] => True
  | x :: xs => (x ∉ xs) ∧ Unique xs

theorem uncons {x y : α} {xs : List α} (h : x ∈ y :: xs) : x = y ∨ x ∈ xs := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

theorem alph (q : Nat) : ∃ l : List (Fin q), Unique l ∧ l.length = q ∧ ∀ x, x ∈ l := by
  induction q with
  | zero => exact ⟨[], True.intro, rfl, fun x => False.elim (Nat.not_lt_zero _ x.isLt)⟩
  | succ q ih =>
    obtain ⟨l,u,len,all⟩ := ih
    have sub (t : List (Fin q)) (x : Fin (q+1)) (hx : x ∈ t.map Fin.succ) :
        ∃ y, y ∈ t ∧ y.succ = x := by
      induction t with
      | nil => exact False.elim (List.not_mem_nil hx)
      | cons a t ih =>
        rcases uncons hx with e | e
        · exact ⟨a, .head _, e.symm⟩
        · obtain ⟨b,hb,eq⟩ := ih e
          exact ⟨b,.tail _ hb,eq⟩
    have liftU (t : List (Fin q)) (ut : Unique t) : Unique (t.map Fin.succ) := by
      induction t with
      | nil => exact True.intro
      | cons a t ih =>
        refine ⟨fun h => ?_, ih ut.2⟩
        obtain ⟨b,hb,eq⟩ := sub t _ h
        exact ut.1 (Fin.succ_inj.mp eq ▸ hb)
    have len' (t : List (Fin q)) : (t.map Fin.succ).length = t.length := by
      induction t with
      | nil => rfl
      | cons a t ih => exact congrArg Nat.succ ih
    refine ⟨(⟨0,Nat.succ_pos q⟩ : Fin (q+1)) :: l.map Fin.succ, ⟨fun h => ?_,liftU l u⟩, congrArg Nat.succ ((len' l).trans len), ?_⟩
    · obtain ⟨b,_,eq⟩ := sub l _ h
      exact Nat.not_succ_le_zero _ (Nat.le_of_eq (congrArg Fin.val eq : b.val+1 = 0))
    · intro x
      cases x with
      | mk i hi =>
        cases i with
        | zero => exact .head _
        | succ j =>
          let a : Fin q := ⟨j,Nat.le_of_succ_le_succ hi⟩
          have liftM (t : List (Fin q)) (ha : a ∈ t) : a.succ ∈ t.map Fin.succ := by
            induction ha with
            | head => exact .head _
            | tail _ _ ih => exact .tail _ ih
          exact .tail _ (liftM l (all a))

theorem memOr [DecidableEq α] (x : α) (l : List α) : x ∈ l ∨ x ∉ l := by
  induction l with
  | nil => exact .inr List.not_mem_nil
  | cons y l ih =>
    by_cases h : x = y
    · subst x; exact .inl (.head _)
    · rcases ih with e|e
      · exact .inl (.tail y e)
      · exact .inr fun hx => (uncons hx).elim h e

theorem omitOne (x : α) (l : List α) (u : Unique l) (hp : 0 < l.length)
    [DecidableEq α] :
    ∃ t : List α, Unique t ∧ t.length+1 = l.length ∧ ∀ y, y ∈ t → y ∈ l ∧ y ≠ x := by
  induction l with
  | nil => exact False.elim (Nat.lt_irrefl _ hp)
  | cons a l ih =>
    rcases memOr x l with h|h
    · have pos : 0 < l.length := by
        cases l with
        | nil => exact False.elim (List.not_mem_nil h)
        | cons => exact Nat.succ_pos _
      obtain ⟨t,ut,lt,st⟩ := ih u.2 pos
      refine ⟨a :: t, ⟨fun ha => u.1 (st _ ha).1,ut⟩,congrArg Nat.succ lt,?_⟩
      intro y hy
      rcases uncons hy with e|e
      · subst y
        exact ⟨.head _, fun eq => u.1 (eq.symm ▸ h)⟩
      · exact ⟨.tail _ (st _ e).1,(st _ e).2⟩
    · exact ⟨l,u.2,rfl,fun y hy => ⟨.tail _ hy,fun eq => h (eq ▸ hy)⟩⟩

theorem omitMany [DecidableEq β] (l : List β) (u : Unique l) (b : List α) (f : α → β)
    (hb : b.length ≤ l.length) :
    ∃ t : List β, Unique t ∧ t.length + b.length = l.length ∧
      ∀ x, x ∈ t → ∀ i, i ∈ b → f i ≠ x := by
  induction b generalizing l with
  | nil => exact ⟨l,u,rfl,fun _ _ _ hi => False.elim (List.not_mem_nil hi)⟩
  | cons i b ih =>
    obtain ⟨t,ut,lt,no⟩ := ih l u (Nat.le_trans (Nat.le_succ _) hb)
    have ht : 0 < t.length := by
      cases e : t.length with
      | zero =>
        rw [e, Nat.zero_add] at lt
        rw [← lt] at hb
        exact False.elim (Nat.not_succ_le_self _ hb)
      | succ => exact Nat.succ_pos _
    obtain ⟨r,ur,lr,sr⟩ := omitOne (f i) t ut ht
    refine ⟨r,ur,?_,?_⟩
    · rw [List.length_cons, ← lt, ← lr, Nat.succ_add]; rfl
    · intro x hx j hj
      rcases uncons hj with e|e
      · subst j
        exact fun h => (sr x hx).2 h.symm
      · exact no x (sr x hx).1 j e

/- A projection marks a symbol at most once per row. -/
variable [DecidableEq β]
private def membership (x : β) : (xs : List β) → Decidable (x ∈ xs)
  | [] => .isFalse List.not_mem_nil
  | y :: ys =>
    if h : x = y then .isTrue (h.symm ▸ (List.Mem.head ys : y ∈ y :: ys))
    else match membership x ys with
    | .isTrue t => .isTrue (.tail y t)
    | .isFalse t => .isFalse fun hx => (uncons hx).elim h t

local instance (priority := high) (x : β) (l : List β) : Decidable (x ∈ l) := membership x l

def bit (x y : β) : Nat := if x = y then 1 else 0

theorem countOne (x : β) (l : List β) (u : Unique l) :
    total l (bit x) = if x ∈ l then 1 else 0 := by
  induction l with
  | nil => exact (ite_eq_right List.not_mem_nil).symm
  | cons y l ih =>
    rw [total, ih u.2]
    by_cases h : x = y
    · subst x
      have e : y ∈ y :: l := .head _
      rw [ite_eq_left e, ite_eq_right u.1, bit, ite_eq_left rfl]
    · rw [bit, ite_eq_right h, Nat.zero_add]
      rcases memOr x l with t|t
      · have e : x ∈ y :: l := .tail y t
        rw [ite_eq_left t, ite_eq_left e]
      · rw [ite_eq_right t, ite_eq_right (fun hh => (uncons hh).elim h t)]

def mark (I : List α) (f : α → β) (x : β) : Nat :=
  if x ∈ I.map f then 1 else 0

theorem here {I : List α} (f : α → β) {i : α} (hi : i ∈ I) :
    mark I f (f i) = 1 := by
  apply ite_eq_left
  induction hi with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem binary (I : List α) (f : α → β) (x : β) :
    mark I f x = 0 ∨ mark I f x = 1 := by
  unfold mark
  rcases memOr x (I.map f) with h|h
  · exact .inr (ite_eq_left h)
  · exact .inl (ite_eq_right h)

omit [DecidableEq β] in
private theorem inMap {x : β} {J : List α} (f : α → β) (hy : x ∈ J.map f) :
    ∃ i, i ∈ J ∧ f i = x := by
  induction J with
  | nil => exact False.elim (List.not_mem_nil hy)
  | cons i J ih =>
    rcases uncons hy with e|e
    · exact ⟨i, .head _,e.symm⟩
    · obtain ⟨j,hj,he⟩ := ih e
      exact ⟨j,.tail _ hj,he⟩

private theorem incidence (I : List α) (f : α → β) (l : List β) (u : Unique l) :
    total I (fun i => total l (bit (f i))) ≤ I.length := by
  have h1 (i : α) : total l (bit (f i)) ≤ 1 := by
    rw [countOne _ _ u]
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  exact Nat.le_trans (mono I (g := fun _ => 1) (fun i _ => h1 i))
    (Nat.le_of_eq ((const I 1).trans (Nat.mul_one _)))

theorem markBound (I : List α) (f : α → β) (l : List β) (u : Unique l) :
    total l (mark I f) ≤ I.length := by
  have h (x : β) : mark I f x ≤ total I (fun i => bit (f i) x) := by
    rcases memOr x (I.map f) with hx|hx
    · obtain ⟨i,hi,he⟩ := inMap f hx
      have z := oneTerm hi (fun j => bit (f j) x)
      rw [bit, ite_eq_left he] at z
      rw [mark, ite_eq_left hx]
      exact z
    · rw [mark, ite_eq_right hx]
      exact Nat.zero_le _
  apply Nat.le_trans (mono l fun x _ => h x)
  rw [flip l I]
  exact incidence I f l u

def keep (P : α → Prop) [DecidablePred P] : List α → List α
  | [] => []
  | i :: I => if P i then i :: keep P I else keep P I

theorem kept {P : α → Prop} [DecidablePred P] {i : α} {I : List α}
    (hi : i ∈ I) (hp : P i) : i ∈ keep P I := by
  induction hi with
  | head => rw [keep, ite_eq_left hp]; exact .head _
  | tail j _ ih =>
    rw [keep]
    split
    · exact .tail _ ih
    · exact ih

theorem keepLen (P : α → Prop) [DecidablePred P] (I : List α) :
    (keep P I).length = total I (fun i => if P i then 1 else 0) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [keep, total]
    by_cases h : P i
    · rw [ite_eq_left h, ite_eq_left h, List.length_cons, ih, Nat.add_comm]
    · rw [ite_eq_right h, ite_eq_right h, Nat.zero_add, ih]

def fiber (I : List α) (f : α → β) (x : β) := keep (fun i => f i = x) I

theorem fiberBound (I : List α) (f : α → β) (l : List β) (u : Unique l) :
    total l (fun x => (fiber I f x).length) ≤ I.length := by
  unfold fiber
  rw [congr l (g := fun x => total I fun i => bit (f i) x)
        (fun x => keepLen (fun i => f i = x) I), flip l I]
  exact incidence I f l u

theorem fromKeep {P : α → Prop} [DecidablePred P] {i : α} {I : List α}
    (h : i ∈ keep P I) : i ∈ I ∧ P i := by
  induction I with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a I ih =>
    rw [keep] at h
    by_cases ha : P a
    · rw [ite_eq_left ha] at h
      rcases uncons h with e|e
      · subst i; exact ⟨.head _,ha⟩
      · exact ⟨.tail _ (ih e).1,(ih e).2⟩
    · rw [ite_eq_right ha] at h
      exact ⟨.tail _ (ih h).1,(ih h).2⟩

def edge (I : List α) (X Y : α → β) (x y : β) :=
  mark (fiber I X x) Y y

theorem edgeHit {I : List α} (X Y : α → β) {i : α} (hi : i ∈ I) :
    edge I X Y (X i) (Y i) = 1 :=
  here (I := fiber I X (X i)) Y (kept hi rfl)

theorem mirror (I : List α) (X Y : α → β) (x y : β) :
    edge I X Y x y = edge I Y X y x := by
  have move (A B : α → β) (a b : β) (h : b ∈ (fiber I A a).map B) :
      edge I B A b a = 1 := by
    obtain ⟨i,hi,he⟩ := inMap B h
    obtain ⟨hm,hx⟩ := fromKeep hi
    rw [← he, ← hx]
    exact edgeHit B A hm
  rcases memOr y ((fiber I X x).map Y) with h|h
  · rw [move X Y x y h, edge, mark, ite_eq_left h]
  rcases memOr x ((fiber I Y y).map X) with t|t
  · rw [move Y X y x t, edge, mark, ite_eq_left t]
  · rw [edge, edge, mark, mark, ite_eq_right h, ite_eq_right t]

/- A vertex with two incident indicators u and v contributes
   3(u+v) - 4uv. Three such contributions pay for any marked triple. -/
def score (u v : Nat) := 3*(u+v) - 4*(u*v)

theorem scoreId {u v : Nat} (hu : u=0 ∨ u=1) (hv : v=0 ∨ v=1) :
    score u v + 4*(u*v) = 3*(u+v) := by
  rcases hu with h|h <;> rcases hv with k|k <;> rw [h,k] <;> rfl

theorem paid {u v w : Nat} (hu : u=0 ∨ u=1) (hv : v=0 ∨ v=1) (hw : w=0 ∨ w=1)
    (h : u=1 ∨ v=1 ∨ w=1) : 6 ≤ score u w + score v u + score w v := by
  rcases hu with h1|h1 <;> rcases hv with h2|h2 <;> rcases hw with h3|h3 <;>
    rw [h1,h2,h3] at h ⊢
  · exact False.elim ((show ¬(0=1 ∨ 0=1 ∨ 0=1) from by decide) h)
  all_goals decide

omit [DecidableEq β] in
theorem product (l r : List β) (f g : β → Nat) :
    total l (fun x => total r (fun y => f x * g y)) = total l f * total r g := by
  rw [congr l (g := fun x => f x * total r g) (fun x => scale r (f x) g)]
  rw [congr l (g := fun x => total r g * f x) (fun x => Nat.mul_comm _ _), scale, Nat.mul_comm]

omit [DecidableEq β] in
theorem sumScore {s : Nat} {Y Z : List β} (ly : Y.length = s) (lz : Z.length = s)
    (f g : β → Nat) (hf : ∀ y, f y=0 ∨ f y=1) (hg : ∀ z, g z=0 ∨ g z=1) :
    total Y (fun y => total Z (fun z => score (f y) (g z))) + 4*(total Y f * total Z g) =
    3*s*(total Y f + total Z g) := by
  rw [← product Y Z f g, ← scale, ← plus]
  calc
    _ = total Y (fun y => total Z (fun z => 3*(f y+g z))) := by
      apply congr; intro y
      rw [← scale, ← plus]
      exact congr Z fun z => scoreId (hf y) (hg z)
    _ = total Y (fun y => 3*(s*f y + total Z g)) := by
      apply congr; intro y
      rw [scale, plus, const, lz]
    _ = _ := by rw [scale, plus, scale, const, ly, ← Nat.mul_add, assoc]

/- For an s by s plane, a and b count distinct marked neighbours.
   A centre through the vertex contributes at most one of each kind. -/
def valid (s L E : Nat) : Prop :=
  ∀ a, a ≤ s → ∀ b, b ≤ s → 3*s*(a+b) ≤ 2*E+2*L*max a b+4*(a*b)

def fee (I : List α) (X Y Z : α → β) (x y z : β) :=
  score (edge I X Y x y) (edge I X Z x z)

theorem small (I : List α) (f : α → β) (l : List β) :
    total l (mark I f) ≤ l.length := by
  have h (x : β) : mark I f x ≤ 1 :=
    (binary I f x).elim (fun e => e.symm ▸ Nat.zero_le _) (fun e => Nat.le_of_eq e)
  exact Nat.le_trans (mono l (g := fun _ => 1) (fun x _ => h x))
    (Nat.le_of_eq ((const l 1).trans (Nat.mul_one _)))

def cube (xs ys zs : List β) (f : β → β → β → Nat) :=
  total xs fun x => total ys fun y => total zs (f x y)

theorem axis {s L E : Nat} {xs ys zs : List β}
    (ux : Unique xs) (uy : Unique ys) (uz : Unique zs)
    (lx : xs.length = s) (ly : ys.length = s) (lz : zs.length = s)
    (hv : valid s L E) (I : List α) (X Y Z : α → β) :
    cube xs ys zs (fee I X Y Z) ≤ s*(2*E) + 2*L*I.length := by
  have h (x : β) :
      total ys (fun y => total zs (fee I X Y Z x y)) ≤ 2*E+2*L*(fiber I X x).length := by
    let J := fiber I X x
    let f := mark J Y
    let g := mark J Z
    have va := hv _ (Nat.le_trans (small J Y ys) (Nat.le_of_eq ly))
                  _ (Nat.le_trans (small J Z zs) (Nat.le_of_eq lz))
    have ma : max (total ys f) (total zs g) ≤ J.length := by
      rw [Nat.max_def]
      split
      · exact markBound J Z zs uz
      · exact markBound J Y ys uy
    apply cancel (c := 4*(total ys f * total zs g))
    exact Nat.le_trans (Nat.le_of_eq (sumScore ly lz f g (binary J Y) (binary J Z)))
      (Nat.le_trans va (Nat.add_le_add
        (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ ma)) (Nat.le_refl _)))
  unfold cube
  apply Nat.le_trans (mono xs fun x _ => h x)
  rw [plus, const, lx, scale]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (fiberBound I X xs ux))

omit [DecidableEq β] in
theorem addCube (xs ys zs : List β) (f g : β → β → β → Nat) :
    cube xs ys zs (fun x y z => f x y z + g x y z) = cube xs ys zs f + cube xs ys zs g := by
  unfold cube
  rw [← plus]
  apply congr; intro x
  rw [← plus]
  exact congr ys fun y => plus zs (f x y) (g x y)

omit [DecidableEq β] in
theorem scaleCube (xs ys zs : List β) (k : Nat) (f : β → β → β → Nat) :
    cube xs ys zs (fun x y z => k*f x y z) = k*cube xs ys zs f := by
  unfold cube
  rw [← scale]
  apply congr; intro x
  rw [← scale]
  exact congr ys fun y => scale zs k (f x y)

def pt (I : List α) (X Y Z : α → β) (x y z : β) :=
  mark (fiber (fiber I X x) Y y) Z z

theorem points {xs ys zs : List β} (ux : Unique xs) (uy : Unique ys) (uz : Unique zs)
    (I : List α) (X Y Z : α → β) : cube xs ys zs (pt I X Y Z) ≤ I.length := by
  apply Nat.le_trans _ (fiberBound I X xs ux)
  apply mono; intro x _
  apply Nat.le_trans _ (fiberBound _ Y ys uy)
  exact mono ys fun _ _ => markBound _ _ zs uz

def touches (I : List α) (X Y Z : α → β) (x y z : β) :=
  edge I X Y x y = 1 ∨ edge I Y Z y z = 1 ∨ edge I Z X z x = 1

/- Sum the scores on the three axes. Each isolated point costs six. -/
theorem sectionBound {s L E : Nat} {xs ys zs : List β}
    (ux : Unique xs) (uy : Unique ys) (uz : Unique zs)
    (lx : xs.length = s) (ly : ys.length = s) (lz : zs.length = s)
    (hv : valid s L E) (I P : List α) (X Y Z : α → β)
    (cover : ∀ x, x ∈ xs → ∀ y, y ∈ ys → ∀ z, z ∈ zs →
      pt P X Y Z x y z = 1 ∨ touches I X Y Z x y z) :
    s*s*s ≤ P.length + s*E + L*I.length := by
  let F := fee I X Y Z
  let G := fun x y z => fee I Y Z X y z x
  let J := fun x y z => fee I Z X Y z x y
  have h (x : β) (hx : x ∈ xs) (y : β) (hy : y ∈ ys) (z : β) (hz : z ∈ zs) :
      6 ≤ 6 * pt P X Y Z x y z + (F x y z + G x y z + J x y z) := by
    rcases cover x hx y hy z hz with e|e
    · rw [e, Nat.mul_one]; exact Nat.le_add_right _ _
    · apply Nat.le_trans _ (Nat.le_add_left _ _)
      unfold F G J fee
      rw [mirror I X Z, mirror I Y X, mirror I Z Y]
      exact paid (binary _ _ _) (binary _ _ _) (binary _ _ _) e
  have low : cube xs ys zs (fun _ _ _ => 6) ≤
      cube xs ys zs (fun x y z => 6 * pt P X Y Z x y z + (F x y z + G x y z + J x y z)) :=
    mono xs fun x hx => mono ys fun y hy => mono zs (h x hx y hy)
  have cl : cube xs ys zs (fun _ _ _ => 6) = 6*(s*s*s) := by
    unfold cube
    rw [const, const, const, lx, ly, lz, ← assoc, ← assoc, Nat.mul_comm]
  have g : cube xs ys zs G = cube ys zs xs (fee I Y Z X) := rotate xs ys zs G
  have j : cube xs ys zs J = cube zs xs ys (fee I Z X Y) :=
    (rotate zs xs ys (fee I Z X Y)).symm
  rw [cl, addCube, scaleCube, addCube, addCube, g, j] at low
  have top := Nat.le_trans low (Nat.add_le_add
    (Nat.mul_le_mul_left _ (points ux uy uz P X Y Z))
    (Nat.add_le_add (Nat.add_le_add (axis ux uy uz lx ly lz hv I X Y Z)
                                    (axis uy uz ux ly lz lx hv I Y Z X))
                                    (axis uz ux uy lz lx ly hv I Z X Y)))
  have eq : s*(2*E) + 2*L*I.length = 2*(s*E+L*I.length) := by
    rw [swap s 2, assoc 2 L, Nat.mul_add]
  rw [eq, ← distR, ← distR,
      show (2+2+2 : Nat) = 6 from rfl, ← Nat.mul_add, ← Nat.add_assoc] at top
  exact Nat.le_of_mul_le_mul_left top (by decide)

/- The three last coordinates of a word. -/
abbrev Word (q n : Nat) := Fin n → Fin q
variable {q n : Nat}

def push (x : Fin q) (t : Word q n) : Word q (n+1)
  | ⟨0,_⟩ => x
  | ⟨j+1,h⟩ => t ⟨j,Nat.le_of_succ_le_succ h⟩

def tail (w : Word q (n+1)) : Word q n := fun j => w j.succ
def first (w : Word q (n+1)) := w ⟨0,Nat.succ_pos _⟩

def miss (x y : Fin q) : Nat := if x = y then 0 else 1

def hamming : {n : Nat} → Word q n → Word q n → Nat
  | 0, _, _ => 0
  | _+1, w, t => miss (first w) (first t) + hamming (tail w) (tail t)

def triple (x y z : Fin q) : Word q 3 :=
  push x (push y (push z (fun i => False.elim (Nat.not_lt_zero _ i.isLt))))

theorem three (w : Word q 3) (x y z : Fin q) :
    hamming w (triple x y z) =
      miss (first w) x + (miss (first (tail w)) y + miss (first (tail (tail w))) z) := rfl

def Covers (R : Nat) (C : List (Word q n)) :=
  ∀ t : Word q n, ∃ w, w ∈ C ∧ hamming w t ≤ R

def Lower (q n R M : Nat) : Prop :=
  ∀ C : List (Word q n), Covers R C → M ≤ C.length

def localWeight (R L H D i : Nat) : Nat :=
  (if i=R then 1 else 0) + L*(if i+1=R then 1 else 0) +
    H*(if i+2=R then 1 else 0) + D*(if i+3≤R then 1 else 0)

def Allowed (q L H D : Nat) : Prop :=
  ∀ s b, s+b=q → ∃ E, valid s L E ∧ D + s*E ≤ s*s*s + H*b

theorem payAll {R L H D : Nat} {I : List α} {i : α} {d : α → Nat}
    (hi : i ∈ I) (h : d i + 3 ≤ R) : D ≤ total I (fun j => localWeight R L H D (d j)) := by
  apply Nat.le_trans _ (oneTerm hi _)
  rw [localWeight, ite_eq_left h, Nat.mul_one]
  exact Nat.le_add_left _ _

theorem charge (I : List α) (d : α → Nat) (R L H D : Nat) :
    (keep (fun i => d i = R) I).length + L*(keep (fun i => d i+1=R) I).length +
      H*(keep (fun i => d i+2=R) I).length ≤ total I (fun i => localWeight R L H D (d i)) := by
  rw [keepLen,keepLen,keepLen,← scale,← scale,← plus,← plus]
  exact mono I fun _ _ => Nat.le_add_right _ _

theorem need {a b c x y z : Fin q} {d R : Nat}
    (h : d + (miss a x + (miss b y + miss c z)) ≤ R) (smallD : d+3 > R)
    (omitD : d+2=R → a ≠ x ∧ b ≠ y ∧ c ≠ z) :
    (d=R ∧ a=x ∧ b=y ∧ c=z) ∨
    (d+1=R ∧ ((a=x ∧ b=y) ∨ (b=y ∧ c=z) ∨ (c=z ∧ a=x))) := by
  have dl := Nat.le_trans (Nat.le_add_right _ _) h
  rcases Nat.eq_or_lt_of_le dl with e|e
  · left
    refine ⟨e,?_⟩
    have hz := cancel (a := miss a x + (miss b y + miss c z)) (b := 0) (c := d)
    have sub : miss a x + (miss b y + miss c z) ≤ 0 := by
      apply hz
      rw [Nat.add_comm, Nat.zero_add]
      exact Nat.le_trans h (Nat.le_of_eq e.symm)
    have eq {u v : Fin q} (hh : miss u v ≤ 0) : u = v := by
      by_cases ht : u=v
      · exact ht
      · rw [miss, ite_eq_right ht] at hh
        exact False.elim (Nat.not_succ_le_zero _ hh)
    have rest := Nat.le_trans (Nat.le_add_left _ _) sub
    exact ⟨eq (Nat.le_trans (Nat.le_add_right _ _) sub),
      eq (Nat.le_trans (Nat.le_add_right _ _) rest),eq (Nat.le_trans (Nat.le_add_left _ _) rest)⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt e) with e1|e1
  · right
    refine ⟨e1,?_⟩
    have bad (hh : 2 ≤ miss a x + (miss b y + miss c z)) : False :=
      Nat.not_succ_le_self (d+1) (Nat.le_trans (Nat.add_le_add_left hh d)
        (Nat.le_trans h (Nat.le_of_eq e1.symm)))
    by_cases ha : a=x
    · by_cases hb : b=y
      · exact .inl ⟨ha,hb⟩
      · by_cases hc : c=z
        · exact .inr (.inr ⟨hc,ha⟩)
        · apply False.elim; apply bad
          rw [miss, miss, miss, ite_eq_left ha, ite_eq_right hb, ite_eq_right hc]
          exact Nat.le_refl _
    · by_cases hb : b=y
      · by_cases hc : c=z
        · exact .inr (.inl ⟨hb,hc⟩)
        · apply False.elim; apply bad
          rw [miss, miss, miss, ite_eq_right ha, ite_eq_left hb, ite_eq_right hc]
          exact Nat.le_refl _
      · apply False.elim; apply bad
        rw [miss, miss, ite_eq_right ha, ite_eq_right hb, ← Nat.add_assoc]
        exact Nat.le_add_right _ _
  · have e2 : d+2=R := Nat.le_antisymm e1 (Nat.le_of_lt_succ smallD)
    obtain ⟨ha,hb,hc⟩ := omitD e2
    rw [miss, miss, miss, ite_eq_right ha, ite_eq_right hb, ite_eq_right hc] at h
    exact False.elim (Nat.not_le_of_gt smallD h)

/- P, A and B have remaining radii zero, one and two. Remove the
   symbols of B on all axes before applying the section inequality. -/
theorem base {L H D R : Nat} (ok : Allowed q L H D) (I : List α)
    (w : α → Word q 3) (d : α → Nat)
    (cov : ∀ t, ∃ i, i ∈ I ∧ d i + hamming (w i) t ≤ R) :
    D ≤ total I (fun i => localWeight R L H D (d i)) := by
  let X := fun i => first (w i)
  let Y := fun i => first (tail (w i))
  let Z := fun i => first (tail (tail (w i)))
  let P := keep (fun i => d i = R) I
  let A := keep (fun i => d i + 1 = R) I
  let B := keep (fun i => d i + 2 = R) I
  rcases Nat.lt_or_ge (total I (fun i => localWeight R L H D (d i))) D with fail|win
  · apply False.elim; apply Nat.not_le_of_gt fail
    apply Nat.le_trans _ (charge I d R L H D)
    rcases Nat.le_total q B.length with big|hb
    · obtain ⟨E,_,get⟩ := ok 0 q (Nat.zero_add _)
      rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul,Nat.zero_add] at get
      exact Nat.le_trans get (Nat.le_trans (Nat.mul_le_mul_left H big) (Nat.le_add_left _ _))
    obtain ⟨l,u,ll,_⟩ := alph q
    have bl := Nat.le_trans hb (Nat.le_of_eq ll.symm)
    obtain ⟨xs,ux,lx,hx⟩ := omitMany l u B X bl
    obtain ⟨ys,uy,ly,hy⟩ := omitMany l u B Y bl
    obtain ⟨zs,uz,lz,hz⟩ := omitMany l u B Z bl
    have eqy : ys.length = xs.length :=
      Nat.le_antisymm (cancel (Nat.le_of_eq (ly.trans lx.symm))) (cancel (Nat.le_of_eq (lx.trans ly.symm)))
    have eqz : zs.length = xs.length :=
      Nat.le_antisymm (cancel (Nat.le_of_eq (lz.trans lx.symm))) (cancel (Nat.le_of_eq (lx.trans lz.symm)))
    obtain ⟨E,hv,req⟩ := ok xs.length B.length (lx.trans ll)
    have sub : ∀ x, x ∈ xs → ∀ y, y ∈ ys → ∀ z, z ∈ zs →
        pt P X Y Z x y z = 1 ∨ touches A X Y Z x y z := by
      intro x xh y yh z zh
      obtain ⟨i,hi,hh⟩ := cov (triple x y z)
      rw [three] at hh
      have hs : d i + 3 > R := Nat.lt_of_not_ge fun hi3 =>
        Nat.not_le_of_gt fail (payAll hi hi3)
      have barred (e : d i + 2 = R) : X i ≠ x ∧ Y i ≠ y ∧ Z i ≠ z := by
        have hB : i ∈ B := kept hi e
        exact ⟨hx _ xh i hB, hy _ yh i hB, hz _ zh i hB⟩
      rcases need hh hs barred with ⟨e,ex,ey,ez⟩ | ⟨e,h⟩
      · left
        have hP : i ∈ P := kept hi e
        have hi' : i ∈ fiber (fiber P X x) Y y := kept (kept hP ex) ey
        rw [← ez]
        exact here Z hi'
      · right
        have hA : i ∈ A := kept hi e
        rcases h with ⟨ex,ey⟩|⟨ey,ez⟩|⟨ez,ex⟩
        · left; rw [← ex,← ey]; exact edgeHit X Y hA
        · right; left; rw [← ey,← ez]; exact edgeHit Y Z hA
        · right; right; rw [← ez,← ex]; exact edgeHit Z X hA
    have sec := sectionBound ux uy uz rfl eqy eqz hv A P X Y Z sub
    have fin := Nat.le_trans req (Nat.add_le_add sec (Nat.le_refl (H*B.length)))
    rw [Nat.add_right_comm P.length, Nat.add_right_comm _ (xs.length*E)] at fin
    exact cancel fin
  · exact win

/- Summing over one more coordinate. The two branches are equality
   with the centre and each of the other q-1 letters. -/
def cost (q R L H D : Nat) : Nat → Nat → Nat
  | 0, i => localWeight R L H D i
  | m+1, i => cost q R L H D m i + (q-1) * cost q R L H D m (i+1)

theorem splitSum (q : Nat) (x : Fin q) (l : List (Fin q)) (u : Unique l)
    (ll : l.length=q) (hx : x ∈ l) (g : Nat → Nat) (d : Nat) :
    total l (fun y => g (d+miss x y)) = g d + (q-1)*g (d+1) := by
  have eq (y : Fin q) :
      g (d+miss x y) + g (d+1)*bit x y = g d * bit x y + g (d+1) := by
    unfold miss bit
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left h, Nat.mul_one, Nat.mul_one]; rfl
    · rw [ite_eq_right h, ite_eq_right h, Nat.mul_zero, Nat.mul_zero, Nat.zero_add]; rfl
  have e := congr l eq
  rw [plus,plus,scale,scale,countOne x l u,ite_eq_left hx,Nat.mul_one,Nat.mul_one,const,ll] at e
  have pos : 1 ≤ q := Nat.le_trans (Nat.succ_pos _) x.isLt
  have qeq : q*g (d+1) = (q-1)*g (d+1)+g (d+1) := by
    rw [← Nat.succ_mul]; exact congrArg (fun a => a*g (d+1)) (minus pos).symm
  rw [qeq, ← Nat.add_assoc] at e
  exact Nat.le_antisymm (cancel (Nat.le_of_eq e)) (cancel (Nat.le_of_eq e.symm))

theorem weighted {L H D R : Nat} (ok : Allowed q L H D) (m : Nat)
    (I : List α) (w : α → Word q (m+3)) (d : α → Nat)
    (cov : ∀ t, ∃ i, i ∈ I ∧ d i + hamming (w i) t ≤ R) :
    q^m*D ≤ total I (fun i => cost q R L H D m (d i)) := by
  induction m generalizing d with
  | zero => rw [Nat.pow_zero, Nat.one_mul]; exact base ok I w d cov
  | succ m ih =>
    obtain ⟨l,u,ll,all⟩ := alph q
    let w' := fun i => tail (w i)
    let newD := fun y i => d i + miss (first (w i)) y
    have step (y : Fin q) : q^m*D ≤ total I (fun i => cost q R L H D m (newD y i)) := by
      apply ih w' (newD y)
      intro t
      obtain ⟨i,hi,h⟩ := cov (push y t)
      refine ⟨i,hi,?_⟩
      unfold newD
      rw [Nat.add_assoc]
      exact h
    have z := mono l (f := fun _ => q^m*D) (fun y _ => step y)
    rw [const, ll, flip l I, ← assoc, Nat.mul_comm q, ← Nat.pow_succ] at z
    apply Nat.le_trans z
    exact mono I fun i _ => Nat.le_of_eq
      (splitSum q (first (w i)) l u ll (all _) (cost q R L H D m) (d i))

theorem bound {L H D R m : Nat} (ok : Allowed q L H D)
    (C : List (Word q (m+3))) (h : Covers R C) :
    q^m*D ≤ C.length * cost q R L H D m 0 := by
  have cov : ∀ t, ∃ i, i ∈ C ∧ 0 + hamming i t ≤ R := by
    intro t
    obtain ⟨i,hi,p⟩ := h t
    exact ⟨i,hi,by rw [Nat.zero_add]; exact p⟩
  have z := weighted ok m C (fun i => i) (fun _ => 0) cov
  rw [const] at z
  exact z

/- Replaying the finite inequalities by kernel reduction. -/
def thru (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | i+1 => f (i+1) && thru f i

private theorem andParts {a b : Bool} (h : (a && b) = true) : a=true ∧ b=true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl,h⟩

theorem thruOk {f : Nat → Bool} {k : Nat} (e : thru f k = true) (a : Nat) (ha : a ≤ k) :
    f a = true := by
  induction k with
  | zero => rw [Nat.eq_zero_of_le_zero ha]; exact e
  | succ k ih =>
    have both := andParts e
    rcases Nat.eq_or_lt_of_le ha with h|h
    · rw [h]; exact both.1
    · exact ih both.2 (Nat.le_of_lt_succ h)

def slack (s L : Nat) := (3*s-L)^2 / 8

def test (q L H D : Nat) : Bool :=
  thru (fun s =>
    decide (D + s*slack s L ≤ s*s*s + H*(q-s)) &&
    thru (fun a => thru (fun b =>
      decide (3*s*(a+b) ≤ 2*slack s L+2*L*max a b+4*(a*b))) s) s) q

theorem sound {L H D : Nat} (e : test q L H D = true) : Allowed q L H D := by
  intro s b sb
  have hs := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sb)
  have t := andParts (thruOk e s hs)
  refine ⟨slack s L,?_,?_⟩
  · intro a ha c hc
    exact of_decide_eq_true (thruOk (thruOk t.2 a ha) c hc)
  · have e1 := (minus hs).trans sb.symm
    rw [Nat.add_comm s b] at e1
    have sub : q-s = b :=
      Nat.le_antisymm (cancel (Nat.le_of_eq e1)) (cancel (Nat.le_of_eq e1.symm))
    have h := of_decide_eq_true t.1
    rw [sub] at h
    exact h

theorem certify (q m R L H D k : Nat) (e : test q L H D = true)
    (strict : k * cost q R L H D m 0 < q^m*D) :
    Lower q (m+3) R (k+1) := by
  intro C h
  have v := bound (sound e) C h
  exact Nat.lt_of_not_ge fun contra => Nat.not_le_of_gt strict
    (Nat.le_trans v (Nat.mul_le_mul_right _ contra))

/- Numerical instances. -/
#print axioms bound
#print axioms certify

set_option maxHeartbeats 3000000 in
theorem K_5_9_3 : 354 < 355 ∧ Lower 5 9 3 355 :=
  ⟨by decide, certify 5 6 3 9 45 105 354 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_5_9_3

set_option maxHeartbeats 3000000 in
theorem K_5_10_3 : 1215 < 1238 ∧ Lower 5 10 3 1238 :=
  ⟨by decide, certify 5 7 3 9 45 105 1237 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_5_10_3

set_option maxHeartbeats 3000000 in
theorem K_5_11_3 : 4366 < 4478 ∧ Lower 5 11 3 4478 :=
  ⟨by decide, certify 5 8 3 9 45 105 4477 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_5_11_3

set_option maxHeartbeats 3000000 in
theorem K_5_11_4 : 546 < 556 ∧ Lower 5 11 4 556 :=
  ⟨by decide, certify 5 8 4 9 45 105 555 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_5_11_4

set_option maxHeartbeats 3000000 in
theorem K_6_7_2 : 528 < 539 ∧ Lower 6 7 2 539 :=
  ⟨by decide, certify 6 4 2 12 72 192 538 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_6_7_2

set_option maxHeartbeats 3000000 in
theorem K_6_8_2 : 2367 < 2401 ∧ Lower 6 8 2 2401 :=
  ⟨by decide, certify 6 5 2 12 72 192 2400 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_6_8_2

set_option maxHeartbeats 3000000 in
theorem K_6_8_3 : 246 < 247 ∧ Lower 6 8 3 247 :=
  ⟨by decide, certify 6 5 3 9 51 156 246 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_6_8_3

set_option maxHeartbeats 3000000 in
theorem K_6_9_2 : 10965 < 11101 ∧ Lower 6 9 2 11101 :=
  ⟨by decide, certify 6 6 2 12 72 192 11100 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_6_9_2

set_option maxHeartbeats 3000000 in
theorem K_6_9_3 : 926 < 963 ∧ Lower 6 9 3 963 :=
  ⟨by decide, certify 6 6 3 9 51 156 962 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_6_9_3

set_option maxHeartbeats 3000000 in
theorem K_6_10_3 : 3836 < 4015 ∧ Lower 6 10 3 4015 :=
  ⟨by decide, certify 6 7 3 12 72 192 4014 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_6_10_3

set_option maxHeartbeats 3000000 in
theorem K_6_10_4 : 441 < 467 ∧ Lower 6 10 4 467 :=
  ⟨by decide, certify 6 7 4 9 51 156 466 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_6_10_4

set_option maxHeartbeats 3000000 in
theorem K_7_7_2 : 1081 < 1121 ∧ Lower 7 7 2 1121 :=
  ⟨by decide, certify 7 4 2 12 81 273 1120 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_7_7_2

set_option maxHeartbeats 3000000 in
theorem K_7_8_2 : 5631 < 5787 ∧ Lower 7 8 2 5787 :=
  ⟨by decide, certify 7 5 2 15 105 315 5786 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_7_8_2

set_option maxHeartbeats 3000000 in
theorem K_7_8_3 : 471 < 500 ∧ Lower 7 8 3 500 :=
  ⟨by decide, certify 7 5 3 12 81 273 499 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_7_8_3

set_option maxHeartbeats 3000000 in
theorem K_7_9_2 : 30562 < 31274 ∧ Lower 7 9 2 31274 :=
  ⟨by decide, certify 7 6 2 15 105 315 31273 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_7_9_2

set_option maxHeartbeats 3000000 in
theorem K_7_9_3 : 2143 < 2296 ∧ Lower 7 9 3 2296 :=
  ⟨by decide, certify 7 6 3 12 81 273 2295 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_7_9_3

set_option maxHeartbeats 3000000 in
theorem K_7_10_2 : 170632 < 173988 ∧ Lower 7 10 2 173988 :=
  ⟨by decide, certify 7 7 2 15 105 315 173987 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_7_10_2

set_option maxHeartbeats 3000000 in
theorem K_7_10_3 : 10577 < 11072 ∧ Lower 7 10 3 11072 :=
  ⟨by decide, certify 7 7 3 12 81 273 11071 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_7_10_3

set_option maxHeartbeats 3000000 in
theorem K_7_10_4 : 1007 < 1078 ∧ Lower 7 10 4 1078 :=
  ⟨by decide, certify 7 7 4 12 72 264 1077 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_7_10_4

set_option maxHeartbeats 3000000 in
theorem K_8_6_2 : 382 < 384 ∧ Lower 8 6 2 384 :=
  ⟨by decide, certify 8 3 2 14 115 416 383 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_8_6_2

set_option maxHeartbeats 3000000 in
theorem K_8_7_2 : 1984 < 2130 ∧ Lower 8 7 2 2130 :=
  ⟨by decide, certify 8 4 2 15 117 432 2129 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_8_7_2

set_option maxHeartbeats 3000000 in
theorem K_8_8_2 : 12033 < 12506 ∧ Lower 8 8 2 12506 :=
  ⟨by decide, certify 8 5 2 15 117 432 12505 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_8_8_2

set_option maxHeartbeats 3000000 in
theorem K_8_8_3 : 856 < 929 ∧ Lower 8 8 3 929 :=
  ⟨by decide, certify 8 5 3 11 79 338 928 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_8_8_3

set_option maxHeartbeats 3000000 in
theorem K_8_9_2 : 75783 < 76960 ∧ Lower 8 9 2 76960 :=
  ⟨by decide, certify 8 6 2 18 144 480 76959 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_8_9_2

set_option maxHeartbeats 3000000 in
theorem K_8_9_3 : 4523 < 4875 ∧ Lower 8 9 3 4875 :=
  ⟨by decide, certify 8 6 3 15 117 432 4874 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_8_9_3

set_option maxHeartbeats 3000000 in
theorem K_8_9_4 : 429 < 482 ∧ Lower 8 9 4 482 :=
  ⟨by decide, certify 8 6 4 11 79 338 481 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_8_9_4

set_option maxHeartbeats 3000000 in
theorem K_8_10_2 : 478586 < 489846 ∧ Lower 8 10 2 489846 :=
  ⟨by decide, certify 8 7 2 18 144 480 489845 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_8_10_2

set_option maxHeartbeats 3000000 in
theorem K_8_10_3 : 25767 < 26960 ∧ Lower 8 10 3 26960 :=
  ⟨by decide, certify 8 7 3 15 117 432 26959 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_8_10_3

set_option maxHeartbeats 3000000 in
theorem K_8_10_4 : 2045 < 2256 ∧ Lower 8 10 4 2256 :=
  ⟨by decide, certify 8 7 4 12 81 354 2255 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_8_10_4

set_option maxHeartbeats 3000000 in
theorem K_9_6_2 : 585 < 604 ∧ Lower 9 6 2 604 :=
  ⟨by decide, certify 9 3 2 14 124 540 603 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_9_6_2

set_option maxHeartbeats 3000000 in
theorem K_9_7_2 : 3536 < 3756 ∧ Lower 9 7 2 3756 :=
  ⟨by decide, certify 9 4 2 17 157 621 3755 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_9_7_2

set_option maxHeartbeats 3000000 in
theorem K_9_8_2 : 23642 < 24841 ∧ Lower 9 8 2 24841 :=
  ⟨by decide, certify 9 5 2 18 159 639 24840 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_9_8_2

set_option maxHeartbeats 3000000 in
theorem K_9_8_3 : 1464 < 1633 ∧ Lower 9 8 3 1633 :=
  ⟨by decide, certify 9 5 3 14 115 531 1632 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_9_8_3

set_option maxHeartbeats 3000000 in
theorem K_9_9_2 : 165310 < 171252 ∧ Lower 9 9 2 171252 :=
  ⟨by decide, certify 9 6 2 18 159 639 171251 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_9_9_2

set_option maxHeartbeats 3000000 in
theorem K_9_9_3 : 8685 < 9512 ∧ Lower 9 9 3 9512 :=
  ⟨by decide, certify 9 6 3 14 124 540 9511 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_9_9_3

set_option maxHeartbeats 3000000 in
theorem K_9_9_4 : 722 < 828 ∧ Lower 9 9 4 828 :=
  ⟨by decide, certify 9 6 4 14 115 531 827 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_9_9_4

set_option maxHeartbeats 3000000 in
theorem K_9_10_2 : 1206918 < 1223551 ∧ Lower 9 10 2 1223551 :=
  ⟨by decide, certify 9 7 2 21 189 693 1223550 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_9_10_2

set_option maxHeartbeats 3000000 in
theorem K_9_10_3 : 54600 < 59191 ∧ Lower 9 10 3 59191 :=
  ⟨by decide, certify 9 7 3 17 157 621 59190 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_9_10_3

set_option maxHeartbeats 3000000 in
theorem K_9_10_4 : 3872 < 4386 ∧ Lower 9 10 4 4386 :=
  ⟨by decide, certify 9 7 4 14 115 531 4385 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_9_10_4

set_option maxHeartbeats 3000000 in
theorem K_10_6_2 : 890 < 908 ∧ Lower 10 6 2 908 :=
  ⟨by decide, certify 10 3 2 17 169 790 907 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_10_6_2

set_option maxHeartbeats 3000000 in
theorem K_10_7_2 : 5824 < 6237 ∧ Lower 10 7 2 6237 :=
  ⟨by decide, certify 10 4 2 20 205 880 6236 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_10_7_2

set_option maxHeartbeats 3000000 in
theorem K_10_8_2 : 43423 < 45954 ∧ Lower 10 8 2 45954 :=
  ⟨by decide, certify 10 5 2 20 205 880 45953 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_10_8_2

set_option maxHeartbeats 3000000 in
theorem K_10_8_3 : 2415 < 2692 ∧ Lower 10 8 3 2692 :=
  ⟨by decide, certify 10 5 3 17 157 778 2691 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_10_8_3

set_option maxHeartbeats 3000000 in
theorem K_10_9_2 : 337394 < 352113 ∧ Lower 10 9 2 352113 :=
  ⟨by decide, certify 10 6 2 21 207 900 352112 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_10_9_2

set_option maxHeartbeats 3000000 in
theorem K_10_9_3 : 15959 < 17497 ∧ Lower 10 9 3 17497 :=
  ⟨by decide, certify 10 6 3 17 169 790 17496 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_10_9_3

set_option maxHeartbeats 3000000 in
theorem K_10_9_4 : 1160 < 1356 ∧ Lower 10 9 4 1356 :=
  ⟨by decide, certify 10 6 4 14 124 664 1355 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_10_9_4

set_option maxHeartbeats 3000000 in
theorem K_10_10_2 : 2699348 < 2785516 ∧ Lower 10 10 2 2785516 :=
  ⟨by decide, certify 10 7 2 21 207 900 2785515 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_10_10_2

set_option maxHeartbeats 3000000 in
theorem K_10_10_3 : 110867 < 120006 ∧ Lower 10 10 3 120006 :=
  ⟨by decide, certify 10 7 3 20 205 880 120005 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_10_10_3

set_option maxHeartbeats 3000000 in
theorem K_10_10_4 : 6915 < 7937 ∧ Lower 10 10 4 7937 :=
  ⟨by decide, certify 10 7 4 17 157 778 7936 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_10_10_4

set_option maxHeartbeats 3000000 in
theorem K_10_10_5 : 632 < 758 ∧ Lower 10 10 5 758 :=
  ⟨by decide, certify 10 7 5 14 115 646 757 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_10_10_5

set_option maxHeartbeats 3000000 in
theorem K_11_6_2 : 1276 < 1308 ∧ Lower 11 6 2 1308 :=
  ⟨by decide, certify 11 3 2 20 220 1100 1307 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_11_6_2

set_option maxHeartbeats 3000000 in
theorem K_11_7_2 : 9193 < 9942 ∧ Lower 11 7 2 9942 :=
  ⟨by decide, certify 11 4 2 20 220 1100 9941 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_11_7_2

set_option maxHeartbeats 3000000 in
theorem K_11_7_3 : 636 < 641 ∧ Lower 11 7 3 641 :=
  ⟨by decide, certify 11 4 3 17 169 959 640 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_11_7_3

set_option maxHeartbeats 3000000 in
theorem K_11_8_2 : 75448 < 80158 ∧ Lower 11 8 2 80158 :=
  ⟨by decide, certify 11 5 2 23 259 1199 80157 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_11_8_2

set_option maxHeartbeats 3000000 in
theorem K_11_8_3 : 3732 < 4243 ∧ Lower 11 8 3 4243 :=
  ⟨by decide, certify 11 5 3 17 169 959 4242 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_11_8_3

set_option maxHeartbeats 3000000 in
theorem K_12_6_2 : 1764 < 1839 ∧ Lower 12 6 2 1839 :=
  ⟨by decide, certify 12 3 2 19 217 1284 1838 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_12_6_2

set_option maxHeartbeats 3000000 in
theorem K_12_7_2 : 14036 < 15190 ∧ Lower 12 7 2 15190 :=
  ⟨by decide, certify 12 4 2 23 277 1476 15189 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_12_7_2

set_option maxHeartbeats 3000000 in
theorem K_12_7_3 : 878 < 894 ∧ Lower 12 7 3 894 :=
  ⟨by decide, certify 12 4 3 16 175 1110 893 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_12_7_3

set_option maxHeartbeats 3000000 in
theorem K_12_8_2 : 125156 < 133458 ∧ Lower 12 8 2 133458 :=
  ⟨by decide, certify 12 5 2 23 277 1476 133457 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_12_8_2

set_option maxHeartbeats 3000000 in
theorem K_12_8_3 : 5605 < 6453 ∧ Lower 12 8 3 6453 :=
  ⟨by decide, certify 12 5 3 19 217 1284 6452 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_12_8_3

set_option maxHeartbeats 3000000 in
theorem K_13_6_2 : 2233 < 2514 ∧ Lower 13 6 2 2514 :=
  ⟨by decide, certify 13 3 2 22 274 1714 2513 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_13_6_2

set_option maxHeartbeats 3000000 in
theorem K_13_7_2 : 20545 < 22423 ∧ Lower 13 7 2 22423 :=
  ⟨by decide, certify 13 4 2 25 337 1885 22422 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_13_7_2

set_option maxHeartbeats 3000000 in
theorem K_13_7_3 : 1198 < 1217 ∧ Lower 13 7 3 1217 :=
  ⟨by decide, certify 13 4 3 19 217 1501 1216 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_13_7_3

set_option maxHeartbeats 3000000 in
theorem K_13_8_2 : 199633 < 213883 ∧ Lower 13 8 2 213883 :=
  ⟨by decide, certify 13 5 2 26 340 1924 213882 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_13_8_2

set_option maxHeartbeats 3000000 in
theorem K_13_8_3 : 8193 < 9483 ∧ Lower 13 8 3 9483 :=
  ⟨by decide, certify 13 5 3 22 274 1714 9482 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_13_8_3

set_option maxHeartbeats 3000000 in
theorem K_14_5_2 : 381 < 387 ∧ Lower 14 5 2 387 :=
  ⟨by decide, certify 14 2 2 18 234 1716 386 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_14_5_2

set_option maxHeartbeats 3000000 in
theorem K_14_6_2 : 2964 < 3352 ∧ Lower 14 6 2 3352 :=
  ⟨by decide, certify 14 3 2 25 337 2222 3351 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_14_6_2

set_option maxHeartbeats 3000000 in
theorem K_14_7_2 : 29404 < 32242 ∧ Lower 14 7 2 32242 :=
  ⟨by decide, certify 14 4 2 25 355 2240 32241 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_14_7_2

set_option maxHeartbeats 3000000 in
theorem K_14_7_3 : 1570 < 1616 ∧ Lower 14 7 3 1616 :=
  ⟨by decide, certify 14 4 3 19 229 1754 1615 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_14_7_3

set_option maxHeartbeats 3000000 in
theorem K_14_8_2 : 307909 < 330741 ∧ Lower 14 8 2 330741 :=
  ⟨by decide, certify 14 5 2 29 409 2450 330740 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_14_8_2

set_option maxHeartbeats 3000000 in
theorem K_14_8_3 : 11878 < 13575 ∧ Lower 14 8 3 13575 :=
  ⟨by decide, certify 14 5 3 22 289 2018 13574 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_14_8_3

set_option maxHeartbeats 3000000 in
theorem K_15_5_2 : 465 < 473 ∧ Lower 15 5 2 473 :=
  ⟨by decide, certify 15 2 2 21 285 2247 472 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_15_5_2

set_option maxHeartbeats 3000000 in
theorem K_15_6_2 : 3862 < 4395 ∧ Lower 15 6 2 4395 :=
  ⟨by decide, certify 15 3 2 25 355 2595 4394 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_15_6_2

set_option maxHeartbeats 3000000 in
theorem K_15_7_2 : 41361 < 45261 ∧ Lower 15 7 2 45261 :=
  ⟨by decide, certify 15 4 2 28 427 2835 45260 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_15_7_2

set_option maxHeartbeats 3000000 in
theorem K_15_7_3 : 1745 < 2112 ∧ Lower 15 7 3 2112 :=
  ⟨by decide, certify 15 4 3 21 285 2247 2111 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_15_7_3

set_option maxHeartbeats 3000000 in
theorem K_15_8_2 : 461294 < 496534 ∧ Lower 15 8 2 496534 :=
  ⟨by decide, certify 15 5 2 31 481 3015 496533 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_15_8_2

set_option maxHeartbeats 3000000 in
theorem K_15_8_3 : 16380 < 18969 ∧ Lower 15 8 3 18969 :=
  ⟨by decide, certify 15 5 3 25 355 2595 18968 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_15_8_3

set_option maxHeartbeats 3000000 in
theorem K_16_6_2 : 4951 < 5664 ∧ Lower 16 6 2 5664 :=
  ⟨by decide, certify 16 3 2 27 423 3198 5663 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_16_6_2

set_option maxHeartbeats 3000000 in
theorem K_16_7_2 : 56237 < 62097 ∧ Lower 16 7 2 62097 :=
  ⟨by decide, certify 16 4 2 31 505 3520 62096 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_16_7_2

set_option maxHeartbeats 3000000 in
theorem K_16_7_3 : 2226 < 2708 ∧ Lower 16 7 3 2708 :=
  ⟨by decide, certify 16 4 3 24 351 2886 2707 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_16_7_3

set_option maxHeartbeats 3000000 in
theorem K_16_8_2 : 673723 < 726573 ∧ Lower 16 8 2 726573 :=
  ⟨by decide, certify 16 5 2 31 505 3520 726572 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_16_8_2

set_option maxHeartbeats 3000000 in
theorem K_16_8_3 : 22167 < 25910 ∧ Lower 16 8 3 25910 :=
  ⟨by decide, certify 16 5 3 27 423 3198 25909 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_16_8_3

set_option maxHeartbeats 3000000 in
theorem K_17_5_2 : 671 < 683 ∧ Lower 17 5 2 683 :=
  ⟨by decide, certify 17 2 2 23 361 3197 682 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_17_5_2

set_option maxHeartbeats 3000000 in
theorem K_17_6_2 : 6260 < 7177 ∧ Lower 17 6 2 7177 :=
  ⟨by decide, certify 17 3 2 30 501 3957 7176 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_17_6_2

set_option maxHeartbeats 3000000 in
theorem K_17_7_2 : 75559 < 83521 ∧ Lower 17 7 2 83521 :=
  ⟨by decide, certify 17 4 2 34 589 4301 83520 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_17_7_2

set_option maxHeartbeats 3000000 in
theorem K_17_7_3 : 2806 < 3429 ∧ Lower 17 7 3 3429 :=
  ⟨by decide, certify 17 4 3 24 366 3282 3428 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_17_7_3

set_option maxHeartbeats 3000000 in
theorem K_17_8_2 : 962145 < 1040519 ∧ Lower 17 8 2 1040519 :=
  ⟨by decide, certify 17 5 2 34 589 4301 1040518 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_17_8_2

set_option maxHeartbeats 3000000 in
theorem K_17_8_3 : 29652 < 34847 ∧ Lower 17 8 3 34847 :=
  ⟨by decide, certify 17 5 3 27 423 3621 34846 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_17_8_3

set_option maxHeartbeats 3000000 in
theorem K_17_8_4 : 1464 < 1866 ∧ Lower 17 8 4 1866 :=
  ⟨by decide, certify 17 5 4 21 297 2865 1865 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_17_8_4

set_option maxHeartbeats 3000000 in
theorem K_18_5_2 : 807 < 808 ∧ Lower 18 5 2 808 :=
  ⟨by decide, certify 18 2 2 26 436 4008 807 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_18_5_2

set_option maxHeartbeats 3000000 in
theorem K_18_6_2 : 7804 < 8991 ∧ Lower 18 6 2 8991 :=
  ⟨by decide, certify 18 3 2 30 522 4500 8990 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_18_6_2

set_option maxHeartbeats 3000000 in
theorem K_18_7_2 : 100579 < 110843 ∧ Lower 18 7 2 110843 :=
  ⟨by decide, certify 18 4 2 33 585 4818 110842 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_18_7_2

set_option maxHeartbeats 3000000 in
theorem K_18_7_3 : 3492 < 4279 ∧ Lower 18 7 3 4279 :=
  ⟨by decide, certify 18 4 3 27 441 4098 4278 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_18_7_3

set_option maxHeartbeats 3000000 in
theorem K_18_8_2 : 1346931 < 1458970 ∧ Lower 18 8 2 1458970 :=
  ⟨by decide, certify 18 5 2 37 679 5184 1458969 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_18_8_2

set_option maxHeartbeats 3000000 in
theorem K_18_8_3 : 39755 < 46064 ∧ Lower 18 8 3 46064 :=
  ⟨by decide, certify 18 5 3 30 501 4458 46063 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_18_8_3

set_option maxHeartbeats 3000000 in
theorem K_18_8_4 : 1839 < 2323 ∧ Lower 18 8 4 2323 :=
  ⟨by decide, certify 18 5 4 24 366 3648 2322 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_18_8_4

set_option maxHeartbeats 3000000 in
theorem K_19_6_2 : 9624 < 11119 ∧ Lower 19 6 2 11119 :=
  ⟨by decide, certify 19 3 2 32 604 5356 11118 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_19_6_2

set_option maxHeartbeats 3000000 in
theorem K_19_7_2 : 130081 < 144727 ∧ Lower 19 7 2 144727 :=
  ⟨by decide, certify 19 4 2 36 675 5787 144726 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_19_7_2

set_option maxHeartbeats 3000000 in
theorem K_19_7_3 : 4282 < 5279 ∧ Lower 19 7 3 5279 :=
  ⟨by decide, certify 19 4 3 26 436 4444 5278 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_19_7_3

set_option maxHeartbeats 3000000 in
theorem K_19_8_2 : 1852296 < 2007942 ∧ Lower 19 8 2 2007942 :=
  ⟨by decide, certify 19 5 2 39 771 6099 2007941 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_19_8_2

set_option maxHeartbeats 3000000 in
theorem K_19_8_3 : 51278 < 59922 ∧ Lower 19 8 3 59922 :=
  ⟨by decide, certify 19 5 3 30 522 5022 59921 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_19_8_3

set_option maxHeartbeats 3000000 in
theorem K_19_8_4 : 2256 < 2861 ∧ Lower 19 8 4 2861 :=
  ⟨by decide, certify 19 5 4 23 361 3919 2860 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_19_8_4

set_option maxHeartbeats 3000000 in
theorem K_20_5_2 : 1088 < 1101 ∧ Lower 20 5 2 1101 :=
  ⟨by decide, certify 20 2 2 28 529 5378 1100 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_20_5_2

set_option maxHeartbeats 3000000 in
theorem K_20_6_2 : 11778 < 13597 ∧ Lower 20 6 2 13597 :=
  ⟨by decide, certify 20 3 2 35 697 6416 13596 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_20_6_2

set_option maxHeartbeats 3000000 in
theorem K_20_7_2 : 167204 < 186274 ∧ Lower 20 7 2 186274 :=
  ⟨by decide, certify 20 4 2 39 771 6870 186273 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_20_7_2

set_option maxHeartbeats 3000000 in
theorem K_20_7_3 : 5215 < 6453 ∧ Lower 20 7 3 6453 :=
  ⟨by decide, certify 20 4 3 29 517 5444 6452 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_20_7_3

set_option maxHeartbeats 3000000 in
theorem K_20_8_2 : 2506759 < 2720552 ∧ Lower 20 8 2 2720552 :=
  ⟨by decide, certify 20 5 2 39 801 6900 2720551 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_20_8_2

set_option maxHeartbeats 3000000 in
theorem K_20_8_3 : 65351 < 77075 ∧ Lower 20 8 3 77075 :=
  ⟨by decide, certify 20 5 3 32 604 5960 77074 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_20_8_3

set_option maxHeartbeats 3000000 in
theorem K_20_8_4 : 2760 < 3488 ∧ Lower 20 8 4 3488 :=
  ⟨by decide, certify 20 5 4 26 436 4880 3487 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_20_8_4

set_option maxHeartbeats 3000000 in
theorem K_21_5_2 : 1257 < 1272 ∧ Lower 21 5 2 1272 :=
  ⟨by decide, certify 21 2 2 28 544 5952 1271 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_21_5_2

set_option maxHeartbeats 3000000 in
theorem K_21_6_2 : 14201 < 16493 ∧ Lower 21 6 2 16493 :=
  ⟨by decide, certify 21 3 2 35 721 7161 16492 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_21_6_2

set_option maxHeartbeats 3000000 in
theorem K_21_7_2 : 213881 < 236941 ∧ Lower 21 7 2 236941 :=
  ⟨by decide, certify 21 4 2 39 801 7701 236940 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_21_7_2

set_option maxHeartbeats 3000000 in
theorem K_21_7_3 : 6294 < 7800 ∧ Lower 21 7 3 7800 :=
  ⟨by decide, certify 21 4 3 29 535 6033 7799 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_21_7_3

set_option maxHeartbeats 3000000 in
theorem K_21_8_2 : 3343629 < 3635595 ∧ Lower 21 8 2 3635595 :=
  ⟨by decide, certify 21 5 2 42 906 8106 3635594 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_21_8_2

set_option maxHeartbeats 3000000 in
theorem K_21_8_3 : 82595 < 97874 ∧ Lower 21 8 3 97874 :=
  ⟨by decide, certify 21 5 3 35 697 7113 97873 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_21_8_3

set_option maxHeartbeats 3000000 in
theorem K_21_8_4 : 3288 < 4212 ∧ Lower 21 8 4 4212 :=
  ⟨by decide, certify 21 5 4 26 451 5391 4211 (by decide +kernel) (by decide +kernel)⟩
#print axioms K_21_8_4

end Cubes
