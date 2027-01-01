import Init

/- The alphabet and the row indices may use any explicit finite numbering.
   Distance at least d excludes every set of n-d+1 agreement positions. -/
namespace PA

def Inj {A B : Type} (f : A → B) := ∀ ⦃x y⦄, f x = f y → x = y
def Onto {A B : Type} (f : A → B) := ∀ y, ∃ x, f x = y
def Perm {A : Type} (f : A → A) := Inj f ∧ Onto f

structure Numbering (A : Type) (n : Nat) where
  code : A → Fin n
  unique : Inj code
  full : Onto code

variable {A B I : Type} {n m d : Nat}

def standard (n) : Numbering (Fin n) n := ⟨id, fun _ _ h => h, fun x => ⟨x,rfl⟩⟩

theorem gap {a b : Nat} (h : a ≤ b) : ∃ k, b = a + k := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih => obtain ⟨k,hk⟩ := ih; exact ⟨k+1,congrArg Nat.succ hk⟩

theorem cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  rcases Nat.lt_trichotomy b c with l|e|g
  · exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left l a) h)
  · exact e
  · exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left g a) h.symm)

def plus (u : Numbering A n) (v : Numbering B m) : Numbering (Sum A B) (n+m) where
  code
    | .inl x => ⟨(u.code x).val, Nat.lt_add_right m (u.code x).isLt⟩
    | .inr y => ⟨n+(v.code y).val,Nat.add_lt_add_left (v.code y).isLt n⟩
  unique := by
    intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (u.unique (Fin.ext (congrArg (@Fin.val (n+m)) h)))
      | inr b => exact False.elim (Nat.ne_of_lt
          (Nat.lt_of_lt_of_le (u.code a).isLt (Nat.le_add_right n (v.code b).val))
          (congrArg Fin.val h))
    | inr a =>
      cases y with
      | inl b => exact False.elim (Nat.ne_of_lt
          (Nat.lt_of_lt_of_le (u.code b).isLt (Nat.le_add_right n (v.code a).val))
          (congrArg Fin.val h.symm))
      | inr b => exact congrArg Sum.inr (v.unique (Fin.ext
          (cancel (a:=n) (congrArg Fin.val h))))
  full := by
    intro i
    rcases Nat.lt_or_ge i.val n with l|g
    · obtain ⟨a,h⟩ := u.full ⟨i.val,l⟩
      exact ⟨.inl a, Fin.ext (congrArg (@Fin.val n) h)⟩
    · obtain ⟨k,e⟩ := gap g
      have hk : n + k < n + m := e ▸ i.isLt
      obtain ⟨b,h⟩ := v.full ⟨k,Nat.lt_of_add_lt_add_left hk⟩
      exact ⟨.inr b, Fin.ext ((congrArg (fun z => n + z.val) h).trans e.symm)⟩

theorem block {i j a b : Nat} (l : i < j) (ha : a < n) :
    n*i+a < n*j+b := by
  have t : n*i+n ≤ n*j := Nat.mul_le_mul_left n l
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha _) (Nat.le_trans t (Nat.le_add_right _ _))

theorem digits (i : Fin (n*m)) : ∃ x : Fin n, ∃ y : Fin m, n*y.val+x.val = i.val := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ k ih =>
    rcases Nat.lt_or_ge i.val (n*k) with l|g
    · obtain ⟨x,y,e⟩ := ih ⟨i.val,l⟩
      exact ⟨x,⟨y.val,Nat.lt_succ_of_lt y.isLt⟩,e⟩
    · obtain ⟨a,e⟩ := gap g
      have h : n*k+a < n*k+n := e ▸ i.isLt
      exact ⟨⟨a,Nat.lt_of_add_lt_add_left h⟩,⟨k,Nat.lt_succ_self k⟩,e.symm⟩

def times (u : Numbering A n) (v : Numbering B m) : Numbering (A × B) (n*m) where
  code p := ⟨n*(v.code p.2).val+(u.code p.1).val,
    block (b:=0) (v.code p.2).isLt (u.code p.1).isLt⟩
  unique := by
    rintro ⟨a,b⟩ ⟨c,e⟩ h
    have eq : n*(v.code b).val+(u.code a).val = n*(v.code e).val+(u.code c).val :=
      congrArg Fin.val h
    rcases Nat.lt_trichotomy (v.code b).val (v.code e).val with l|f|g
    · exact False.elim (Nat.ne_of_lt (block l (u.code a).isLt) eq)
    · have he := v.unique (Fin.ext f)
      cases he
      have ha := u.unique (Fin.ext (cancel eq))
      cases ha; rfl
    · exact False.elim (Nat.ne_of_lt (block g (u.code c).isLt) eq.symm)
  full := by
    intro i
    obtain ⟨x,y,h⟩ := digits i
    obtain ⟨a,ha⟩ := u.full x
    obtain ⟨b,hb⟩ := v.full y
    cases ha; cases hb
    exact ⟨(a,b),Fin.ext h⟩

def Matches (f g : A → A) (k : Nat) :=
  ∃ w : Fin k → A, Inj w ∧ ∀ i, f (w i) = g (w i)

def Far (n d : Nat) (f g : A → A) := d ≤ n ∧ ¬ Matches f g (n-d+1)

def MAtLeast (n d m : Nat) : Prop :=
  ∃ (X J : Type) (_ : Numbering X n) (_ : Numbering J m) (row : J → X → X),
    (∀ i, Perm (row i)) ∧ (∀ i j, (∀ x, row i x = row j x) → i = j) ∧
    (∀ i j, i ≠ j → Far n d (row i) (row j))

/- Construct a list of k distinct positions without any choice principle. -/
theorem samples (u : Numbering A n) (k : Nat) (h : k ≤ n) :
    ∃ w : Fin k → A, ∀ i, (u.code (w i)).val = i.val := by
  induction k with
  | zero =>
    exact ⟨fun i => False.elim (Nat.not_lt_zero _ i.isLt),
      fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | succ k ih =>
    obtain ⟨v,ok⟩ := ih (Nat.le_of_succ_le h)
    obtain ⟨x,ex⟩ := u.full ⟨k,h⟩
    refine ⟨fun i => if l : i.val < k then v ⟨i.val,l⟩ else x, ?_⟩
    intro i
    dsimp only
    split
    · exact ok _
    · next l =>
      exact (congrArg Fin.val ex).trans (Nat.le_antisymm (Nat.le_of_not_lt l)
        (Nat.le_of_lt_succ i.isLt))

theorem packRows (u : Numbering A n) (v : Numbering I m) (f : I → A → A)
    (perms : ∀ i, Perm (f i)) (pos : 0 < d)
    (apart : ∀ i j, i ≠ j → Far n d (f i) (f j)) : MAtLeast n d m := by
  refine ⟨A,I,u,v,f,perms,?_,apart⟩
  intro i j eq
  by_cases same : v.code i = v.code j
  · exact v.unique same
  · have far := apart i j (fun h => same (congrArg v.code h))
    obtain ⟨w,hw⟩ := samples u (n-d+1) (Nat.sub_lt (Nat.lt_of_lt_of_le pos far.1) pos)
    apply False.elim
    apply far.2
    refine ⟨w,?_,fun t => eq _⟩
    intro a b he
    exact Fin.ext ((hw a).symm.trans ((congrArg (fun x => (u.code x).val) he).trans (hw b)))

#print axioms packRows

theorem oneMatch {f g : A → A} (h : ∀ x y, f x = g x → f y = g y → x = y) :
    Far (d+1) d f g := by
  refine ⟨Nat.le_succ _, ?_⟩
  have e : d+1-d = 1 := by
    induction d with
    | zero => rfl
    | succ t ih => exact (Nat.succ_sub_succ_eq_sub _ _).trans ih
  refine Eq.mpr (congrArg (fun k => ¬ Matches f g (k+1)) e) ?_
  rintro ⟨w,hw,he⟩
  exact Nat.noConfusion (congrArg Fin.val (hw (h _ _ (he ⟨0,Nat.zero_lt_succ 1⟩) (he ⟨1,Nat.lt_succ_self 1⟩))))

/- Right cosets. Membership of the relative action is the only closure
   property needed. The two implications preserve every agreement count. -/

theorem leftInvariant (g h inv r s : A → A) (hh : Inj inv)
    (cancelH : ∀ x, inv (h x) = x) (k : Nat) :
    Matches (g ∘ r) (h ∘ s) k ↔ Matches ((inv ∘ g) ∘ r) s k := by
  constructor
  · rintro ⟨w,i,e⟩
    exact ⟨w,i,fun j => (congrArg inv (e j)).trans (cancelH _)⟩
  · rintro ⟨w,i,e⟩
    exact ⟨w,i,fun j => hh ((e j).trans (cancelH _).symm)⟩

theorem compose {f g : A → A} (u : Perm f) (v : Perm g) : Perm (f ∘ g) := by
  refine ⟨fun _ _ h => v.1 (u.1 h), ?_⟩
  intro y
  obtain ⟨z,hz⟩ := u.2 y
  obtain ⟨x,hx⟩ := v.2 z
  exact ⟨x,(congrArg f hx).trans hz⟩

structure GroupAction (A G : Type) where
  act : G → A → A
  inv : G → A → A
  rel : G → G → G
  unit : G
  perm : ∀ g, Perm (act g)
  inverse : ∀ g x, inv g (act g x) = x
  invInj : ∀ g, Inj (inv g)
  closure : ∀ h g x, inv h (act g x) = act (rel h g) x
  identity : ∀ x, act unit x = x
  faithful : ∀ h g, rel h g = unit → h = g

theorem cosetUnion {G : Type} {k : Nat} (a : Numbering A n) (b : Numbering G k)
    (T : GroupAction A G) (r : Fin m → A → A) (pr : ∀ i, Perm (r i))
    (positive : 0 < d)
    (inside : ∀ g, g ≠ T.unit → Far n d (T.act g) id)
    (across : ∀ i j : Fin m, i.val < j.val → ∀ g, Far n d (T.act g ∘ r i) (r j)) :
    MAtLeast n d (m*k) := by
  have ordered : ∀ i j : Fin m, i.val < j.val → ∀ g h,
      Far n d (T.act g ∘ r i) (T.act h ∘ r j) := by
    intro i j l g h
    have t := across i j l (T.rel h g)
    refine ⟨t.1, fun e => t.2 ?_⟩
    obtain ⟨w,u,v⟩ := (leftInvariant _ _ _ _ _ (T.invInj h) (T.inverse h) _).mp e
    exact ⟨w,u,fun z => (T.closure h g _).symm.trans (v z)⟩
  refine packRows a (times (standard m) b) (fun p => T.act p.2 ∘ r p.1)
    (fun _ => compose (T.perm _) (pr _)) positive ?_
  rintro ⟨i,g⟩ ⟨j,h⟩ ne
  rcases Nat.lt_trichotomy i.val j.val with l|e|u
  · exact ordered i j l g h
  · have eq := Fin.ext e
    cases eq
    have t := inside (T.rel h g) (fun he => ne (congrArg (Prod.mk i) (T.faithful h g he).symm))
    refine ⟨t.1,fun he => t.2 ?_⟩
    obtain ⟨w,hw,hv⟩ := (leftInvariant _ _ _ _ _ (T.invInj h) (T.inverse h) _).mp he
    exact ⟨r i ∘ w,fun _ _ h' => hw ((pr i).1 h'),fun z =>
      (T.closure h g _).symm.trans (hv z)⟩
  · have t := ordered j i u h g
    refine ⟨t.1,?_⟩
    rintro ⟨w,hw,hv⟩
    exact t.2 ⟨w,hw,fun z => (hv z).symm⟩

#print axioms leftInvariant
#print axioms cosetUnion

/- A finite scalar arithmetic interface. The tables below check the laws
   directly on residues, including the inverse for every nonzero divisor. -/
structure Ops (F : Type) where
  z : F
  add : F → F → F
  sub : F → F → F
  mul : F → F → F
  div : F → F → F

variable {F : Type} (o : Ops F)
local infixl:65 " ⊞ " => o.add
local infixl:65 " ⊖ " => o.sub
local infixl:70 " ⊗ " => o.mul
local infixl:70 " ⊘ " => o.div

def Laws : Prop :=
  (∀ x y, (x ⊞ y) ⊖ y = x) ∧
  (∀ x y, (x ⊖ y) ⊞ y = x) ∧
  (∀ x, x ⊖ x = o.z) ∧
  (∀ x, o.z ⊞ x = x) ∧
  (∀ x, x ⊗ o.z = o.z) ∧
  (∀ x y, x ⊗ y = y ⊗ x) ∧
  (∀ x y, y ≠ o.z → y ⊗ (x ⊘ y) = x) ∧
  (∀ x y z, (x ⊞ y) ⊖ (z ⊞ y) = x ⊖ z) ∧
  (∀ x y z, (x ⊖ y) ⊖ (z ⊖ y) = x ⊖ z) ∧
  (∀ x y z, (x ⊞ y) ⊖ (x ⊞ z) = y ⊖ z) ∧
  (∀ x y z, x ⊗ (y ⊖ z) = x ⊗ y ⊖ x ⊗ z) ∧
  (∀ x y z, x ⊗ (y ⊞ z) = x ⊗ y ⊞ x ⊗ z) ∧
  (∀ x y z, x ⊗ (y ⊗ z) = y ⊗ (x ⊗ z)) ∧
  (∀ x y z, y ⊞ (x ⊖ y ⊞ z) = x ⊞ z) ∧
  (∀ x z, x ≠ o.z → (x ⊗ z) ⊘ x = z) ∧
  (∀ x y z, x ⊞ y ⊖ z = x ⊞ (y ⊖ z)) ∧
  (∀ x, x ⊞ o.z = x) ∧
  (∀ x y, x ⊞ y = y ⊞ x)

def residues (q : Nat) (iv : Fin (q+1) → Nat) : Ops (Fin (q+1)) where
  z := ⟨0,Nat.zero_lt_succ _⟩
  add x y := ⟨(x.val+y.val)%(q+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  sub x y := ⟨(x.val+(q+1)-y.val)%(q+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  mul x y := ⟨(x.val*y.val)%(q+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  div x y := ⟨(x.val*iv y)%(q+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩


variable {o}
theorem Laws.undo (h : Laws o) : (∀ x y, (x ⊞ y) ⊖ y = x) := h.1
theorem Laws.redo (h : Laws o) : (∀ x y, (x ⊖ y) ⊞ y = x) := h.2.1
theorem Laws.self (h : Laws o) : (∀ x, x ⊖ x = o.z) := h.2.2.1
theorem Laws.zeroL (h : Laws o) : (∀ x, o.z ⊞ x = x) := h.2.2.2.1
theorem Laws.annih (h : Laws o) : (∀ x, x ⊗ o.z = o.z) := h.2.2.2.2.1
theorem Laws.comm (h : Laws o) : (∀ x y, x ⊗ y = y ⊗ x) := h.2.2.2.2.2.1
theorem Laws.solve (h : Laws o) : (∀ x y, y ≠ o.z → y ⊗ (x ⊘ y) = x) := h.2.2.2.2.2.2.1
theorem Laws.subR (h : Laws o) : (∀ x y z, (x ⊞ y) ⊖ (z ⊞ y) = x ⊖ z) := h.2.2.2.2.2.2.2.1
theorem Laws.subBoth (h : Laws o) : (∀ x y z, (x ⊖ y) ⊖ (z ⊖ y) = x ⊖ z) := h.2.2.2.2.2.2.2.2.1
theorem Laws.subL (h : Laws o) : (∀ x y z, (x ⊞ y) ⊖ (x ⊞ z) = y ⊖ z) := h.2.2.2.2.2.2.2.2.2.1
theorem Laws.distr (h : Laws o) : (∀ x y z, x ⊗ (y ⊖ z) = x ⊗ y ⊖ x ⊗ z) := h.2.2.2.2.2.2.2.2.2.2.1
theorem Laws.addDist (h : Laws o) : (∀ x y z, x ⊗ (y ⊞ z) = x ⊗ y ⊞ x ⊗ z) := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem Laws.switch (h : Laws o) : (∀ x y z, x ⊗ (y ⊗ z) = y ⊗ (x ⊗ z)) := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Laws.balance (h : Laws o) : (∀ x y z, y ⊞ (x ⊖ y ⊞ z) = x ⊞ z) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Laws.rev (h : Laws o) : (∀ x z, x ≠ o.z → (x ⊗ z) ⊘ x = z) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Laws.divSub (h : Laws o) : (∀ x y z, x ⊞ y ⊖ z = x ⊞ (y ⊖ z)) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Laws.zeroR (h : Laws o) : (∀ x, x ⊞ o.z = x) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Laws.swap (h : Laws o) : (∀ x y, x ⊞ y = y ⊞ x) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

variable (L : Laws o)
variable [DecidableEq F]
include L
omit [DecidableEq F] in
theorem subZero {x y : F} (e : x ⊖ y = o.z) : x = y :=
  (L.redo x y).symm.trans ((congrArg (fun t => t ⊞ y) e).trans (L.zeroL _))

omit [DecidableEq F] in
theorem mulCancel {a x y : F} (ha : a ≠ o.z) (e : a ⊗ x = a ⊗ y) : x = y :=
  (L.rev _ _ ha).symm.trans ((congrArg (fun t => t ⊘ a) e).trans (L.rev _ _ ha))

theorem slopes {a b u : F} (h : a ≠ b) (e : a ⊗ u = b ⊗ u) : u = o.z := by
  by_cases z : u = o.z
  · exact z
  · exact False.elim (h (mulCancel L z ((L.comm _ _).trans (e.trans (L.comm _ _)))))
omit L

abbrev Pt (F : Type) := F × F
variable (o)

def base (a : F) (b x : Pt F) : Pt F :=
  (a ⊗ x.1 ⊞ b.1, a ⊗ (x.2 ⊖ a) ⊞ b.2 ⊞ a)

def line (a s u : F) : Pt F := (u,s ⊗ u ⊞ a)
def root (a : F) (b : Pt F) (s t : F) :=
  ((b.2 ⊖ t ⊗ b.1) ⊘ (t ⊖ s)) ⊘ a
def pos (a : F) (b : Pt F) (s t : F) := line o a s (root o a b s t)
def val (a : F) (b : Pt F) (s t : F) :=
  line o a t (a ⊗ root o a b s t ⊞ b.1)

def Along (t : F) (b c : Pt F) := b.2 ⊖ c.2 = t ⊗ (b.1 ⊖ c.1)
variable {o}
include L

theorem uniqueDir {s t : F} {b c : Pt F} (ne : b ≠ c)
    (h : Along o s b c) (k : Along o t b c) : s = t := by
  by_cases e : s = t
  · exact e
  · have z := slopes L e (h.symm.trans k)
    have z' := h.trans ((congrArg (o.mul s) z).trans (L.annih _))
    exact False.elim (ne (Prod.ext (subZero L z) (subZero L z')))

omit [DecidableEq F] in
theorem baseDiff (a : F) (b x y : Pt F) :
    (base o a b x).1 ⊖ (base o a b y).1 = a ⊗ (x.1 ⊖ y.1) ∧
    (base o a b x).2 ⊖ (base o a b y).2 = a ⊗ (x.2 ⊖ y.2) := by
  unfold base
  exact ⟨(L.subR _ _ _).trans (L.distr _ _ _).symm,
    (L.subR _ _ _).trans ((L.subR _ _ _).trans ((L.distr _ _ _).symm.trans
      (congrArg (o.mul a) (L.subBoth _ _ _))))⟩

omit [DecidableEq F] in
theorem basePerm {a : F} (ha : a ≠ o.z) (b : Pt F) : Perm (base o a b) := by
  constructor
  · intro x y eq
    have h := baseDiff L a b x y
    rw [eq,L.self,L.self] at h
    exact Prod.ext (subZero L (mulCancel L ha (h.1.symm.trans (L.annih a).symm)))
      (subZero L (mulCancel L ha (h.2.symm.trans (L.annih a).symm)))
  · rintro ⟨u,v⟩
    refine ⟨((u ⊖ b.1) ⊘ a, ((v ⊖ a ⊖ b.2) ⊘ a) ⊞ a),?_⟩
    change (a ⊗ ((u ⊖ b.1) ⊘ a) ⊞ b.1,
      a ⊗ ((((v ⊖ a ⊖ b.2) ⊘ a) ⊞ a) ⊖ a) ⊞ b.2 ⊞ a) = (u,v)
    rw [L.undo,L.solve _ _ ha,L.solve _ _ ha,L.redo,L.redo,L.redo]

theorem baseCross {a a' : F} {b c x y : Pt F} (ne : a ≠ a')
    (u : base o a b x = base o a' c x) (v : base o a b y = base o a' c y) : x = y := by
  have h := baseDiff L a b x y
  have k := baseDiff L a' c x y
  rw [u,v] at h
  exact Prod.ext (subZero L (slopes L ne (h.1.symm.trans k.1)))
    (subZero L (slopes L ne (h.2.symm.trans k.2)))

omit [DecidableEq F] in
theorem baseParallel {a : F} {b c x : Pt F} (h : base o a b x = base o a c x) : b = c := by
  have e := Prod.mk.inj h
  have h₁ := (L.subL (a ⊗ x.1) b.1 c.1).symm
  have h₂ := (L.subL (a ⊗ (x.2 ⊖ a)) b.2 c.2).symm.trans (L.subR _ a _).symm
  exact Prod.ext (subZero L (h₁.trans ((congrArg (fun z => z ⊖ _) e.1).trans (L.self _))))
    (subZero L (h₂.trans ((congrArg (fun z => z ⊖ _) e.2).trans (L.self _))))

omit [DecidableEq F] in
theorem meet {a s t : F} (ha : a ≠ o.z) (b : Pt F) (ne : s ≠ t) :
    base o a b (pos o a b s t) = val o a b s t := by
  let u := root o a b s t
  have z : t ⊖ s ≠ o.z := fun e => ne (subZero L e).symm
  have e : t ⊗ (a ⊗ u) ⊖ s ⊗ (a ⊗ u) = b.2 ⊖ t ⊗ b.1 := by
    rw [L.comm t,L.comm s,← L.distr,L.comm _ (t ⊖ s)]
    unfold u root
    rw [L.solve _ _ ha,L.solve _ _ z]
  have h := L.balance (t ⊗ (a ⊗ u)) (s ⊗ (a ⊗ u)) (t ⊗ b.1)
  rw [e,L.redo,← L.addDist] at h
  apply Prod.ext
  · rfl
  · change a ⊗ ((s ⊗ u ⊞ a) ⊖ a) ⊞ b.2 ⊞ a = t ⊗ (a ⊗ u ⊞ b.1) ⊞ a
    rw [L.undo,L.switch,h]

omit [DecidableEq F] in
theorem posDir {a s t : F} (ha : a ≠ o.z) (ne : s ≠ t) {b c : Pt F}
    (h : pos o a b s t = pos o a c s t) : Along o t b c := by
  have e : root o a b s t = root o a c s t := congrArg Prod.fst h
  have z : t ⊖ s ≠ o.z := fun u => ne (subZero L u).symm
  unfold root at e
  have w := congrArg (o.mul a) e
  rw [L.solve _ _ ha,L.solve _ _ ha] at w
  have v := congrArg (o.mul (t ⊖ s)) w
  rw [L.solve _ _ z,L.solve _ _ z] at v
  have eq := L.redo b.2 (t ⊗ b.1)
  rw [v] at eq
  unfold Along
  rw [← eq,L.distr]
  have step := L.subL (c.2 ⊖ t ⊗ c.1) (t ⊗ b.1) (t ⊗ c.1)
  rw [L.redo] at step
  exact step

#print axioms meet
#print axioms basePerm
omit [DecidableEq F] in
theorem diffEq {x y u v : F} (eq : x ⊞ u = y ⊞ v) : u ⊖ v = y ⊖ x := by
  have h := (L.subL x u v).symm
  rw [eq,L.subR] at h
  exact h

omit [DecidableEq F] in
theorem valDir {a s t : F} (ha : a ≠ o.z) (ne : s ≠ t) {b c : Pt F}
    (h : val o a b s t = val o a c s t) : Along o s b c := by
  have x := (meet L ha b ne).trans (h.trans (meet L ha c ne).symm)
  have e := Prod.mk.inj x
  have h₁ := diffEq L e.1
  have h₂ := congrArg (fun z => z ⊖ a) e.2
  change (a ⊗ ((s ⊗ root o a b s t ⊞ a) ⊖ a) ⊞ b.2 ⊞ a) ⊖ a =
    (a ⊗ ((s ⊗ root o a c s t ⊞ a) ⊖ a) ⊞ c.2 ⊞ a) ⊖ a at h₂
  rw [L.undo,L.undo,L.undo,L.undo,L.switch a s,L.switch a s] at h₂
  unfold Along
  rw [h₁,L.distr]
  exact diffEq L h₂

theorem center {a s t u v : F} (ne : s ≠ t)
    (eq : line o a s u = line o a t v) : u = o.z := by
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  cases e
  have g := congrArg (fun z => z ⊖ a) f
  change (s ⊗ u ⊞ a) ⊖ a = (t ⊗ u ⊞ a) ⊖ a at g
  rw [L.undo,L.undo] at g
  exact slopes L ne g

omit [DecidableEq F] in
theorem lineCenter {a a' s u v : F} (h : line o a s u = line o a' s v) : a = a' := by
  obtain ⟨e,f⟩ := Prod.mk.inj h
  cases e
  exact subZero L ((diffEq L f).trans (L.self _))

theorem noRepeat {a s t s' t' : F} {b : Pt F} (ha : a ≠ o.z)
    (hb : b ≠ (o.z,o.z)) (ne : s ≠ t) (ne' : s' ≠ t') (hs : s ≠ s') (ht : t ≠ t')
    (h : pos o a b s t = pos o a b s' t') : False := by
  have z := center L hs h
  have e := (meet L ha b ne).symm.trans ((congrArg (base o a b) h).trans (meet L ha b ne'))
  have w := center L ht e
  rw [z,L.annih,L.zeroL] at w
  have f := meet L ha b ne
  unfold pos val line base at f
  change (a ⊗ root o a b s t ⊞ b.1, a ⊗ ((s ⊗ root o a b s t ⊞ a) ⊖ a) ⊞ b.2 ⊞ a) = (a ⊗ root o a b s t ⊞ b.1, t ⊗ (a ⊗ root o a b s t ⊞ b.1) ⊞ a) at f
  rw [z,L.annih,L.annih,L.zeroL,L.undo,L.annih,L.zeroL,w,L.annih] at f
  exact hb (Prod.ext w (subZero L ((L.subR b.2 a o.z).symm.trans
    ((congrArg (fun y => y ⊖ (o.z ⊞ a)) (Prod.mk.inj f).2).trans (L.self _)))))

omit L
#print axioms noRepeat
#print axioms valDir
#print axioms center
#print axioms lineCenter
#print axioms baseParallel
#print axioms baseCross
#print axioms posDir

/- A finite lookup returns either a witness or a proof of absence. -/
inductive Lookup (P : A → Prop) : Type where
  | hit (x : A) (ok : P x)
  | miss (no : ∀ x, ¬ P x)

def lookup : (k : Nat) → (P : Fin k → Prop) → (∀ i, Decidable (P i)) → Lookup P
  | 0, _, _ => .miss (fun i => False.elim (Nat.not_lt_zero _ i.isLt))
  | k+1, P, test =>
    let first : Fin (k+1) := ⟨0,Nat.zero_lt_succ k⟩
    match test first with
    | .isTrue h => .hit first h
    | .isFalse h =>
      match lookup k (fun i => P i.succ) (fun i => test i.succ) with
      | .hit i e => .hit i.succ e
      | .miss e => .miss (by
          rintro ⟨_|j,hj⟩
          · exact h
          · exact e ⟨j,Nat.lt_of_succ_lt_succ hj⟩)

section
variable {r : Nat} [DecidableEq A] (pick : Fin r → A) (f : A → A)
def move (x : Sum A (Fin r)) : Sum A (Fin r) :=
  match x with
  | .inr j => .inl (f (pick j))
  | .inl u =>
    match lookup r (fun j => pick j = u) (fun _ => inferInstance) with
    | .hit j _ => .inr j
    | .miss _ => .inl (f u)

theorem moveCases (x : A) :
    (move pick f (.inl x) = .inl (f x) ∧ ∀ j, pick j ≠ x) ∨
    (∃ j, move pick f (.inl x) = .inr j ∧ pick j = x) := by
  dsimp only [move]
  cases lookup r (fun j => pick j = x) (fun _ => inferInstance) with
  | hit j e => exact .inr ⟨j,rfl,e⟩
  | miss e => exact .inl ⟨rfl,e⟩

theorem movePerm (i : Inj pick) (p : Perm f) : Perm (move pick f) := by
  constructor
  · intro x y h
    cases x with
    | inl u =>
      rcases moveCases pick f u with ⟨e,k⟩|⟨j,e,k⟩
      · cases y with
        | inl v =>
          rcases moveCases pick f v with ⟨g,_⟩|⟨_,g,_⟩
          · exact congrArg Sum.inl (p.1 (Sum.inl.inj (e.symm.trans (h.trans g))))
          · cases (e.symm.trans (h.trans g))
        | inr j => exact False.elim (k j (p.1 (Sum.inl.inj (h.symm.trans e))))
      · cases y with
        | inl v =>
          rcases moveCases pick f v with ⟨g,_⟩|⟨t,g,l⟩
          · cases (e.symm.trans (h.trans g))
          · exact congrArg Sum.inl (k.symm.trans ((congrArg pick
              (Sum.inr.inj (e.symm.trans (h.trans g)))).trans l))
        | inr t => cases (e.symm.trans h)
    | inr j =>
      cases y with
      | inl v =>
        rcases moveCases pick f v with ⟨g,w⟩|⟨_,g,_⟩
        · exact False.elim (w j (p.1 (Sum.inl.inj (h.trans g))))
        · cases (h.trans g)
      | inr t => exact congrArg Sum.inr (i (p.1 (Sum.inl.inj h)))
  · intro y
    cases y with
    | inl v =>
      obtain ⟨x,h⟩ := p.2 v
      rcases moveCases pick f x with ⟨e,_⟩|⟨j,_,e⟩
      · exact ⟨.inl x,e.trans (congrArg Sum.inl h)⟩
      · exact ⟨.inr j,congrArg Sum.inl ((congrArg f e).trans h)⟩
    | inr j =>
      rcases moveCases pick f (pick j) with ⟨_,k⟩|⟨t,e,k⟩
      · exact False.elim (k j rfl)
      · exact ⟨.inl (pick j),e.trans (congrArg Sum.inr (i k))⟩

theorem agree (pick' : Fin r → A) (f' : A → A) (x : Sum A (Fin r))
    (h : move pick f x = move pick' f' x) :
    (∃ u, x = .inl u ∧ f u = f' u) ∨
    (∃ j, x = .inl (pick j) ∧ pick j = pick' j) ∨
    (∃ j, x = .inr j ∧ f (pick j) = f' (pick' j)) := by
  cases x with
  | inr j => exact .inr (.inr ⟨j,rfl,Sum.inl.inj h⟩)
  | inl u =>
    rcases moveCases pick f u with ⟨e,_⟩|⟨j,e,k⟩ <;>
      rcases moveCases pick' f' u with ⟨g,_⟩|⟨t,g,l⟩
    · exact .inl ⟨u,rfl,Sum.inl.inj (e.symm.trans (h.trans g))⟩
    · cases (e.symm.trans (h.trans g))
    · cases (e.symm.trans (h.trans g))
    · have eq := Sum.inr.inj (e.symm.trans (h.trans g))
      cases eq
      exact .inr (.inl ⟨j,congrArg Sum.inl k.symm,k.trans l.symm⟩)
end
#print axioms movePerm
#print axioms agree

structure Directions (F : Type) (r : Nat) where
  s : Fin r → F
  t : Fin r → F
  si : Inj s
  ti : Inj t
  apart : ∀ i j, s i ≠ t j

variable {r : Nat} (D : Directions F r) (o)
def pickAt (a : F) (b : Pt F) (j : Fin r) := pos o a b (D.s j) (D.t j)
def row (a : F) (b : Pt F) := move (pickAt o D a b) (base o a b)
variable {o}
include L

theorem rowPerm {a : F} {b : Pt F} (ha : a ≠ o.z) (hb : b ≠ (o.z,o.z)) :
    Perm (row o D a b) := by
  apply movePerm _ _ _ (basePerm L ha b)
  intro i j h
  by_cases e : i = j
  · exact e
  · exact False.elim (noRepeat L ha hb (D.apart i i) (D.apart j j)
      (fun he => e (D.si he)) (fun he => e (D.ti he)) h)

theorem crossOnly {a a' : F} {b c : Pt F} (ha : a ≠ o.z) (ha' : a' ≠ o.z)
    (ne : a ≠ a') {x} (e : row o D a b x = row o D a' c x) :
    ∃ u, x = .inl u ∧ base o a b u = base o a' c u := by
  rcases agree _ _ _ _ _ e with h|⟨j,_,eq⟩|⟨j,_,eq⟩
  · exact h
  · exact False.elim (ne (lineCenter L eq))
  · exact False.elim (ne (lineCenter L ((meet L ha b (D.apart j j)).symm.trans
      (eq.trans (meet L ha' c (D.apart j j))))))

omit L
def dir : Sum (Fin r) (Fin r) → F
  | .inl j => D.t j
  | .inr j => D.s j

omit [DecidableEq F] in
theorem dirInj : Inj (dir D) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (D.ti h)
  · exact False.elim (D.apart j i h.symm)
  · exact False.elim (D.apart i j h)
  · exact congrArg Sum.inr (D.si h)

variable (o)
def slot (a : F) (b : Pt F) : Sum (Fin r) (Fin r) → Sum (Pt F) (Fin r)
  | .inl j => .inl (pickAt o D a b j)
  | .inr j => .inr j
variable {o}
include L

theorem sameOnly {a : F} {b c : Pt F} (ha : a ≠ o.z) (ne : b ≠ c)
    {x} (e : row o D a b x = row o D a c x) :
    ∃ j, x = slot o D a b j ∧ Along o (dir D j) b c := by
  rcases agree _ _ _ _ _ e with ⟨_,_,eq⟩|⟨j,h,eq⟩|⟨j,h,eq⟩
  · exact False.elim (ne (baseParallel L eq))
  · exact ⟨.inl j,h,posDir L ha (D.apart j j) eq⟩
  · exact ⟨.inr j,h,valDir L ha (D.apart j j) ((meet L ha b (D.apart j j)).symm.trans
      (eq.trans (meet L ha c (D.apart j j))))⟩

include D
theorem construction {p k l : Nat} (numbers : Numbering F p)
    (a : A → F) (na : Numbering A k) (ia : Inj a) (za : ∀ i, a i ≠ o.z)
    (b : B → Pt F) (nb : Numbering B l) (ib : Inj b) (zb : ∀ i, b i ≠ (o.z,o.z))
    (positive : 0 < d) (size : p*p+r = d+1) : MAtLeast (p*p+r) d (k*l) := by
  refine packRows (plus (times numbers numbers) (standard r)) (times na nb)
    (fun i => row o D (a i.1) (b i.2)) (fun _ => rowPerm L D (za _) (zb _)) positive ?_
  rintro ⟨i,u⟩ ⟨j,v⟩ ne
  change Far (p*p+r) d (row o D (a i) (b u)) (row o D (a j) (b v))
  rw [size]
  apply oneMatch
  intro x y hx hy
  by_cases e : a i = a j
  · have h := ia e
    cases h
    have z : b u ≠ b v := fun f => ne (congrArg (Prod.mk i) (ib f))
    obtain ⟨s,hs,ds⟩ := sameOnly L D (za i) z hx
    obtain ⟨t,ht,dt⟩ := sameOnly L D (za i) z hy
    exact hs.trans ((congrArg (slot o D (a i) (b u))
      (dirInj D (uniqueDir L z ds dt))).trans ht.symm)
  · obtain ⟨s,hs,ds⟩ := crossOnly L D (za i) (za j) e hx
    obtain ⟨t,ht,dt⟩ := crossOnly L D (za i) (za j) e hy
    exact hs.trans ((congrArg Sum.inl (baseCross L e ds dt)).trans ht.symm)
omit L
#print axioms construction
omit D
variable {q : Nat}

def intervals (h : r+r ≤ q+1) : Directions (Fin (q+1)) r where
  s i := ⟨i.val,Nat.lt_of_lt_of_le (Nat.lt_add_right r i.isLt) h⟩
  t i := ⟨r+i.val,Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt r) h⟩
  si := fun _ _ e => Fin.ext (congrArg (@Fin.val (q+1)) e)
  ti := fun _ _ e => Fin.ext (cancel (a:=r) (congrArg Fin.val e))
  apart := fun i j e => Nat.ne_of_lt
    (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r j.val)) (congrArg Fin.val e)

def origin (q : Nat) : Fin (q+1) := ⟨0,Nat.zero_lt_succ q⟩
def offset : Sum (Fin q × Fin (q+1)) (Fin q) → Pt (Fin (q+1))
  | .inl (u,v) => (u.succ,v)
  | .inr v => (origin q,v.succ)

theorem nextInj : Inj (@Fin.succ q) :=
  fun _ _ e => Fin.ext (Nat.succ.inj (congrArg Fin.val e))

theorem nextNZ (x : Fin q) : x.succ ≠ origin q :=
  fun e => Nat.noConfusion (congrArg Fin.val e)

theorem offsetInj : Inj (@offset q) := by
  rintro (⟨x,y⟩|v) (⟨i,j⟩|w) e
  · exact congrArg Sum.inl (Prod.ext (nextInj (Prod.mk.inj e).1) (Prod.mk.inj e).2)
  · exact False.elim (nextNZ x (Prod.mk.inj e).1)
  · exact False.elim (nextNZ i (Prod.mk.inj e).1.symm)
  · exact congrArg Sum.inr (nextInj (Prod.mk.inj e).2)

theorem offsetNZ (x : Sum (Fin q × Fin (q+1)) (Fin q)) :
    offset x ≠ (origin q,origin q) := by
  rintro e
  rcases x with ⟨i,j⟩|i
  · exact nextNZ i (Prod.mk.inj e).1
  · exact nextNZ i (Prod.mk.inj e).2

theorem square (ops : Ops (Fin (q+1))) (laws : Laws ops) (zero : ops.z = origin q)
    (h : r+r ≤ q+1) (positive : 0 < d) (dim : (q+1)*(q+1)+r = d+1) :
    MAtLeast ((q+1)*(q+1)+r) d (q*(q*(q+1)+q)) := by
  apply construction laws (intervals h) (standard _) Fin.succ (standard q) nextInj _
    offset (plus (times (standard q) (standard (q+1))) (standard q)) offsetInj _ positive dim
  · rw [zero]
    exact nextNZ
  · rw [zero]
    exact offsetNZ

#print axioms square

/- The omitted offset can be restored in selected blocks. The new letters
   are permuted among themselves, with disjoint images in each column. -/
def separate (g : A → A) (v : B → B) : Sum A B → Sum A B
  | .inl x => .inl (g x)
  | .inr j => .inr (v j)

theorem separatePerm {g : A → A} {v : B → B} (hg : Perm g) (hv : Perm v) :
    Perm (separate g v) := by
  constructor
  · rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (hg.1 (Sum.inl.inj e))
    · cases e
    · cases e
    · exact congrArg Sum.inr (hv.1 (Sum.inr.inj e))
  · rintro (x|x)
    · obtain ⟨z,h⟩ := hg.2 x
      exact ⟨.inl z,congrArg Sum.inl h⟩
    · obtain ⟨z,h⟩ := hv.2 x
      exact ⟨.inr z,congrArg Sum.inr h⟩

theorem mixed [DecidableEq A] (pick : Fin r → A) (f g : A → A)
    (v : Fin r → Fin r) {x} (h : move pick f x = separate g v x) :
    ∃ u, x = .inl u ∧ f u = g u := by
  cases x with
  | inr j => cases h
  | inl u =>
    rcases moveCases pick f u with ⟨e,_⟩|⟨_,e,_⟩
    · exact ⟨u,rfl,Sum.inl.inj (e.symm.trans h)⟩
    · cases (e.symm.trans h)

include L D
theorem mixedUnique {a a' : F} {b : Pt F} (hb : b ≠ (o.z,o.z))
    (v : Fin r → Fin r) {x y}
    (hx : row o D a b x = separate (base o a' (o.z,o.z)) v x)
    (hy : row o D a b y = separate (base o a' (o.z,o.z)) v y) : x = y := by
  obtain ⟨s,hs,ds⟩ := mixed _ _ _ _ hx
  obtain ⟨t,ht,dt⟩ := mixed _ _ _ _ hy
  by_cases e : a = a'
  · cases e
    exact False.elim (hb (baseParallel L ds))
  · exact hs.trans ((congrArg Sum.inl (baseCross L e ds dt)).trans ht.symm)

omit D
theorem restoredUnique {a a' : F} (ne : a ≠ a') {v w : Fin r → Fin r}
    (diff : ∀ j, v j ≠ w j) {x y}
    (hx : separate (base o a (o.z,o.z)) v x = separate (base o a' (o.z,o.z)) w x)
    (hy : separate (base o a (o.z,o.z)) v y = separate (base o a' (o.z,o.z)) w y) :
    x = y := by
  cases x with
  | inr j => exact False.elim (diff j (Sum.inr.inj hx))
  | inl u =>
    cases y with
    | inr j => exact False.elim (diff j (Sum.inr.inj hy))
    | inl t => exact congrArg Sum.inl (baseCross L ne (Sum.inl.inj hx) (Sum.inl.inj hy))

omit L
def shift (i j : Fin r) : Fin r :=
  ⟨(i.val+j.val)%r,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
def Cycles (r : Nat) : Prop :=
  (∀ i : Fin r, (∀ x y, shift i x = shift i y → x = y) ∧
    ∀ y, shift i (shift ⟨(r-i.val)%r,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ y) = y) ∧
  (∀ i j : Fin r, i ≠ j → ∀ x, shift i x ≠ shift j x)

include L D
theorem restored {p k l : Nat} (numbers : Numbering F p)
    (a : A → F) (na : Numbering A k) (ia : Inj a) (za : ∀ i, a i ≠ o.z)
    (b : B → Pt F) (nb : Numbering B l) (ib : Inj b) (zb : ∀ i, b i ≠ (o.z,o.z))
    (c : Fin r → F) (ic : Inj c) (zc : ∀ i, c i ≠ o.z) (cy : Cycles r)
    (positive : 0 < d) (size : p*p+r = d+1) : MAtLeast (p*p+r) d (k*l+r) := by
  let f : Sum (A × B) (Fin r) → Sum (Pt F) (Fin r) → Sum (Pt F) (Fin r)
    | .inl i => row o D (a i.1) (b i.2)
    | .inr j => separate (base o (c j) (o.z,o.z)) (shift j)
  refine packRows (plus (times numbers numbers) (standard r))
    (plus (times na nb) (standard r)) f ?_ positive ?_
  · rintro (⟨i,u⟩|j)
    · exact rowPerm L D (za i) (zb u)
    · exact separatePerm (basePerm L (zc j) _) ⟨fun x y => (cy.1 j).1 x y,fun y => ⟨_,(cy.1 j).2 y⟩⟩
  intro u v ne
  rw [size]
  apply oneMatch
  intro x y hx hy
  rcases u with ⟨i,u⟩|i <;> rcases v with ⟨j,v⟩|j
  · by_cases e : a i = a j
    · have h := ia e
      cases h
      have z : b u ≠ b v := fun g => ne (congrArg Sum.inl (congrArg (Prod.mk i) (ib g)))
      obtain ⟨s,hs,ds⟩ := sameOnly L D (za i) z hx
      obtain ⟨t,ht,dt⟩ := sameOnly L D (za i) z hy
      exact hs.trans ((congrArg (slot o D (a i) (b u))
        (dirInj D (uniqueDir L z ds dt))).trans ht.symm)
    · obtain ⟨s,hs,ds⟩ := crossOnly L D (za i) (za j) e hx
      obtain ⟨t,ht,dt⟩ := crossOnly L D (za i) (za j) e hy
      exact hs.trans ((congrArg Sum.inl (baseCross L e ds dt)).trans ht.symm)
  · exact mixedUnique L D (a:=a i) (a':=c j) (zb u) (shift j) hx hy
  · exact mixedUnique L D (a:=a j) (a':=c i) (zb v) (shift i) hx.symm hy.symm
  · have z : i ≠ j := fun e => ne (congrArg Sum.inr e)
    exact restoredUnique L (fun h => z (ic (x:=i) (y:=j) h)) (cy.2 i j z) hx hy
omit L D
#print axioms restored

def firstScalars (h : r ≤ q) (i : Fin r) : Fin (q+1) :=
  (⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩ : Fin q).succ

theorem extendedSquare (ops : Ops (Fin (q+1))) (laws : Laws ops) (zero : ops.z = origin q)
    (h : r+r ≤ q+1) (hr : r ≤ q) (cy : Cycles r) (positive : 0 < d)
    (dim : (q+1)*(q+1)+r = d+1) :
    MAtLeast ((q+1)*(q+1)+r) d (q*(q*(q+1)+q)+r) := by
  apply restored laws (intervals h) (standard _) Fin.succ (standard q) nextInj _
    offset (plus (times (standard q) (standard (q+1))) (standard q)) offsetInj _
    (firstScalars hr) _ _ cy positive dim
  · rw [zero]
    exact nextNZ
  · rw [zero]
    exact offsetNZ
  · exact fun _ _ e => Fin.ext (Nat.succ.inj (congrArg Fin.val e))
  · rw [zero]
    exact fun i => nextNZ ⟨i.val,Nat.lt_of_lt_of_le i.isLt hr⟩
#print axioms extendedSquare
theorem cycles2 : Cycles 2 := by unfold Cycles; decide +kernel
#print axioms cycles2
theorem cycles3 : Cycles 3 := by unfold Cycles; decide +kernel
#print axioms cycles3
theorem cycles4 : Cycles 4 := by unfold Cycles; decide +kernel
#print axioms cycles4
theorem cycles5 : Cycles 5 := by unfold Cycles; decide +kernel
#print axioms cycles5
theorem cycles6 : Cycles 6 := by unfold Cycles; decide +kernel
#print axioms cycles6
theorem cycles7 : Cycles 7 := by unfold Cycles; decide +kernel
#print axioms cycles7
theorem cycles8 : Cycles 8 := by unfold Cycles; decide +kernel
#print axioms cycles8
theorem cycles9 : Cycles 9 := by unfold Cycles; decide +kernel
#print axioms cycles9
theorem cycles10 : Cycles 10 := by unfold Cycles; decide +kernel
#print axioms cycles10
theorem cycles11 : Cycles 11 := by unfold Cycles; decide +kernel
#print axioms cycles11
/- Three ternary laws suffice. Derive the remaining identities once. -/
variable (o)
omit L [DecidableEq F] in
theorem assembleLaws
    (u : ∀ x y, (x ⊞ y) ⊖ y = x)
    (v : ∀ x y, (x ⊖ y) ⊞ y = x)
    (s : ∀ x, x ⊖ x = o.z)
    (l : ∀ x, o.z ⊞ x = x)
    (a : ∀ x, x ⊗ o.z = o.z)
    (m : ∀ x y, x ⊗ y = y ⊗ x)
    (d : ∀ x y, y ≠ o.z → y ⊗ (x ⊘ y) = x)
    (ad : ∀ x y z, x ⊗ (y ⊞ z) = x ⊗ y ⊞ x ⊗ z)
    (sw : ∀ x y z, x ⊗ (y ⊗ z) = y ⊗ (x ⊗ z))
    (rev : ∀ x z, x ≠ o.z → (x ⊗ z) ⊘ x = z)
    (ds : ∀ x y z, x ⊞ y ⊖ z = x ⊞ (y ⊖ z))
    (zr : ∀ x, x ⊞ o.z = x)
    (c : ∀ x y, x ⊞ y = y ⊞ x) : Laws o := by
  have assoc : ∀ x y z, x ⊞ y ⊞ z = x ⊞ (y ⊞ z) := by
    intro x y z
    have h := ds x (y ⊞ z) z
    rw [u] at h
    exact (congrArg (fun t => t ⊞ z) h.symm).trans (v _ _)
  have sr : ∀ x y z, (x ⊞ y) ⊖ (z ⊞ y) = x ⊖ z := by
    intro x y z
    have h := u (x ⊖ z) (z ⊞ y)
    rw [← assoc,v] at h
    exact h
  refine ⟨u,v,s,l,a,m,d,sr,?_,?_,?_,ad,sw,?_,rev,ds,zr,c⟩
  · intro x y z
    have h := sr (x ⊖ y) y (z ⊖ y)
    rw [v,v] at h
    exact h.symm
  · intro x y z
    rw [c x y,c x z,sr]
  · intro x y z
    have h := ad x (y ⊖ z) z
    rw [v] at h
    exact (u _ _).symm.trans (congrArg (fun t => t ⊖ (x ⊗ z)) h.symm)
  · intro x y z
    rw [← assoc,c y (x ⊖ y),v]
#print axioms assembleLaws

/- For prime fields, induction by one reduces cubic checks to quadratic ones. -/
def walk (e : F) : Nat → F
  | 0 => o.z
  | k+1 => walk e k ⊞ e

omit L [DecidableEq F] in
theorem cyclicLaws (e : F) (idx : F → Nat) (cover : ∀ x, walk o e (idx x) = x)
    (p : ∀ x y, x ⊞ (y ⊞ e) = (x ⊞ y) ⊞ e)
    (t : ∀ x y, x ⊗ (y ⊞ e) = (x ⊗ y) ⊞ x)
    (u : ∀ x y, (x ⊞ y) ⊖ y = x)
    (v : ∀ x y, (x ⊖ y) ⊞ y = x)
    (s : ∀ x, x ⊖ x = o.z)
    (l : ∀ x, o.z ⊞ x = x)
    (a : ∀ x, x ⊗ o.z = o.z)
    (m : ∀ x y, x ⊗ y = y ⊗ x)
    (d : ∀ x y, y ≠ o.z → y ⊗ (x ⊘ y) = x)
    (rev : ∀ x z, x ≠ o.z → (x ⊗ z) ⊘ x = z)
    (zr : ∀ x, x ⊞ o.z = x)
    (c : ∀ x y, x ⊞ y = y ⊞ x) : Laws o := by
  have ind : ∀ P : F → Prop, P o.z → (∀ x, P x → P (x ⊞ e)) → ∀ x, P x := by
    intro P h0 hs x
    have b : ∀ k, P (walk o e k) := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih => exact hs _ ih
    exact Eq.mp (congrArg P (cover x)) (b _)
  have assoc : ∀ x y z, x ⊞ (y ⊞ z) = x ⊞ y ⊞ z := by
    intro x y
    apply ind
    · rw [zr,zr]
    · intro z ih
      rw [p,p,ih,p]
  have ad : ∀ x y z, x ⊗ (y ⊞ z) = x ⊗ y ⊞ x ⊗ z := by
    intro x y
    apply ind
    · rw [zr,a,zr]
    · intro z ih
      rw [p,t,ih,t,assoc]
  refine assembleLaws o u v s l a m d ad ?_ rev ?_ zr c
  · intro x y
    apply ind
    · rw [a,a,a]
    · intro z ih
      rw [t,ad,ih,t,ad,m x y]
  · intro x y z
    have h := assoc x (y ⊖ z) z
    rw [v] at h
    exact (congrArg (fun b => b ⊖ z) h).trans (u _ _)
#print axioms cyclicLaws

def f9 : Ops (Fin 9) where
  z := origin 8
  add x y := ⟨(96051920073429517465643282160833405478053728016721738867077621179668491191620 / 9^(9*x.val+y.val))%9,Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  sub x y := ⟨(3072297198678177109928979983403162696974160454707477315146721029716339544388 / 9^(9*x.val+y.val))%9,Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  mul x y := ⟨(134933521601014739983835492958995385744646755219336662194622111016280497100512 / 9^(9*x.val+y.val))%9,Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  div x y := ⟨(38399086090726275483295776084048744826075997912473210342341521956706909821152 / 9^(9*x.val+y.val))%9,Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

local infixl:65 " ⋆add9⋆ " => f9.add
local infixl:65 " ⋆sub9⋆ " => f9.sub
local infixl:70 " ⋆mul9⋆ " => f9.mul
local infixl:70 " ⋆div9⋆ " => f9.div
private theorem check9_1 : (∀ x y : Fin 9, (x ⋆add9⋆ y) ⋆sub9⋆ y = x) := by decide +kernel
private theorem check9_2 : (∀ x y : Fin 9, (x ⋆sub9⋆ y) ⋆add9⋆ y = x) := by decide +kernel
private theorem check9_3 : (∀ x : Fin 9, x ⋆sub9⋆ x = f9.z) := by decide +kernel
private theorem check9_4 : (∀ x : Fin 9, f9.z ⋆add9⋆ x = x) := by decide +kernel
private theorem check9_5 : (∀ x : Fin 9, x ⋆mul9⋆ f9.z = f9.z) := by decide +kernel
private theorem check9_6 : (∀ x y : Fin 9, x ⋆mul9⋆ y = y ⋆mul9⋆ x) := by decide +kernel
private theorem check9_7 : (∀ x y : Fin 9, y ≠ f9.z → y ⋆mul9⋆ (x ⋆div9⋆ y) = x) := by decide +kernel
private theorem check9_12 : (∀ x y z : Fin 9, x ⋆mul9⋆ (y ⋆add9⋆ z) = x ⋆mul9⋆ y ⋆add9⋆ x ⋆mul9⋆ z) := by decide +kernel
private theorem check9_13 : (∀ x y z : Fin 9, x ⋆mul9⋆ (y ⋆mul9⋆ z) = y ⋆mul9⋆ (x ⋆mul9⋆ z)) := by decide +kernel
private theorem check9_15 : (∀ x z : Fin 9, x ≠ f9.z → (x ⋆mul9⋆ z) ⋆div9⋆ x = z) := by decide +kernel
private theorem check9_16 : (∀ x y z : Fin 9, x ⋆add9⋆ y ⋆sub9⋆ z = x ⋆add9⋆ (y ⋆sub9⋆ z)) := by decide +kernel
private theorem check9_17 : (∀ x : Fin 9, x ⋆add9⋆ f9.z = x) := by decide +kernel
private theorem check9_18 : (∀ x y : Fin 9, x ⋆add9⋆ y = y ⋆add9⋆ x) := by decide +kernel
theorem law9 : Laws f9 :=
  assembleLaws f9 check9_1 check9_2 check9_3 check9_4 check9_5 check9_6 check9_7 check9_12 check9_13 check9_15 check9_16 check9_17 check9_18
#print axioms law9

def f16 : Ops (Fin 16) where
  z := origin 15
  add x y := ⟨(798974726605473726946832238011593618400339158202517049033210936078539962612148351302787556971974837864606271200763683943951953866025539096785282858647326000342156170857478456413950631519959977197563975844721619162716127815821009475742892049151496040916675244806998969647283770674449648040311876430683451920 / 16^(16*x.val+y.val))%16,Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  sub x y := ⟨(798974726605473726946832238011593618400339158202517049033210936078539962612148351302787556971974837864606271200763683943951953866025539096785282858647326000342156170857478456413950631519959977197563975844721619162716127815821009475742892049151496040916675244806998969647283770674449648040311876430683451920 / 16^(16*x.val+y.val))%16,Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  mul x y := ⟨(116196760129267793630862849262464326346044543732748708940920453221664288556434379745879494961270582141731748813355742142288220638766218855867759359510984593843506004200114943278699875244065120512813025380665946106619127097398772031257643617143689515450995722003729973585221105779229319991106539050771048038400 / 16^(16*x.val+y.val))%16,Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  div x y := ⟨(13069071037681329738979603808334160296117556612042419952122921223712017287511563872938689396562056000938664183630663650785747335640959906632310482126573007611270820019291841242623061856373046405631306892876311613083956934618564923667399682104611740681935807162124754013324012918456586659273176812899165798400 / 16^(16*x.val+y.val))%16,Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

local infixl:65 " ⋆add16⋆ " => f16.add
local infixl:65 " ⋆sub16⋆ " => f16.sub
local infixl:70 " ⋆mul16⋆ " => f16.mul
local infixl:70 " ⋆div16⋆ " => f16.div
private theorem check16_1 : (∀ x y : Fin 16, (x ⋆add16⋆ y) ⋆sub16⋆ y = x) := by decide +kernel
private theorem check16_2 : (∀ x y : Fin 16, (x ⋆sub16⋆ y) ⋆add16⋆ y = x) := by decide +kernel
private theorem check16_3 : (∀ x : Fin 16, x ⋆sub16⋆ x = f16.z) := by decide +kernel
private theorem check16_4 : (∀ x : Fin 16, f16.z ⋆add16⋆ x = x) := by decide +kernel
private theorem check16_5 : (∀ x : Fin 16, x ⋆mul16⋆ f16.z = f16.z) := by decide +kernel
private theorem check16_6 : (∀ x y : Fin 16, x ⋆mul16⋆ y = y ⋆mul16⋆ x) := by decide +kernel
private theorem check16_7 : (∀ x y : Fin 16, y ≠ f16.z → y ⋆mul16⋆ (x ⋆div16⋆ y) = x) := by decide +kernel
private theorem check16_12 : (∀ x y z : Fin 16, x ⋆mul16⋆ (y ⋆add16⋆ z) = x ⋆mul16⋆ y ⋆add16⋆ x ⋆mul16⋆ z) := by decide +kernel
private theorem check16_13 : (∀ x y z : Fin 16, x ⋆mul16⋆ (y ⋆mul16⋆ z) = y ⋆mul16⋆ (x ⋆mul16⋆ z)) := by decide +kernel
private theorem check16_15 : (∀ x z : Fin 16, x ≠ f16.z → (x ⋆mul16⋆ z) ⋆div16⋆ x = z) := by decide +kernel
private theorem check16_16 : (∀ x y z : Fin 16, x ⋆add16⋆ y ⋆sub16⋆ z = x ⋆add16⋆ (y ⋆sub16⋆ z)) := by decide +kernel
private theorem check16_17 : (∀ x : Fin 16, x ⋆add16⋆ f16.z = x) := by decide +kernel
private theorem check16_18 : (∀ x y : Fin 16, x ⋆add16⋆ y = y ⋆add16⋆ x) := by decide +kernel
theorem law16 : Laws f16 :=
  assembleLaws f16 check16_1 check16_2 check16_3 check16_4 check16_5 check16_6 check16_7 check16_12 check16_13 check16_15 check16_16 check16_17 check16_18
#print axioms law16

def f19 := residues 18 (fun x =>
  if x.val = 1 then 1 else
  if x.val = 2 then 10 else
  if x.val = 3 then 13 else
  if x.val = 4 then 5 else
  if x.val = 5 then 4 else
  if x.val = 6 then 16 else
  if x.val = 7 then 11 else
  if x.val = 8 then 12 else
  if x.val = 9 then 17 else
  if x.val = 10 then 2 else
  if x.val = 11 then 7 else
  if x.val = 12 then 8 else
  if x.val = 13 then 3 else
  if x.val = 14 then 15 else
  if x.val = 15 then 14 else
  if x.val = 16 then 6 else
  if x.val = 17 then 9 else
  if x.val = 18 then 18 else 0)

local infixl:65 " ⋆add19⋆ " => f19.add
local infixl:65 " ⋆sub19⋆ " => f19.sub
local infixl:70 " ⋆mul19⋆ " => f19.mul
local infixl:70 " ⋆div19⋆ " => f19.div
private theorem check19_1 : (∀ x y : Fin 19, (x ⋆add19⋆ y) ⋆sub19⋆ y = x) := by decide +kernel
private theorem check19_2 : (∀ x y : Fin 19, (x ⋆sub19⋆ y) ⋆add19⋆ y = x) := by decide +kernel
private theorem check19_3 : (∀ x : Fin 19, x ⋆sub19⋆ x = f19.z) := by decide +kernel
private theorem check19_4 : (∀ x : Fin 19, f19.z ⋆add19⋆ x = x) := by decide +kernel
private theorem check19_5 : (∀ x : Fin 19, x ⋆mul19⋆ f19.z = f19.z) := by decide +kernel
private theorem check19_6 : (∀ x y : Fin 19, x ⋆mul19⋆ y = y ⋆mul19⋆ x) := by decide +kernel
private theorem check19_7 : (∀ x y : Fin 19, y ≠ f19.z → y ⋆mul19⋆ (x ⋆div19⋆ y) = x) := by decide +kernel
private theorem check19_15 : (∀ x z : Fin 19, x ≠ f19.z → (x ⋆mul19⋆ z) ⋆div19⋆ x = z) := by decide +kernel
private theorem check19_17 : (∀ x : Fin 19, x ⋆add19⋆ f19.z = x) := by decide +kernel
private theorem check19_18 : (∀ x y : Fin 19, x ⋆add19⋆ y = y ⋆add19⋆ x) := by decide +kernel
theorem law19 : Laws f19 :=
  cyclicLaws f19 ⟨1,by decide⟩ Fin.val (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    check19_1 check19_2 check19_3 check19_4 check19_5 check19_6 check19_7 check19_15 check19_17 check19_18
#print axioms law19

def f23 := residues 22 (fun x =>
  if x.val = 1 then 1 else
  if x.val = 2 then 12 else
  if x.val = 3 then 8 else
  if x.val = 4 then 6 else
  if x.val = 5 then 14 else
  if x.val = 6 then 4 else
  if x.val = 7 then 10 else
  if x.val = 8 then 3 else
  if x.val = 9 then 18 else
  if x.val = 10 then 7 else
  if x.val = 11 then 21 else
  if x.val = 12 then 2 else
  if x.val = 13 then 16 else
  if x.val = 14 then 5 else
  if x.val = 15 then 20 else
  if x.val = 16 then 13 else
  if x.val = 17 then 19 else
  if x.val = 18 then 9 else
  if x.val = 19 then 17 else
  if x.val = 20 then 15 else
  if x.val = 21 then 11 else
  if x.val = 22 then 22 else 0)

local infixl:65 " ⋆add23⋆ " => f23.add
local infixl:65 " ⋆sub23⋆ " => f23.sub
local infixl:70 " ⋆mul23⋆ " => f23.mul
local infixl:70 " ⋆div23⋆ " => f23.div
private theorem check23_1 : (∀ x y : Fin 23, (x ⋆add23⋆ y) ⋆sub23⋆ y = x) := by decide +kernel
private theorem check23_2 : (∀ x y : Fin 23, (x ⋆sub23⋆ y) ⋆add23⋆ y = x) := by decide +kernel
private theorem check23_3 : (∀ x : Fin 23, x ⋆sub23⋆ x = f23.z) := by decide +kernel
private theorem check23_4 : (∀ x : Fin 23, f23.z ⋆add23⋆ x = x) := by decide +kernel
private theorem check23_5 : (∀ x : Fin 23, x ⋆mul23⋆ f23.z = f23.z) := by decide +kernel
private theorem check23_6 : (∀ x y : Fin 23, x ⋆mul23⋆ y = y ⋆mul23⋆ x) := by decide +kernel
private theorem check23_7 : (∀ x y : Fin 23, y ≠ f23.z → y ⋆mul23⋆ (x ⋆div23⋆ y) = x) := by decide +kernel
private theorem check23_15 : (∀ x z : Fin 23, x ≠ f23.z → (x ⋆mul23⋆ z) ⋆div23⋆ x = z) := by decide +kernel
private theorem check23_17 : (∀ x : Fin 23, x ⋆add23⋆ f23.z = x) := by decide +kernel
private theorem check23_18 : (∀ x y : Fin 23, x ⋆add23⋆ y = y ⋆add23⋆ x) := by decide +kernel
theorem law23 : Laws f23 :=
  cyclicLaws f23 ⟨1,by decide⟩ Fin.val (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    check23_1 check23_2 check23_3 check23_4 check23_5 check23_6 check23_7 check23_15 check23_17 check23_18
#print axioms law23

theorem bound85 : MAtLeast 85 84 644 :=
  extendedSquare (r:=4) (d:=84) f9 law9 rfl (by decide) (by decide) cycles4 (by decide) rfl
#print axioms bound85

theorem bound259 : MAtLeast 259 258 3828 :=
  extendedSquare (r:=3) (d:=258) f16 law16 rfl (by decide) (by decide) cycles3 (by decide) rfl
#print axioms bound259

theorem bound260 : MAtLeast 260 259 3829 :=
  extendedSquare (r:=4) (d:=259) f16 law16 rfl (by decide) (by decide) cycles4 (by decide) rfl
#print axioms bound260

theorem bound261 : MAtLeast 261 260 3830 :=
  extendedSquare (r:=5) (d:=260) f16 law16 rfl (by decide) (by decide) cycles5 (by decide) rfl
#print axioms bound261

theorem bound262 : MAtLeast 262 261 3831 :=
  extendedSquare (r:=6) (d:=261) f16 law16 rfl (by decide) (by decide) cycles6 (by decide) rfl
#print axioms bound262

theorem bound363 : MAtLeast 363 362 6482 :=
  extendedSquare (r:=2) (d:=362) f19 law19 rfl (by decide) (by decide) cycles2 (by decide) rfl
#print axioms bound363

theorem bound364 : MAtLeast 364 363 6483 :=
  extendedSquare (r:=3) (d:=363) f19 law19 rfl (by decide) (by decide) cycles3 (by decide) rfl
#print axioms bound364

theorem bound365 : MAtLeast 365 364 6484 :=
  extendedSquare (r:=4) (d:=364) f19 law19 rfl (by decide) (by decide) cycles4 (by decide) rfl
#print axioms bound365

theorem bound366 : MAtLeast 366 365 6485 :=
  extendedSquare (r:=5) (d:=365) f19 law19 rfl (by decide) (by decide) cycles5 (by decide) rfl
#print axioms bound366

theorem bound369 : MAtLeast 369 368 6488 :=
  extendedSquare (r:=8) (d:=368) f19 law19 rfl (by decide) (by decide) cycles8 (by decide) rfl
#print axioms bound369

theorem bound370 : MAtLeast 370 369 6489 :=
  extendedSquare (r:=9) (d:=369) f19 law19 rfl (by decide) (by decide) cycles9 (by decide) rfl
#print axioms bound370

theorem bound531 : MAtLeast 531 530 11618 :=
  extendedSquare (r:=2) (d:=530) f23 law23 rfl (by decide) (by decide) cycles2 (by decide) rfl
#print axioms bound531

theorem bound532 : MAtLeast 532 531 11619 :=
  extendedSquare (r:=3) (d:=531) f23 law23 rfl (by decide) (by decide) cycles3 (by decide) rfl
#print axioms bound532

theorem bound533 : MAtLeast 533 532 11620 :=
  extendedSquare (r:=4) (d:=532) f23 law23 rfl (by decide) (by decide) cycles4 (by decide) rfl
#print axioms bound533

theorem bound534 : MAtLeast 534 533 11621 :=
  extendedSquare (r:=5) (d:=533) f23 law23 rfl (by decide) (by decide) cycles5 (by decide) rfl
#print axioms bound534

theorem bound535 : MAtLeast 535 534 11622 :=
  extendedSquare (r:=6) (d:=534) f23 law23 rfl (by decide) (by decide) cycles6 (by decide) rfl
#print axioms bound535

theorem bound536 : MAtLeast 536 535 11623 :=
  extendedSquare (r:=7) (d:=535) f23 law23 rfl (by decide) (by decide) cycles7 (by decide) rfl
#print axioms bound536

theorem bound537 : MAtLeast 537 536 11624 :=
  extendedSquare (r:=8) (d:=536) f23 law23 rfl (by decide) (by decide) cycles8 (by decide) rfl
#print axioms bound537

theorem bound538 : MAtLeast 538 537 11625 :=
  extendedSquare (r:=9) (d:=537) f23 law23 rfl (by decide) (by decide) cycles9 (by decide) rfl
#print axioms bound538

theorem bound539 : MAtLeast 539 538 11626 :=
  extendedSquare (r:=10) (d:=538) f23 law23 rfl (by decide) (by decide) cycles10 (by decide) rfl
#print axioms bound539

theorem bound540 : MAtLeast 540 539 11627 :=
  extendedSquare (r:=11) (d:=539) f23 law23 rfl (by decide) (by decide) cycles11 (by decide) rfl
#print axioms bound540

end PA
