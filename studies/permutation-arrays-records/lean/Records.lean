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

/- Small independent arithmetic checks bound the peak memory. -/
def f7 := residues 6 (fun x =>
  if x.val = 1 then 1 else
  if x.val = 2 then 4 else
  if x.val = 3 then 5 else
  if x.val = 4 then 2 else
  if x.val = 5 then 3 else
  if x.val = 6 then 6 else 0)

local infixl:65 " ⋆add7⋆ " => f7.add
local infixl:65 " ⋆sub7⋆ " => f7.sub
local infixl:70 " ⋆mul7⋆ " => f7.mul
local infixl:70 " ⋆div7⋆ " => f7.div
private theorem check7_1 : (∀ x y : Fin 7, (x ⋆add7⋆ y) ⋆sub7⋆ y = x) := by decide +kernel
private theorem check7_2 : (∀ x y : Fin 7, (x ⋆sub7⋆ y) ⋆add7⋆ y = x) := by decide +kernel
private theorem check7_3 : (∀ x : Fin 7, x ⋆sub7⋆ x = f7.z) := by decide +kernel
private theorem check7_4 : (∀ x : Fin 7, f7.z ⋆add7⋆ x = x) := by decide +kernel
private theorem check7_5 : (∀ x : Fin 7, x ⋆mul7⋆ f7.z = f7.z) := by decide +kernel
private theorem check7_6 : (∀ x y : Fin 7, x ⋆mul7⋆ y = y ⋆mul7⋆ x) := by decide +kernel
private theorem check7_7 : (∀ x y : Fin 7, y ≠ f7.z → y ⋆mul7⋆ (x ⋆div7⋆ y) = x) := by decide +kernel
private theorem check7_8 : (∀ x y z : Fin 7, (x ⋆add7⋆ y) ⋆sub7⋆ (z ⋆add7⋆ y) = x ⋆sub7⋆ z) := by decide +kernel
private theorem check7_9 : (∀ x y z : Fin 7, (x ⋆sub7⋆ y) ⋆sub7⋆ (z ⋆sub7⋆ y) = x ⋆sub7⋆ z) := by decide +kernel
private theorem check7_10 : (∀ x y z : Fin 7, (x ⋆add7⋆ y) ⋆sub7⋆ (x ⋆add7⋆ z) = y ⋆sub7⋆ z) := by decide +kernel
private theorem check7_11 : (∀ x y z : Fin 7, x ⋆mul7⋆ (y ⋆sub7⋆ z) = x ⋆mul7⋆ y ⋆sub7⋆ x ⋆mul7⋆ z) := by decide +kernel
private theorem check7_12 : (∀ x y z : Fin 7, x ⋆mul7⋆ (y ⋆add7⋆ z) = x ⋆mul7⋆ y ⋆add7⋆ x ⋆mul7⋆ z) := by decide +kernel
private theorem check7_13 : (∀ x y z : Fin 7, x ⋆mul7⋆ (y ⋆mul7⋆ z) = y ⋆mul7⋆ (x ⋆mul7⋆ z)) := by decide +kernel
private theorem check7_14 : (∀ x y z : Fin 7, y ⋆add7⋆ (x ⋆sub7⋆ y ⋆add7⋆ z) = x ⋆add7⋆ z) := by decide +kernel
private theorem check7_15 : (∀ x z : Fin 7, x ≠ f7.z → (x ⋆mul7⋆ z) ⋆div7⋆ x = z) := by decide +kernel
private theorem check7_16 : (∀ x y z : Fin 7, x ⋆add7⋆ y ⋆sub7⋆ z = x ⋆add7⋆ (y ⋆sub7⋆ z)) := by decide +kernel
private theorem check7_17 : (∀ x : Fin 7, x ⋆add7⋆ f7.z = x) := by decide +kernel
private theorem check7_18 : (∀ x y : Fin 7, x ⋆add7⋆ y = y ⋆add7⋆ x) := by decide +kernel
theorem law7 : Laws f7 :=
  ⟨check7_1, check7_2, check7_3, check7_4, check7_5, check7_6, check7_7, check7_8, check7_9, check7_10, check7_11, check7_12, check7_13, check7_14, check7_15, check7_16, check7_17, check7_18⟩
#print axioms law7

def f11 := residues 10 (fun x =>
  if x.val = 1 then 1 else
  if x.val = 2 then 6 else
  if x.val = 3 then 4 else
  if x.val = 4 then 3 else
  if x.val = 5 then 9 else
  if x.val = 6 then 2 else
  if x.val = 7 then 8 else
  if x.val = 8 then 7 else
  if x.val = 9 then 5 else
  if x.val = 10 then 10 else 0)

local infixl:65 " ⋆add11⋆ " => f11.add
local infixl:65 " ⋆sub11⋆ " => f11.sub
local infixl:70 " ⋆mul11⋆ " => f11.mul
local infixl:70 " ⋆div11⋆ " => f11.div
private theorem check11_1 : (∀ x y : Fin 11, (x ⋆add11⋆ y) ⋆sub11⋆ y = x) := by decide +kernel
private theorem check11_2 : (∀ x y : Fin 11, (x ⋆sub11⋆ y) ⋆add11⋆ y = x) := by decide +kernel
private theorem check11_3 : (∀ x : Fin 11, x ⋆sub11⋆ x = f11.z) := by decide +kernel
private theorem check11_4 : (∀ x : Fin 11, f11.z ⋆add11⋆ x = x) := by decide +kernel
private theorem check11_5 : (∀ x : Fin 11, x ⋆mul11⋆ f11.z = f11.z) := by decide +kernel
private theorem check11_6 : (∀ x y : Fin 11, x ⋆mul11⋆ y = y ⋆mul11⋆ x) := by decide +kernel
private theorem check11_7 : (∀ x y : Fin 11, y ≠ f11.z → y ⋆mul11⋆ (x ⋆div11⋆ y) = x) := by decide +kernel
private theorem check11_8 : (∀ x y z : Fin 11, (x ⋆add11⋆ y) ⋆sub11⋆ (z ⋆add11⋆ y) = x ⋆sub11⋆ z) := by decide +kernel
private theorem check11_9 : (∀ x y z : Fin 11, (x ⋆sub11⋆ y) ⋆sub11⋆ (z ⋆sub11⋆ y) = x ⋆sub11⋆ z) := by decide +kernel
private theorem check11_10 : (∀ x y z : Fin 11, (x ⋆add11⋆ y) ⋆sub11⋆ (x ⋆add11⋆ z) = y ⋆sub11⋆ z) := by decide +kernel
private theorem check11_11 : (∀ x y z : Fin 11, x ⋆mul11⋆ (y ⋆sub11⋆ z) = x ⋆mul11⋆ y ⋆sub11⋆ x ⋆mul11⋆ z) := by decide +kernel
private theorem check11_12 : (∀ x y z : Fin 11, x ⋆mul11⋆ (y ⋆add11⋆ z) = x ⋆mul11⋆ y ⋆add11⋆ x ⋆mul11⋆ z) := by decide +kernel
private theorem check11_13 : (∀ x y z : Fin 11, x ⋆mul11⋆ (y ⋆mul11⋆ z) = y ⋆mul11⋆ (x ⋆mul11⋆ z)) := by decide +kernel
private theorem check11_14 : (∀ x y z : Fin 11, y ⋆add11⋆ (x ⋆sub11⋆ y ⋆add11⋆ z) = x ⋆add11⋆ z) := by decide +kernel
private theorem check11_15 : (∀ x z : Fin 11, x ≠ f11.z → (x ⋆mul11⋆ z) ⋆div11⋆ x = z) := by decide +kernel
private theorem check11_16 : (∀ x y z : Fin 11, x ⋆add11⋆ y ⋆sub11⋆ z = x ⋆add11⋆ (y ⋆sub11⋆ z)) := by decide +kernel
private theorem check11_17 : (∀ x : Fin 11, x ⋆add11⋆ f11.z = x) := by decide +kernel
private theorem check11_18 : (∀ x y : Fin 11, x ⋆add11⋆ y = y ⋆add11⋆ x) := by decide +kernel
theorem law11 : Laws f11 :=
  ⟨check11_1, check11_2, check11_3, check11_4, check11_5, check11_6, check11_7, check11_8, check11_9, check11_10, check11_11, check11_12, check11_13, check11_14, check11_15, check11_16, check11_17, check11_18⟩
#print axioms law11

def f13 := residues 12 (fun x =>
  if x.val = 1 then 1 else
  if x.val = 2 then 7 else
  if x.val = 3 then 9 else
  if x.val = 4 then 10 else
  if x.val = 5 then 8 else
  if x.val = 6 then 11 else
  if x.val = 7 then 2 else
  if x.val = 8 then 5 else
  if x.val = 9 then 3 else
  if x.val = 10 then 4 else
  if x.val = 11 then 6 else
  if x.val = 12 then 12 else 0)

local infixl:65 " ⋆add13⋆ " => f13.add
local infixl:65 " ⋆sub13⋆ " => f13.sub
local infixl:70 " ⋆mul13⋆ " => f13.mul
local infixl:70 " ⋆div13⋆ " => f13.div
private theorem check13_1 : (∀ x y : Fin 13, (x ⋆add13⋆ y) ⋆sub13⋆ y = x) := by decide +kernel
private theorem check13_2 : (∀ x y : Fin 13, (x ⋆sub13⋆ y) ⋆add13⋆ y = x) := by decide +kernel
private theorem check13_3 : (∀ x : Fin 13, x ⋆sub13⋆ x = f13.z) := by decide +kernel
private theorem check13_4 : (∀ x : Fin 13, f13.z ⋆add13⋆ x = x) := by decide +kernel
private theorem check13_5 : (∀ x : Fin 13, x ⋆mul13⋆ f13.z = f13.z) := by decide +kernel
private theorem check13_6 : (∀ x y : Fin 13, x ⋆mul13⋆ y = y ⋆mul13⋆ x) := by decide +kernel
private theorem check13_7 : (∀ x y : Fin 13, y ≠ f13.z → y ⋆mul13⋆ (x ⋆div13⋆ y) = x) := by decide +kernel
private theorem check13_8 : (∀ x y z : Fin 13, (x ⋆add13⋆ y) ⋆sub13⋆ (z ⋆add13⋆ y) = x ⋆sub13⋆ z) := by decide +kernel
private theorem check13_9 : (∀ x y z : Fin 13, (x ⋆sub13⋆ y) ⋆sub13⋆ (z ⋆sub13⋆ y) = x ⋆sub13⋆ z) := by decide +kernel
private theorem check13_10 : (∀ x y z : Fin 13, (x ⋆add13⋆ y) ⋆sub13⋆ (x ⋆add13⋆ z) = y ⋆sub13⋆ z) := by decide +kernel
private theorem check13_11 : (∀ x y z : Fin 13, x ⋆mul13⋆ (y ⋆sub13⋆ z) = x ⋆mul13⋆ y ⋆sub13⋆ x ⋆mul13⋆ z) := by decide +kernel
private theorem check13_12 : (∀ x y z : Fin 13, x ⋆mul13⋆ (y ⋆add13⋆ z) = x ⋆mul13⋆ y ⋆add13⋆ x ⋆mul13⋆ z) := by decide +kernel
private theorem check13_13 : (∀ x y z : Fin 13, x ⋆mul13⋆ (y ⋆mul13⋆ z) = y ⋆mul13⋆ (x ⋆mul13⋆ z)) := by decide +kernel
private theorem check13_14 : (∀ x y z : Fin 13, y ⋆add13⋆ (x ⋆sub13⋆ y ⋆add13⋆ z) = x ⋆add13⋆ z) := by decide +kernel
private theorem check13_15 : (∀ x z : Fin 13, x ≠ f13.z → (x ⋆mul13⋆ z) ⋆div13⋆ x = z) := by decide +kernel
private theorem check13_16 : (∀ x y z : Fin 13, x ⋆add13⋆ y ⋆sub13⋆ z = x ⋆add13⋆ (y ⋆sub13⋆ z)) := by decide +kernel
private theorem check13_17 : (∀ x : Fin 13, x ⋆add13⋆ f13.z = x) := by decide +kernel
private theorem check13_18 : (∀ x y : Fin 13, x ⋆add13⋆ y = y ⋆add13⋆ x) := by decide +kernel
theorem law13 : Laws f13 :=
  ⟨check13_1, check13_2, check13_3, check13_4, check13_5, check13_6, check13_7, check13_8, check13_9, check13_10, check13_11, check13_12, check13_13, check13_14, check13_15, check13_16, check13_17, check13_18⟩
#print axioms law13

def f17 := residues 16 (fun x =>
  if x.val = 1 then 1 else
  if x.val = 2 then 9 else
  if x.val = 3 then 6 else
  if x.val = 4 then 13 else
  if x.val = 5 then 7 else
  if x.val = 6 then 3 else
  if x.val = 7 then 5 else
  if x.val = 8 then 15 else
  if x.val = 9 then 2 else
  if x.val = 10 then 12 else
  if x.val = 11 then 14 else
  if x.val = 12 then 10 else
  if x.val = 13 then 4 else
  if x.val = 14 then 11 else
  if x.val = 15 then 8 else
  if x.val = 16 then 16 else 0)

local infixl:65 " ⋆add17⋆ " => f17.add
local infixl:65 " ⋆sub17⋆ " => f17.sub
local infixl:70 " ⋆mul17⋆ " => f17.mul
local infixl:70 " ⋆div17⋆ " => f17.div
private theorem check17_1 : (∀ x y : Fin 17, (x ⋆add17⋆ y) ⋆sub17⋆ y = x) := by decide +kernel
private theorem check17_2 : (∀ x y : Fin 17, (x ⋆sub17⋆ y) ⋆add17⋆ y = x) := by decide +kernel
private theorem check17_3 : (∀ x : Fin 17, x ⋆sub17⋆ x = f17.z) := by decide +kernel
private theorem check17_4 : (∀ x : Fin 17, f17.z ⋆add17⋆ x = x) := by decide +kernel
private theorem check17_5 : (∀ x : Fin 17, x ⋆mul17⋆ f17.z = f17.z) := by decide +kernel
private theorem check17_6 : (∀ x y : Fin 17, x ⋆mul17⋆ y = y ⋆mul17⋆ x) := by decide +kernel
private theorem check17_7 : (∀ x y : Fin 17, y ≠ f17.z → y ⋆mul17⋆ (x ⋆div17⋆ y) = x) := by decide +kernel
private theorem check17_8 : (∀ x y z : Fin 17, (x ⋆add17⋆ y) ⋆sub17⋆ (z ⋆add17⋆ y) = x ⋆sub17⋆ z) := by decide +kernel
private theorem check17_9 : (∀ x y z : Fin 17, (x ⋆sub17⋆ y) ⋆sub17⋆ (z ⋆sub17⋆ y) = x ⋆sub17⋆ z) := by decide +kernel
private theorem check17_10 : (∀ x y z : Fin 17, (x ⋆add17⋆ y) ⋆sub17⋆ (x ⋆add17⋆ z) = y ⋆sub17⋆ z) := by decide +kernel
private theorem check17_11 : (∀ x y z : Fin 17, x ⋆mul17⋆ (y ⋆sub17⋆ z) = x ⋆mul17⋆ y ⋆sub17⋆ x ⋆mul17⋆ z) := by decide +kernel
private theorem check17_12 : (∀ x y z : Fin 17, x ⋆mul17⋆ (y ⋆add17⋆ z) = x ⋆mul17⋆ y ⋆add17⋆ x ⋆mul17⋆ z) := by decide +kernel
private theorem check17_13 : (∀ x y z : Fin 17, x ⋆mul17⋆ (y ⋆mul17⋆ z) = y ⋆mul17⋆ (x ⋆mul17⋆ z)) := by decide +kernel
private theorem check17_14 : (∀ x y z : Fin 17, y ⋆add17⋆ (x ⋆sub17⋆ y ⋆add17⋆ z) = x ⋆add17⋆ z) := by decide +kernel
private theorem check17_15 : (∀ x z : Fin 17, x ≠ f17.z → (x ⋆mul17⋆ z) ⋆div17⋆ x = z) := by decide +kernel
private theorem check17_16 : (∀ x y z : Fin 17, x ⋆add17⋆ y ⋆sub17⋆ z = x ⋆add17⋆ (y ⋆sub17⋆ z)) := by decide +kernel
private theorem check17_17 : (∀ x : Fin 17, x ⋆add17⋆ f17.z = x) := by decide +kernel
private theorem check17_18 : (∀ x y : Fin 17, x ⋆add17⋆ y = y ⋆add17⋆ x) := by decide +kernel
theorem law17 : Laws f17 :=
  ⟨check17_1, check17_2, check17_3, check17_4, check17_5, check17_6, check17_7, check17_8, check17_9, check17_10, check17_11, check17_12, check17_13, check17_14, check17_15, check17_16, check17_17, check17_18⟩
#print axioms law17

theorem bound52 : MAtLeast 52 51 288 :=
  square (r:=3) (d:=51) f7 law7 rfl (by decide) (by decide) rfl
#print axioms bound52

theorem bound123 : MAtLeast 123 122 1200 :=
  square (r:=2) (d:=122) f11 law11 rfl (by decide) (by decide) rfl
#print axioms bound123

theorem bound124 : MAtLeast 124 123 1200 :=
  square (r:=3) (d:=123) f11 law11 rfl (by decide) (by decide) rfl
#print axioms bound124

theorem bound171 : MAtLeast 171 170 2016 :=
  square (r:=2) (d:=170) f13 law13 rfl (by decide) (by decide) rfl
#print axioms bound171

theorem bound172 : MAtLeast 172 171 2016 :=
  square (r:=3) (d:=171) f13 law13 rfl (by decide) (by decide) rfl
#print axioms bound172

theorem bound175 : MAtLeast 175 174 2016 :=
  square (r:=6) (d:=174) f13 law13 rfl (by decide) (by decide) rfl
#print axioms bound175

theorem bound291 : MAtLeast 291 290 4608 :=
  square (r:=2) (d:=290) f17 law17 rfl (by decide) (by decide) rfl
#print axioms bound291

theorem bound292 : MAtLeast 292 291 4608 :=
  square (r:=3) (d:=291) f17 law17 rfl (by decide) (by decide) rfl
#print axioms bound292

theorem bound295 : MAtLeast 295 294 4608 :=
  square (r:=6) (d:=294) f17 law17 rfl (by decide) (by decide) rfl
#print axioms bound295

theorem bound296 : MAtLeast 296 295 4608 :=
  square (r:=7) (d:=295) f17 law17 rfl (by decide) (by decide) rfl
#print axioms bound296

theorem bound297 : MAtLeast 297 296 4608 :=
  square (r:=8) (d:=296) f17 law17 rfl (by decide) (by decide) rfl
#print axioms bound297

end PA
