import Init

namespace Pairs

/- A point names a block and a coordinate. Signed shifts are reduced at expansion. -/
abbrev Point := Nat × Int
abbrev Row := List Point
abbrev Matrix := List Row

def parity {α : Type} (f : α → Bool) (l : List α) : Bool :=
  l.foldr (fun q b => f q ^^ b) false

theorem parity_append {α : Type} (f : α → Bool) (u v : List α) :
    parity f (u ++ v) = (parity f u ^^ parity f v) := by
  induction u with
  | nil => simp [parity]
  | cons q qs ih =>
    change (f q ^^ parity f (qs ++ v)) = ((f q ^^ parity f qs) ^^ parity f v)
    rw [ih, Bool.xor_assoc]

theorem parity_perm {α : Type} (f : α → Bool) {u v : List α} (h : u.Perm v) :
    parity f u = parity f v := by
  induction h with
  | nil => rfl
  | cons q _ ih => exact congrArg (f q ^^ ·) ih
  | swap q t l =>
    change (f t ^^ (f q ^^ parity f l)) = (f q ^^ (f t ^^ parity f l))
    rw [← Bool.xor_assoc, Bool.xor_comm (f t), Bool.xor_assoc]
  | trans _ _ ih ik => exact ih.trans ik

theorem parity_map {α β : Type} (f : β → Bool) (g : α → β) (l : List α) :
    parity f (l.map g) = parity (fun q => f (g q)) l := by
  induction l with
  | nil => rfl
  | cons q _ ih => exact congrArg (f (g q) ^^ ·) ih

theorem parity_flatMap {α β : Type} (f : β → Bool) (g : α → List β) (l : List α) :
    parity f (l.flatMap g) = parity (fun q => parity f (g q)) l := by
  induction l with
  | nil => rfl
  | cons q qs ih => rw [List.flatMap_cons, parity_append, ih]; rfl

/- Toggle an unmatched occurrence. Success pairs every occurrence with an equal one. -/
def unmatched {α : Type} [BEq α] : List α → List α
  | [] => []
  | q :: qs =>
    let tail := unmatched qs
    if tail.contains q then tail.erase q else q :: tail

def paired {α : Type} [BEq α] (l : List α) : Bool := (unmatched l).isEmpty

theorem parity_unmatched {α : Type} [BEq α] [LawfulBEq α] (f : α → Bool) (l : List α) :
    parity f (unmatched l) = parity f l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    change parity f (unmatched (q :: qs)) = (f q ^^ parity f qs)
    rw [← ih, unmatched]
    dsimp only
    split
    · rename_i h
      have he := parity_perm f (List.perm_cons_erase (List.contains_iff_mem.mp h))
      change parity f (unmatched qs) = (f q ^^ parity f ((unmatched qs).erase q)) at he
      exact (congrArg (f q ^^ ·) he |>.trans (by
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor])).symm
    · rfl

theorem paired_zero {α : Type} [BEq α] [LawfulBEq α] (f : α → Bool) {l : List α}
    (h : paired l = true) : parity f l = false := by
  have e : unmatched l = [] := List.isEmpty_iff.mp h
  rw [← parity_unmatched f, e]
  rfl

def dot (u v : Row) : Bool := parity (fun i => parity (fun j => i == j) v) u

theorem dot_cons (q : Point) (u v : Row) :
    dot u (q :: v) = (parity (fun i => i == q) u ^^ dot u v) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change (((i == q) ^^ parity (fun j => i == j) v) ^^ dot u (q :: v)) =
      (((i == q) ^^ parity (fun j => j == q) u) ^^ (parity (fun j => i == j) v ^^ dot u v))
    rw [ih, Bool.xor_assoc, Bool.xor_assoc, ← Bool.xor_assoc (parity _ v),
        Bool.xor_comm (parity _ v), Bool.xor_assoc (parity _ u)]

theorem dot_comm (u v : Row) : dot u v = dot v u := by
  induction u with
  | nil =>
    induction v with
    | nil => rfl
    | cons q qs ih =>
      change false = (false ^^ dot qs [])
      rw [Bool.false_xor]; exact ih
  | cons q qs ih =>
    change (parity (fun j => q == j) v ^^ dot qs v) = dot v (q :: qs)
    rw [dot_cons, ih]
    have h : (fun j => q == j) = (fun j => j == q) := by
      funext j; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
    rw [h]

def lift (p r : Int) (a : Row) : Row := a.map fun q => (q.1, (r + q.2) % p)

def offsets (p : Int) (a b : Row) : List Int :=
  a.flatMap fun i => b.flatMap fun j =>
    if i.1 == j.1 then [(j.2 - i.2) % p] else []

theorem offset_eq (p r u : Int) (i j : Point) :
    (((i.1, (r + i.2) % p) : Point) == (j.1, (u + j.2) % p)) =
    parity (fun t => t == ((r - u) % p)) (if i.1 == j.1 then [(j.2 - i.2) % p] else []) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, Prod.mk.injEq]
  by_cases h : i.1 = j.1
  · simp only [h, true_and, beq_self_eq_true, ite_true, parity, List.foldr_cons, List.foldr_nil,
      Bool.xor_false, beq_iff_eq]
    rw [@eq_comm Int ((j.2 - i.2) % p) _, Int.emod_eq_emod_iff_emod_sub_eq_zero,
        Int.emod_eq_emod_iff_emod_sub_eq_zero]
    rw [show r + i.2 - (u + j.2) = r - u - (j.2 - i.2) by omega]
  · simp [h, parity]

theorem dot_lift (p r u : Int) (a b : Row) :
    dot (lift p r a) (lift p u b) =
    parity (fun t => t == ((r - u) % p)) (offsets p a b) := by
  unfold dot lift offsets
  simp only [parity_map, parity_flatMap, offset_eq]

def partition (p : Int) (a b : Matrix) : Bool :=
  a.all fun x => b.all fun y => paired (offsets p x y)

def CSS (p : Int) (a b : Matrix) : Prop :=
  ∀ x ∈ a, ∀ y ∈ b, ∀ r u : Int, dot (lift p r x) (lift p u y) = false

theorem partition_css {p : Int} {a b : Matrix} (h : partition p a b = true) : CSS p a b := by
  intro x hx y hy r u
  rw [dot_lift]
  exact paired_zero _ (List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy)

/- Each table entry records (π j, h j). The row index on the reflected side is -u. -/
def reflect (table : Row) (q : Point) : Point :=
  let t := table[q.1]?.getD (0, 0)
  (t.1, t.2 - q.2)

def D (p : Int) (table : Row) (q : Point) : Point :=
  let t := reflect table q
  (t.1, t.2 % p)

def reflected (table : Row) (a : Matrix) : Matrix := a.map fun y => y.map (reflect table)

theorem reflection_lift (p u : Int) (table y : Row) :
    (lift p u y).map (D p table) = lift p (-u) (y.map (reflect table)) := by
  simp only [lift, List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply, D, reflect, Int.sub_emod_emod, Prod.mk.injEq, true_and]
  congr 1
  omega

theorem rectangular_pair_partition {p : Int} {table : Row} {a : Matrix}
    (h : partition p a (reflected table a) = true) :
    ∀ x ∈ a, ∀ y ∈ a, ∀ r u : Int, dot (lift p r x) ((lift p u y).map (D p table)) = false := by
  intro x hx y hy r u
  rw [reflection_lift]
  exact partition_css h x hx _ (List.mem_map.mpr ⟨y, hy, rfl⟩) r (-u)

/- D alone can fail even for a fixed-point-free column permutation. -/
theorem reflection_alone_fails :
    let table : Row := [(1, 0), (0, 0)]
    let x : Row := [(0, 0)]
    let y : Row := [(1, 0)]
    dot (lift 5 0 x) ((lift 5 0 y).map (D 5 table)) = true := by decide

def cycle (p : Int) (a : Matrix) (z : Row) : Prop :=
  ∀ x ∈ a, ∀ r : Int, dot (lift p r x) z = false

/- Concatenation is binary addition. The last rule identifies lists with
   matching coordinate parities, including reorderings and cancellations. -/
inductive Span (p : Int) (a : Matrix) : Row → Prop
  | empty : Span p a []
  | generator (x : Row) (hx : x ∈ a) (r : Int) : Span p a (lift p r x)
  | sum {u v : Row} (hu : Span p a u) (hv : Span p a v) : Span p a (u ++ v)
  | equivalent {u v : Row} (hu : Span p a u)
      (e : ∀ q, parity (fun i => i == q) u = parity (fun i => i == q) v) : Span p a v

theorem annihilate_span {p : Int} {a : Matrix} {z v : Row} (hc : cycle p a z)
    (hv : Span p a v) : dot v z = false := by
  induction hv with
  | empty => rfl
  | generator x hx r => exact hc x hx r
  | sum _ _ ih ik =>
    unfold dot at *
    rw [parity_append, ih, ik]; rfl
  | @equivalent u v _ e ih =>
    have h : ∀ w, dot u w = dot v w := by
      intro w
      induction w with
      | nil => rw [dot_comm, dot_comm v]; rfl
      | cons q qs hq => rw [dot_cons, dot_cons q v, e, hq]
    rw [← h, ih]

theorem odd_excludes_span {p : Int} {a : Matrix} {z v : Row} (hc : cycle p a z)
    (h : dot v z = true) : ¬ Span p a v := by
  intro hv
  rw [annihilate_span hc hv] at h
  contradiction

def valid (p : Int) (columns : Nat) (z : Row) : Bool :=
  z.all fun q => decide (q.1 < columns ∧ 0 ≤ q.2 ∧ q.2 < p)

theorem lift_zero {p : Int} {columns : Nat} {z : Row} (h : valid p columns z = true) :
    lift p 0 z = z := by
  unfold lift
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id z)
  intro q hq
  have hp := of_decide_eq_true (List.all_eq_true.mp h q hq)
  simp [Int.emod_eq_of_lt hp.2.1 hp.2.2]

def checkCycle (p : Int) (columns : Nat) (a : Matrix) (z : Row) : Bool :=
  valid p columns z && a.all fun x => paired (offsets p x z)

theorem checked_cycle {p : Int} {columns : Nat} {a : Matrix} {z : Row}
    (h : checkCycle p columns a z = true) : cycle p a z := by
  obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.mp h
  intro x hx r
  rw [← lift_zero hv, dot_lift]
  exact paired_zero _ (List.all_eq_true.mp hs x hx)

def logical (p : Int) (columns d : Nat) (a b : Matrix) (v : Row) : Prop :=
  valid p columns v = true ∧ v.Nodup ∧ v.length = d ∧ cycle p b v ∧ ¬ Span p a v

def checkLogical (p : Int) (columns d : Nat) (a b : Matrix) (v dual : Row) : Bool :=
  decide v.Nodup && (v.length == d) && checkCycle p columns b v &&
    checkCycle p columns a dual && dot v dual

theorem checked_logical {p : Int} {columns d : Nat} {a b : Matrix} {v dual : Row}
    (h : checkLogical p columns d a b v dual = true) : logical p columns d a b v := by
  simp only [checkLogical, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨hn, hl⟩, hc⟩, hd⟩, ho⟩ := h
  exact ⟨(Bool.and_eq_true_iff.mp hc).1, of_decide_eq_true hn, beq_iff_eq.mp hl,
    checked_cycle hc, odd_excludes_span (checked_cycle hd) ho⟩

def action (table : Row) (j : Nat) := table[j]?.getD (0, 0)

def exchanges (table : Row) : Bool :=
  (List.range table.length).all fun j =>
    let t := action table j
    decide (t.1 < table.length) && (action table t.1 == (j, t.2))

theorem d_involutive {table : Row} (h : exchanges table = true) {p : Int} (q : Point)
    (hj : q.1 < table.length) (hr : 0 ≤ q.2) (hp : q.2 < p) :
    D p table (D p table q) = q := by
  have ht := List.all_eq_true.mp h q.1 (List.mem_range.mpr hj)
  have he := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ht).2
  change ((action table (action table q.1).1).1, ((action table (action table q.1).1).2 -
    ((action table q.1).2 - q.2) % p) % p) = q
  rw [he, Int.sub_emod_emod]
  have hs : ∀ a : Int, a - (a - q.2) = q.2 := by intro a; omega
  simp only [hs, Int.emod_eq_of_lt hr hp]

structure Code where
  period : Int
  table : Row
  xRows : Matrix

def Code.zRows (c : Code) : Matrix := reflected c.table c.xRows

def Code.certified (c : Code) (d : Nat) (x z : Row) : Prop :=
  0 < c.period ∧ exchanges c.table = true ∧ CSS c.period c.xRows c.zRows ∧
  logical c.period c.table.length d c.xRows c.zRows x ∧
  logical c.period c.table.length d c.zRows c.xRows z

def Code.verify (c : Code) (d : Nat) (x z dx dz : Row) : Bool :=
  decide (0 < c.period) && exchanges c.table && partition c.period c.xRows c.zRows &&
  checkLogical c.period c.table.length d c.xRows c.zRows x dx &&
  checkLogical c.period c.table.length d c.zRows c.xRows z dz

theorem Code.sound {c : Code} {d : Nat} {x z dx dz : Row}
    (h : c.verify d x z dx dz = true) : c.certified d x z := by
  simp only [verify, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨hp, he⟩, hc⟩, hx⟩, hz⟩ := h
  exact ⟨of_decide_eq_true hp, he, partition_css hc, checked_logical hx, checked_logical hz⟩

/- Every shift in the two templates is a linear form in at most six integers.
   Matching coefficient vectors pairs terms before any numerical substitution. -/
abbrev Form := Int × Int × Int × Int × Int × Int
abbrev Symbolic := List (Nat × Form)

def eval (t f : Form) : Int :=
  t.1 * f.1 + t.2.1 * f.2.1 + t.2.2.1 * f.2.2.1 +
  t.2.2.2.1 * f.2.2.2.1 + t.2.2.2.2.1 * f.2.2.2.2.1 + t.2.2.2.2.2 * f.2.2.2.2.2

def minus (f g : Form) : Form :=
  (f.1 - g.1, f.2.1 - g.2.1, f.2.2.1 - g.2.2.1, f.2.2.2.1 - g.2.2.2.1,
    f.2.2.2.2.1 - g.2.2.2.2.1, f.2.2.2.2.2 - g.2.2.2.2.2)

theorem eval_minus (t f g : Form) : eval t (minus f g) = eval t f - eval t g := by
  simp only [eval, minus, Int.mul_sub]
  omega

def specialize (t : Form) (a : Symbolic) : Row := a.map fun q => (q.1, eval t q.2)

def symbolicReflect (table : Symbolic) (a : Symbolic) : Symbolic :=
  a.map fun q =>
    let e := table[q.1]?.getD (0, 0, 0, 0, 0, 0, 0)
    (e.1, minus e.2 q.2)

theorem specialize_reflect (t : Form) (table a : Symbolic) :
    (specialize t a).map (reflect (specialize t table)) =
      specialize t (symbolicReflect table a) := by
  unfold specialize symbolicReflect
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply, reflect, List.getElem?_map, eval_minus]
  cases table[q.1]? <;> simp [eval]

def symbolicOffsets (a b : Symbolic) : List Form :=
  a.flatMap fun i => b.flatMap fun j =>
    if i.1 == j.1 then [minus j.2 i.2] else []

theorem specialize_offsets (p : Int) (t : Form) (a b : Symbolic) :
    offsets p (specialize t a) (specialize t b) =
      (symbolicOffsets a b).map (fun f => eval t f % p) := by
  simp only [offsets, specialize, symbolicOffsets, List.flatMap_map, List.map_flatMap,
    apply_ite (List.map _), List.map_cons, List.map_nil, eval_minus]

def symbolicPartition (a b : List Symbolic) : Bool :=
  a.all fun x => b.all fun y => paired (symbolicOffsets x y)

theorem symbolic_css (p : Int) (t : Form) {a b : List Symbolic}
    (h : symbolicPartition a b = true) :
    CSS p (a.map (specialize t)) (b.map (specialize t)) := by
  intro x hx y hy r u
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  rw [dot_lift, specialize_offsets, parity_map]
  exact paired_zero _ (List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj)

structure Template where
  table : Symbolic
  rows : List Symbolic

def Template.instantiate (s : Template) (p : Int) (t : Form) : Code :=
  ⟨p, specialize t s.table, s.rows.map (specialize t)⟩

theorem Template.css (s : Template)
    (h : symbolicPartition s.rows (s.rows.map (symbolicReflect s.table)) = true)
    (p : Int) (t : Form) :
    CSS p (s.instantiate p t).xRows (s.instantiate p t).zRows := by
  have hc := symbolic_css p t h
  simp only [Code.zRows, reflected, instantiate, List.map_map, Function.comp_def,
    specialize_reflect] at hc ⊢
  exact hc

/- Normalizing a sparse vector removes all pairs without changing any parity. -/
theorem unmatched_properties (v : Row) :
    (unmatched v).Nodup ∧ (unmatched v).length ≤ v.length ∧ unmatched v ⊆ v := by
  induction v with
  | nil => simp [unmatched]
  | cons q qs ih =>
    obtain ⟨hn, hl, hs⟩ := ih
    rw [unmatched]
    dsimp only
    split
    · exact ⟨List.Nodup.erase _ hn,
        Nat.le_succ_of_le (Nat.le_trans List.length_erase_le hl),
        fun _ h => List.mem_cons_of_mem _ (hs (List.erase_subset h))⟩
    · rename_i h
      exact ⟨List.nodup_cons.mpr ⟨fun hm => h (List.contains_iff_mem.mpr hm), hn⟩,
        Nat.succ_le_succ hl, List.cons_subset_cons _ hs⟩

theorem point_parity (q : Point) (v : Row) (h : v.Nodup) :
    parity (fun i => i == q) v = true ↔ q ∈ v := by
  induction v with
  | nil => simp [parity]
  | cons a v ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp h
    change ((a == q) ^^ parity (fun i => i == q) v) = true ↔ _
    by_cases e : a = q
    · subst a
      have hz : parity (fun i => i == q) v = false := by
        exact Bool.eq_false_iff.mpr (fun hh => ha ((ih hn).mp hh))
      simp [hz]
    · have he : (a == q) = false := Bool.eq_false_iff.mpr (fun h => e (beq_iff_eq.mp h))
      rw [he, Bool.false_xor, ih hn, List.mem_cons, or_iff_right (Ne.symm e)]

theorem parity_ext {u v : Row} (f : Point → Bool)
    (e : ∀ q, parity (fun i => i == q) u = parity (fun i => i == q) v) :
    parity f u = parity f v := by
  have h : unmatched (u ++ v) = [] := by
    have empty : ∀ q, q ∉ unmatched (u ++ v) := by
      intro q hq
      have he := (point_parity q _ (unmatched_properties (u ++ v)).1).mpr hq
      rw [parity_unmatched, parity_append, e q, Bool.xor_self] at he
      contradiction
    exact List.eq_nil_iff_forall_not_mem.mpr empty
  have hh := parity_unmatched f (u ++ v)
  rw [h, parity_append] at hh
  change false = (parity f u ^^ parity f v) at hh
  cases h₁ : parity f u <;> cases h₂ : parity f v <;> simp_all

def projects (blocks : List Nat) (q : Point) : Bool := blocks.contains q.1

theorem projection_annihilates {blocks : List Nat} {p : Int} {a : Matrix} {v : Row}
    (hp : ∀ x ∈ a, parity (projects blocks) x = false)
    (h : Span p a v) : parity (projects blocks) v = false := by
  induction h with
  | empty => rfl
  | generator x hx r =>
    rw [lift, parity_map]
    exact hp x hx
  | sum _ _ ih ik => rw [parity_append, ih, ik]; rfl
  | equivalent _ e ih => rw [← parity_ext _ e, ih]

def sProject (blocks : List Nat) (q : Nat × Form) : Bool := blocks.contains q.1

theorem specialization_projection (blocks : List Nat) (t : Form) (v : Symbolic) :
    parity (projects blocks) (specialize t v) = parity (sProject blocks) v := by
  rw [specialize, parity_map]; rfl

def support (p : Int) (t : Form) (v : Symbolic) : Row :=
  unmatched (lift p 0 (specialize t v))

theorem logical_cap (a b : List Symbolic) (v : Symbolic) (blocks : List Nat) (columns : Nat)
    (hv : v.all (fun q => q.1 < columns) = true)
    (hpair : symbolicPartition a [v] = true)
    (hz : b.all (fun x => !(parity (sProject blocks) x)) = true)
    (hodd : parity (sProject blocks) v = true)
    (p : Int) (hp : 0 < p) (t : Form) :
    let z := support p t v
    z.length ≤ v.length ∧
      logical p columns z.length (b.map (specialize t)) (a.map (specialize t)) z := by
  intro z
  obtain ⟨hn, hl, hs⟩ := unmatched_properties (lift p 0 (specialize t v))
  rw [lift, specialize, List.length_map, List.length_map] at hl
  refine ⟨hl, ?_, hn, rfl, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro q hq
    have h := hs hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    apply decide_eq_true
    exact ⟨of_decide_eq_true (List.all_eq_true.mp hv j hj),
      Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩
  · intro x hx r
    have hc := symbolic_css p t hpair x hx (specialize t v) (by simp) r 0
    unfold z support
    rw [dot_comm, dot, parity_unmatched]
    exact (dot_comm _ _).trans hc
  · intro hspan
    have hproj : ∀ x ∈ b.map (specialize t), parity (projects blocks) x = false := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      rw [specialization_projection]
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp hz j hj
    have he := projection_annihilates hproj hspan
    rw [(show z = unmatched (lift p 0 (specialize t v)) from rfl),
        parity_unmatched, lift, parity_map] at he
    change parity (projects blocks) (specialize t v) = false at he
    rw [specialization_projection, hodd] at he
    contradiction

def Template.dual (s : Template) : List Symbolic := s.rows.map (symbolicReflect s.table)

theorem Template.zRows (s : Template) (p : Int) (t : Form) :
    (s.instantiate p t).zRows = s.dual.map (specialize t) := by
  simp only [dual, Code.zRows, reflected, instantiate, List.map_map, Function.comp_def,
    specialize_reflect]

def six : Template := ⟨
  [(9, (0, 0, 0, 0, 0, 0)), (10, (0, 0, 0, 0, 0, 0)), (11, (0, 0, 0, 0, 0, 0)), (12, (0, 0, 0, 0, 0, 0)), (13, (0, 0, 0, 0, 0, 0)), (14, (0, 0, 0, 0, 0, 0)), (15, (0, 0, 0, 0, 0, 0)), (16, (0, 0, 0, 0, 0, 0)), (17, (0, 0, 0, 0, 0, 0)), (0, (0, 0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 0, 0)), (2, (0, 0, 0, 0, 0, 0)), (3, (0, 0, 0, 0, 0, 0)), (4, (0, 0, 0, 0, 0, 0)), (5, (0, 0, 0, 0, 0, 0)), (6, (0, 0, 0, 0, 0, 0)), (7, (0, 0, 0, 0, 0, 0)), (8, (0, 0, 0, 0, 0, 0))],
  [[(0, (0, 0, 0, 0, 0, 0)), (6, (0, 0, 0, 0, 0, 0)), (7, (0, 0, 0, 0, 0, 0)), (8, (0, 0, 0, 0, 0, 0)), (10, (0, 0, 0, 0, 0, 0)), (17, (0, 0, -2, 0, 0, 0))],
   [(4, (0, 0, 0, 0, 0, 0)), (8, (0, 0, 0, 0, 0, 0)), (9, (0, 0, -2, 0, 0, 0)), (13, (-1, 0, -1, 0, 0, 0)), (16, (0, 0, -1, 0, 0, 0)), (17, (0, 0, -1, 0, 0, 0))],
   [(2, (0, 0, 0, 0, 0, 0)), (5, (0, 0, 0, 0, 0, 0)), (6, (0, 0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, 0, 0)), (11, (0, 1, -2, 0, 0, 0)), (14, (-1, 1, -3, 0, 0, 0))],
   [(2, (0, 0, 0, 0, 0, 0)), (4, (1, 0, 0, 0, 0, 0)), (5, (1, 0, 1, 0, 0, 0)), (7, (0, 0, 0, 0, 0, 0)), (9, (1, 0, 0, 1, 0, 0)), (16, (1, 0, 0, 1, 0, 0))],
   [(3, (0, 0, 0, 0, 0, 0)), (6, (0, 0, 0, 0, 0, 0)), (8, (0, 0, 2, 0, 0, 0)), (13, (0, 0, 1, 0, 0, 0)), (14, (0, 0, 0, 0, 0, 0)), (15, (0, 0, 0, 0, 0, 0))],
   [(0, (0, 0, 0, 0, 0, 0)), (1, (1, 0, 0, 0, 0, 0)), (2, (1, -1, 2, 0, 0, 0)), (4, (1, 0, -1, 0, 0, 0)), (11, (1, 0, 0, 1, 0, 0)), (15, (1, 0, 0, 0, 0, 0))],
   [(3, (0, 0, 0, 0, 0, 0)), (10, (0, 0, 2, 0, 0, 0)), (11, (0, 1, 0, 0, 0, 0)), (12, (0, 1, 0, 0, 0, 0)), (15, (0, 1, 0, 0, 0, 0)), (16, (0, 1, 0, 0, 0, 0))],
   [(1, (0, 0, 0, 0, 0, 0)), (3, (0, 0, 1, 0, 0, 0)), (7, (0, 0, 1, 0, 0, 0)), (12, (0, 0, 2, 0, 0, 0)), (14, (0, 0, 0, 1, 0, 0)), (17, (0, 0, 0, 0, 0, 0))]]⟩

def eight : Template := ⟨
  [(7, (0, 0, 0, 0, 0, 0)), (2, (1, -1, 0, 0, 1, 0)), (1, (1, -1, 0, 0, 1, 0)), (4, (0, 0, 1, -1, 0, 1)), (3, (0, 0, 1, -1, 0, 1)), (6, (1, -1, 1, -1, 1, 1)), (5, (1, -1, 1, -1, 1, 1)), (0, (0, 0, 0, 0, 0, 0))],
  [[(0, (0, 0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 0, 0)), (2, (0, 0, 0, 0, 0, 0)), (3, (0, 0, 0, 0, 0, 0)), (4, (0, 0, 0, 0, 0, 0)), (5, (0, 0, 0, 0, 0, 0)), (6, (0, 0, 0, 0, 0, 0)), (7, (0, 0, 0, 0, 0, 0))],
   [(0, (0, 0, 0, 0, 0, 0)), (1, (0, -1, 0, 0, 1, 0)), (2, (1, -1, 0, 0, 1, 0)), (3, (0, -1, 1, -1, 0, 1)), (4, (0, 0, 0, -1, 0, 1)), (5, (0, -1, 1, -1, 1, 1)), (6, (1, -1, 0, -1, 1, 1)), (7, (0, -1, 0, 0, 0, 0))],
   [(0, (0, 0, 0, 0, 0, 0)), (1, (1, -1, 0, -1, 1, 0)), (2, (1, -1, 0, 0, 0, 0)), (3, (0, 0, 1, -1, 0, 0)), (4, (0, 0, 1, -1, 0, 1)), (5, (1, -1, 1, -1, 1, 0)), (6, (1, -1, 1, -1, 0, 1)), (7, (0, 0, 0, -1, 0, 0))]]⟩

def sixBound : Symbolic :=
  [(0, (-2, 0, 0, -1, 0, 0)), (0, (-2, 0, 2, 0, 0, 0)), (0, (-2, 0, 2, -1, 0, 0)), (0, (-2, 0, 1, -1, 0, 0)), (1, (-1, 0, 0, -1, 0, 0)), (1, (-2, 0, 1, -1, 0, 0)), (1, (-1, 0, 1, -1, 0, 0)), (4, (-2, 0, 0, -1, 0, 0)), (4, (-1, 0, 1, -1, 0, 0)), (7, (-2, 0, 0, -1, 0, 0)), (7, (-2, 0, 2, -1, 0, 0)), (7, (-1, 0, 2, -1, 0, 0)), (9, (-1, 0, 0, 0, 0, 0)), (9, (-2, 0, 0, 0, 0, 0)), (9, (-1, 0, 1, 0, 0, 0)), (9, (0, 0, 2, 0, 0, 0)), (17, (-2, 0, -1, -1, 0, 0)), (17, (-1, 0, 0, -1, 0, 0)), (13, (-1, 0, 3, 0, 0, 0)), (13, (-2, 0, 1, 0, 0, 0)), (8, (-2, 0, 2, 0, 0, 0)), (15, (-1, 0, 2, 0, 0, 0)), (16, (-1, 0, 2, 0, 0, 0))]

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem six_css (p : Int) (t : Form) :
    CSS p (six.instantiate p t).xRows (six.instantiate p t).zRows :=
  Template.css six (by decide +kernel) p t

theorem eight_css (p : Int) (t : Form) :
    CSS p (eight.instantiate p t).xRows (eight.instantiate p t).zRows :=
  Template.css eight (by decide +kernel) p t

/- At any positive period, either support can shrink through coincident
   terms. Odd block parity keeps both classes nonzero after cancellation. -/
theorem six_wall (p : Int) (hp : 0 < p) (t : Form) :
    let c := six.instantiate p t
    let z := support p t sixBound
    let x := support p t (symbolicReflect six.table sixBound)
    x.length ≤ 23 ∧ logical p 18 x.length c.xRows c.zRows x ∧
    z.length ≤ 23 ∧ logical p 18 z.length c.zRows c.xRows z := by
  intro c z x
  have hz := logical_cap six.rows six.dual sixBound [1,2,9] 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp t
  have hx := logical_cap six.dual six.rows (symbolicReflect six.table sixBound) [10,11,0] 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp t
  unfold c
  rw [Template.zRows]
  exact ⟨hx.1, hx.2, hz⟩

#print axioms rectangular_pair_partition
#print axioms six_css
#print axioms eight_css
#print axioms six_wall
#print axioms d_involutive

end Pairs

-- Concrete witnesses from data/witnesses.json
namespace Pairs
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def w6p155 : Code := six.instantiate 155 (25, 147, 1, 80, 0, 0)
def w6p155_X : Row := [(0, 24), (0, 25), (0, 50), (0, 153), (4, 22), (4, 49), (6, 23), (7, 23), (8, 105), (8, 131), (9, 48), (9, 128), (9, 129), (9, 130), (10, 104), (10, 105), (10, 129), (13, 104), (13, 130), (16, 103), (16, 128), (16, 130), (17, 48)]
def w6p155_Z : Row := [(0, 25), (0, 26), (0, 27), (0, 107), (1, 26), (1, 50), (1, 51), (4, 25), (4, 51), (7, 25), (7, 27), (7, 52), (8, 107), (9, 2), (9, 105), (9, 130), (9, 131), (13, 106), (13, 133), (15, 132), (16, 132), (17, 24), (17, 50)]
def w6p155_dualX : Row := [(0, 3), (0, 40), (0, 122), (0, 132), (1, 2), (1, 39), (1, 121), (1, 131), (2, 2), (2, 3), (2, 49), (2, 75), (2, 131), (4, 27), (4, 130), (4, 147), (5, 2), (5, 3), (5, 49), (5, 75), (5, 131), (7, 3), (7, 40), (7, 122), (7, 132), (9, 25), (9, 128), (9, 145)]
def w6p155_dualZ : Row := [(0, 10), (0, 27), (0, 130), (9, 23), (9, 33), (9, 115), (9, 152), (10, 24), (10, 34), (10, 116), (10, 153), (11, 24), (11, 80), (11, 106), (11, 152), (11, 153), (13, 8), (13, 25), (13, 128), (14, 24), (14, 80), (14, 106), (14, 152), (14, 153), (16, 23), (16, 33), (16, 115), (16, 152)]
theorem w6p155_certificate : w6p155.certified 23 w6p155_X w6p155_Z := by
  apply Code.sound (dx := w6p155_dualX) (dz := w6p155_dualZ)
  decide +kernel
#print axioms w6p155_certificate

def w6p55 : Code := six.instantiate 55 (44, 1, 8, 30, 0, 0)
def w6p55_X : Row := [(0, 19), (0, 23), (0, 33), (4, 4), (4, 47), (5, 50), (6, 11), (8, 25), (9, 0), (9, 9), (9, 42), (10, 20), (10, 50), (11, 38), (12, 12), (13, 3), (14, 0), (14, 50), (15, 0), (15, 50), (16, 42), (17, 50)]
def w6p55_Z : Row := [(0, 0), (0, 13), (0, 46), (1, 5), (1, 35), (2, 17), (3, 43), (4, 52), (5, 0), (5, 5), (6, 0), (6, 5), (7, 13), (8, 5), (9, 22), (9, 32), (9, 36), (13, 8), (13, 51), (14, 5), (15, 44), (17, 30)]
def w6p55_dualX : Row := [(0, 0), (0, 8), (0, 38), (0, 47), (1, 0), (1, 36), (1, 44), (4, 44), (4, 47), (7, 8), (7, 47), (7, 52), (8, 38), (9, 11), (9, 16), (9, 19), (9, 22), (13, 30), (13, 35), (15, 27), (16, 27), (17, 36), (17, 39)]
def w6p55_dualZ : Row := [(0, 33), (0, 36), (0, 39), (0, 44), (4, 20), (4, 25), (6, 28), (7, 28), (8, 16), (8, 19), (9, 0), (9, 8), (9, 17), (9, 47), (10, 0), (10, 11), (10, 19), (13, 8), (13, 11), (16, 3), (16, 8), (16, 47), (17, 17)]
theorem w6p55_certificate : w6p55.certified 22 w6p55_X w6p55_Z := by
  apply Code.sound (dx := w6p55_dualX) (dz := w6p55_dualZ)
  decide +kernel
#print axioms w6p55_certificate

def w6p84 : Code := six.instantiate 84 (47, 1, 69, 56, 0, 0)
def w6p84_X : Row := [(0, 10), (0, 30), (0, 47), (0, 62), (4, 8), (4, 25), (6, 77), (7, 77), (8, 19), (8, 51), (9, 12), (9, 40), (9, 66), (9, 81), (10, 19), (10, 34), (10, 81), (13, 34), (13, 66), (16, 12), (16, 49), (16, 66), (17, 40)]
def w6p84_Z : Row := [(0, 3), (0, 18), (0, 44), (0, 72), (1, 3), (1, 50), (1, 65), (4, 18), (4, 50), (7, 18), (7, 35), (7, 72), (8, 44), (9, 22), (9, 37), (9, 54), (9, 74), (13, 59), (13, 76), (15, 7), (16, 7), (17, 33), (17, 65)]
def w6p84_dualX : Row := [(0, 45), (0, 50), (0, 76), (0, 77), (1, 7), (1, 8), (1, 60), (1, 65), (2, 8), (2, 34), (2, 60), (2, 66), (2, 77), (4, 39), (4, 55), (4, 75), (5, 8), (5, 34), (5, 60), (5, 66), (5, 77), (7, 45), (7, 50), (7, 76), (7, 77), (9, 1), (9, 21), (9, 69)]
def w6p84_dualZ : Row := [(0, 15), (0, 63), (0, 83), (9, 7), (9, 8), (9, 34), (9, 39), (10, 19), (10, 24), (10, 76), (10, 77), (11, 7), (11, 18), (11, 24), (11, 50), (11, 76), (13, 9), (13, 29), (13, 45), (14, 7), (14, 18), (14, 24), (14, 50), (14, 76), (16, 7), (16, 8), (16, 34), (16, 39)]
theorem w6p84_certificate : w6p84.certified 23 w6p84_X w6p84_Z := by
  apply Code.sound (dx := w6p84_dualX) (dz := w6p84_dualZ)
  decide +kernel
#print axioms w6p84_certificate

def w6p85 : Code := six.instantiate 85 (74, 1, 61, 39, 0, 0)
def w6p85_X : Row := [(0, 13), (0, 48), (0, 63), (0, 74), (4, 2), (4, 61), (6, 37), (7, 37), (8, 28), (8, 78), (9, 17), (9, 26), (9, 41), (9, 65), (10, 28), (10, 41), (10, 52), (13, 17), (13, 52), (16, 17), (16, 65), (16, 76), (17, 26)]
def w6p85_Z : Row := [(0, 20), (0, 44), (0, 59), (0, 68), (1, 33), (1, 44), (1, 57), (4, 33), (4, 68), (7, 9), (7, 20), (7, 68), (8, 59), (9, 11), (9, 22), (9, 37), (9, 72), (13, 24), (13, 83), (15, 48), (16, 48), (17, 7), (17, 57)]
def w6p85_dualX : Row := [(0, 27), (0, 28), (0, 36), (0, 63), (1, 2), (1, 51), (1, 52), (1, 60), (2, 2), (2, 11), (2, 28), (2, 52), (2, 61), (4, 16), (4, 26), (4, 41), (5, 2), (5, 11), (5, 28), (5, 52), (5, 61), (7, 27), (7, 28), (7, 36), (7, 63), (9, 4), (9, 64), (9, 74)]
def w6p85_dualZ : Row := [(0, 11), (0, 21), (0, 81), (9, 22), (9, 49), (9, 57), (9, 58), (10, 25), (10, 33), (10, 34), (10, 83), (11, 24), (11, 33), (11, 57), (11, 74), (11, 83), (13, 44), (13, 59), (13, 69), (14, 24), (14, 33), (14, 57), (14, 74), (14, 83), (16, 22), (16, 49), (16, 57), (16, 58)]
theorem w6p85_certificate : w6p85.certified 23 w6p85_X w6p85_Z := by
  apply Code.sound (dx := w6p85_dualX) (dz := w6p85_dualZ)
  decide +kernel
#print axioms w6p85_certificate

def w6p86 : Code := six.instantiate 86 (38, 1, 74, 64, 0, 0)
def w6p86_X : Row := [(0, 24), (0, 38), (0, 50), (0, 76), (4, 2), (4, 74), (6, 62), (7, 62), (8, 16), (8, 42), (9, 14), (9, 54), (9, 66), (9, 78), (10, 16), (10, 28), (10, 66), (13, 28), (13, 54), (16, 40), (16, 54), (16, 78), (17, 14)]
def w6p86_Z : Row := [(0, 8), (0, 20), (0, 32), (0, 72), (1, 20), (1, 58), (1, 70), (4, 32), (4, 58), (7, 8), (7, 32), (7, 46), (8, 72), (9, 10), (9, 36), (9, 48), (9, 62), (13, 12), (13, 84), (15, 24), (16, 24), (17, 44), (17, 70)]
def w6p86_dualX : Row := [(0, 15), (0, 16), (0, 61), (0, 76), (1, 2), (1, 27), (1, 28), (1, 73), (2, 2), (2, 16), (2, 28), (2, 48), (2, 74), (4, 14), (4, 53), (4, 66), (5, 2), (5, 16), (5, 28), (5, 48), (5, 74), (7, 15), (7, 16), (7, 61), (7, 76), (9, 4), (9, 38), (9, 77)]
def w6p86_dualZ : Row := [(0, 9), (0, 48), (0, 82), (9, 10), (9, 25), (9, 70), (9, 71), (10, 13), (10, 58), (10, 59), (10, 84), (11, 12), (11, 38), (11, 58), (11, 70), (11, 84), (13, 20), (13, 33), (13, 72), (14, 12), (14, 38), (14, 58), (14, 70), (14, 84), (16, 10), (16, 25), (16, 70), (16, 71)]
theorem w6p86_certificate : w6p86.certified 23 w6p86_X w6p86_Z := by
  apply Code.sound (dx := w6p86_dualX) (dz := w6p86_dualZ)
  decide +kernel
#print axioms w6p86_certificate

def w6p87 : Code := six.instantiate 87 (17, 1, 24, 58, 0, 0)
def w6p87_X : Row := [(0, 17), (0, 34), (0, 39), (0, 80), (4, 10), (4, 32), (6, 56), (7, 56), (8, 29), (8, 75), (9, 5), (9, 44), (9, 68), (9, 73), (10, 51), (10, 68), (10, 75), (13, 5), (13, 51), (16, 5), (16, 27), (16, 44), (17, 73)]
def w6p87_Z : Row := [(0, 14), (0, 19), (0, 43), (0, 82), (1, 12), (1, 19), (1, 36), (4, 36), (4, 82), (7, 43), (7, 60), (7, 82), (8, 14), (9, 7), (9, 48), (9, 53), (9, 70), (13, 55), (13, 77), (15, 31), (16, 31), (17, 12), (17, 58)]
def w6p87_dualX : Row := [(0, 14), (0, 35), (0, 54), (0, 55), (1, 11), (1, 30), (1, 31), (1, 77), (2, 12), (2, 31), (2, 55), (2, 58), (2, 77), (4, 48), (4, 53), (4, 71), (5, 12), (5, 31), (5, 55), (5, 58), (5, 77), (7, 14), (7, 35), (7, 54), (7, 55), (9, 0), (9, 5), (9, 23)]
def w6p87_dualZ : Row := [(0, 0), (0, 64), (0, 82), (9, 32), (9, 33), (9, 52), (9, 73), (10, 10), (10, 56), (10, 57), (10, 76), (11, 10), (11, 29), (11, 32), (11, 56), (11, 75), (13, 16), (13, 34), (13, 39), (14, 10), (14, 29), (14, 32), (14, 56), (14, 75), (16, 32), (16, 33), (16, 52), (16, 73)]
theorem w6p87_certificate : w6p87.certified 23 w6p87_X w6p87_Z := by
  apply Code.sound (dx := w6p87_dualX) (dz := w6p87_dualZ)
  decide +kernel
#print axioms w6p87_certificate

def w6p88 : Code := six.instantiate 88 (64, 1, 38, 78, 0, 0)
def w6p88_X : Row := [(0, 12), (0, 26), (0, 40), (0, 64), (4, 2), (4, 38), (6, 76), (7, 76), (8, 54), (8, 68), (9, 30), (9, 42), (9, 52), (9, 80), (10, 16), (10, 54), (10, 80), (13, 16), (13, 30), (16, 30), (16, 42), (16, 66), (17, 52)]
def w6p88_Z : Row := [(0, 8), (0, 36), (0, 46), (0, 58), (1, 8), (1, 34), (1, 72), (4, 58), (4, 72), (7, 22), (7, 46), (7, 58), (8, 36), (9, 24), (9, 48), (9, 62), (9, 76), (13, 50), (13, 86), (15, 12), (16, 12), (17, 20), (17, 34)]
def w6p88_dualX : Row := [(0, 40), (0, 53), (0, 54), (0, 75), (1, 2), (1, 15), (1, 16), (1, 37), (2, 2), (2, 16), (2, 24), (2, 38), (2, 54), (4, 29), (4, 52), (4, 80), (5, 2), (5, 16), (5, 24), (5, 38), (5, 54), (7, 40), (7, 53), (7, 54), (7, 75), (9, 4), (9, 41), (9, 64)]
def w6p88_dualZ : Row := [(0, 24), (0, 47), (0, 84), (9, 13), (9, 34), (9, 35), (9, 48), (10, 51), (10, 72), (10, 73), (10, 86), (11, 34), (11, 50), (11, 64), (11, 72), (11, 86), (13, 8), (13, 36), (13, 59), (14, 34), (14, 50), (14, 64), (14, 72), (14, 86), (16, 13), (16, 34), (16, 35), (16, 48)]
theorem w6p88_certificate : w6p88.certified 23 w6p88_X w6p88_Z := by
  apply Code.sound (dx := w6p88_dualX) (dz := w6p88_dualZ)
  decide +kernel
#print axioms w6p88_certificate

def w8p189 : Code := eight.instantiate 189 (60, 131, 54, 72, 68, 179)
def w8p189_X : Row := [(1, 27), (1, 105), (1, 111), (1, 123), (1, 141), (1, 168), (2, 27), (2, 115), (2, 145), (2, 165), (2, 168), (2, 183), (4, 27), (4, 83), (4, 86), (4, 90), (4, 98), (4, 158), (7, 55), (7, 108), (7, 111), (7, 144), (7, 148), (7, 168)]
def w8p189_Z : Row := [(0, 21), (0, 41), (0, 45), (0, 78), (0, 81), (0, 134), (1, 3), (1, 18), (1, 21), (1, 41), (1, 71), (1, 159), (2, 18), (2, 45), (2, 63), (2, 75), (2, 81), (2, 159), (3, 3), (3, 63), (3, 71), (3, 75), (3, 78), (3, 134)]
def w8p189_dualX : Row := [(0, 36), (0, 83), (0, 96), (0, 139), (0, 158), (0, 162), (1, 8), (1, 33), (1, 36), (1, 76), (1, 87), (1, 158), (2, 33), (2, 68), (2, 80), (2, 87), (2, 96), (2, 162), (4, 8), (4, 68), (4, 76), (4, 80), (4, 83), (4, 139)]
def w8p189_dualZ : Row := [(1, 24), (1, 90), (1, 99), (1, 106), (1, 118), (1, 153), (2, 28), (2, 99), (2, 110), (2, 150), (2, 153), (2, 178), (3, 22), (3, 78), (3, 81), (3, 85), (3, 93), (3, 153), (7, 27), (7, 31), (7, 50), (7, 93), (7, 106), (7, 153)]
theorem w8p189_certificate : w8p189.certified 24 w8p189_X w8p189_Z := by
  apply Code.sound (dx := w8p189_dualX) (dz := w8p189_dualZ)
  decide +kernel
#print axioms w8p189_certificate

def w8p193 : Code := eight.instantiate 193 (112, 22, 140, 55, 142, 168)
def w8p193_X : Row := [(1, 23), (1, 51), (1, 61), (1, 77), (1, 124), (1, 159), (2, 77), (2, 78), (2, 124), (2, 129), (2, 163), (2, 167), (4, 44), (4, 77), (4, 83), (4, 99), (4, 150), (4, 180), (7, 12), (7, 17), (7, 22), (7, 23), (7, 124), (7, 128)]
def w8p193_Z : Row := [(0, 65), (0, 69), (0, 170), (0, 171), (0, 176), (0, 181), (1, 65), (1, 69), (1, 103), (1, 108), (1, 154), (1, 155), (2, 16), (2, 73), (2, 108), (2, 155), (2, 171), (2, 181), (3, 16), (3, 73), (3, 103), (3, 154), (3, 170), (3, 176)]
def w8p193_dualX : Row := [(0, 17), (0, 98), (0, 100), (0, 174), (0, 180), (0, 187), (1, 84), (1, 98), (1, 107), (1, 137), (1, 158), (1, 187), (2, 17), (2, 20), (2, 77), (2, 84), (2, 100), (2, 137), (4, 20), (4, 77), (4, 107), (4, 158), (4, 174), (4, 180)]
def w8p193_dualZ : Row := [(1, 19), (1, 22), (1, 95), (1, 132), (1, 148), (1, 155), (2, 45), (2, 74), (2, 95), (2, 125), (2, 134), (2, 148), (3, 40), (3, 73), (3, 79), (3, 95), (3, 146), (3, 176), (7, 6), (7, 13), (7, 19), (7, 93), (7, 95), (7, 176)]
theorem w8p193_certificate : w8p193.certified 24 w8p193_X w8p193_Z := by
  apply Code.sound (dx := w8p193_dualX) (dz := w8p193_dualZ)
  decide +kernel
#print axioms w8p193_certificate

def w8p194 : Code := eight.instantiate 194 (80, 152, 100, 82, 31, 161)
def w8p194_X : Row := [(1, 30), (1, 32), (1, 50), (1, 57), (1, 171), (1, 180), (2, 81), (2, 108), (2, 112), (2, 130), (2, 171), (2, 180), (4, 15), (4, 56), (4, 58), (4, 107), (4, 138), (4, 180), (7, 1), (7, 30), (7, 91), (7, 98), (7, 149), (7, 171)]
def w8p194_Z : Row := [(0, 23), (0, 45), (0, 96), (0, 103), (0, 164), (0, 193), (1, 23), (1, 41), (1, 45), (1, 72), (1, 167), (1, 176), (2, 96), (2, 103), (2, 121), (2, 123), (2, 167), (2, 176), (3, 41), (3, 72), (3, 121), (3, 123), (3, 164), (3, 193)]
def w8p194_dualX : Row := [(0, 0), (0, 45), (0, 57), (0, 137), (0, 165), (0, 188), (1, 16), (1, 42), (1, 57), (1, 73), (1, 116), (1, 188), (2, 16), (2, 45), (2, 116), (2, 122), (2, 124), (2, 137), (4, 0), (4, 42), (4, 73), (4, 122), (4, 124), (4, 165)]
def w8p194_dualZ : Row := [(1, 16), (1, 29), (1, 31), (1, 37), (1, 108), (1, 137), (2, 37), (2, 80), (2, 96), (2, 111), (2, 137), (2, 159), (3, 14), (3, 55), (3, 57), (3, 106), (3, 137), (3, 179), (7, 0), (7, 6), (7, 29), (7, 57), (7, 137), (7, 149)]
theorem w8p194_certificate : w8p194.certified 24 w8p194_X w8p194_Z := by
  apply Code.sound (dx := w8p194_dualX) (dz := w8p194_dualZ)
  decide +kernel
#print axioms w8p194_certificate

def w8p196 : Code := eight.instantiate 196 (178, 171, 52, 128, 116, 157)
def w8p196_X : Row := [(1, 28), (1, 33), (1, 47), (1, 68), (1, 118), (1, 188), (2, 33), (2, 40), (2, 47), (2, 50), (2, 130), (2, 170), (4, 3), (4, 8), (4, 26), (4, 33), (4, 76), (4, 88), (7, 47), (7, 65), (7, 101), (7, 113), (7, 118), (7, 148)]
def w8p196_Z : Row := [(0, 48), (0, 78), (0, 83), (0, 95), (0, 131), (0, 149), (1, 73), (1, 76), (1, 83), (1, 90), (1, 149), (1, 189), (2, 5), (2, 55), (2, 76), (2, 90), (2, 95), (2, 131), (3, 5), (3, 48), (3, 55), (3, 73), (3, 78), (3, 189)]
def w8p196_dualX : Row := [(0, 7), (0, 63), (0, 93), (0, 175), (0, 185), (0, 187), (1, 7), (1, 8), (1, 88), (1, 130), (1, 175), (1, 182), (2, 20), (2, 70), (2, 130), (2, 182), (2, 185), (2, 187), (4, 8), (4, 20), (4, 63), (4, 70), (4, 88), (4, 93)]
def w8p196_dualZ : Row := [(1, 53), (1, 103), (1, 132), (1, 134), (1, 137), (1, 189), (2, 35), (2, 115), (2, 116), (2, 137), (2, 144), (2, 189), (3, 11), (3, 18), (3, 61), (3, 73), (3, 184), (3, 189), (7, 9), (7, 11), (7, 21), (7, 103), (7, 133), (7, 189)]
theorem w8p196_certificate : w8p196.certified 24 w8p196_X w8p196_Z := by
  apply Code.sound (dx := w8p196_dualX) (dz := w8p196_dualZ)
  decide +kernel
#print axioms w8p196_certificate

def w8p197 : Code := eight.instantiate 197 (6, 99, 87, 176, 49, 48)
def w8p197_X : Row := [(1, 13), (1, 14), (1, 64), (1, 103), (1, 130), (1, 187), (2, 13), (2, 20), (2, 60), (2, 64), (2, 109), (2, 117), (4, 13), (4, 63), (4, 89), (4, 106), (4, 112), (4, 133), (7, 34), (7, 54), (7, 58), (7, 64), (7, 130), (7, 161)]
def w8p197_Z : Row := [(0, 36), (0, 67), (0, 133), (0, 139), (0, 143), (0, 163), (1, 36), (1, 44), (1, 89), (1, 93), (1, 133), (1, 140), (2, 23), (2, 50), (2, 89), (2, 139), (2, 140), (2, 163), (3, 23), (3, 44), (3, 50), (3, 67), (3, 93), (3, 143)]
def w8p197_dualX : Row := [(0, 26), (0, 69), (0, 87), (0, 93), (0, 145), (0, 153), (1, 26), (1, 43), (1, 46), (1, 87), (1, 95), (1, 130), (2, 25), (2, 43), (2, 52), (2, 93), (2, 130), (2, 153), (4, 25), (4, 46), (4, 52), (4, 69), (4, 95), (4, 145)]
def w8p197_dualZ : Row := [(1, 0), (1, 23), (1, 60), (1, 101), (1, 110), (1, 128), (2, 23), (2, 58), (2, 66), (2, 107), (2, 110), (2, 127), (3, 11), (3, 61), (3, 87), (3, 104), (3, 110), (3, 131), (7, 44), (7, 52), (7, 104), (7, 110), (7, 128), (7, 171)]
theorem w8p197_certificate : w8p197.certified 24 w8p197_X w8p197_Z := by
  apply Code.sound (dx := w8p197_dualX) (dz := w8p197_dualZ)
  decide +kernel
#print axioms w8p197_certificate

def w8p198 : Code := eight.instantiate 198 (21, 166, 22, 126, 38, 23)
def w8p198_X : Row := [(1, 7), (1, 42), (1, 56), (1, 57), (1, 161), (1, 185), (2, 42), (2, 78), (2, 95), (2, 144), (2, 182), (2, 185), (4, 10), (4, 42), (4, 82), (4, 170), (4, 173), (4, 187), (7, 4), (7, 56), (7, 114), (7, 123), (7, 164), (7, 185)]
def w8p198_Z : Row := [(0, 13), (0, 34), (0, 75), (0, 84), (0, 142), (0, 194), (1, 13), (1, 49), (1, 104), (1, 107), (1, 145), (1, 194), (2, 34), (2, 35), (2, 49), (2, 84), (2, 104), (2, 128), (3, 35), (3, 75), (3, 107), (3, 128), (3, 142), (3, 145)]
def w8p198_dualX : Row := [(0, 4), (0, 25), (0, 64), (0, 89), (0, 152), (0, 156), (1, 4), (1, 64), (1, 95), (1, 117), (1, 121), (1, 159), (2, 25), (2, 49), (2, 95), (2, 117), (2, 142), (2, 152), (4, 49), (4, 89), (4, 121), (4, 142), (4, 156), (4, 159)]
def w8p198_dualZ : Row := [(1, 42), (1, 66), (1, 137), (1, 147), (1, 172), (1, 194), (2, 27), (2, 87), (2, 130), (2, 168), (2, 172), (2, 194), (3, 28), (3, 68), (3, 156), (3, 159), (3, 173), (3, 194), (7, 42), (7, 46), (7, 109), (7, 134), (7, 173), (7, 194)]
theorem w8p198_certificate : w8p198.certified 24 w8p198_X w8p198_Z := by
  apply Code.sound (dx := w8p198_dualX) (dz := w8p198_dualZ)
  decide +kernel
#print axioms w8p198_certificate

def w8p200 : Code := eight.instantiate 200 (23, 131, 83, 199, 126, 161)
def w8p200_X : Row := [(1, 13), (1, 37), (1, 97), (1, 102), (1, 132), (1, 151), (2, 24), (2, 36), (2, 102), (2, 110), (2, 120), (2, 132), (4, 40), (4, 63), (4, 64), (4, 82), (4, 132), (4, 137), (7, 6), (7, 37), (7, 79), (7, 87), (7, 102), (7, 133)]
def w8p200_Z : Row := [(0, 67), (0, 98), (0, 113), (0, 121), (0, 163), (0, 194), (1, 86), (1, 98), (1, 108), (1, 116), (1, 182), (1, 194), (2, 5), (2, 67), (2, 86), (2, 116), (2, 121), (2, 181), (3, 5), (3, 108), (3, 113), (3, 163), (3, 181), (3, 182)]
def w8p200_dualX : Row := [(0, 33), (0, 127), (0, 151), (0, 160), (0, 174), (0, 177), (1, 52), (1, 122), (1, 151), (1, 160), (1, 169), (1, 196), (2, 19), (2, 33), (2, 52), (2, 169), (2, 174), (2, 195), (4, 19), (4, 122), (4, 127), (4, 177), (4, 195), (4, 196)]
def w8p200_dualZ : Row := [(1, 23), (1, 44), (1, 49), (1, 166), (1, 185), (1, 199), (2, 22), (2, 49), (2, 58), (2, 67), (2, 96), (2, 166), (3, 26), (3, 49), (3, 50), (3, 68), (3, 118), (3, 123), (7, 23), (7, 26), (7, 40), (7, 49), (7, 73), (7, 167)]
theorem w8p200_certificate : w8p200.certified 24 w8p200_X w8p200_Z := by
  apply Code.sound (dx := w8p200_dualX) (dz := w8p200_dualZ)
  decide +kernel
#print axioms w8p200_certificate

end Pairs
