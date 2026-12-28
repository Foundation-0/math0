import Init

namespace Twists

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

def reflected (table : Row) (a : Matrix) : Matrix := a.map fun y => y.map (reflect table)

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

def projectionTest (p : Int) (columns d : Nat) (a b : Matrix) (v : Row)
    (blocks : List Nat) : Bool :=
  decide v.Nodup && (v.length == d) && checkCycle p columns b v &&
    (a.all fun x => !(parity (projects blocks) x)) && parity (projects blocks) v

theorem projected_logical {p : Int} {columns d : Nat} {a b : Matrix} {v : Row}
    {blocks : List Nat} (h : projectionTest p columns d a b v blocks = true) :
    logical p columns d a b v := by
  simp only [projectionTest, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨hn, hl⟩, hc⟩, hp⟩, ho⟩ := h
  refine ⟨(Bool.and_eq_true_iff.mp hc).1, of_decide_eq_true hn, beq_iff_eq.mp hl,
    checked_cycle hc, ?_⟩
  intro hspan
  have hz : ∀ x ∈ a, parity (projects blocks) x = false := by
    intro x hx
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp hp x hx
  rw [projection_annihilates hz hspan] at ho
  contradiction

def Code.projectCheck (c : Code) (d : Nat) (x z : Row) (bx bz : List Nat) : Bool :=
  decide (0 < c.period) && exchanges c.table && partition c.period c.xRows c.zRows &&
  projectionTest c.period c.table.length d c.xRows c.zRows x bx &&
  projectionTest c.period c.table.length d c.zRows c.xRows z bz

theorem Code.projectSound {c : Code} {d : Nat} {x z : Row} {bx bz : List Nat}
    (h : c.projectCheck d x z bx bz = true) : c.certified d x z := by
  simp only [projectCheck, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨hp, he⟩, hc⟩, hx⟩, hz⟩ := h
  exact ⟨of_decide_eq_true hp, he, partition_css hc, projected_logical hx, projected_logical hz⟩
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def signed8 : Code := ⟨403, [(14, 0), (15, 0), (4, 0), (5, 0), (2, 0), (3, 0), (8, 0), (9, 0), (6, 0), (7, 0), (12, 0), (13, 0), (10, 0), (11, 0), (0, 0), (1, 0)], [[(0, 0), (2, 384), (4, 0), (6, 66), (8, 307), (10, 239), (13, 307), (15, 0)], [(1, 0), (3, 173), (5, 0), (7, 47), (9, 96), (11, 28), (12, 96), (14, 0)], [(0, 88), (3, 133), (5, 318), (6, 30), (8, 337), (10, 37), (12, 164), (14, 337)], [(1, 315), (2, 152), (4, 334), (7, 241), (9, 161), (11, 248), (13, 180), (15, 337)], [(0, 192), (2, 73), (5, 396), (6, 227), (9, 145), (11, 227), (13, 138), (14, 73)], [(1, 211), (3, 73), (4, 396), (7, 227), (8, 145), (10, 227), (12, 138), (15, 73)]]⟩
def signed8_X : Row := [(8, 27), (8, 58), (8, 89), (8, 120), (8, 151), (8, 182), (8, 213), (8, 244), (8, 275), (8, 306), (8, 337), (8, 368), (8, 399), (14, 0), (14, 31), (14, 62), (14, 93), (14, 124), (14, 155), (14, 186), (14, 217), (14, 248), (14, 279), (14, 310), (14, 341), (14, 372)]
def signed8_Z : Row := [(0, 0), (0, 31), (0, 62), (0, 93), (0, 124), (0, 155), (0, 186), (0, 217), (0, 248), (0, 279), (0, 310), (0, 341), (0, 372), (6, 4), (6, 35), (6, 66), (6, 97), (6, 128), (6, 159), (6, 190), (6, 221), (6, 252), (6, 283), (6, 314), (6, 345), (6, 376)]
def signed8_dualX : Row := [(0, 14), (0, 30), (0, 138), (0, 156), (0, 180), (0, 246), (0, 288), (0, 388), (3, 4), (3, 154), (3, 157), (3, 183), (3, 241), (3, 307), (3, 333), (3, 391), (5, 47), (5, 89), (5, 189), (5, 218), (5, 234), (5, 342), (5, 360), (5, 384), (8, 2), (8, 42), (8, 150), (8, 192), (8, 226), (8, 237), (8, 263), (8, 292), (8, 337), (8, 379), (10, 16), (10, 158), (10, 169), (10, 195), (10, 253), (10, 311), (10, 337), (10, 395), (12, 35), (12, 53), (12, 80), (12, 106), (12, 143), (12, 164), (12, 185), (12, 230), (12, 256), (12, 285)]
def signed8_dualZ : Row := [(3, 19), (3, 43), (3, 61), (3, 169), (3, 185), (3, 214), (3, 314), (3, 356), (5, 12), (5, 70), (5, 96), (5, 162), (5, 220), (5, 246), (5, 249), (5, 399), (6, 24), (6, 66), (6, 111), (6, 140), (6, 166), (6, 177), (6, 211), (6, 253), (6, 361), (6, 401), (10, 118), (10, 147), (10, 173), (10, 218), (10, 239), (10, 260), (10, 297), (10, 323), (10, 350), (10, 368), (12, 8), (12, 66), (12, 92), (12, 150), (12, 208), (12, 234), (12, 245), (12, 387), (14, 15), (14, 115), (14, 157), (14, 223), (14, 247), (14, 265), (14, 373), (14, 389)]
theorem signed8_certificate : signed8.certified 26 signed8_X signed8_Z := by
  apply Code.sound (dx := signed8_dualX) (dz := signed8_dualZ)
  decide +kernel
#print axioms signed8_certificate


def signed6 : Code := ⟨185, [(18, 0), (19, 0), (20, 0), (21, 0), (22, 0), (23, 0), (24, 0), (25, 0), (26, 0), (27, 0), (28, 0), (29, 0), (30, 0), (31, 0), (32, 0), (33, 0), (34, 0), (35, 0), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0)], [[(0, 177), (12, 180), (14, 180), (16, 180), (20, 180), (34, 100)], [(1, 8), (13, 5), (15, 5), (17, 5), (21, 5), (35, 100)], [(8, 0), (16, 0), (18, 108), (26, 157), (33, 50), (35, 50)], [(9, 0), (17, 0), (19, 92), (27, 141), (32, 50), (34, 50)], [(4, 0), (10, 182), (12, 0), (20, 72), (22, 79), (28, 43)], [(5, 0), (11, 3), (13, 0), (21, 78), (23, 79), (29, 43)], [(5, 0), (8, 78), (11, 36), (15, 0), (18, 164), (32, 161)], [(4, 0), (9, 94), (10, 36), (14, 0), (19, 158), (33, 161)], [(6, 180), (12, 180), (16, 80), (27, 130), (28, 3), (30, 0)], [(7, 5), (13, 5), (17, 90), (26, 140), (29, 182), (31, 0)], [(0, 0), (3, 86), (5, 7), (8, 136), (23, 164), (31, 86)], [(1, 0), (2, 86), (4, 7), (9, 136), (22, 158), (30, 86)], [(6, 0), (20, 85), (22, 164), (24, 164), (30, 164), (32, 164)], [(7, 0), (21, 85), (23, 164), (25, 164), (31, 164), (33, 164)], [(2, 0), (7, 135), (15, 135), (24, 85), (28, 75), (34, 0)], [(3, 0), (6, 135), (14, 135), (25, 85), (29, 75), (35, 0)]]⟩
def signed6_X : Row := [(1, 32), (1, 69), (1, 106), (1, 143), (1, 180), (9, 20), (9, 57), (9, 94), (9, 131), (9, 168), (10, 36), (10, 73), (10, 110), (10, 147), (10, 184), (20, 0), (20, 37), (20, 74), (20, 111), (20, 148), (22, 5), (22, 42), (22, 79), (22, 116), (22, 153)]
def signed6_Z : Row := [(2, 0), (2, 37), (2, 74), (2, 111), (2, 148), (4, 32), (4, 69), (4, 106), (4, 143), (4, 180), (19, 5), (19, 42), (19, 79), (19, 116), (19, 153), (27, 17), (27, 54), (27, 91), (27, 128), (27, 165), (28, 1), (28, 38), (28, 75), (28, 112), (28, 149)]
def signed6_blocksX : List Nat := [1, 6, 13, 29, 30]
def signed6_blocksZ : List Nat := [11, 12, 19, 24, 31]
theorem signed6_certificate : signed6.certified 25 signed6_X signed6_Z := by
  apply Code.projectSound (bx := signed6_blocksX) (bz := signed6_blocksZ)
  decide +kernel
#print axioms signed6_certificate


def signed6B : Code := ⟨185, [(18, 0), (19, 0), (20, 0), (21, 0), (22, 0), (23, 0), (24, 0), (25, 0), (26, 0), (27, 0), (28, 0), (29, 0), (30, 0), (31, 0), (32, 0), (33, 0), (34, 0), (35, 0), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0)], [[(0, 19), (12, 126), (14, 126), (16, 126), (20, 126), (34, 174)], [(1, 166), (13, 59), (15, 59), (17, 59), (21, 59), (35, 174)], [(8, 0), (16, 0), (18, 155), (26, 175), (33, 87), (35, 87)], [(9, 0), (17, 0), (19, 8), (27, 28), (32, 87), (34, 87)], [(4, 0), (10, 78), (12, 0), (20, 150), (22, 159), (28, 168)], [(5, 0), (11, 107), (13, 0), (21, 179), (23, 159), (29, 168)], [(5, 0), (8, 97), (11, 176), (15, 0), (18, 72), (32, 150)], [(4, 0), (9, 59), (10, 176), (14, 0), (19, 43), (33, 150)], [(6, 126), (12, 126), (16, 137), (27, 39), (28, 107), (30, 0)], [(7, 59), (13, 59), (17, 70), (26, 157), (29, 78), (31, 0)], [(0, 0), (3, 78), (5, 104), (8, 165), (23, 72), (31, 78)], [(1, 0), (2, 78), (4, 104), (9, 165), (22, 43), (30, 78)], [(6, 0), (20, 11), (22, 170), (24, 170), (30, 170), (32, 170)], [(7, 0), (21, 11), (23, 170), (25, 170), (31, 170), (33, 170)], [(2, 0), (7, 98), (15, 98), (24, 11), (28, 72), (34, 0)], [(3, 0), (6, 98), (14, 98), (25, 11), (29, 72), (35, 0)]]⟩
def signed6B_X : Row := [(9, 33), (9, 70), (9, 107), (9, 144), (9, 181), (10, 2), (10, 39), (10, 76), (10, 113), (10, 150), (20, 0), (20, 37), (20, 74), (20, 111), (20, 148), (27, 24), (27, 61), (27, 98), (27, 135), (27, 172), (28, 18), (28, 55), (28, 92), (28, 129), (28, 166)]
def signed6B_Z : Row := [(2, 0), (2, 37), (2, 74), (2, 111), (2, 148), (9, 13), (9, 50), (9, 87), (9, 124), (9, 161), (10, 19), (10, 56), (10, 93), (10, 130), (10, 167), (27, 4), (27, 41), (27, 78), (27, 115), (27, 152), (28, 35), (28, 72), (28, 109), (28, 146), (28, 183)]
def signed6B_blocksX : List Nat := [0, 7, 12, 28, 31]
def signed6B_blocksZ : List Nat := [10, 13, 18, 25, 30]
theorem signed6B_certificate : signed6B.certified 25 signed6B_X signed6B_Z := by
  apply Code.projectSound (bx := signed6B_blocksX) (bz := signed6B_blocksZ)
  decide +kernel
#print axioms signed6B_certificate

end Twists
