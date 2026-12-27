import Init

namespace Upper

variable {α : Type}
abbrev Word (α : Type) := α → Bool
abbrev Family (α : Type) := List (Word α)

/-- Count the ones on a list of coordinates. -/
def wt : List α → Word α → Nat
  | [], _ => 0
  | p :: ps, x => (x p).toNat + wt ps x

def dist (ps : List α) (x y : Word α) := wt ps (fun p => Bool.xor (x p) (y p))

def Valid (ps : List α) (C : Family α) (d w : Nat) : Prop :=
  (∀ x ∈ C, wt ps x = w) ∧ C.Pairwise (fun x y => d ≤ dist ps x y)

def Bound (n d w m : Nat) : Prop :=
  ∀ {β : Type} (ps : List β) (C : Family β), ps.length = n → Valid ps C d w → C.length ≤ m

def UpperBound (n d w m : Nat) : Prop :=
  ∀ C : Family (Fin n), Valid (List.finRange n) C d w → C.length ≤ m

def slice (p : α) : Family α → Family α
  | [] => []
  | x :: xs => bif x p then x :: slice p xs else slice p xs

def mass : List α → Family α → Nat
  | [], _ => 0
  | p :: ps, C => (slice p C).length + mass ps C

variable {C : Family α} {ps qs : List α} {p q : α} {n d w a b m : Nat}

theorem plen (r : ps.Perm qs) : ps.length = qs.length := by
  induction r with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih
  | swap => rfl
  | trans _ _ i j => exact i.trans j

theorem reorder (r : ps.Perm qs) (x : Word α) : wt ps x = wt qs x := by
  induction r with
  | nil => rfl
  | cons p _ ih => exact congrArg ((x p).toNat + ·) ih
  | swap => exact Nat.add_left_comm _ _ _
  | trans _ _ i j => exact i.trans j

theorem move (r : ps.Perm qs) (v : Valid ps C d w) : Valid qs C d w := by
  refine ⟨fun x h => (reorder r x).symm.trans (v.1 x h), v.2.imp ?_⟩
  intro x y h
  unfold dist at *
  rw [← reorder r]
  exact h

theorem inside {x : Word α} (h : x ∈ slice p C) : x ∈ C ∧ x p = true := by
  induction C with
  | nil => cases h
  | cons y ys ih =>
    rw [slice] at h
    cases e : y p with
    | false =>
      rw [e] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
    | true =>
      rw [e] at h
      change x ∈ y :: slice p ys at h
      cases h with
      | head => exact ⟨.head _, e⟩
      | tail _ h => exact ⟨.tail _ (ih h).1, (ih h).2⟩

theorem part (p : α) (C : Family α) : (slice p C).Sublist C := by
  induction C with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [slice]
    cases x p
    · exact .cons x ih
    · exact .cons_cons x ih

theorem shorten (v : Valid (p :: ps) C d (w+1)) : Valid ps (slice p C) d w := by
  constructor
  · intro x h
    have e := v.1 x (inside h).1
    rw [wt, (inside h).2] at e
    change 1 + wt ps x = w+1 at e
    rw [Nat.add_comm] at e
    exact Nat.succ.inj e
  · apply (v.2.sublist (part p C)).imp_of_mem
    intro x y hx hy h
    unfold dist at h
    rw [wt, (inside hx).2, (inside hy).2] at h
    change d ≤ 0 + dist ps x y at h
    rw [Nat.zero_add] at h
    exact h

theorem commute (p q : α) (C : Family α) : slice p (slice q C) = slice q (slice p C) := by
  induction C with
  | nil => rfl
  | cons x xs ih =>
    rw [slice.eq_2 q x xs, slice.eq_2 p x xs]
    cases hp : x p <;> cases hq : x q
    · exact ih
    · change slice p (x :: slice q xs) = slice q (slice p xs)
      rw [slice, hp]; exact ih
    · change slice p (slice q xs) = slice q (x :: slice p xs)
      rw [slice, hq]; exact ih
    · change slice p (x :: slice q xs) = slice q (x :: slice p xs)
      rw [slice, slice.eq_2 q x (slice p xs), hp, hq]
      exact congrArg (x :: ·) ih

theorem extra (ps : List α) (x : Word α) (C : Family α) :
    mass ps (x :: C) = wt ps x + mass ps C := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have e : (slice p (x :: C)).length = (x p).toNat + (slice p C).length := by
      rw [slice]
      cases x p
      · exact (Nat.zero_add _).symm
      · exact (Nat.one_add _).symm
    rw [mass, mass, e, ih, wt, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (slice p C).length]

theorem total (v : Valid ps C d w) : mass ps C = C.length * w := by
  induction C with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    clear v
    induction ps with
    | nil => rfl
    | cons p ps ih => rw [mass, ih]; rfl
  | cons x xs ih =>
    have sub : Valid ps xs d w :=
      ⟨fun y hy => v.1 y (.tail _ hy), (List.pairwise_cons.mp v.2).2⟩
    rw [extra, v.1 x (.head _), ih sub, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem limited (h : ∀ p rs, ps.Perm (p :: rs) → (slice p C).length ≤ a) :
    mass ps C ≤ ps.length * a := by
  induction ps with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
  | cons p ps ih =>
    rw [mass, List.length_cons, Nat.succ_mul, Nat.add_comm (ps.length * a)]
    exact Nat.add_le_add (h p ps (.refl _)) (ih fun q rs r =>
      h q (p :: rs) ((r.cons p).trans (.swap q p rs)))

theorem low (h : mass ps C < ps.length * a) :
    ∃ p rs, ps.Perm (p :: rs) ∧ (slice p C).length < a := by
  induction ps with
  | nil => rw [List.length_nil, Nat.zero_mul] at h; exact False.elim (Nat.not_lt_zero _ h)
  | cons p ps ih =>
    rcases Nat.lt_or_ge (slice p C).length a with e | e
    · exact ⟨p, ps, .refl _, e⟩
    rw [mass, List.length_cons, Nat.succ_mul, Nat.add_comm (ps.length * a)] at h
    have small := Nat.lt_of_le_of_lt (Nat.add_le_add_right e (mass ps C)) h
    obtain ⟨q,rs,r,u⟩ := ih (Nat.lt_of_add_lt_add_left small)
    exact ⟨q, p :: rs, (r.cons p).trans (.swap q p rs), u⟩

theorem capTail (bound : Bound n d w a) (v : Valid (p :: ps) C d (w+1))
    (len : ps.length = n) : mass ps C ≤ ps.length * a := by
  apply limited
  intro q rs r
  have l : (p :: rs).length = n := (plen r).symm.trans len
  exact bound _ _ l (shorten (move ((r.cons p).trans (.swap q p rs)) v))

theorem johnson (bound : Bound n d w a) (num : (n+1)*a < (m+1)*(w+1)) :
    Bound (n+1) d (w+1) m := by
  intro β ps C len v
  have cap : mass ps C ≤ ps.length * a := by
    apply limited
    intro p rs r
    exact bound _ _ (Nat.succ.inj ((plen r).symm.trans len)) (shorten (move r v))
  rw [total v, len] at cap
  apply Nat.le_of_not_lt
  intro bad
  exact Nat.not_le_of_lt num (Nat.le_trans (Nat.mul_le_mul_right _ bad) cap)

theorem triangle (ps : List α) (x y : Word α) : dist ps x y ≤ wt ps x + wt ps y := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    have bit : (Bool.xor (x p) (y p)).toNat ≤ (x p).toNat + (y p).toNat := by
      cases x p <;> cases y p <;> decide
    unfold dist at *
    change (Bool.xor (x p) (y p)).toNat + dist ps x y ≤
      ((x p).toNat + wt ps x) + ((y p).toNat + wt ps y)
    exact Nat.le_trans (Nat.add_le_add bit ih) (by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (y p).toNat]
      exact Nat.le_refl _)

theorem base (n : Nat) (small : w+w < d) : Bound n d w 1 := by
  intro β ps C _ v
  match C with
  | [] => exact Nat.zero_le _
  | [_] => exact Nat.le_refl _
  | x :: y :: xs =>
    have e := triangle ps x y
    rw [v.1 x (.head _), v.1 y (.tail _ (.head _))] at e
    exact False.elim (Nat.not_le_of_lt small
      (Nat.le_trans ((List.pairwise_cons.mp v.2).1 y (.head _)) e))

#print axioms johnson
#print axioms capTail
#print axioms base

/-- If the slice through p is short of a, one of the pairs through p is
short of b. Interchanging its endpoints forces another short slice. -/
theorem twoLow (pair : Bound n d w b) (fill : a*(w+1) = (n+1)*b)
    (v : Valid (p :: ps) C d (w+2)) (len : ps.length = n+1)
    (weak : (slice p C).length < a) :
    ∃ q rs, ps.Perm (q :: rs) ∧ (slice q C).length < a := by
  have e : mass ps (slice p C) < ps.length * b := by
    rw [total (shorten v), len, ← fill]
    exact Nat.mul_lt_mul_of_pos_right weak (Nat.succ_pos _)
  obtain ⟨q, rs, r, hq⟩ := low e
  rw [commute] at hq
  have l : rs.length = n := Nat.succ.inj ((plen r).symm.trans len)
  have vq := shorten (move ((r.cons p).trans (.swap q p rs)) v)
  have less := Nat.add_lt_add_of_lt_of_le hq (capTail pair vq l)
  rw [← mass.eq_2, total vq, l, Nat.add_comm b, ← Nat.succ_mul, ← fill] at less
  refine ⟨q, rs, r, Nat.lt_of_not_ge ?_⟩
  intro h
  exact Nat.not_le_of_lt less (Nat.mul_le_mul_right _ h)

/-- At a total deficit of one, the two short slices give a contradiction. -/
theorem refineOne (pair : Bound n d w b) (fill : a*(w+1) = (n+1)*b)
    (gap : (n+2)*a = (m+1)*(w+2)+1) : Bound (n+2) d (w+2) m := by
  intro β ps C len v
  have single : Bound (n+1) d (w+1) a := by
    apply johnson pair
    rw [← fill, Nat.succ_mul]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have rounded : Bound (n+2) d (w+2) (m+1) := by
    apply johnson single
    rw [gap, Nat.succ_mul (m+1)]
    exact Nat.add_lt_add_left (by exact Nat.succ_lt_succ (Nat.succ_pos _)) _
  rcases Nat.eq_or_lt_of_le (rounded _ _ len v) with eq | lt
  · have close : mass ps C + 1 = ps.length * a := by rw [total v, eq, len, gap]
    obtain ⟨p,ts,r,hp⟩ := low (Nat.lt_of_succ_le (Nat.le_of_eq close))
    have l : ts.length = n+1 := Nat.succ.inj ((plen r).symm.trans len)
    obtain ⟨q,rs,s,hq⟩ := twoLow pair fill (move r v) l hp
    have v' := move (r.trans (s.cons p)) v
    have l' : rs.length = n := Nat.succ.inj ((plen s).symm.trans l)
    have cap : mass rs C ≤ rs.length * a := by
      apply limited
      intro z us t
      have e : (p :: q :: us).length = n+1 :=
        congrArg Nat.succ ((plen t).symm.trans l')
      have f := move ((t.cons q).cons p) v'
      have g := move ((List.Perm.swap z q us).cons p) f
      exact single _ _ e (shorten (move (.swap z p _) g))
    have a1 := Nat.add_le_add hq cap
    have a2 := Nat.add_le_add hp a1
    change (slice p C).length.succ + ((slice q C).length.succ + mass rs C)
      ≤ a + (a + rs.length * a) at a2
    rw [Nat.succ_add, Nat.succ_add, Nat.add_succ, ← mass.eq_2, ← mass.eq_2,
        total v', eq, l', Nat.add_comm a (n*a), ← Nat.succ_mul,
        Nat.add_comm a, ← Nat.succ_mul, gap] at a2
    exact False.elim (Nat.not_succ_le_self _ a2)
  · exact Nat.le_of_lt_succ lt

#print axioms refineOne

/-- Sum a bound on the degree of each coordinate that depends on its
joint degree with the chosen coordinate. -/
theorem sumGap (h : ∀ q rs, ps.Perm (q :: rs) →
    (slice q C).length + 1 ≤ a + (slice q (slice p C)).length) :
    mass ps C + ps.length ≤ ps.length * a + mass ps (slice p C) := by
  induction ps with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
  | cons q ps ih =>
    have e := Nat.add_le_add (h q ps (.refl _))
      (ih fun z rs r => h z (q :: rs) ((r.cons q).trans (.swap z q rs)))
    rw [mass, mass, List.length_cons, Nat.succ_mul, Nat.add_comm (ps.length * a),
      Nat.add_comm ps.length 1, Nat.add_assoc, Nat.add_left_comm (mass ps C), Nat.add_assoc a,
      Nat.add_left_comm (ps.length * a)]
    rw [Nat.add_assoc, Nat.add_assoc a] at e
    exact e

/-- The intermediate length 53 packing has pair capacity one.
If p is below capacity, every coordinate missing from its pairs is also below capacity. -/
theorem five : Bound 53 8 5 136 := by
  have pair : Bound 51 8 3 1 := base 51 (by decide)
  have single : Bound 52 8 4 13 := johnson pair (by decide)
  have rounded : Bound 53 8 5 137 := johnson single (by decide)
  intro β ps C len v
  rcases Nat.eq_or_lt_of_le (rounded _ _ len v) with eq | lt
  · have small : mass ps C < ps.length * 13 := by rw [total v, len, eq]; decide
    obtain ⟨p,ts,r,hp⟩ := low small
    have l : ts.length = 52 := Nat.succ.inj ((plen r).symm.trans len)
    have u := move r v
    have h (q : β) (rs : List β) (s : ts.Perm (q :: rs)) :
        (slice q C).length + 1 ≤ 13 + (slice q (slice p C)).length := by
      have l' : rs.length = 51 := Nat.succ.inj ((plen s).symm.trans l)
      have t := move ((s.cons p).trans (.swap q p rs)) u
      have vq := shorten t
      rcases Nat.eq_or_lt_of_le (single (p :: rs) _ ((plen s).symm.trans l) vq) with e | e
      · have k := capTail pair vq l'
        rw [l'] at k
        have z := total vq
        rw [mass, e, commute] at z
        have b := Nat.add_le_add_left k (slice q (slice p C)).length
        rw [z] at b
        have j : 1 + 51 ≤ (slice q (slice p C)).length + 51 := b
        rw [e]
        exact Nat.add_le_add_left (Nat.le_of_not_lt (fun h =>
          Nat.not_lt_of_ge j (Nat.add_lt_add_right h 51))) 13
      · exact Nat.le_trans e (Nat.le_add_right _ _)
    have g := sumGap h
    rw [l, total (shorten u)] at g
    have k := Nat.add_le_add hp g
    rw [Nat.succ_add, ← Nat.add_assoc, ← mass.eq_2, total u, eq] at k
    have extraBound := Nat.mul_le_mul_right 4 (Nat.le_of_lt_succ hp)
    have impossible : 738 ≤ 737 := Nat.le_trans k
      (Nat.add_le_add_left (Nat.add_le_add_left extraBound (52*13)) 13)
    exact Nat.not_succ_le_self 737 impossible |>.elim
  · exact Nat.le_of_lt_succ lt

#print axioms sumGap
#print axioms five

theorem case39 : Bound 39 6 5 888 :=
  refineOne (a := 114) (b := 12)
    (johnson (base 36 (by decide)) (by decide)) (by decide) (by decide)

theorem case46 : Bound 46 8 7 4336 :=
  refineOne (a := 660) (b := 88)
    (johnson (a := 10) (johnson (base 42 (by decide)) (by decide)) (by decide))
    (by decide) (by decide)

theorem case52 : Bound 52 8 7 7576 :=
  refineOne (a := 1020) (b := 120)
    (johnson (a := 12) (johnson (base 48 (by decide)) (by decide)) (by decide))
    (by decide) (by decide)

theorem case55a : Bound 55 8 7 9616 :=
  refineOne (a := 1224) five (by decide) (by decide)

theorem case55b : Bound 55 10 7 706 :=
  refineOne (a := 90) (b := 10)
    (johnson (base 52 (by decide)) (by decide)) (by decide) (by decide)

theorem A39_6_5 : UpperBound 39 6 5 888 :=
  fun C v => case39 (List.finRange 39) C rfl v
theorem A40_6_6 : UpperBound 40 6 6 5920 :=
  fun C v => johnson (m := 5920) case39 (by decide) (List.finRange 40) C rfl v
theorem A46_8_7 : UpperBound 46 8 7 4336 :=
  fun C v => case46 (List.finRange 46) C rfl v
theorem A52_8_7 : UpperBound 52 8 7 7576 :=
  fun C v => case52 (List.finRange 52) C rfl v
theorem A55_8_7 : UpperBound 55 8 7 9616 :=
  fun C v => case55a (List.finRange 55) C rfl v
theorem A55_10_7 : UpperBound 55 10 7 706 :=
  fun C v => case55b (List.finRange 55) C rfl v
theorem A56_10_8 : UpperBound 56 10 8 4942 :=
  fun C v => johnson (m := 4942) case55b (by decide) (List.finRange 56) C rfl v

#print axioms A39_6_5
#print axioms A40_6_6
#print axioms A46_8_7
#print axioms A52_8_7
#print axioms A55_8_7
#print axioms A55_10_7
#print axioms A56_10_8
end Upper

namespace Upper

variable {α : Type} {C D : Family α} {ps : List α} {p q : α}
variable {n d w a b c k m : Nat}

/-- If a family fills all the available incidences, then the first
coordinate is full. The list can first be reordered to choose that coordinate. -/
theorem full (child : Bound n d w b) (fit : a*(w+1) = (n+1)*b)
    (v : Valid (p :: ps) C d (w+1)) (len : ps.length = n) (e : C.length = a) :
    (slice p C).length = b := by
  rcases Nat.eq_or_lt_of_le (child _ _ len (shorten v)) with eq | h
  · exact eq
  have bad := Nat.add_lt_add_of_lt_of_le h (capTail child v len)
  rw [← mass.eq_2, total v, len, e, fit, Nat.succ_mul, Nat.add_comm b] at bad
  exact False.elim (Nat.lt_irrefl _ bad)

theorem distribute (x y k : Nat) : (x+y)*k = x*k + y*k := by
  induction y with
  | zero => rw [Nat.zero_mul]; rfl
  | succ y ih => rw [Nat.add_succ, Nat.succ_mul, ih, Nat.succ_mul, Nat.add_assoc]

/-- Add the inequalities at all remaining coordinates. -/
theorem aggregate (h : ∀ r rs, ps.Perm (r :: rs) →
    (slice r C).length*k + b ≤ a*k + (slice r D).length) :
    mass ps C * k + ps.length*b ≤ ps.length*(a*k) + mass ps D := by
  induction ps with
  | nil => rw [List.length_nil, mass, mass, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
           exact Nat.le_refl 0
  | cons r ps ih =>
    have e := Nat.add_le_add (h r ps (.refl _))
      (ih fun z rs t => h z (r :: rs) ((t.cons r).trans (.swap z r rs)))
    rw [mass, mass, List.length_cons, distribute, Nat.succ_mul, Nat.succ_mul,
      Nat.add_comm (ps.length*b) b, Nat.add_comm (ps.length*(a*k)),
      Nat.add_assoc, Nat.add_left_comm (mass ps C*k), Nat.add_assoc (a*k),
      Nat.add_left_comm (ps.length*(a*k))]
    rw [Nat.add_assoc, Nat.add_assoc (a*k)] at e
    exact e

theorem combine {x y z : Nat} (left : x ≤ y) (right : mass ps D ≤ z)
    (h : ∀ r rs, ps.Perm (r :: rs) →
      (slice r C).length*k + b ≤ a*k + (slice r D).length) :
    (x + mass ps C)*k + ps.length*b ≤ y*k + (ps.length*(a*k) + z) := by
  rw [distribute, Nat.add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ left)
    (Nat.le_trans (aggregate h) (Nat.add_le_add_left right _))

/-- With a full point r, all pairs through r are full. All triples
through r are then full as well. -/
theorem third (pair : Bound (n+1) d (w+1) b) (triple : Bound n d w c)
    (one : a*(w+2) = (n+2)*b) (two : b*(w+1) = (n+1)*c)
    (v : Valid (p :: q :: ps) C d (w+3)) (l : ps.length = n+1)
    (r : α) (rs : List α) (t : ps.Perm (r :: rs)) (e : (slice r C).length = a) :
    (slice r (slice q (slice p C))).length = c := by
  have l' : rs.length = n := Nat.succ.inj ((plen t).symm.trans l)
  have u := move ((t.cons q).cons p) v
  have f := move ((List.Perm.swap r q rs).cons p) u
  have h := shorten (move (.swap r p _) f)
  have g := full pair one h (congrArg Nat.succ l') e
  have j := full triple two (shorten h) l' g
  rw [commute r q, commute r p]
  exact j

theorem tripleLoss (single : Bound (n+2) d (w+2) (a+1))
    (pair : Bound (n+1) d (w+1) (b+3)) (triple : Bound n d w c)
    (one : (a+1)*(w+2) = (n+2)*(b+3)) (two : (b+3)*(w+1) = (n+1)*c)
    (lo : (m+1)*(w+3) < (n+3)*(a+1)) (hi : (n+3)*(a+1) < (m+2)*(w+3))
    (cost1 : a*2+((n+2)*((a+1)*2)+a*(w+2)) < (m+1)*(w+3)*2 + (n+2)*(b+3))
    (cost2 : (a+a)*c+((n+1)*((a+1)*c)+b*(w+1)) < (m+1)*(w+3)*c + (n+1)*c) :
    Bound (n+3) d (w+3) m := by
  intro β ps C len v
  rcases Nat.eq_or_lt_of_le (johnson single hi ps C len v) with eq | lt
  · have small : mass ps C < ps.length * (a+1) := by rw [total v, len, eq]; exact lo
    obtain ⟨p,ts,r,hp⟩ := low small
    have l : ts.length = n+2 := Nat.succ.inj ((plen r).symm.trans len)
    have u := move r v
    have shortP := Nat.le_of_lt_succ hp
    have byPair (q : β) (rs : List β) (s : ts.Perm (q :: rs)) :
        (slice q C).length*2 + (b+3) ≤ (a+1)*2 + (slice q (slice p C)).length := by
      have l' : rs.length = n+1 := Nat.succ.inj ((plen s).symm.trans l)
      have f := move (s.cons p) u
      have t := shorten (move (.swap q p rs) f)
      rcases Nat.eq_or_lt_of_le (single (p :: rs) _ ((plen s).symm.trans l) t) with e | e
      · rw [commute q p, full pair one t l' e, e]
        exact Nat.le_refl _
      have shortQ := Nat.le_of_lt_succ e
      rcases Nat.lt_or_ge b (slice q (slice p C)).length with enough | bad
      · rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm 2]
        exact Nat.add_le_add (Nat.mul_le_mul_right 2 shortQ) (Nat.add_le_add_right enough 2)
      have byTriple (z : β) (us : List β) (h : rs.Perm (z :: us)) :
          (slice z C).length*c + c ≤ (a+1)*c + (slice z (slice q (slice p C))).length := by
        have L : (p :: q :: us).length = n+2 := congrArg Nat.succ ((plen h).symm.trans l')
        have g := move ((h.cons q).cons p) f
        have g' := move ((List.Perm.swap z q us).cons p) g
        have pos := shorten (move (.swap z p _) g')
        rcases Nat.eq_or_lt_of_le (single _ _ L pos) with exactZ | below
        · rw [third pair triple one two f l' z us h exactZ, exactZ]
          exact Nat.le_refl _
        · rw [← Nat.succ_mul]
          exact Nat.le_trans (Nat.mul_le_mul_right c below) (Nat.le_add_right _ _)
      have smallPair := Nat.mul_le_mul_right (w+1) bad
      rw [← total (shorten (shorten f))] at smallPair
      have bound := combine (Nat.add_le_add shortP shortQ) smallPair byTriple
      rw [Nat.add_assoc, ← mass.eq_2, ← mass.eq_2, total f, eq, l'] at bound
      exact False.elim (Nat.not_le_of_lt cost2 bound)
    have smallPoint := Nat.mul_le_mul_right (w+2) shortP
    rw [← total (shorten u)] at smallPoint
    have bound := combine shortP smallPoint byPair
    rw [← mass.eq_2, total u, eq, l] at bound
    exact False.elim (Nat.not_le_of_lt cost1 bound)
  · exact Nat.le_of_lt_succ lt

#print axioms tripleLoss
#print axioms full
#print axioms aggregate
#print axioms third
#print axioms combine

theorem case26 : Bound 26 8 7 370 := by
  have triples : Bound 23 8 4 5 := johnson (base 22 (by decide)) (by decide)
  have pairs : Bound 24 8 5 24 := johnson triples (by decide)
  have points : Bound 25 8 6 100 := johnson pairs (by decide)
  intro β ps C
  exact tripleLoss (m := 370) points pairs triples (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ps C

theorem case37 : Bound 37 10 8 831 := by
  have triples : Bound 34 10 5 6 := johnson (base 33 (by decide)) (by decide)
  have pairs : Bound 35 10 6 35 := johnson triples (by decide)
  have points : Bound 36 10 7 180 := johnson pairs (by decide)
  intro β ps C
  exact tripleLoss (m := 831) points pairs triples (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ps C

theorem A26_8_7 : UpperBound 26 8 7 370 :=
  fun C v => case26 (List.finRange 26) C rfl v
theorem A27_8_8 : UpperBound 27 8 8 1248 :=
  fun C v => johnson (m := 1248) case26 (by decide) (List.finRange 27) C rfl v
theorem A37_10_8 : UpperBound 37 10 8 831 :=
  fun C v => case37 (List.finRange 37) C rfl v
#print axioms A26_8_7
#print axioms A27_8_8
#print axioms A37_10_8
end Upper
