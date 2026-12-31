import AbelianWalsh.Vec

/-
The two block lemmas: minimal sets of low connectivity, for a translation-invariant submodular
function on a finite abelian 2-group, are cosets of subgroups. Counting is over an explicit list.
-/

namespace AbelianWalsh

/-- A finite abelian group with decidable equality and a repetition-free list of all its elements. -/
class FinAbGroup (G : Type) extends Add G, Zero G, Neg G where
  add_assoc : ∀ a b c : G, a + b + c = a + (b + c)
  add_comm : ∀ a b : G, a + b = b + a
  zero_add : ∀ a : G, 0 + a = a
  add_neg : ∀ a : G, a + -a = 0
  decEq : DecidableEq G
  elems : List G
  nodup : elems.Nodup
  complete : ∀ a : G, a ∈ elems

namespace FinAb
variable {G : Type} [FinAbGroup G]

/-- `x` doubled `m` times, that is, `2^m x`. -/
def dpow : Nat → G → G
  | 0, x => x
  | m + 1, x => dpow m x + dpow m x

/-- Every element has order a power of two. -/
def TwoGroup (G : Type) [FinAbGroup G] : Prop := ∀ x : G, ∃ m, dpow m x = 0

/-- Number of elements of a subset. -/
def size (S : G → Bool) : Nat := (FinAbGroup.elems (G := G)).countP S

/-- Complement. -/
def cpl (S : G → Bool) : G → Bool := fun x => !S x
/-- Intersection. -/
def inter (S T : G → Bool) : G → Bool := fun x => S x && T x
/-- Union. -/
def uni (S T : G → Bool) : G → Bool := fun x => S x || T x
/-- Difference. -/
def diff (S T : G → Bool) : G → Bool := fun x => S x && !T x
/-- Translate by `t`. -/
def tr (t : G) (S : G → Bool) : G → Bool := fun x => S (x + -t)

/-- A subgroup, given by its indicator. -/
structure IsSubgroup (W : G → Bool) : Prop where
  zero : W 0 = true
  add : ∀ x y, W x = true → W y = true → W (x + y) = true
  neg : ∀ x, W x = true → W (-x) = true

/-! ## Group identities -/

theorem add_zero (a : G) : a + 0 = a := by rw [FinAbGroup.add_comm, FinAbGroup.zero_add]

theorem neg_add (a : G) : -a + a = 0 := by rw [FinAbGroup.add_comm, FinAbGroup.add_neg]

theorem add_neg_cancel_right (a b : G) : a + b + -b = a := by
  rw [FinAbGroup.add_assoc, FinAbGroup.add_neg, add_zero]

theorem neg_add_cancel_right (a b : G) : a + -b + b = a := by
  rw [FinAbGroup.add_assoc, neg_add, add_zero]

theorem neg_eq {a b : G} (h : a + b = 0) : -a = b := by
  have k : -a + (a + b) = b := by rw [← FinAbGroup.add_assoc, neg_add, FinAbGroup.zero_add]
  rw [h, add_zero] at k; exact k

theorem neg_neg (a : G) : - -a = a := neg_eq (neg_add a)

theorem add_swap (a b c e : G) : (a + b) + (c + e) = (a + c) + (b + e) := by
  rw [FinAbGroup.add_assoc, FinAbGroup.add_assoc, ← FinAbGroup.add_assoc b c e,
    FinAbGroup.add_comm b c, FinAbGroup.add_assoc c b e]

theorem neg_add_rev (a b : G) : -(a + b) = -a + -b :=
  neg_eq (by rw [add_swap, FinAbGroup.add_neg, FinAbGroup.add_neg, add_zero])

/-! ## Counting -/

/-- A member of a list can be taken out, shortening it by one. -/
theorem take_out {α : Type} [DecidableEq α] (a : α) : ∀ l : List α, a ∈ l →
    ∃ l' : List α, l'.length + 1 = l.length ∧ ∀ x, x ∈ l → x ≠ a → x ∈ l'
  | [], h => absurd h List.not_mem_nil
  | b :: t, h => by
    by_cases e : a = b
    · exact ⟨t, rfl, fun x hx ne => (List.mem_cons.1 hx).resolve_left (fun k => ne (k.trans e.symm))⟩
    · obtain ⟨t', len, mem⟩ := take_out a t ((List.mem_cons.1 h).resolve_left e)
      refine ⟨b :: t', by rw [List.length_cons, List.length_cons, len], fun x hx ne => ?_⟩
      rcases List.mem_cons.1 hx with k | k
      · exact List.mem_cons.2 (.inl k)
      · exact List.mem_cons_of_mem _ (mem x k ne)

theorem nodup_length {α : Type} [DecidableEq α] : ∀ (l1 l2 : List α), l1.Nodup →
    (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, nd, sub => by
    rw [List.nodup_cons] at nd
    obtain ⟨l', len, mem⟩ := take_out a l2 (sub a List.mem_cons_self)
    have ih := nodup_length t l' nd.2 (fun x hx =>
      mem x (sub x (List.mem_cons_of_mem _ hx)) (fun e => nd.1 (e ▸ hx)))
    rw [List.length_cons]; omega

/-- An injection of `S` into `T` bounds the sizes. -/
theorem size_le_of_inj (S T : G → Bool) (f : G → G) (inj : ∀ a b, f a = f b → a = b)
    (h : ∀ x, S x = true → T (f x) = true) : size S ≤ size T := by
  have := FinAbGroup.decEq (G := G)
  unfold size
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have nd : ((FinAbGroup.elems.filter S).map f).Nodup :=
    List.pairwise_map.2 ((List.Pairwise.filter S (FinAbGroup.nodup (G := G))).imp
      (fun ne e => ne (inj _ _ e)))
  have := nodup_length _ (FinAbGroup.elems.filter T) nd (fun x hx => by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
    exact List.mem_filter.2 ⟨FinAbGroup.complete x, e ▸ h y (List.mem_filter.1 hy).2⟩)
  rw [List.length_map] at this
  exact this

theorem size_mono {S T : G → Bool} (h : ∀ x, S x = true → T x = true) : size S ≤ size T :=
  size_le_of_inj S T id (fun _ _ e => e) h

theorem size_tr (t : G) (S : G → Bool) : size (tr t S) = size S := by
  apply Nat.le_antisymm
  · refine size_le_of_inj _ _ (fun x => x + -t) (fun a b e => ?_) (fun _ h => h)
    have := congrArg (· + t) e
    simp only [neg_add_cancel_right] at this; exact this
  · refine size_le_of_inj _ _ (fun x => x + t) (fun a b e => ?_) (fun x h => ?_)
    · have := congrArg (· + -t) e
      simp only [add_neg_cancel_right] at this; exact this
    · show S (x + t + -t) = true
      rw [add_neg_cancel_right]; exact h

theorem size_union_inter (S T : G → Bool) : size (uni S T) + size (inter S T) = size S + size T := by
  unfold size uni inter
  induction FinAbGroup.elems (G := G) with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons]
    cases S a <;> cases T a <;>
      simp only [Bool.or_false, Bool.or_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
        ite_true, ite_false] <;> omega

theorem size_compl (S : G → Bool) : size S + size (cpl S) = (FinAbGroup.elems (G := G)).length := by
  unfold size cpl
  induction FinAbGroup.elems (G := G) with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons]
    cases S a <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem size_diff (S T : G → Bool) : size (diff S T) + size (inter S T) = size S := by
  unfold size diff inter
  induction FinAbGroup.elems (G := G) with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons]
    cases S a <;> cases T a <;>
      simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
        ite_true, ite_false] <;> omega

theorem size_pos {S : G → Bool} : 0 < size S ↔ ∃ x, S x = true := by
  unfold size
  rw [List.countP_pos_iff]
  exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, FinAbGroup.complete a, h⟩⟩

/-- A subset at least as large as a superset is the superset. -/
theorem eq_of_size {S T : G → Bool} (h : ∀ x, S x = true → T x = true) (le : size T ≤ size S) :
    S = T := by
  have := FinAbGroup.decEq (G := G)
  funext x
  cases hS : S x
  · cases hT : T x
    · rfl
    · have l := size_le_of_inj (uni S (fun y => decide (y = x))) T id (fun _ _ e => e) (fun y hy => by
        unfold uni at hy
        rw [Bool.or_eq_true] at hy
        rcases hy with a | a
        · exact h y a
        · show T y = true
          rw [of_decide_eq_true a]; exact hT)
      have u := size_union_inter S (fun y => decide (y = x))
      have i : size (inter S (fun y => decide (y = x))) = 0 := by
        refine Nat.eq_zero_of_not_pos (fun p => ?_)
        obtain ⟨y, hy⟩ := size_pos.1 p
        unfold inter at hy
        rw [Bool.and_eq_true] at hy
        rw [of_decide_eq_true hy.2, hS] at hy
        exact Bool.noConfusion hy.1
      have s : 0 < size (fun y : G => decide (y = x)) := size_pos.2 ⟨x, decide_eq_true rfl⟩
      omega
  · exact (h x hS).symm

/-! ## Cosets -/

/-- A nonempty set disjoint from or equal to each translate is a coset. -/
theorem coset_of_block (X : G → Bool) (a : G) (ha : X a = true)
    (h : ∀ t, (∃ x, X x = true ∧ tr t X x = true) → tr t X = X) :
    IsSubgroup (fun w => X (w + a)) ∧ tr (-a) X = fun w => X (w + a) := by
  have st : ∀ w, X (w + a) = true → ∀ x, X (x + -w) = X x := by
    intro w hw x
    refine congrFun (h w ⟨w + a, hw, ?_⟩) x
    show X (w + a + -w) = true
    rw [FinAbGroup.add_comm w a, add_neg_cancel_right]; exact ha
  refine ⟨⟨?_, fun u v hu hv => ?_, fun u hu => ?_⟩, funext fun x => ?_⟩
  · show X (0 + a) = true
    rw [FinAbGroup.zero_add]; exact ha
  · have := st v hv (u + v + a)
    have e : u + v + a + -v = u + a := by
      rw [FinAbGroup.add_assoc u, FinAbGroup.add_comm v, ← FinAbGroup.add_assoc,
        add_neg_cancel_right]
    rw [e, hu] at this
    exact this.symm
  · have := st u hu a
    rw [ha] at this
    show X (-u + a) = true
    rw [FinAbGroup.add_comm]; exact this
  · show X (x + - -a) = X (x + a)
    rw [neg_neg]

/-- Either `X` is a block, or some translate meets it without being equal to it. -/
theorem block_or (X : G → Bool) :
    (∀ t, (∃ x, X x = true ∧ tr t X x = true) → tr t X = X) ∨
      ∃ t, (∃ x, X x = true ∧ tr t X x = true) ∧ tr t X ≠ X := by
  let meet : G → Bool := fun t => FinAbGroup.elems.any (fun x => X x && tr t X x)
  let same : G → Bool := fun t => FinAbGroup.elems.all (fun x => tr t X x == X x)
  have m : ∀ t, meet t = true ↔ ∃ x, X x = true ∧ tr t X x = true := by
    intro t
    simp only [meet, List.any_eq_true, Bool.and_eq_true]
    exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, FinAbGroup.complete x, h⟩⟩
  have s : ∀ t, same t = true ↔ tr t X = X := by
    intro t
    simp only [same, List.all_eq_true, beq_iff_eq]
    exact ⟨fun h => funext fun x => h x (FinAbGroup.complete x), fun h x _ => congrFun h x⟩
  cases c : FinAbGroup.elems.all (fun t => !meet t || same t)
  · have find : ∀ (p : G → Bool) (l : List G), l.all p = false → ∃ t, ¬ p t = true := by
      intro p l
      induction l with
      | nil => intro h; exact Bool.noConfusion h
      | cons b l ih =>
        intro h
        rw [List.all_cons] at h
        cases hb : p b
        · exact ⟨b, fun k => by rw [hb] at k; exact Bool.noConfusion k⟩
        · rw [hb, Bool.true_and] at h; exact ih h
    obtain ⟨t, ht⟩ := find _ _ c
    cases hm : meet t
    · exact absurd (by rw [hm]; rfl) ht
    · refine .inr ⟨t, (m t).1 hm, fun e => ht ?_⟩
      rw [(s t).2 e, Bool.or_true]
  · refine .inl (fun t ht => (s t).1 ?_)
    have := List.all_eq_true.1 c t (FinAbGroup.complete t)
    rw [(m t).2 ht] at this
    exact this

/-! ## Connectivity functions -/

/-- A symmetric, translation-invariant, submodular function equal to the size on small sets. -/
structure Conn (l : (G → Bool) → Nat) : Prop where
  sub : ∀ X Y, l (inter X Y) + l (uni X Y) ≤ l X + l Y
  compl : ∀ X, l (cpl X) = l X
  inv : ∀ t X, l (tr t X) = l X
  small : ∀ X, size X ≤ 3 → l X = size X

theorem Conn.pos {l : (G → Bool) → Nat} (h : Conn l) (X Y : G → Bool) :
    l (diff X Y) + l (diff Y X) ≤ l X + l Y := by
  have := h.sub X (cpl Y)
  rw [h.compl Y] at this
  have e1 : inter X (cpl Y) = diff X Y := rfl
  have e2 : l (uni X (cpl Y)) = l (diff Y X) := by
    rw [← h.compl (diff Y X)]
    refine congrArg l (funext fun x => ?_)
    show (X x || !Y x) = !(Y x && !X x)
    cases X x <;> cases Y x <;> rfl
  rwa [e1, e2] at this

omit [FinAbGroup G] in
theorem cpl_cpl (X : G → Bool) : cpl (cpl X) = X := funext fun x => Bool.not_not (X x)

/-- Sizes attached to a set and a translate that meets it and differs from it. -/
theorem cards (X : G → Bool) (t : G) (meet : ∃ x, X x = true ∧ tr t X x = true) (ne : tr t X ≠ X) :
    1 ≤ size (inter X (tr t X)) ∧ size (inter X (tr t X)) < size X ∧
    size (diff X (tr t X)) + size (inter X (tr t X)) = size X ∧
    size (diff (tr t X) X) + size (inter X (tr t X)) = size X ∧
    size (uni X (tr t X)) + size (inter X (tr t X)) = 2 * size X := by
  have i1 : 0 < size (inter X (tr t X)) := by
    obtain ⟨x, a, b⟩ := meet
    exact size_pos.2 ⟨x, by unfold inter; rw [a, b]; rfl⟩
  have sub : ∀ x, inter X (tr t X) x = true → X x = true := fun x h => by
    unfold inter at h; rw [Bool.and_eq_true] at h; exact h.1
  have i2 : size (inter X (tr t X)) < size X := by
    refine Nat.lt_of_le_of_ne (size_mono sub) (fun e => ne ?_)
    have e1 := eq_of_size sub (Nat.le_of_eq e.symm)
    have s2 : ∀ x, X x = true → tr t X x = true := fun x h => by
      have k := congrFun e1 x
      unfold inter at k
      rw [h, Bool.true_and] at k; exact k
    exact (eq_of_size s2 (Nat.le_of_eq (size_tr t X))).symm
  have a := size_diff X (tr t X)
  have b := size_diff (tr t X) X
  have c : inter (tr t X) X = inter X (tr t X) := funext fun x => Bool.and_comm _ _
  rw [c, size_tr] at b
  have u := size_union_inter X (tr t X)
  rw [size_tr] at u
  exact ⟨i1, i2, a, b, by omega⟩

/-- **2-separations**: reduces 3-connectivity to subgroups with connectivity one. -/
theorem two_sep {l : (G → Bool) → Nat} (h : Conn l)
    (conn : ∀ X : G → Bool, 1 ≤ size X → 1 ≤ size (cpl X) → 1 ≤ l X)
    (X0 : G → Bool) (h0 : l X0 = 1) (c0 : 2 ≤ size X0) (d0 : 2 ≤ size (cpl X0)) :
    ∃ W : G → Bool, IsSubgroup W ∧ l W = 1 ∧ 4 ≤ size W ∧ 4 ≤ size (cpl W) := by
  have main : ∀ n (X : G → Bool), size X = n → l X = 1 → 2 ≤ size X → 2 ≤ size (cpl X) →
      ∃ W : G → Bool, IsSubgroup W ∧ l W = 1 ∧ 4 ≤ size W ∧ 4 ≤ size (cpl W) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro X hn h1 c1 d1
      have tot := size_compl X
      by_cases half : size (cpl X) < size X
      · exact ih _ (hn ▸ half) (cpl X) rfl (by rw [h.compl, h1]) d1 (by rwa [cpl_cpl])
      have big : 4 ≤ size X := by
        refine Nat.le_of_not_lt (fun q => ?_)
        have := h.small X (by omega); omega
      rcases block_or X with blk | ⟨t, meet, ne⟩
      · obtain ⟨a, ha⟩ := size_pos.1 (show 0 < size X by omega)
        obtain ⟨sg, e⟩ := coset_of_block X a ha blk
        have s := size_tr (-a) X
        have c := size_compl (tr (-a) X)
        refine ⟨_, sg, ?_, ?_, ?_⟩
        · rw [← e, h.inv, h1]
        · rw [← e]; omega
        · rw [← e]; omega
      · obtain ⟨i1, i2, kd, ke, ku⟩ := cards X t meet ne
        have cI := size_compl (inter X (tr t X))
        have cU := size_compl (uni X (tr t X))
        have cD := size_compl (diff X (tr t X))
        have cE := size_compl (diff (tr t X) X)
        by_cases pI : l (inter X (tr t X)) = 1 ∧ 2 ≤ size (inter X (tr t X))
        · exact ih _ (hn ▸ i2) _ rfl pI.1 pI.2 (by omega)
        by_cases pD : l (diff X (tr t X)) = 1 ∧ 2 ≤ size (diff X (tr t X))
        · exact ih (size (diff X (tr t X))) (by omega) _ rfl pD.1 pD.2 (by omega)
        have a1 := h.sub X (tr t X)
        rw [h.inv, h1] at a1
        have a2 := h.pos X (tr t X)
        rw [h.inv, h1] at a2
        have b1 := conn (inter X (tr t X)) (by omega) (by omega)
        have b2 := conn (uni X (tr t X)) (by omega) (by omega)
        have b3 := conn (diff X (tr t X)) (by omega) (by omega)
        have b4 := conn (diff (tr t X) X) (by omega) (by omega)
        have m1 : ¬ 2 ≤ size (inter X (tr t X)) := fun q => pI ⟨by omega, q⟩
        have m2 : ¬ 2 ≤ size (diff X (tr t X)) := fun q => pD ⟨by omega, q⟩
        exfalso
        omega
  exact main _ X0 rfl h0 c0 d0

/-- **3-separations**, any finite abelian group: with no 4-element set of connectivity two, reduces to
subgroups of order at least five. -/
theorem three_sep {l : (G → Bool) → Nat} (h : Conn l)
    (conn : ∀ X : G → Bool, 2 ≤ size X → 2 ≤ size (cpl X) → 2 ≤ l X)
    (noquad : ∀ X : G → Bool, size X = 4 → l X ≠ 2)
    (X0 : G → Bool) (h0 : l X0 = 2) (c0 : 4 ≤ size X0) (d0 : 4 ≤ size (cpl X0)) :
    ∃ W : G → Bool, IsSubgroup W ∧ l W = 2 ∧ 5 ≤ size W ∧ 5 ≤ size (cpl W) := by
  have main : ∀ n (X : G → Bool), size X = n → l X = 2 → 4 ≤ size X → 4 ≤ size (cpl X) →
      ∃ W : G → Bool, IsSubgroup W ∧ l W = 2 ∧ 5 ≤ size W ∧ 5 ≤ size (cpl W) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro X hn h1 c1 d1
      have tot := size_compl X
      by_cases half : size (cpl X) < size X
      · exact ih _ (hn ▸ half) (cpl X) rfl (by rw [h.compl, h1]) d1 (by rwa [cpl_cpl])
      have big : 5 ≤ size X := by
        refine Nat.le_of_not_lt (fun q => ?_)
        exact noquad X (by omega) h1
      rcases block_or X with blk | ⟨t, meet, ne⟩
      · obtain ⟨a, ha⟩ := size_pos.1 (show 0 < size X by omega)
        obtain ⟨sg, e⟩ := coset_of_block X a ha blk
        have s := size_tr (-a) X
        have c := size_compl (tr (-a) X)
        refine ⟨_, sg, ?_, ?_, ?_⟩
        · rw [← e, h.inv, h1]
        · rw [← e]; omega
        · rw [← e]; omega
      · obtain ⟨i1, i2, kd, ke, ku⟩ := cards X t meet ne
        have cI := size_compl (inter X (tr t X))
        have cU := size_compl (uni X (tr t X))
        have cD := size_compl (diff X (tr t X))
        have cE := size_compl (diff (tr t X) X)
        have a1 := h.sub X (tr t X)
        rw [h.inv, h1] at a1
        have a2 := h.pos X (tr t X)
        rw [h.inv, h1] at a2
        by_cases pI : l (inter X (tr t X)) = 2 ∧ 4 ≤ size (inter X (tr t X))
        · exact ih _ (hn ▸ i2) _ rfl pI.1 pI.2 (by omega)
        by_cases pD : l (diff X (tr t X)) = 2 ∧ 4 ≤ size (diff X (tr t X))
        · exact ih (size (diff X (tr t X))) (by omega) _ rfl pD.1 pD.2 (by omega)
        have cap : size (inter X (tr t X)) ≤ 2 := by
          refine Nat.le_of_not_lt (fun large => ?_)
          have b1 := conn (inter X (tr t X)) (by omega) (by omega)
          have b2 := conn (uni X (tr t X)) (by omega) (by omega)
          have m1 : ¬ 4 ≤ size (inter X (tr t X)) := fun q => pI ⟨by omega, q⟩
          have := h.small (inter X (tr t X)) (by omega)
          omega
        have b3 := conn (diff X (tr t X)) (by omega) (by omega)
        have b4 := conn (diff (tr t X) X) (by omega) (by omega)
        have m2 : ¬ 4 ≤ size (diff X (tr t X)) := fun q => pD ⟨by omega, q⟩
        have := h.small (diff X (tr t X)) (by omega)
        exfalso
        omega
  exact main _ X0 rfl h0 c0 d0

/-! ## Orders in a 2-group -/

/-- In a finite abelian 2-group every subgroup has order a power of two. -/
theorem subgroup_size_pow (two : TwoGroup G) (W : G → Bool) (hW : IsSubgroup W) :
    ∃ m, size W = 2 ^ m := by
  have := FinAbGroup.decEq (G := G)
  have grow : ∀ n (K : G → Bool), IsSubgroup K → (∀ x, K x = true → W x = true) →
      (∃ j, size K = 2 ^ j) → size W - size K = n → ∃ m, size W = 2 ^ m := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro K hK sub pow hn
      cases out : FinAbGroup.elems.any (fun x => W x && !K x)
      · have e : K = W := eq_of_size sub (size_mono (fun x hx => by
          cases hk : K x
          · have : FinAbGroup.elems.any (fun x => W x && !K x) = true :=
              List.any_eq_true.2 ⟨x, FinAbGroup.complete x, by rw [hx, hk]; rfl⟩
            rw [out] at this; exact Bool.noConfusion this
          · rfl))
        rw [← e]; exact pow
      obtain ⟨x, _, hx⟩ := List.any_eq_true.1 out
      rw [Bool.and_eq_true] at hx
      have hxW : W x = true := hx.1
      have hxK : K x = false := by
        cases hk : K x
        · rfl
        · rw [hk] at hx; exact Bool.noConfusion hx.2
      -- an element of `W` outside `K` whose double lies in `K`
      have half : ∀ m (z : G), W z = true → K z = false → K (dpow m z) = true →
          ∃ y, W y = true ∧ K y = false ∧ K (y + y) = true := by
        intro m
        induction m with
        | zero =>
          intro z _ zk h
          change K z = true at h
          rw [zk] at h; exact Bool.noConfusion h
        | succ m ihm =>
          intro z zw zk h
          have dw : ∀ m, W (dpow m z) = true := by
            intro m
            induction m with
            | zero => exact zw
            | succ m im => exact hW.add _ _ im im
          cases c : K (dpow m z)
          · exact ⟨_, dw m, c, h⟩
          · exact ihm z zw zk c
      obtain ⟨m, hm⟩ := two x
      obtain ⟨y, yW, yK, yy⟩ := half m x hxW hxK (by rw [hm]; exact hK.zero)
      let K' : G → Bool := uni K (tr y K)
      have mem : ∀ z, K' z = true ↔ K z = true ∨ K (z + -y) = true := fun z => by
        show (K z || K (z + -y)) = true ↔ _
        rw [Bool.or_eq_true]
      have lower : ∀ a, K (a + -y) = true → K (-a + -y) = true := by
        intro a ha
        have h1 := hK.add _ _ (hK.neg _ ha) (hK.neg _ yy)
        have e : -(a + -y) + -(y + y) = -a + -y := by
          rw [neg_add_rev, neg_neg, neg_add_rev, add_swap, FinAbGroup.add_neg, add_zero]
        rwa [e] at h1
      have sg : IsSubgroup K' := by
        refine ⟨(mem _).2 (.inl hK.zero), fun a b ha hb => (mem _).2 ?_, fun a ha => (mem _).2 ?_⟩
        · rcases (mem _).1 ha with p | p <;> rcases (mem _).1 hb with q | q
          · exact .inl (hK.add _ _ p q)
          · refine .inr ?_
            rw [FinAbGroup.add_assoc]; exact hK.add _ _ p q
          · refine .inr ?_
            have e : a + b + -y = (a + -y) + b := by
              rw [FinAbGroup.add_assoc, FinAbGroup.add_comm b, ← FinAbGroup.add_assoc]
            rw [e]; exact hK.add _ _ p q
          · refine .inl ?_
            have h1 := hK.add _ _ (hK.add _ _ p q) yy
            have e : (a + -y) + (b + -y) + (y + y) = a + b := by
              rw [add_swap a, FinAbGroup.add_assoc, add_swap (-y), neg_add, FinAbGroup.zero_add,
                add_zero]
            rwa [e] at h1
        · rcases (mem _).1 ha with p | p
          · exact .inl (hK.neg _ p)
          · exact .inr (lower a p)
      obtain ⟨j, hj⟩ := pow
      have disj : size (inter K (tr y K)) = 0 := by
        refine Nat.eq_zero_of_not_pos (fun p => ?_)
        obtain ⟨z, hz⟩ := size_pos.1 p
        unfold inter tr at hz
        rw [Bool.and_eq_true] at hz
        have h1 := hK.add _ _ hz.1 (hK.neg _ hz.2)
        have e : z + -(z + -y) = y := by
          rw [neg_add_rev, neg_neg, ← FinAbGroup.add_assoc, FinAbGroup.add_neg, FinAbGroup.zero_add]
        rw [e, yK] at h1; exact Bool.noConfusion h1
      have s2 : size K' = 2 * size K := by
        have u := size_union_inter K (tr y K)
        rw [disj, size_tr] at u
        show size (uni K (tr y K)) = 2 * size K
        omega
      have sub' : ∀ z, K' z = true → W z = true := by
        intro z hz
        rcases (mem _).1 hz with p | p
        · exact sub _ p
        · have := hW.add _ _ (sub _ p) yW
          rwa [neg_add_cancel_right] at this
      have p0 : 0 < 2 ^ j := Nat.pow_pos (by decide)
      have le := size_mono sub'
      exact ih (size W - size K') (by omega) K' sg sub'
        ⟨j + 1, by rw [s2, hj, Nat.pow_succ, Nat.mul_comm]⟩ rfl
  let K0 : G → Bool := fun x => decide (x = 0)
  have k0 : ∀ x, K0 x = true ↔ x = 0 := fun x => decide_eq_true_iff
  have sg0 : IsSubgroup K0 :=
    ⟨(k0 _).2 rfl, fun a b ha hb => (k0 _).2 (by rw [(k0 _).1 ha, (k0 _).1 hb, add_zero]),
      fun a ha => (k0 _).2 (by
        rw [(k0 _).1 ha]; exact neg_eq (add_zero 0))⟩
  have one : size K0 = 1 := by
    have cnt : ∀ l : List G, l.Nodup → (0 : G) ∈ l → l.countP K0 = 1 := by
      intro l nd mz
      induction l with
      | nil => exact absurd mz List.not_mem_nil
      | cons a t ih =>
        rw [List.nodup_cons] at nd
        rw [List.countP_cons]
        by_cases e : a = 0
        · have none : ∀ l : List G, (0 : G) ∉ l → l.countP K0 = 0 := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons b l ihl =>
              intro h
              have f : K0 b = false := decide_eq_false (fun k => h (List.mem_cons.2 (.inl k.symm)))
              rw [List.countP_cons, f, ihl (fun k => h (List.mem_cons_of_mem _ k))]
              rfl
          rw [none t (e ▸ nd.1), (k0 a).2 e]; rfl
        · have f : K0 a = false := decide_eq_false e
          rw [f]
          rcases List.mem_cons.1 mz with h | h
          · exact absurd h.symm e
          · rw [ih nd.2 h]; rfl
    exact cnt _ FinAbGroup.nodup (FinAbGroup.complete 0)
  exact grow _ K0 sg0 (fun x hx => by rw [(k0 x).1 hx]; exact hW.zero) ⟨0, one⟩ rfl

/-- **3-separations in a finite abelian 2-group**: the subgroup and its complement have order at least
eight. -/
theorem three_sep_two {l : (G → Bool) → Nat} (two : TwoGroup G) (h : Conn l)
    (conn : ∀ X : G → Bool, 2 ≤ size X → 2 ≤ size (cpl X) → 2 ≤ l X)
    (noquad : ∀ X : G → Bool, size X = 4 → l X ≠ 2)
    (X0 : G → Bool) (h0 : l X0 = 2) (c0 : 4 ≤ size X0) (d0 : 4 ≤ size (cpl X0)) :
    ∃ W : G → Bool, IsSubgroup W ∧ l W = 2 ∧ 8 ≤ size W ∧ 8 ≤ size (cpl W) := by
  obtain ⟨W, sg, h2, big, co⟩ := three_sep h conn noquad X0 h0 c0 d0
  obtain ⟨m, hm⟩ := subgroup_size_pow two W sg
  obtain ⟨n, hn⟩ := subgroup_size_pow two (fun _ => true) ⟨rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  have all : size (fun _ : G => true) = (FinAbGroup.elems (G := G)).length := by
    unfold size
    exact List.countP_eq_length.2 (fun _ _ => rfl)
  have c := size_compl W
  have m3 : 3 ≤ m := by
    refine Nat.le_of_not_lt (fun q => ?_)
    have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt_succ q)
    omega
  have p8 : 8 ≤ size W := by
    rw [hm]; exact Nat.pow_le_pow_right (n := 2) (by decide) m3
  have mn : m < n := by
    refine Nat.lt_of_not_le (fun q => ?_)
    have := Nat.pow_le_pow_right (n := 2) (by decide) q
    omega
  have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt mn)
  rw [Nat.pow_succ] at this
  exact ⟨W, sg, h2, p8, by omega⟩

end FinAb

/-! ## The elementary abelian case -/

/-- All vectors of `F_2^k`. -/
def allVectors : (k : Nat) → List (V k)
  | 0 => [()]
  | k + 1 => (allVectors k).map (cons false) ++ (allVectors k).map (cons true)

theorem mem_allVectors {k : Nat} (x : V k) : x ∈ allVectors k := by
  induction k with
  | zero => exact List.mem_cons_self
  | succ k ih =>
    rw [← cons_head_tail x]
    unfold allVectors
    rw [List.mem_append]
    cases head x
    · exact .inl (List.mem_map.2 ⟨_, ih _, rfl⟩)
    · exact .inr (List.mem_map.2 ⟨_, ih _, rfl⟩)

theorem nodup_allVectors (k : Nat) : (allVectors k).Nodup := by
  induction k with
  | zero => exact List.pairwise_singleton _ _
  | succ k ih =>
    have inj : ∀ b : Bool, ((allVectors k).map (cons b)).Nodup := fun b =>
      List.pairwise_map.2 (ih.imp (fun {x y} ne e => by
        have t : x = y := congrArg tail e
        exact ne t))
    refine List.nodup_append.2 ⟨inj _, inj _, fun a ha b hb e => ?_⟩
    obtain ⟨x, _, ex⟩ := List.mem_map.1 ha
    obtain ⟨y, _, ey⟩ := List.mem_map.1 hb
    rw [← ex, ← ey] at e
    exact Bool.noConfusion (congrArg head e : false = true)

/-- `F_2^k` as a finite abelian group. -/
instance (k : Nat) : FinAbGroup (V k) :=
  { neg := fun x => x, add_assoc := AbelianWalsh.add_assoc, add_comm := AbelianWalsh.add_comm,
    zero_add := AbelianWalsh.zero_add, add_neg := AbelianWalsh.add_self, decEq := decEqV k,
    elems := allVectors k, nodup := nodup_allVectors k, complete := mem_allVectors }

/-- `F_2^k` is a 2-group, so both block lemmas apply to it. -/
theorem twoGroup_V (k : Nat) : FinAb.TwoGroup (V k) := fun x => ⟨1, AbelianWalsh.add_self x⟩

end AbelianWalsh
