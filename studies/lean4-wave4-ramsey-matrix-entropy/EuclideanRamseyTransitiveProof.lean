import Mathlib

namespace OAI

namespace EuclideanRamsey

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Congruent {s d D : ℕ} (a : Fin s → Space d) (b : Fin s → Space D) : Prop :=
  ∀ i j, dist (b i) (b j) = dist (a i) (a j)

def Ramsey {s d : ℕ} (a : Fin s → Space d) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
    ∀ c : Space D → Fin r, ∃ b : Fin s → Space D,
      Congruent a b ∧ ∃ k : Fin r, ∀ i, c (b i) = k

namespace TransitiveConsequence

-- uncompiled_source
-- Source: upstream ComparatorChallenges/EuclideanRamseyTransitive.lean
-- Begin orbit kernel
namespace OrbitWords

open Equiv
variable {X Y A T U V Z B : Type}

/-- A fixed letter or one active occurrence. -/
def read (e : T → X → A) (p : A ⊕ T) (x : X) : A :=
  p.elim id (fun t => e t x)

def cost (w : T → ℕ) (p : A ⊕ T) : ℕ :=
  p.elim (fun _ => 0) w

def marks (p : A ⊕ T) := cost (fun _ => 1) p

def Fixed (e : T → X → A) (R : X → X → Prop) (b : ℕ) : Prop :=
  ∀ (C : Type) [Finite C], ∃ (I : Type) (_ : Fintype I),
    ∀ c : (I → A) → C, ∃ p : I → A ⊕ T,
      (∑ i, marks (p i)) = b ∧
      ∀ x y, R x y → c (fun i => read e (p i) x) = c (fun i => read e (p i) y)

def Power (e : T → X → A) (R : X → X → Prop) : Prop :=
  ∃ b, 0 < b ∧ Fixed e R b

def slotsRead (e : T → X → A) {L : Type} (p : A ⊕ (L × T)) (x : L → X) : A :=
  p.elim id (fun t => e t.2 (x t.1))

/-- Profiles are chosen before any coloring. A weighted test keeps track of
the number of active places contributed by each of the slots. -/
lemma slots [Finite X] [Finite A] {e : T → X → A} {R : X → X → Prop} {b : ℕ}
    (h : Fixed e R b) {L : Type} [Finite L] (s : Finset L) :
    ∀ (C : Type) [Finite C], ∃ (I : Type) (_ : Fintype I),
      ∀ c : (I → A) → C, ∃ p : I → A ⊕ (L × T),
        (∀ w : L → ℕ, (∑ i, cost (fun t => w t.1) (p i)) = (∑ l ∈ s, w l) * b) ∧
        ∀ x y : L → X, (∀ l, R (x l) (y l)) →
          c (fun i => slotsRead e (p i) x) = c (fun i => slotsRead e (p i) y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro C _
    refine ⟨Empty, inferInstance, fun c => ⟨Empty.elim, by simp, ?_⟩⟩
    intro x y _
    exact congrArg c (funext fun i => Empty.elim i)
  | @insert l s hl ih =>
    intro C _
    obtain ⟨I, hi, first⟩ := h ((L → X) → C)
    obtain ⟨J, hj, rest⟩ := ih ((I → A) → C)
    refine ⟨I ⊕ J, inferInstance, ?_⟩
    intro c
    obtain ⟨q, hq, hqc⟩ := rest (fun v u => c (Sum.elim u v))
    obtain ⟨p, hp, hpc⟩ := first (fun u x =>
      c (Sum.elim u (fun j => slotsRead e (q j) x)))
    let r : I → A ⊕ (L × T) := fun i => (p i).map id (fun t => (l,t))
    refine ⟨Sum.elim r q, ?_, ?_⟩
    · intro w
      rw [Fintype.sum_sum_type, Finset.sum_insert hl, add_mul]
      simp only [Sum.elim_inl, Sum.elim_inr, hq w]
      congr 1
      rw [← hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold r
      cases p i <;> simp [marks, cost]
    · intro x y hxy
      have expand : ∀ z : L → X,
          (fun i => slotsRead e (Sum.elim r q i) z) =
            Sum.elim (fun i => read e (p i) (z l)) (fun j => slotsRead e (q j) z) := by
        intro z
        funext i
        cases i with
        | inr => rfl
        | inl i =>
          simp only [Sum.elim_inl, r]
          cases p i <;> rfl
      rw [expand x, expand y]
      exact (congrFun (hpc _ _ (hxy l)) x).trans
        (congrFun (hqc x y hxy) (fun i => read e (p i) (y l)))

/-- Substitute one orbit word per outer position. Each resulting letter
may itself be a block. The relation can be checked before or after lifting. -/
lemma blocks [Finite Y] [Finite A]
    {e : T → Y → A} {S : Y → Y → Prop} (hi : Power e S)
    {f : U → X → B} {R : X → X → Prop} (ho : Power f R)
    {D K : Type} [Fintype K] {g : V → Z → D} {Q : Z → Z → Prop}
    (proj : Z → X) (rep : B → Y) (lift : U → Z → Y)
    (hrep : ∀ a, S (rep a) (rep a))
    (hlift : ∀ u z, S (lift u z) (rep (f u (proj z))))
    (hQ : ∀ z z', Q z z' → R (proj z) (proj z') ∨ ∀ u, S (lift u z) (lift u z'))
    (flat : A → K → D) (term : T → U → K → D ⊕ V)
    (he : ∀ t u k z, read g (term t u k) z = flat (e t (lift u z)) k)
    (d : ℕ) (hd : 0 < d) (hc : ∀ t u, (∑ k, marks (term t u k)) = d) :
    Power g Q := by
  classical
  obtain ⟨b, hb, inner⟩ := hi
  obtain ⟨a, ha, outer⟩ := ho
  refine ⟨d * (a * b), by positivity, ?_⟩
  intro C _
  obtain ⟨L, hL, out⟩ := outer C
  obtain ⟨I, hI, ins⟩ := slots inner (Finset.univ : Finset L) C
  refine ⟨I × K, inferInstance, ?_⟩
  intro c
  let col : (I → A) → C := fun v => c (fun p => flat (v p.1) p.2)
  obtain ⟨p, hp, hpcol⟩ := ins col
  let color : (L → Y) → C := fun x => col (fun i => slotsRead e (p i) x)
  obtain ⟨q, hq, hqcol⟩ := out (fun x => color (fun l => rep (x l)))
  let embed : Z → L → Y := fun z l => (q l).elim rep (fun u => lift u z)
  let build : A ⊕ (L × T) → K → D ⊕ V := fun w k =>
    w.elim (fun v => Sum.inl (flat v k)) (fun t =>
      (q t.1).elim (fun v => Sum.inl (flat (e t.2 (rep v)) k)) (fun u => term t.2 u k))
  refine ⟨fun v => build (p v.1) v.2, ?_, ?_⟩
  · have aux (w : A ⊕ (L × T)) :
        (∑ k, marks (build w k)) = d * cost (fun t => marks (q t.1)) w := by
      rcases w with v | ⟨l,t⟩
      · simp [build, marks, cost]
      · cases h : q l with
        | inl => simp [build, h, marks, cost]
        | inr u =>
          simpa [build, h, marks, cost] using hc t u
    rw [Fintype.sum_prod_type]
    simp only [aux, ← Finset.mul_sum, hp (fun l => marks (q l)), hq]
  · have expand (z : Z) :
        c (fun v : I × K => read g (build (p v.1) v.2) z) = color (embed z) := by
      apply congrArg c
      funext v
      rcases v with ⟨i,k⟩
      change read g (build (p i) k) z = flat (slotsRead e (p i) (embed z)) k
      rcases p i with a' | ⟨l,t⟩
      · rfl
      · simp only [build, slotsRead, embed, Sum.elim_inr]
        cases q l with
        | inl => rfl
        | inr u => exact he t u k z
    have pull (z : Z) :
        color (embed z) = color (fun l => rep (read f (q l) (proj z))) := by
      apply hpcol
      intro l
      unfold embed
      cases q l with
      | inl v => exact hrep v
      | inr u => exact hlift u z
    intro z z' hz
    rw [expand z, expand z']
    rcases hQ z z' hz with h | h
    · rw [pull z, pull z']
      exact hqcol _ _ h
    · apply hpcol
      intro l
      unfold embed
      cases q l with
      | inl v => exact hrep v
      | inr u => exact h u

lemma compose [Finite Y]
    {e : T → Y → Y} {S : Y → Y → Prop} (hi : Power e S)
    {f : U → X → B} {R : X → X → Prop} (ho : Power f R)
    {g : V → Z → Y} {Q : Z → Z → Prop}
    (proj : Z → X) (rep : B → Y) (lift : U → Z → Y)
    (hrep : ∀ a, S (rep a) (rep a))
    (hlift : ∀ u z, S (lift u z) (rep (f u (proj z))))
    (hQ : ∀ z z', Q z z' → R (proj z) (proj z') ∨ ∀ u, S (lift u z) (lift u z'))
    (op : T → U → V) (he : ∀ t u z, g (op t u) z = e t (lift u z)) :
    Power g Q :=
  blocks hi ho proj rep lift hrep hlift hQ (fun y (_ : Unit) => y)
    (fun t u _ => Sum.inr (op t u)) (fun t u _ z => he t u z)
    1 (by decide) (by simp [marks, cost])


def Regular (op : T → T → T) := Power op (fun _ _ => True)

def orbit (e : T → X → X) (x y : X) : Prop := ∃ t, x = e t y

lemma trivialPower (e : T → X → X) (t : T) : Power e Eq := by
  refine ⟨1, by decide, ?_⟩
  intro C _
  exact ⟨Unit, inferInstance, fun _ => ⟨fun _ => Sum.inr t, by simp [marks, cost],
    fun _ _ h => by cases h; rfl⟩⟩

lemma changeRel {e : T → X → A} {R S : X → X → Prop} (h : Power e R)
    (test : ∀ (C : Type) (c : X → C), (∀ x y, R x y → c x = c y) →
      ∀ x y, S x y → c x = c y) : Power e S := by
  obtain ⟨b, hb, fixed⟩ := h
  refine ⟨b, hb, ?_⟩
  intro C _
  obtain ⟨I, fi, step⟩ := fixed C
  refine ⟨I, fi, fun c => ?_⟩
  obtain ⟨p, hp, eq⟩ := step c
  exact ⟨p, hp, test C (fun x => c (fun i => read e (p i) x)) eq⟩

lemma allActions [Finite X] {op : T → T → T} (reg : Regular op)
    (e : T → X → X) (one : T) (eid : ∀ x, e one x = x)
    (emul : ∀ u v x, e (op u v) x = e u (e v x)) : Power e (orbit e) := by
  classical
  letI := Fintype.ofFinite X
  let rel (s : Finset X) (x y : X) :=
    x = y ∨ ∃ a ∈ s, ∃ u v, x = e u a ∧ y = e v a
  have single (a : X) : Power e (rel {a}) := by
    obtain ⟨b, hb, fix⟩ := reg
    refine ⟨b, hb, ?_⟩
    intro C _
    obtain ⟨I, fi, step⟩ := fix C
    refine ⟨I, fi, fun c => ?_⟩
    obtain ⟨p, hp, eq⟩ := step (fun w => c (fun i => e (w i) a))
    let q := fun i => (p i).map (fun t => e t a) id
    refine ⟨q, ?_, ?_⟩
    · rw [← hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold q
      cases p i <;> rfl
    · have aux (u : T) : (fun i => read e (q i) (e u a)) =
          (fun i => e (read op (p i) u) a) := by
        funext i
        unfold q
        cases p i with
        | inl => rfl
        | inr t => exact (emul t u a).symm
      rintro x y (rfl | ⟨z,hz,u,v,rfl,rfl⟩)
      · rfl
      obtain rfl := Finset.mem_singleton.mp hz
      rw [aux, aux]
      exact eq u v trivial
  have many (s : Finset X) : Power e (rel s) := by
    induction s using Finset.induction_on with
    | empty => simpa [rel] using trivialPower e one
    | @insert a s _ ih =>
      refine compose ih (single a) id id e (fun x => Or.inl rfl)
        (fun u z => Or.inl rfl) ?_ op emul
      rintro x y (rfl | ⟨z,hz,u,v,rfl,rfl⟩)
      · exact Or.inl (Or.inl rfl)
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact Or.inl (Or.inr ⟨_, Finset.mem_singleton_self _, u, v, rfl, rfl⟩)
      · exact Or.inr fun t => Or.inr ⟨z,h,op t u,op t v,
          (emul t u z).symm,(emul t v z).symm⟩
  apply changeRel (many Finset.univ)
  rintro C c h x y ⟨u,rfl⟩
  exact h _ _ (Or.inr ⟨y,Finset.mem_univ _,u,one,rfl,(eid y).symm⟩)

def flipOp (t u : Bool) : Bool := if t then !u else u

lemma flipRegular : Regular flipOp := by
  classical
  refine ⟨2, by decide, ?_⟩
  intro C _
  letI := Fintype.ofFinite C
  let I := Fin (Fintype.card C + 1)
  refine ⟨I, inferInstance, ?_⟩
  intro c
  let w (i j : I) := if j = i then true else false
  obtain ⟨i,j,hn,hc⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (w i))
    (by simp [I])
  let p : I → Bool ⊕ Bool := fun k =>
    if k = i then .inr false else if k = j then .inr true else .inl false
  refine ⟨p, ?_, ?_⟩
  · have wt (k : I) : marks (p k) =
        (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
      by_cases a : k = i
      · subst k
        simp [p, hn, marks, cost]
      · by_cases b : k = j
        · subst k
          simp [p, a, marks, cost]
        · simp [p, a, b, marks, cost]
    simp [wt, Finset.sum_add_distrib]
  · have a : (fun k => read flipOp (p k) true) = w i := by
      funext k
      by_cases h : k = i
      · subst k
        simp [p,w,hn,read,flipOp]
      · by_cases g : k = j
        · subst k
          simp [p,w,h,read,flipOp]
        · simp [p,w,h,g,read,flipOp]
    have b : (fun k => read flipOp (p k) false) = w j := by
      funext k
      by_cases h : k = i
      · subst k
        simp [p,w,hn,read,flipOp]
      · by_cases g : k = j
        · subst k
          simp [p,w,h,read,flipOp]
        · simp [p,w,h,g,read,flipOp]
    intro x y _
    cases x <;> cases y <;> simp only [a,b] <;> first | rfl | exact hc | exact hc.symm

variable {K M : Type}

abbrev PairW (K M : Type) := (K → M) × (K → M)
abbrev Moves (K : Type) := Perm K × Perm K

def sides (t : Moves K) (x : PairW K M) : PairW K M :=
  (x.1 ∘ t.1.symm, x.2 ∘ t.2.symm)

def turn (u : Bool) (x : PairW K M) := if u then x.swap else x

def move (t : Moves K × Bool) (x : PairW K M) := sides t.1 (turn t.2 x)

lemma pairPower [Finite K] [Finite M] (reg : Regular (fun u v : Perm K => u * v)) :
    Power (@move K M) (orbit move) := by
  let l (t : Perm K) (x : PairW K M) : PairW K M := (x.1 ∘ t.symm, x.2)
  let r (t : Perm K) (x : PairW K M) : PairW K M := (x.1, x.2 ∘ t.symm)
  have pl := allActions reg l 1 (fun _ => rfl) (fun _ _ _ => rfl)
  have pr := allActions reg r 1 (fun _ => rfl) (fun _ _ _ => rfl)
  have ps : Power (@sides K M) (fun x y => orbit l x y ∨ orbit r x y) := by
    refine compose pl pr id id r (fun x => ⟨1,rfl⟩) (fun t x => ⟨1,rfl⟩)
      ?_ Prod.mk (fun _ _ _ => rfl)
    rintro x y (⟨t,rfl⟩|h)
    · exact Or.inr (fun _ => ⟨t,rfl⟩)
    · exact Or.inl h
  have both : Power (@sides K M) (orbit sides) := by
    apply changeRel ps
    rintro C c h x y ⟨⟨u,v⟩,rfl⟩
    exact (h _ (r v y) (Or.inl ⟨u,rfl⟩)).trans (h _ y (Or.inr ⟨v,rfl⟩))
  have pt := allActions flipRegular (@turn K M) false (fun _ => rfl)
    (by intro u v x; cases u <;> cases v <;> rfl)
  have full : Power (@move K M) (fun x y => orbit sides x y ∨ orbit turn x y) := by
    refine compose both pt id id turn (fun _ => ⟨(1,1),rfl⟩)
      (fun _ _ => ⟨(1,1),rfl⟩) ?_ Prod.mk (fun _ _ _ => rfl)
    rintro x y (⟨t,rfl⟩|h)
    · right
      intro u
      cases u
      · exact ⟨t,rfl⟩
      · exact ⟨t.swap,rfl⟩
    · exact Or.inl h
  apply changeRel full
  rintro C c h x y ⟨⟨t,u⟩,rfl⟩
  exact (h _ (turn u y) (Or.inl ⟨t,rfl⟩)).trans (h _ y (Or.inr ⟨u,rfl⟩))


section Split
variable [DecidableEq M]

abbrev Rest (a : M) := {i : M // i ≠ a}

def paint (a : M) (s : Finset M) (i : M) : M := if i ∈ s then i else a

def tmpl (w : M → M) := Power (fun j (π : Perm M) => w (π j)) (fun _ _ => True)

def del (a : M) (w : M → M) (π : Perm M) (j : M) (k : Rest a) :=
  w (π (swap a j k.val))

def extra (a b : M) (w : M → M) (i : M) (k : Rest a) :=
  if k.val = b then w i else w k.val

def double (a b : M) (w : M → M) (j : M) (π : Perm M) : PairW (Rest a) M :=
  (del a w π j, extra a b w (π j))

/-- Relabel the omitted position by a point of the same color. -/
lemma del_eq (a : M) (w : M → M) (π : Perm M) (j i : M) (h : w (π j) = w i) :
    ∃ t : Perm (Rest a), del a w π j = (del a w 1 i) ∘ t.symm := by
  let τ := swap a i * swap (π j) i * π * swap a j
  have ha : τ a = a := by simp [τ]
  have ht (x : M) : τ x ≠ a ↔ x ≠ a := by
    rw [← ha, τ.injective.ne_iff, ha]
  refine ⟨(τ.subtypePerm (p := fun x => x ≠ a) ht).symm, ?_⟩
  funext k
  change w (π (swap a j k.val)) = w (swap a i (τ k.val))
  have inv (x : M) : w (swap (π j) i x) = w x := by
    by_cases h₁ : x = π j
    · subst x
      rw [swap_apply_left,h]
    by_cases h₂ : x = i
    · subst x
      rw [swap_apply_right,h]
    rw [swap_apply_of_ne_of_ne h₁ h₂]
  simp only [τ, Perm.mul_apply, swap_apply_self, inv]

lemma double_orbit (a b : M) (s : Finset M) (hb : b ∉ s) (hne : b ≠ a)
    (j : M) (π : Perm M) :
    let w := paint a (insert b s)
    orbit move (double a b w j π) (double a b w (paint a s (π j)) 1) := by
  intro w
  have wa : w a = a := by simp [w,paint]
  have wb : w b = b := by simp [w,paint]
  by_cases h : π j = b
  · have old : paint a s (π j) = a := by simp [paint,h,hb]
    rw [old]
    obtain ⟨t,ht⟩ := del_eq a w π j b (by rw [h])
    have e₁ : del a w 1 b = extra a b w a := by
      funext k
      simp only [del, Perm.one_apply, extra, swap_apply_def, if_neg k.property]
      split <;> rfl
    have e₂ : extra a b w (π j) = del a w 1 a := by
      funext k
      simp only [extra, del, Perm.one_apply, swap_self, Equiv.refl_apply, h]
      split
      · rename_i hk
        rw [hk]
      · rfl
    rw [e₁] at ht
    exact ⟨((t,1),true),Prod.ext ht e₂⟩
  · have same : w (π j) = w (paint a s (π j)) := by
      by_cases hm : π j ∈ s
      · simp [paint,hm]
      · rw [show paint a s (π j) = a from if_neg hm, wa]
        simp [w,paint,h,hm]
    obtain ⟨t,ht⟩ := del_eq a w π j _ same
    have he : extra a b w (π j) = extra a b w (paint a s (π j)) := by
      funext k
      simp only [extra,same]
    exact ⟨((t,1),false),Prod.ext ht he⟩

def flat (x : PairW K M) : K ⊕ K → M := Sum.elim x.1 x.2

def letters (a b : M) (w : M → M) (j : M) : PairW (Rest a) (M ⊕ M) :=
  (fun k => .inr (swap a j k.val),
   fun k => if k.val = b then .inr j else .inl (w k.val))

lemma flatten_read (a b : M) (w : M → M) (j : M) (π : Perm M)
    (t : Moves (Rest a) × Bool) (k : Rest a ⊕ Rest a) :
    read (fun v (σ : Perm M) => w (σ v)) (flat (move t (letters a b w j)) k) π =
      flat (move t (double a b w j π)) k := by
  rcases t with ⟨⟨u,v⟩,s⟩
  cases s <;> cases k <;>
    simp [flat, move, sides, turn, double, del, extra, letters, read] <;>
    split <;> rfl

lemma moved_sum [Fintype K] (p : PairW K (M ⊕ M)) (t : Moves K × Bool) :
    (∑ k, marks (flat (move t p) k)) = ∑ k, marks (flat p k) := by
  rcases t with ⟨⟨u,v⟩,s⟩
  have aux (t : Perm K) (f : K → M ⊕ M) :
      (∑ k, marks (f (t.symm k))) = ∑ k, marks (f k) :=
    Equiv.sum_comp t.symm (fun k => marks (f k))
  cases s <;> simp [flat, move, sides, turn, Fintype.sum_sum_type, aux, add_comm]

lemma splitTemplate [Fintype M] (a b : M) (s : Finset M) (hb : b ∉ s) (hne : b ≠ a)
    (reg : Regular (fun u v : Perm (Rest a) => u * v)) (old : tmpl (paint a s)) :
    tmpl (paint a (insert b s)) := by
  let w := paint a (insert b s)
  let r := fun i => double a b w i 1
  haveI : Nonempty (Rest a) := ⟨⟨b,hne⟩⟩
  unfold tmpl
  refine blocks (pairPower (M := M) reg) old id r (double a b w)
    (fun i => ⟨((1,1),false),rfl⟩) (double_orbit a b s hb hne)
    (fun _ _ _ => Or.inl trivial) flat
    (fun t j => flat (move t (letters a b w j))) (fun t j k π => flatten_read a b w j π t k)
    (Fintype.card (Rest a) + 1) (Nat.succ_pos _) ?_
  intro t j
  rw [moved_sum, Fintype.sum_sum_type]
  have aux (k : Rest a) :
      marks (flat (letters a b w j) (Sum.inr k)) =
        if k = (⟨b,hne⟩ : Rest a) then 1 else 0 := by
    by_cases h : k.val = b
    · have hk : k = ⟨b,hne⟩ := Subtype.ext h
      simp [flat,letters,marks,cost,h,hk]
    · have hk : k ≠ ⟨b,hne⟩ := fun eq => h (congrArg Subtype.val eq)
      simp [flat,letters,marks,cost,h,hk]
  simp only [aux]
  simp [flat,letters,marks,cost]

lemma distinct [Fintype M] (a : M)
    (reg : Regular (fun u v : Perm (Rest a) => u * v)) : tmpl (@id M) := by
  have step (s : Finset M) (ha : a ∉ s) : tmpl (paint a s) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1,by decide,?_⟩
      intro C _
      exact ⟨Unit,inferInstance,fun _ => ⟨fun _ => Sum.inr a,
        by simp [marks,cost],by simp [read,paint]⟩⟩
    | @insert b s hb ih =>
      simp only [Finset.mem_insert, not_or] at ha
      exact splitTemplate a b s hb ha.1.symm reg (ih ha.2)
  have eq : paint a (Finset.univ.erase a) = id := by
    funext x
    by_cases h : x = a <;> simp [paint,h]
  rw [← eq]
  exact step _ (Finset.notMem_erase _ _)

lemma symmetricStep [Fintype M] (a : M)
    (reg : Regular (fun u v : Perm (Rest a) => u * v)) :
    Regular (fun u v : Perm M => u * v) := by
  let act (t : Perm (Rest a)) (π : Perm M) := Perm.ofSubtype t * π
  have inner := allActions reg act 1 (by simp [act]) (by simp [act,mul_assoc])
  let lift (j : M) (π : Perm M) := swap a j * π
  unfold Regular
  refine compose inner (distinct a reg) (fun π : Perm M => π.symm) (swap a) lift
    (fun j => ⟨1,by simp [act]⟩) ?_ (fun _ _ _ => Or.inl trivial)
    (fun t j => Perm.ofSubtype t * swap a j) (by simp [act,lift,mul_assoc])
  intro j π
  let σ := lift j π * swap a (π.symm j)
  have ha : σ a = a := by simp [σ,lift]
  have hσ (x : M) : σ x ≠ a ↔ x ≠ a := by rw [← ha, σ.injective.ne_iff, ha]
  have hfix (x : M) (hx : σ x ≠ x) : x ≠ a := by
    rintro rfl
    exact hx ha
  refine ⟨σ.subtypePerm (p := fun x => x ≠ a) hσ, ?_⟩
  change lift j π = Perm.ofSubtype (σ.subtypePerm (p := fun x => x ≠ a) hσ) * swap a (π.symm j)
  rw [Perm.ofSubtype_subtypePerm hσ hfix]
  ext x
  simp only [σ, Perm.mul_apply, swap_apply_self]

end Split

lemma symmetric (M : Type) [Fintype M] : Regular (fun u v : Perm M => u * v) := by
  classical
  by_cases h : Nonempty M
  · let a := Classical.choice h
    exact symmetricStep a (symmetric (Rest a))
  · haveI : IsEmpty M := not_nonempty_iff.mp h
    apply changeRel (trivialPower (fun u v : Perm M => u * v) 1)
    intro C c _ x y _
    exact congrArg c (Equiv.ext fun i => isEmptyElim i)
termination_by Fintype.card M
decreasing_by
  exact Fintype.card_subtype_lt (p := fun x => x ≠ a) (x := a) (by simp)

lemma groupPower (G : Type) [Group G] [Fintype G] :
    Regular (fun u v : G => u * v) := by
  classical
  have dt := distinct (1 : G) (symmetric (Rest (1 : G)))
  obtain ⟨b,hb,step⟩ := dt
  refine ⟨b,hb,?_⟩
  intro C _
  obtain ⟨I,fi,h⟩ := step C
  refine ⟨I,fi,fun c => ?_⟩
  obtain ⟨p,hp,eq⟩ := h c
  refine ⟨p,hp,?_⟩
  intro x y _
  have aux (z : G) :
      (fun i => read (fun u v : G => u * v) (p i) z) =
      (fun i => read (fun j (π : Perm G) => id (π j)) (p i) (Equiv.mulRight z)) := by
    funext i
    cases p i <;> rfl
  rw [aux x, aux y]
  exact eq _ _ trivial


/-- Pack scaled copies in orthogonal blocks. The extra zero also handles
the case of a zero-dimensional input. -/
theorem orbitImage {X : Type} [Fintype X] {d : ℕ} (y : X → Space d) (r : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ c : Space D → Fin r, ∃ b : X → Space D,
      (∀ i j, dist (b i) (b j) = dist (y i) (y j)) ∧
      ∀ σ : Equiv.Perm X, (∀ i j, dist (y (σ i)) (y (σ j)) = dist (y i) (y j)) →
        ∀ i, c (b (σ i)) = c (b i) := by
  classical
  let H : Subgroup (Perm X) :=
    { carrier := {σ | ∀ i j, dist (y (σ i)) (y (σ j)) = dist (y i) (y j)}
      one_mem' := fun _ _ => rfl
      mul_mem' := by
        intro σ τ hs ht i j
        exact (hs (τ i) (τ j)).trans (ht i j)
      inv_mem' := by
        intro σ hs i j
        simpa using (hs (σ.symm i) (σ.symm j)).symm }
  let act (σ : H) (x : X) := σ.val x
  obtain ⟨b,hb,hpower⟩ := allActions (groupPower H) act 1
    (fun _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨I,hi,step⟩ := hpower (Fin r)
  let W := Option (I × Fin d)
  let N := Fintype.card W
  let η : W ≃ Fin N := Fintype.equivFin W
  let coord (v : I → X) : W → ℝ :=
    fun z => z.elim 0 (fun p => y (v p.1) p.2 / Real.sqrt (b : ℝ))
  let pack (v : I → X) : Space N := WithLp.toLp 2 (fun i => coord v (η.symm i))
  refine ⟨N,Fintype.card_pos,?_⟩
  intro c
  obtain ⟨p,hp,mono⟩ := step (fun v => c (pack v))
  let w (x : X) (i : I) := read act (p i) x
  refine ⟨fun x => pack (w x), ?_, ?_⟩
  · intro x z
    have one (i : I) :
        dist (y (w x i)) (y (w z i)) ^ 2 = (marks (p i) : ℝ) * dist (y x) (y z) ^ 2 := by
      unfold w
      cases p i with
      | inl => simp [read,marks,cost]
      | inr t =>
        have ht : dist (y (act t x)) (y (act t z)) = dist (y x) (y z) := t.property x z
        simp [read,marks,cost,ht]
    have block (i : I) :
        (∑ j : Fin d, dist (coord (w x) (some (i,j))) (coord (w z) (some (i,j))) ^ 2) =
          ((marks (p i) : ℝ) * dist (y x) (y z) ^ 2) / b := by
      rw [← one, EuclideanSpace.dist_sq_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      change dist (y (w x i) j / Real.sqrt (b : ℝ))
        (y (w z i) j / Real.sqrt (b : ℝ)) ^ 2 = _
      rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, ← sub_div, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg b)]
    have hs : dist (pack (w x)) (pack (w z)) ^ 2 = dist (y x) (y z) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      change (∑ i : Fin N, dist (coord (w x) (η.symm i)) (coord (w z) (η.symm i)) ^ 2) = _
      rw [Equiv.sum_comp η.symm (fun i => dist (coord (w x) i) (coord (w z) i) ^ 2)]
      unfold W
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      have hn : coord (w x) none = coord (w z) none := rfl
      rw [hn, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add]
      simp only [block, ← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum, hp]
      have hb' : (b : ℝ) ≠ 0 := by positivity
      exact (div_eq_iff hb').mpr (mul_comm _ _)
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hs
  · intro σ hσ i
    exact mono (σ i) i ⟨⟨σ,hσ⟩,rfl⟩

end OrbitWords
-- End orbit kernel

theorem subset_of_finite_transitive_ramsey {s t D : ℕ}
    (a : Fin s → Space D) (y : Fin t → Space D)
    (hs : 0 < s) (ha : Function.Injective a) (_hy : Function.Injective y)
    (htrans : ∀ i j : Fin t, ∃ σ : Equiv.Perm (Fin t),
      (∀ k l : Fin t, dist (y (σ k)) (y (σ l)) = dist (y k) (y l)) ∧ σ i = j)
    (hsub : Set.range a ⊆ Set.range y) : Ramsey a := by
  classical
  intro r _
  obtain ⟨D',hD,h⟩ := OrbitWords.orbitImage y r
  refine ⟨D',hD,?_⟩
  intro c
  obtain ⟨b,hb,hcol⟩ := h c
  have sub (i : Fin s) : ∃ j, y j = a i := hsub (Set.mem_range_self i)
  choose f hf using sub
  let i₀ : Fin s := ⟨0,hs⟩
  refine ⟨fun i => b (f i), ?_, c (b (f i₀)), ?_⟩
  · intro i j
    rw [hb, hf, hf]
  · intro i
    obtain ⟨σ,hσ,e⟩ := htrans (f i₀) (f i)
    have hci := hcol σ hσ (f i₀)
    rwa [e] at hci

end TransitiveConsequence
end EuclideanRamsey

end OAI
