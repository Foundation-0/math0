import Mathlib

namespace OAI

noncomputable section
namespace EuclideanRamsey

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Congruent {s d D : ℕ} (a : Fin s → Space d) (b : Fin s → Space D) : Prop :=
  ∀ i j, dist (b i) (b j) = dist (a i) (a j)

def Ramsey {s d : ℕ} (a : Fin s → Space d) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
    ∀ c : Space D → Fin r, ∃ b : Fin s → Space D,
      Congruent a b ∧ ∃ k : Fin r, ∀ i, c (b i) = k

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
-- Begin real kernel
/- uncompiled_source. Separate contexts are required by the common upstream names. -/

open scoped TensorProduct Matrix
open Finset

def realAug {s d : ℕ} (a : Fin s → Space d) (i : Fin s) : Option (Fin d) → ℝ
  | none => 1
  | some j => a i j

abbrev QuadIndex (d : ℕ) := Option (Fin d) × Option (Fin d)

def realRows {s d : ℕ} (a : Fin s → Space d) : Matrix (Fin s) (QuadIndex d) ℝ :=
  Matrix.of fun i q => realAug a i q.1 * realAug a i q.2

private theorem rightInverseOfRows {I J F : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [Field F] (A : Matrix I J F) (h : LinearIndependent F A.row) :
    ∃ B : Matrix J I F, A * B = 1 := by
  classical
  have hinj : Function.Injective (A.toLinearMapRight') :=
    Matrix.vecMul_injective_iff.mpr h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.toLinearMapRight'
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨g.toMatrixRight', ?_⟩
  apply Matrix.toLinearMapRight'.injective
  rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_one]
  rw [show g.toMatrixRight'.toLinearMapRight' = g from
    LinearMap.toMatrixRight'.symm_apply_apply g]
  exact hg

private theorem rowsOfRightInverse {I J F : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [Field F] (A : Matrix I J F) (B : Matrix J I F) (h : A * B = 1) :
    LinearIndependent F A.row := by
  apply Matrix.vecMul_injective_iff.mp
  intro x y hxy
  have hh := congrArg (fun v => v ᵥ* B) hxy
  change (x ᵥ* A) ᵥ* B = (y ᵥ* A) ᵥ* B at hh
  simpa only [Matrix.vecMul_vecMul, h, Matrix.vecMul_one] using hh

private def sphereColumn {d : ℕ} (c : Space d) (r : ℝ) : QuadIndex d → ℝ
  | (none, none) => (∑ j, (c j)^2) - r^2
  | (some j, none) => -c j
  | (none, some j) => -c j
  | (some j, some k) => if j = k then 1 else 0

private theorem sphereKernel {s d : ℕ} (a : Fin s → Space d)
    (c : Space d) (r : ℝ) (hsphere : ∀ i, dist (a i) c = r) :
    realRows a *ᵥ sphereColumn c r = 0 := by
  funext i
  have he : ∑ j, (a i j - c j)^2 = r^2 := by
    simpa only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply] using
      congrArg (fun t : ℝ => t ^ 2) (hsphere i)
  have hs : ∑ j, (a i j - c j)^2 =
      (∑ j, (c j)^2) + (∑ j, a i j * -c j) +
        ∑ j, (a i j * -c j + a i j * a i j) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp only [Matrix.mulVec_apply_eq_sum, realRows, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_option, realAug, sphereColumn, one_mul, mul_one, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, if_true, Pi.zero_apply]
  linarith only [he, hs]

abbrev RealTensor := ℝ ⊗[ℚ] ℝ

def tensorEval {s d : ℕ} (a : Fin s → Space d) : Matrix (Fin s) (QuadIndex d) RealTensor :=
  Matrix.of fun i q => realAug a i q.1 ⊗ₜ[ℚ] realAug a i q.2

def tensorProductMap : RealTensor →+* ℝ :=
  (Algebra.TensorProduct.lmul' ℚ : RealTensor →ₐ[ℚ] ℝ).toRingHom

private def putLeft (x : ℝ) : RealTensor := x ⊗ₜ[ℚ] (1 : ℝ)

private theorem productPure (x y : ℝ) :
    tensorProductMap (x ⊗ₜ[ℚ] y) = x * y :=
  rfl

private theorem productLeft (x : ℝ) : tensorProductMap (putLeft x) = x := by
  rw [putLeft, productPure, mul_one]

/-- The tensor equations do not assume that any pivot in the tensor ring is a unit. -/
def TensorWitness {s d : ℕ} (a : Fin s → Space d) : Prop :=
  ∃ z : QuadIndex d → RealTensor, tensorEval a *ᵥ z = 0 ∧
    ∀ j k : Fin d, tensorProductMap (z (some j, some k)) = if j = k then 1 else 0

private theorem mappedVector {I J : Type} [Fintype J]
    (A : Matrix I J RealTensor) (v : J → RealTensor) :
    tensorProductMap ∘ (A *ᵥ v) = A.map tensorProductMap *ᵥ (tensorProductMap ∘ v) :=
  funext (RingHom.map_mulVec tensorProductMap A v)

/-- Lift a real kernel vector. A right inverse splits the *real* rows.
After entrywise lifting, the square product has determinant with image one. -/
private theorem adjugateLift {I J : Type} [Fintype I] [Fintype J]
    (D : Matrix I J RealTensor)
    (h : LinearIndependent ℝ (D.map tensorProductMap).row)
    (v : J → ℝ) (hv : D.map tensorProductMap *ᵥ v = 0) :
    ∃ z : J → RealTensor, D *ᵥ z = 0 ∧ tensorProductMap ∘ z = v := by
  classical
  obtain ⟨B, hB⟩ := rightInverseOfRows _ h
  let J' := B.map putLeft
  let M := D * J'
  let w : J → RealTensor := putLeft ∘ v
  have hw : tensorProductMap ∘ w = v := funext fun j => productLeft (v j)
  have hJ : J'.map tensorProductMap = B := by
    ext j i
    exact productLeft (B j i)
  have hdet : tensorProductMap M.det = 1 := by
    rw [RingHom.map_det]
    change (M.map tensorProductMap).det = 1
    rw [show M = D * J' from rfl, Matrix.map_mul, hJ, hB, Matrix.det_one]
  have hcor : tensorProductMap ∘ (J' *ᵥ (M.adjugate *ᵥ (D *ᵥ w))) = 0 := by
    rw [mappedVector, mappedVector, mappedVector, hw, hv, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  refine ⟨M.det • w - J' *ᵥ (M.adjugate *ᵥ (D *ᵥ w)), ?_, ?_⟩
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec _ D J']
    change M.det • (D *ᵥ w) - M *ᵥ (M.adjugate *ᵥ (D *ᵥ w)) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_self]
  · funext j
    have hj : tensorProductMap ((J' *ᵥ (M.adjugate *ᵥ (D *ᵥ w))) j) = 0 :=
      congrFun hcor j
    simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      map_sub, map_mul, hdet, one_mul, hj, sub_zero]
    exact congrFun hw j

theorem rowLift {s d : ℕ} (a : Fin s → Space d)
    (hsphere : ∃ c : Space d, ∃ r : ℝ, ∀ i, dist (a i) c = r)
    (hrows : LinearIndependent ℝ (realRows a).row) : TensorWitness a := by
  obtain ⟨c, r, hc⟩ := hsphere
  have hD : (tensorEval a).map tensorProductMap = realRows a := by
    ext i q
    exact productPure _ _
  obtain ⟨z, hz, hm⟩ := adjugateLift (tensorEval a) (by rwa [hD])
    (sphereColumn c r) (by rw [hD]; exact sphereKernel a c r hc)
  exact ⟨z, hz, fun j k => congrFun hm (some j, some k)⟩

/-- The finite orbit embedding required for coordinate changes. -/
def OrbitEmbedding : Prop :=
  ∀ {X : Type} [Fintype X] {d : ℕ} (y : X → Space d) (r : ℕ),
    ∃ D : ℕ, 1 ≤ D ∧ ∀ c : Space D → Fin r, ∃ b : X → Space D,
      (∀ i j, dist (b i) (b j) = dist (y i) (y j)) ∧
      ∀ σ : Equiv.Perm X, (∀ i j, dist (y (σ i)) (y (σ j)) = dist (y i) (y j)) →
        ∀ i, c (b (σ i)) = c (b i)

/-- A finite array with arbitrarily small distance ratio under rowwise permutations. -/
def TwoScales {s d : ℕ} (a : Fin s → Space d) : Prop :=
  ∀ n : ℕ, ∃ (K : Type) (_ : Fintype K) (q : ℝ), q < 1 / ((n : ℝ) + 1) ∧
    ∃ (f : Fin s → K → ℝ) (σ : Fin s → Equiv.Perm K),
      (∀ i j, (∑ k, (f i k - f j k)^2) = dist (a i) (a j)^2) ∧
      ∀ i j, (∑ k, (f i (σ i k) - f j (σ j k))^2) = q * dist (a i) (a j)^2

/-- For each possible line length t, the first t - 1 blocks switch to
the smaller configuration. Their total weight is fixed before coloring. -/
private theorem partitionWeights (n : ℕ) (hn : 0 < n) (q : ℝ)
    (hq : q < 1 / ((n : ℝ) + 1)) :
    ∃ W : Fin n → ℝ, (∀ i, 0 ≤ W i) ∧
      ∀ t : ℕ, 0 < t → t ≤ n →
        (∑ i, W i * (if i.val < t - 1 then q else 1)) = 1 / (t : ℝ) := by
  let F : ℕ → ℝ := fun i => if i < n then 1 / ((i : ℝ) + 1) else q
  have h0 : F 0 = 1 := by simp [F, hn]
  have hn' : F n = q := by simp [F]
  have hq' : 0 < 1 - q := by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simp
    exact sub_pos.mpr (hq.trans_le h1)
  have hmono : ∀ i : Fin n, F (i.val + 1) ≤ F i.val := by
    intro i
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((i.val : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (by exact_mod_cast i.isLt.le) _)
    simp only [F, if_pos i.isLt]
    split
    · apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    · exact hq.le.trans hle
  refine ⟨fun i => (F i.val - F (i.val + 1)) / (1 - q), fun i =>
    div_nonneg (sub_nonneg.mpr (hmono i)) hq'.le, ?_⟩
  intro t ht htn
  have hcut : F (t - 1) = 1 / (t : ℝ) := by
    have hlt : t - 1 < n := by omega
    simp only [F, if_pos hlt, Nat.cast_sub ht, Nat.cast_one, sub_add_cancel]
  have hsum : (∑ i ∈ range n, if i < t - 1 then F i - F (i + 1) else 0) =
      1 - 1 / (t : ℝ) := by
    rw [← sum_filter, show (range n).filter (fun i => i < t - 1) = range (t - 1) by
      ext i
      simp only [mem_filter, mem_range]
      omega]
    rw [sum_range_sub', h0, hcut]
  calc
    _ = ∑ i ∈ range n, ((F i - F (i+1)) / (1 - q) -
          (if i < t - 1 then F i - F (i+1) else 0)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro i _
      split
      · field_simp [hq'.ne']
        <;> ring
      · ring
    _ = _ := by
      rw [sum_sub_distrib, ← sum_div, sum_range_sub', h0, hn', hsum, div_self hq'.ne']
      ring

private theorem switchableBlocks {s d : ℕ} (a : Fin s → Space d) (htwo : TwoScales a)
    (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (_ : Fintype K) (v : Fin s → K → ℝ),
      ∀ t : ℕ, 0 < t → t ≤ n → ∃ σ : Fin s → Equiv.Perm K,
        ∀ i j, (∑ k, (v i (σ i k) - v j (σ j k))^2) =
          (1 / (t : ℝ)) * dist (a i) (a j)^2 := by
  classical
  obtain ⟨J, inst, q, hq, f, τ, hf, hg⟩ := htwo n
  obtain ⟨W, hW, hw⟩ := partitionWeights n hn q hq
  let v : Fin s → Fin n × J → ℝ := fun i u => Real.sqrt (W u.1) * f i u.2
  refine ⟨Fin n × J, inferInstance, v, ?_⟩
  intro t ht htn
  let S : Fin s → Fin n → Equiv.Perm J :=
    fun i k => if k.val < t - 1 then τ i else Equiv.refl _
  refine ⟨fun i => Equiv.prodCongrRight (S i), ?_⟩
  intro i j
  rw [Fintype.sum_prod_type, ← hw t ht htn, sum_mul]
  apply sum_congr rfl
  intro k _
  change (∑ l, (Real.sqrt (W k) * f i (S i k l) -
    Real.sqrt (W k) * f j (S j k l))^2) = _
  simp_rw [← mul_sub, mul_pow, Real.sq_sqrt (hW k)]
  rw [← mul_sum, mul_assoc]
  by_cases hk : k.val < t - 1
  · simp only [S, if_pos hk, hg]
  · simp only [S, if_neg hk, Equiv.refl_apply, hf, one_mul]

private def packReal {K : Type} [Fintype K] (u : K → ℝ) : Space (Fintype.card K) :=
  WithLp.toLp 2 (u ∘ (Fintype.equivFin K).symm)

private theorem packDistance {K : Type} [Fintype K] (u v : K → ℝ) :
    dist (packReal u) (packReal v)^2 = ∑ k, (u k - v k)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  exact (Fintype.equivFin K).symm.sum_comp (fun k => (u k - v k)^2)

private def rotateLabels {X K : Type} (σ : Equiv.Perm K) :
    Equiv.Perm (X × Equiv.Perm K) where
  toFun z := (z.1, σ.trans z.2)
  invFun z := (z.1, σ.symm.trans z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

/-- Simultaneous permutation invariance of colors for any finite family,
including configurations with repeated labels. -/
private theorem permutationImages (horbit : OrbitEmbedding)
    {X K : Type} [Fintype X] [Fintype K] (v : X → K → ℝ) (r : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ c : Space D → Fin r,
      ∃ b : X → Equiv.Perm K → Space D,
        (∀ i j p p', dist (b i p) (b j p')^2 =
          ∑ k, (v i (p k) - v j (p' k))^2) ∧
        ∀ i p, c (b i p) = c (b i (Equiv.refl K)) := by
  classical
  let y : X × Equiv.Perm K → Space (Fintype.card K) :=
    fun z => packReal (v z.1 ∘ z.2)
  obtain ⟨D, hD, hb⟩ := horbit y r
  refine ⟨D, hD, ?_⟩
  intro c
  obtain ⟨b, he, hc⟩ := hb c
  refine ⟨fun i p => b (i, p), ?_, ?_⟩
  · intro i j p p'
    rw [he]
    exact packDistance _ _
  · intro i p
    have hiso : ∀ z z', dist (y (rotateLabels p z)) (y (rotateLabels p z')) =
        dist (y z) (y z') := by
      intro z z'
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      unfold y
      rw [packDistance, packDistance]
      exact p.sum_comp (fun k => (v z.1 (z.2 k) - v z'.1 (z'.2 k))^2)
    exact hc (rotateLabels p) hiso (i, Equiv.refl K)

/-- The line length and ambient dimension are reserved before the coloring. -/
theorem lineSwitch (horbit : OrbitEmbedding) {s d : ℕ} (a : Fin s → Space d)
    (htwo : TwoScales a) : Ramsey a := by
  classical
  intro r hr
  obtain ⟨I, instI, hI⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin s) (Fin r)
  obtain ⟨l₀, _⟩ := hI (fun _ => ⟨0, by omega⟩)
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨l₀.proper.choose⟩
  obtain ⟨K, instK, v, hv⟩ := switchableBlocks a htwo (Fintype.card I) hn
  let V : (I → Fin s) → I × K → ℝ := fun w u => v (w u.1) u.2
  obtain ⟨D, hD, hV⟩ := permutationImages horbit V r
  refine ⟨D, hD, ?_⟩
  intro c
  obtain ⟨b, he, hc⟩ := hV c
  obtain ⟨l, col, hl⟩ := hI fun w => c (b w (Equiv.refl _))
  let active := univ.filter fun j => l.idxFun j = none
  have ht : 0 < active.card := card_pos.mpr
    ⟨l.proper.choose, mem_filter.mpr ⟨mem_univ _, l.proper.choose_spec⟩⟩
  obtain ⟨σ, hσ⟩ := hv active.card ht (card_le_univ active)
  let perm : Fin s → Equiv.Perm (I × K) :=
    fun i => Equiv.prodCongrRight fun j => σ (l i j)
  refine ⟨fun i => b (l i) (perm i), ?_, col, fun i => (hc _ _).trans (hl i)⟩
  intro i j
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [he, Fintype.sum_prod_type]
  calc
    _ = ∑ k : I, if l.idxFun k = none then
        1 / (active.card : ℝ) * dist (a i) (a j)^2 else 0 := by
      apply sum_congr rfl
      intro k _
      change (∑ u, (v (l i k) (σ (l i k) u) - v (l j k) (σ (l j k) u))^2) = _
      cases hk : l.idxFun k with
      | none => simpa only [Combinatorics.Line.coe_apply, hk, Option.getD_none,
          if_true] using hσ i j
      | some x => simp [hk]
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      change (active.card : ℝ) * (1 / (active.card : ℝ) * dist (a i) (a j)^2) = _
      have ht' : 0 < (active.card : ℝ) := by exact_mod_cast ht
      field_simp

/-- Cleared multiplicities of a signed measure on affine rows. -/
structure SignedRows {s d : ℕ} (a : Fin s → Space d) (ε : ℝ) where
  m : ℕ
  p : Fin m → ℕ
  n : Fin m → ℕ
  u : Fin m → Fin d → ℝ
  c : Fin m → ℝ
  L : ℝ
  scale_pos : 0 < L
  balance : (∑ k, p k) = ∑ k, n k
  fibers : ∀ (i : Fin s) (y : ℝ),
    (∑ k, if c k + (∑ j, u k j * a i j) = y then n k else 0) =
       ∑ k, if c k + (∑ j, u k j * a i j) = y then p k else 0
  moment : ∀ x : Fin d → ℝ,
    (∑ k, (p k : ℝ) * (∑ j, u k j * x j)^2) -
      (∑ k, (n k : ℝ) * (∑ j, u k j * x j)^2) = L * ∑ j, (x j)^2
  tiny : (∑ k, (n k : ℝ) * ∑ j, (u k j)^2) < ε * L

/-- The signed-row construction, reduced below to smoothing. -/
def TensorToScales : Prop :=
  ∀ {s d : ℕ} (a : Fin s → Space d), TensorWitness a →
    ∀ ε : ℝ, 0 < ε → Nonempty (SignedRows a ε)

/- uncompiled_source.
A direct algebraic substitute for the Laurent polynomial lifting step.
The quotient by rational combinations of affine atoms is an additive group.
In that quotient the quadratic moment decomposes into univariate functions
of the evaluations. Difference operators reduce these functions to degree
two, so the tensor equations force the desired moment to vanish there. -/
namespace AffineLift

variable {s d : ℕ}

abbrev Row (d : ℕ) := Option (Fin d) → ℝ

def ev (a : Fin s → Space d) (i : Fin s) : Row d →+ ℝ where
  toFun w := ∑ j, realAug a i j * w j
  map_zero' := by simp
  map_add' u v := by simp only [Pi.add_apply, mul_add, sum_add_distrib]

def axis (j : Option (Fin d)) (t : ℝ) : Row d := Pi.single j t

private theorem ev_axis (a : Fin s → Space d) (i : Fin s)
    (j : Option (Fin d)) (t : ℝ) :
    ev a i (axis j t) = realAug a i j * t := by
  change (∑ k, realAug a i k * Pi.single j t k) = _
  simp [Pi.single_apply, mul_ite]

private theorem ev_surj (a : Fin s → Space d) (i : Fin s) :
    Function.Surjective (ev a i) :=
  fun t => ⟨axis none t, by simp [ev_axis, realAug]⟩

private theorem separate (a : Fin s → Space d) (ha : Function.Injective a)
    (i j : Fin s) (hij : i ≠ j) (t : ℝ) :
    ∃ w, ev a i w = t ∧ ev a j w = 0 := by
  have h : ∃ k, a i k ≠ a j k := by
    by_contra! he
    exact hij (ha (PiLp.ext he))
  obtain ⟨k, hk⟩ := h
  let v := t / (a i k - a j k)
  refine ⟨axis (some k) v - axis none (a j k * v), ?_, ?_⟩
  · simp only [map_sub, ev_axis, realAug, one_mul]
    rw [← sub_mul]
    exact mul_div_cancel₀ t (sub_ne_zero.mpr hk)
  · simp [ev_axis, realAug]

section Differences

variable {G W : Type} [AddCommGroup G] [AddCommGroup W]

private def step (f : W → G) (h x : W) : G := f (x + h) - f x

/-- Every mixed difference of the indicated length vanishes. -/
private def Van : ℕ → (W → G) → Prop
  | 0, f => ∀ x, f x = 0
  | n + 1, f => ∀ h, Van n (step f h)

private theorem vanUp {n : ℕ} {f : W → G} (hf : Van n f) : Van (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro h x
    have h0 : ∀ x, f x = 0 := hf
    simp only [step, h0, sub_self]
  | succ n ih =>
    intro h
    exact ih (hf h)

private theorem vanSub {n : ℕ} {f g : W → G} (hf : Van n f) (hg : Van n g) :
    Van n (fun x => f x - g x) := by
  induction n generalizing f g with
  | zero =>
    intro x
    rw [hf x, hg x, sub_self]
  | succ n ih =>
    intro h
    have he : step (fun x => f x - g x) h = fun x => step f h x - step g h x := by
      funext x
      unfold step
      abel
    rw [he]
    exact ih (hf h) (hg h)

private theorem vanDouble {n : ℕ} {f : W → G} (hf : Van n f) :
    Van n (fun x => f (x+x)) := by
  induction n generalizing f with
  | zero => exact fun x => hf (x+x)
  | succ n ih =>
    intro h
    have he : step (fun x => f (x+x)) h = fun x => step f (h+h) (x+x) := by
      funext x
      unfold step
      rw [add_add_add_comm x h x h]
    rw [he]
    exact ih (hf (h+h))

private theorem vanPull {n : ℕ} {f : ℝ → G} (e : W →+ ℝ)
    (he : Function.Surjective e) (hf : Van n (fun x => f (e x))) : Van n f := by
  induction n generalizing f with
  | zero =>
    intro t
    obtain ⟨x, rfl⟩ := he t
    exact hf x
  | succ n ih =>
    intro h
    obtain ⟨x, rfl⟩ := he h
    apply ih
    simpa +unfoldPartialApp only [step, map_add] using hf x

/-- Kill a summand by differencing in the kernel of its evaluation. -/
private theorem isolate (a : Fin s → Space d) (ha : Function.Injective a)
    (i : Fin s) (S : Finset (Fin s)) (hi : i ∉ S)
    (F : Row d → G) (φ : Fin s → ℝ → G) (hF : Van 3 F)
    (h : ∀ w, F w = φ i (ev a i w) + ∑ j ∈ S, φ j (ev a j w)) :
    Van (3 + S.card) (φ i) := by
  induction S using Finset.induction_on generalizing F φ with
  | empty =>
    simp only [card_empty, Nat.add_zero]
    apply vanPull _ (ev_surj a i)
    have he : (fun x => φ i (ev a i x)) = F :=
      funext fun x => by simpa using (h x).symm
    rwa [he]
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj, ← Nat.add_assoc]
    intro r
    have hne : i ≠ j := fun hij => hi (mem_insert.mpr (.inl hij))
    obtain ⟨v, hv, hz⟩ := separate a ha i j hne r
    let ψ := fun k => step (φ k) (ev a k v)
    have hψ : ψ i = step (φ i) r := by simp only [ψ, hv]
    rw [← hψ]
    apply ih (fun hh => hi (mem_insert_of_mem hh)) (step F v) ψ (vanUp hF v)
    intro w
    simp only [ψ, step, h, sum_insert hj, map_add, hz, add_zero, sum_sub_distrib]
    abel

variable [Module ℚ G]

private theorem vanSmul (r : ℚ) {n : ℕ} {f : W → G} (hf : Van n f) :
    Van n (fun x => r • f x) := by
  induction n generalizing f with
  | zero =>
    intro x
    rw [hf x, smul_zero]
  | succ n ih =>
    intro h
    simpa +unfoldPartialApp only [step, smul_sub] using ih (hf h)

private def trim (n : ℕ) (f : W → G) (x : W) : G :=
  (2 : ℚ)^n • f x - f (x+x)

/-- A dilation cancels the highest degree over the rationals. -/
private theorem vanTrim {n : ℕ} {f : W → G} (hf : Van (n+1) f) :
    Van n (trim n f) := by
  induction n generalizing f with
  | zero =>
    intro x
    have h := hf x x
    simp only [step, sub_eq_zero] at h
    simp only [trim, pow_zero, one_smul, h, sub_self]
  | succ n ih =>
    intro h
    have he : step (trim (n+1) f) h = fun x =>
        (2 : ℚ) • trim n (step f h) x - step (step f h) h (x+x) := by
      funext x
      have hh : x + h + (x + h) = x + x + h + h := by abel
      simp only [step, trim, pow_succ', mul_smul, two_smul, smul_sub, hh]
      abel
    rw [he]
    exact vanSub (vanSmul 2 (ih (hf h))) (vanDouble (hf h h))

private theorem reduceDegree (a : Fin s → Space d) (F : Row d → G)
    (hd : ∀ w, F (w+w) = (4 : ℚ) • F w)
    (n : ℕ) (φ : Fin s → ℝ → G)
    (hv : ∀ i, Van (3+n) (φ i)) (hrep : ∀ w, F w = ∑ i, φ i (ev a i w)) :
    ∃ ψ : Fin s → ℝ → G, (∀ i, Van 3 (ψ i)) ∧ ∀ w, F w = ∑ i, ψ i (ev a i w) := by
  induction n generalizing φ with
  | zero => exact ⟨φ, hv, hrep⟩
  | succ n ih =>
    let r := (2 : ℚ)^(3+n) - 4
    have hr : r ≠ 0 := by
      have hpow : (2 : ℚ)^3 ≤ 2^(3+n) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      unfold r
      norm_num at hpow
      linarith
    let ψ := fun i x => r⁻¹ • trim (3+n) (φ i) x
    refine ih ψ (fun i => vanSmul _ (vanTrim (hv i))) ?_
    intro w
    calc
      F w = r⁻¹ • (r • F w) := (inv_smul_smul₀ hr (F w)).symm
      _ = r⁻¹ • ((2 : ℚ)^(3+n) • F w - F (w+w)) := by rw [hd, ← sub_smul]
      _ = _ := by
        rw [hrep w, hrep (w+w)]
        simp only [ψ, trim, map_add, Finset.smul_sum, sum_sub_distrib, smul_sub]

private def cross (f : ℝ → G) (x y : ℝ) : G := f (x+y) - f x - (f y - f 0)

private theorem cross_add (f : ℝ → G) (hf : Van 3 f) (x y z : ℝ) :
    cross f (x+y) z = cross f x z + cross f y z := by
  calc
    _ = cross f x z + cross f y z + step (step (step f z) y) x 0 := by
      simp only [step, cross, zero_add]
      abel
    _ = _ := by rw [hf z y x 0, add_zero]

private theorem cross_comm (f : ℝ → G) (x y : ℝ) : cross f x y = cross f y x := by
  unfold cross
  rw [add_comm x y]
  abel

private def bilinear (f : ℝ → G) (hf : Van 3 f) : ℝ →ₗ[ℚ] ℝ →ₗ[ℚ] G :=
  AddMonoidHom.toRatLinearMap {
    toFun := fun x => AddMonoidHom.toRatLinearMap {
      toFun := cross f x
      map_zero' := by simp [cross]
      map_add' := fun y z => by
        rw [cross_comm f x, cross_add f hf, cross_comm f y, cross_comm f z] }
    map_zero' := by
      apply LinearMap.ext
      intro y
      change cross f 0 y = 0
      simp [cross]
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro z
      exact cross_add f hf x y z }

end Differences

abbrev Form (d : ℕ) := (Fin d → ℝ) → ℝ
abbrev Marginal (s : ℕ) := Fin s × ℝ →₀ ℚ

private def dir (w : Row d) (x : Fin d → ℝ) : ℝ :=
  ∑ j, w (some j) * x j

def quad (w : Row d) : Form d := fun x => (dir w x)^2

def target (d : ℕ) : Form d := fun x => ∑ j, (x j)^2

private def coord (j : Option (Fin d)) (x : Fin d → ℝ) : ℝ :=
  j.elim 0 x

private def mixed (q : QuadIndex d) : ℝ →+ Form d where
  toFun r x := 2 * r * coord q.1 x * coord q.2 x
  map_zero' := by funext x; simp
  map_add' r t := by funext x; simp only [Pi.add_apply]; ring

private theorem dir_axis (j : Option (Fin d)) (t : ℝ) (x : Fin d → ℝ) :
    dir (axis j t) x = t * coord j x := by
  cases j <;> simp [dir, axis, coord, Pi.single_apply, ite_mul]

private theorem dir_add (v w : Row d) (x : Fin d → ℝ) :
    dir (v+w) x = dir v x + dir w x := by
  simp only [dir, Pi.add_apply, add_mul, sum_add_distrib]

private theorem mixed_axis (q : QuadIndex d) (r t : ℝ) :
    mixed q (r*t) = quad (axis q.1 r + axis q.2 t) - quad (axis q.1 r) -
      (quad (axis q.2 t) - quad 0) := by
  funext x
  have h0 : dir (0 : Row d) x = 0 := by simp [dir]
  change 2 * (r*t) * coord q.1 x * coord q.2 x = _
  simp only [Pi.sub_apply, quad, dir_add, dir_axis, h0]
  ring

private theorem mixed_diag (z : QuadIndex d → RealTensor)
    (hz : ∀ j k, tensorProductMap (z (some j, some k)) = if j = k then 1 else 0) :
    (∑ q, mixed q (tensorProductMap (z q))) = target d + target d := by
  funext x
  have he : ∀ q : QuadIndex d, mixed q (tensorProductMap (z q)) x =
      2 * tensorProductMap (z q) * coord q.1 x * coord q.2 x := fun q => rfl
  simp only [sum_apply, he, Fintype.sum_prod_type, Fintype.sum_option, coord,
    Option.elim_none, Option.elim_some, hz, mul_ite, ite_mul, mul_zero, zero_mul,
    mul_one, sum_const_zero, zero_add, sum_ite_eq, if_true, mem_univ,
    Pi.add_apply, target]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

section Cancellation

variable {G : Type} [AddCommGroup G] [Module ℚ G]

private theorem quadOrder (P : Form d →ₗ[ℚ] G) :
    Van 3 (fun w => P (quad w)) := by
  intro h k l w
  simp only [step, ← map_sub]
  rw [← map_zero P]
  apply congrArg P
  funext x
  simp only [Pi.sub_apply, Pi.zero_apply, quad, dir_add]
  ring

private theorem quadDouble (P : Form d →ₗ[ℚ] G) (w : Row d) :
    P (quad (w+w)) = (4 : ℚ) • P (quad w) := by
  rw [← map_smul]
  apply congrArg P
  funext x
  simp only [quad, dir_add, Pi.smul_apply, Rat.smul_def]
  push_cast
  ring

private theorem tensorPair (a : Fin s → Space d)
    (P : Form d →ₗ[ℚ] G) (ψ : Fin s → ℝ → G)
    (hv : ∀ i, Van 3 (ψ i))
    (hrep : ∀ w, P (quad w) = ∑ i, ψ i (ev a i w))
    (q : QuadIndex d) (z : RealTensor) :
    (∑ i, TensorProduct.lift (bilinear (ψ i) (hv i)) ((tensorEval a i q) * z)) =
      P (mixed q (tensorProductMap z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [productPure, mixed_axis]
    simp only [map_sub, hrep, map_add, map_zero, ev_axis, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [tensorEval, Matrix.of_apply, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.lift.tmul] <;> rfl
  | add x y hx hy =>
    simp only [mul_add, map_add, sum_add_distrib, hx, hy]

private theorem cancel (a : Fin s → Space d) (ha : Function.Injective a)
    (hw : TensorWitness a) (P : Form d →ₗ[ℚ] G) (φ : Fin s → ℝ → G)
    (hrep : ∀ w, P (quad w) = ∑ i, φ i (ev a i w)) :
    P (target d) = 0 := by
  have hvan : ∀ i, Van (3+(s-1)) (φ i) := by
    intro i
    have h := isolate a ha i (univ.erase i) (notMem_erase i univ)
      (fun w => P (quad w)) φ (quadOrder P) fun w => by
        rw [hrep, add_sum_erase _ _ (mem_univ i)]
    simpa only [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] using h
  obtain ⟨ψ, hv, hψ⟩ := reduceDegree a (fun w => P (quad w)) (quadDouble P)
    (s-1) φ hvan hrep
  obtain ⟨z, hz, hdiag⟩ := hw
  have ht : P (target d) + P (target d) = 0 := by
    rw [← map_add, ← mixed_diag z hdiag, map_sum]
    simp_rw [← tensorPair a P ψ hv hψ]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    have hi : (∑ q, tensorEval a i q * z q) = 0 := congrFun hz i
    rw [← map_sum, hi, map_zero]
  have hs : (2 : ℚ) • P (target d) = 0 := by rw [two_smul, ht]
  exact (smul_eq_zero.mp hs).resolve_left (by norm_num)

private theorem cancelAll (a : Fin s → Space d)
    (hw : TensorWitness a) (P : Form d →ₗ[ℚ] G) (φ : Fin s → ℝ → G)
    (hrep : ∀ w, P (quad w) = ∑ i, φ i (ev a i w)) :
    P (target d) = 0 := by
  classical
  let m := Fintype.card (Set.range a)
  let Y : Fin m ≃ Set.range a := (Fintype.equivFin _).symm
  let b : Fin m → Space d := fun j => (Y j).val
  let f : Fin s → Fin m := fun i => Y.symm ⟨a i, Set.mem_range_self i⟩
  have hba : ∀ i, b (f i) = a i := by
    intro i
    simp [f, b]
  have hb : Function.Injective b := fun _ _ h => Y.injective (Subtype.ext h)
  have hag : ∀ i j, b j = a i → ∀ k, realAug b j k = realAug a i k := by
    intro i j hij k
    cases k <;> simp [realAug, hij]
  have hwb : TensorWitness b := by
    obtain ⟨z, hz, hd⟩ := hw
    refine ⟨z, ?_, hd⟩
    funext j
    obtain ⟨i, hi⟩ := (Y j).property
    have ht : ∀ q, tensorEval b j q = tensorEval a i q := by
      intro q
      simp only [tensorEval, Matrix.of_apply, hag i j hi.symm]
    simp only [Matrix.mulVec_apply_eq_sum, ht]
    exact congrFun hz i
  have hev : ∀ i w, ev b (f i) w = ev a i w := by
    intro i w
    change (∑ k, realAug b (f i) k * w k) = ∑ k, realAug a i k * w k
    simp only [hag i (f i) (hba i)]
  let ψ := fun (j : Fin m) (t : ℝ) => ∑ i, if f i = j then φ i t else 0
  apply cancel b hb hwb P ψ
  intro w
  rw [hrep]
  unfold ψ
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true, hev]

end Cancellation

/-- One affine row contributes its squared gradient functional and one point
mass to every projected measure. -/
def atom (a : Fin s → Space d) (w : Row d) : Form d × Marginal s :=
  (quad w, ∑ i, Finsupp.single (i, ev a i w) 1)

/-- Exact simultaneous marginal cancellation with prescribed second moment. -/
theorem finiteLift (a : Fin s → Space d)
    (hw : TensorWitness a) :
    ∃ ν : Row d →₀ ℚ, ν.sum (fun w c => c • atom a w) = (target d, 0) := by
  classical
  let L := Submodule.span ℚ (Set.range (atom a))
  let P := L.mkQ.comp (LinearMap.inl ℚ (Form d) (Marginal s))
  let H := L.mkQ.comp (LinearMap.inr ℚ (Form d) (Marginal s))
  let φ := fun (i : Fin s) (r : ℝ) => -H (Finsupp.single (i, r) 1)
  have hrep : ∀ w, P (quad w) = ∑ i, φ i (ev a i w) := by
    intro w
    have hz : L.mkQ (atom a w) = 0 :=
      Submodule.Quotient.mk_eq_zero.mpr (Submodule.subset_span (Set.mem_range_self w))
    simp only [φ, sum_neg_distrib, ← map_sum]
    apply eq_neg_of_add_eq_zero_left
    change L.mkQ (quad w, 0) + L.mkQ (0, ∑ i, Finsupp.single (i, ev a i w) 1) = 0
    rw [← map_add]
    simpa only [Prod.mk_add_mk, add_zero, zero_add, atom] using hz
  have hmem : (target d, (0 : Marginal s)) ∈ L :=
    Submodule.Quotient.mk_eq_zero.mp (cancelAll a hw P φ hrep)
  change (target d, (0 : Marginal s)) ∈ Submodule.span ℚ (Set.range (atom a)) at hmem
  rw [← Finsupp.range_linearCombination, LinearMap.mem_range] at hmem
  exact hmem

/-- Smoothing is now separated from the algebraic construction of the law. -/
def Smoothing : Prop :=
  ∀ {s d : ℕ} (a : Fin s → Space d) (ν : Row d →₀ ℚ),
    ν.sum (fun w c => c • atom a w) = (target d, 0) →
    ∀ ε : ℝ, 0 < ε → Nonempty (SignedRows a ε)

theorem tensorToScales_of_smoothing (hsmooth : Smoothing) : TensorToScales := by
  intro s d a hw
  obtain ⟨ν, hν⟩ := finiteLift a hw
  exact hsmooth a ν hν

end AffineLift

/- uncompiled_source. A single uniform contraction suffices. -/
namespace AffineLift

variable {s d : ℕ}

def loss (μ : Row d →₀ ℚ) : ℝ :=
  μ.sum fun w r => max (-(r : ℝ)) 0 * ∑ j, (w (some j))^2

/-- The contraction proved below need not have
any support bound, nor depend on an accuracy parameter. -/
def Halving : Prop :=
  ∀ {s d : ℕ} (a : Fin s → Space d) (μ : Row d →₀ ℚ),
    μ.sum (fun w c => c • atom a w) = (target d, 0) →
    ∃ ν : Row d →₀ ℚ, ν.sum (fun w c => c • atom a w) = (target d, 0) ∧
      ν.sum (fun _ c => c) = 0 ∧ loss ν ≤ loss μ / 2

private theorem clearWeights {m : ℕ} (r : Fin m → ℚ) :
    ∃ (N : ℕ) (p n : Fin m → ℕ), 0 < N ∧ ∀ i,
      (p i : ℝ) - (n i : ℝ) = (N : ℝ) * (r i : ℝ) ∧
      (n i : ℝ) = (N : ℝ) * max (-(r i : ℝ)) 0 := by
  let N := ∏ i, (r i).den
  have hN : 0 < N := prod_pos fun i _ => (r i).den_pos
  have hz : ∀ i, ∃ z : ℤ, (z : ℝ) = (N : ℝ) * (r i : ℝ) := by
    intro i
    obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun j => (r j).den) (mem_univ i)
    refine ⟨(r i).num * k, ?_⟩
    have hden : 0 < ((r i).den : ℝ) := by exact_mod_cast (r i).den_pos
    unfold N
    rw [hk, Rat.cast_def]
    push_cast
    field_simp <;> ring
  choose z he using hz
  refine ⟨N, fun i => (z i).toNat, fun i => (-z i).toNat, hN, ?_⟩
  intro i
  have hc : ∀ x : ℤ, (x.toNat : ℝ) = max (x : ℝ) 0 :=
    fun x => by exact_mod_cast Int.toNat_eq_max x
  rw [hc, hc, Int.cast_neg, mul_max_of_nonneg _ _ (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    mul_neg, mul_zero, ← he]
  constructor
  · rcases le_total 0 (z i : ℝ) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  · rfl

private theorem scalarAtom (a : Fin s → Space d) (w : Row d) (i : Fin s) (y : ℝ) :
    (atom a w).2 (i, y) = if ev a i w = y then 1 else 0 := by
  classical
  simp only [atom, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq,
    ite_and, sum_ite_eq', mem_univ, if_true]

/-- Convert a normalized rational law into integer multiplicities. -/
theorem clearLaw (a : Fin s → Space d) (μ : Row d →₀ ℚ)
    (hμ : μ.sum (fun w c => c • atom a w) = (target d, 0))
    (hzero : μ.sum (fun _ c => c) = 0) (ε : ℝ) (htiny : loss μ < ε) :
    Nonempty (SignedRows a ε) := by
  classical
  let m := Fintype.card μ.support
  let E : Fin m ≃ μ.support := (Fintype.equivFin _).symm
  let w : Fin m → Row d := fun i => (E i).val
  let r := fun i => μ (w i)
  have reindex {M : Type} [AddCommMonoid M] (f : Row d → ℚ → M) :
      (∑ i, f (w i) (r i)) = μ.sum f := by
    refine (E.sum_comp fun x => f x.val (μ x.val)).trans ?_
    exact μ.support.sum_attach (fun x => f x (μ x))
  have hmass : (∑ i, r i) = 0 := (reindex (fun _ c => c)).trans hzero
  have hsum : (∑ i, r i • atom a (w i)) = (target d, 0) :=
    (reindex (fun x c => c • atom a x)).trans hμ
  have hform (x : Fin d → ℝ) :
      (∑ i, (r i : ℝ) * (∑ j, w i (some j) * x j)^2) = ∑ j, (x j)^2 := by
    have hh := congrArg (fun t : Form d × Marginal s => t.1 x) hsum
    simpa only [Prod.fst_sum, Prod.smul_fst, sum_apply, Pi.smul_apply,
      Rat.smul_def, atom, target, quad, dir] using hh
  have hcoord (i : Fin s) (y : ℝ) :
      (∑ k, if ev a i (w k) = y then r k else 0) = 0 := by
    have hh := congrArg (fun t : Form d × Marginal s => t.2 (i, y)) hsum
    simpa only [Prod.snd_sum, Prod.smul_snd, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, scalarAtom, mul_ite, mul_one, mul_zero, Finsupp.zero_apply] using hh
  obtain ⟨N, p, n, hN, hpn⟩ := clearWeights r
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hb : ∀ S : Finset (Fin m), (∑ k ∈ S, r k) = 0 →
      (∑ k ∈ S, p k) = ∑ k ∈ S, n k := by
    intro S hS
    have hc : (∑ k ∈ S, (r k : ℝ)) = 0 := by exact_mod_cast hS
    have hr : (∑ k ∈ S, (p k : ℝ)) = ∑ k ∈ S, (n k : ℝ) := by
      rw [← sub_eq_zero, ← sum_sub_distrib]
      simp_rw [fun k => (hpn k).1]
      rw [← mul_sum, hc, mul_zero]
    exact_mod_cast hr
  refine ⟨⟨m, p, n, fun k j => w k (some j), fun k => w k none, N, hNp,
    hb _ hmass, ?_, ?_, ?_⟩⟩
  · intro i y
    have he : ∀ k, ev a i (w k) =
        w k none + ∑ j, w k (some j) * a i j := by
      intro k
      change (∑ j, realAug a i j * w k j) = _
      rw [Fintype.sum_option]
      simp only [realAug, one_mul]
      exact congrArg (w k none + ·) (sum_congr rfl fun j _ => mul_comm _ _)
    have hx := hcoord i y
    simp_rw [he] at hx
    rw [← sum_filter] at hx
    rw [← sum_filter, ← sum_filter]
    exact (hb _ hx).symm
  · intro x
    rw [← sum_sub_distrib]
    simp_rw [← sub_mul, fun k => (hpn k).1, mul_assoc]
    rw [← mul_sum, hform]
  · have hcost : (∑ i, max (-(r i : ℝ)) 0 * ∑ j, (w i (some j))^2) = loss μ :=
      reindex (fun x c => max (-(c : ℝ)) 0 * ∑ j, (x (some j))^2)
    simp_rw [fun k => (hpn k).2, mul_assoc]
    rw [← mul_sum, hcost, mul_comm ε]
    exact mul_lt_mul_of_pos_left htiny hNp

theorem smoothing_of_halving (h : Halving) : Smoothing := by
  intro s d a μ hμ ε hε
  obtain ⟨ν, hν, hz, _⟩ := h a μ hμ
  have hiter : ∀ k : ℕ, ∃ τ : Row d →₀ ℚ,
      τ.sum (fun w c => c • atom a w) = (target d, 0) ∧
      τ.sum (fun _ c => c) = 0 ∧ loss τ ≤ loss ν / (2 : ℝ)^k := by
    intro k
    induction k with
    | zero => exact ⟨ν, hν, hz, by simp⟩
    | succ k ih =>
      obtain ⟨τ, hτ, _, hk⟩ := ih
      obtain ⟨τ', hτ', hz', hle⟩ := h a τ hτ
      refine ⟨τ', hτ', hz', hle.trans ?_⟩
      rw [pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right hk (by norm_num)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (loss ν / ε) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨τ, hτ, hzτ, ht⟩ := hiter k
  refine clearLaw a τ hτ hzτ ε (ht.trans_lt ?_)
  rw [div_lt_iff₀ (by positivity), mul_comm]
  exact (div_lt_iff₀ hε).mp hk

/- uncompiled_source. The scalars in the laws are rational, while the
dominating cost takes real values. -/
private theorem qExtendStep {V : Type} [AddCommGroup V] [Module ℚ V]
    (p : V → ℝ) (padd : ∀ x y, p (x+y) ≤ p x + p y)
    (psmul : ∀ (r : ℚ) (x : V), 0 < r → p (r • x) = (r : ℝ) * p x)
    (g : V →ₗ.[ℚ] ℝ) (hg : ∀ x : g.domain, g x ≤ p x)
    (y : V) (hy : y ∉ g.domain) :
    ∃ h : V →ₗ.[ℚ] ℝ, g ≤ h ∧ y ∈ h.domain ∧ ∀ x : h.domain, h x ≤ p x := by
  let lo := fun x : g.domain => g x - p ((x : V) - y)
  let hi := fun x : g.domain => p ((x : V) + y) - g x
  have hsep : ∀ a ∈ Set.range lo, ∀ b ∈ Set.range hi, a ≤ b := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    have hu := hg (u + v)
    rw [g.map_add] at hu
    change g u + g v ≤ p ((u : V) + (v : V)) at hu
    have hv := padd ((u : V) - y) ((v : V) + y)
    rw [show (u : V) - y + ((v : V) + y) = (u : V) + (v : V) by abel] at hv
    unfold lo hi
    linarith only [hu, hv]
  obtain ⟨c, hlo, hhi⟩ := exists_between_of_forall_le
    (Set.range_nonempty lo) (Set.range_nonempty hi) hsep
  have hp (x : g.domain) : g x + c ≤ p ((x : V) + y) := by
    have hh : c ≤ p ((x : V) + y) - g x := hhi (Set.mem_range_self x)
    linarith only [hh]
  have hn (x : g.domain) : g x + -c ≤ p ((x : V) + -y) := by
    have hh : g x - p ((x : V) - y) ≤ c := hlo (Set.mem_range_self x)
    rw [← sub_eq_add_neg (x : V) y]
    linarith only [hh]
  refine ⟨g.supSpanSingleton y c hy, g.left_le_sup _ _, ?_, ?_⟩
  · rw [LinearPMap.domain_supSpanSingleton]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  rintro ⟨z, hz⟩
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, u, hu, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
  rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx, RingHom.id_apply]
  change g ⟨x, hx⟩ + r • c ≤ p (x + r • y)
  have hpos (v : V) (t : ℝ) (ht : ∀ a : g.domain, g a + t ≤ p ((a : V) + v))
      (q : ℚ) (hq : 0 < q) : g ⟨x, hx⟩ + q • t ≤ p (x + q • v) := by
    have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast hq.le
    have hh := mul_le_mul_of_nonneg_left (ht (q⁻¹ • ⟨x, hx⟩)) hq'
    rw [← psmul q _ hq, ← Rat.smul_def, g.map_smul] at hh
    change q • (q⁻¹ • g ⟨x, hx⟩ + t) ≤ p (q • (q⁻¹ • x + v)) at hh
    simpa only [smul_add, smul_smul, mul_inv_cancel₀ hq.ne', one_smul] using hh
  rcases lt_trichotomy r 0 with hr | hr | hr
  · simpa only [neg_smul, smul_neg, neg_neg] using hpos (-y) (-c) hn (-r) (neg_pos.mpr hr)
  · subst r
    simpa only [zero_smul, add_zero] using hg ⟨x, hx⟩
  · exact hpos y c hp r hr

private theorem qExtend {V : Type} [AddCommGroup V] [Module ℚ V]
    (p : V → ℝ) (p0 : p 0 = 0) (padd : ∀ x y, p (x+y) ≤ p x + p y)
    (psmul : ∀ (r : ℚ) (x : V), 0 < r → p (r • x) = (r : ℝ) * p x)
    (L : Submodule ℚ V) (f : V →ₗ[ℚ] ℝ) (hf : ∀ x ∈ L, f x ≤ p x) :
    ∃ F : V →ₗ[ℚ] ℝ, (∀ x ∈ L, F x = f x) ∧ ∀ x, F x ≤ p x := by
  let S := {g : V →ₗ.[ℚ] ℝ | ∀ x : g.domain, g x ≤ p x}
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ u ∈ S, ∀ z ∈ C, z ≤ u := by
    intro C hCS hc y hy
    have hd := hc.directedOn
    refine ⟨LinearPMap.sSup C hd, ?_, fun z hz => LinearPMap.le_sSup hd hz⟩
    rintro ⟨x, hx⟩
    obtain ⟨g, hg, hxg⟩ := (LinearPMap.mem_domain_sSup_iff ⟨y, hy⟩ hd).mp hx
    exact (LinearPMap.sSup_apply hd hg ⟨x, hxg⟩).le.trans (hCS hg ⟨x, hxg⟩)
  have hinit : f.toPMap L ∈ S := fun x => hf x x.property
  obtain ⟨g, hfg, hg, hmax⟩ := zorn_le_nonempty₀ S hchain (f.toPMap L) hinit
  have hall (y : V) : y ∈ g.domain := by
    by_contra hy
    obtain ⟨h, hgh, hyh, hh⟩ := qExtendStep p padd psmul g hg y hy
    exact hy ((hmax hh hgh).1 hyh)
  refine ⟨g.toFun.comp (LinearMap.id.codRestrict g.domain hall), ?_, ?_⟩
  · intro x hx
    exact (hfg.2 (x := ⟨x, hx⟩) (y := ⟨x, hall x⟩) rfl).symm
  · exact fun x => hg ⟨x, hall x⟩

/- uncompiled_source. An invariant mean for the intercept.
Sequential averages preserve all earlier uniform upper bounds. -/
namespace InterceptMean

private abbrev Op := (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)

private def Good (T : Op) : Prop :=
  (∀ (f : ℝ → ℝ) (u : ℝ), (∀ x, f x ≤ u) → ∀ x, T f x ≤ u) ∧
  (∀ (f : ℝ → ℝ) (h : ℝ), T (fun x => f (x+h)) = fun x => T f (x+h))

private theorem goodId : Good LinearMap.id :=
  ⟨fun _ _ h => h, fun _ _ => rfl⟩

private theorem goodComp {T U : Op} (hT : Good T) (hU : Good U) : Good (T.comp U) := by
  refine ⟨fun f u hf => hT.1 _ u (hU.1 f u hf), ?_⟩
  intro f h
  change T (U (fun x => f (x+h))) = fun x => T (U f) (x+h)
  rw [hU.2 f h, hT.2 (U f) h]

private def avg (N : ℕ) (h : ℝ) : Op where
  toFun f x := (∑ k ∈ range N, f (x + k • h)) / (N : ℝ)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' c f := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]

private theorem goodAvg (N : ℕ) (h : ℝ) (hN : 0 < (N : ℝ)) : Good (avg N h) := by
  constructor
  · intro f u hf x
    change (∑ k ∈ range N, f (x + k • h)) / (N : ℝ) ≤ u
    rw [div_le_iff₀ hN, mul_comm u]
    calc
      _ ≤ ∑ _k ∈ range N, u := sum_le_sum fun _ _ => hf _
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  · intro f t
    funext x
    change (∑ k ∈ range N, f (x + k • h + t)) / (N : ℝ) =
      (∑ k ∈ range N, f (x + t + k • h)) / (N : ℝ)
    apply congrArg (fun z : ℝ => z / N)
    apply sum_congr rfl
    intro k _
    exact congrArg f (add_right_comm _ _ _)

/-- An arbitrary earlier averaging operation can be followed by one
that makes a given scalar multiple uniformly small from above. -/
private def Tiny (f : ℝ → ℝ) : Prop :=
  ∀ (T : Op), Good T → ∀ c : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ S : Op, Good S ∧ ∀ x, S (T (c • f)) x ≤ ε

private theorem tinyAdd {f g : ℝ → ℝ} (hf : Tiny f) (hg : Tiny g) : Tiny (f+g) := by
  intro T hT c ε hε
  obtain ⟨S, hS, hs⟩ := hf T hT c (ε/2) (half_pos hε)
  obtain ⟨R, hR, hr⟩ := hg (S.comp T) (goodComp hS hT) c (ε/2) (half_pos hε)
  refine ⟨R.comp S, goodComp hR hS, ?_⟩
  intro x
  simp only [LinearMap.comp_apply, smul_add, map_add, Pi.add_apply]
  exact (add_le_add (hR.1 _ _ hs x) (hr x)).trans (add_halves ε).le

private theorem tinyDiff (f : ℝ → ℝ) (C : ℝ) (hf : ∀ x, |f x| ≤ C) (h : ℝ) :
    Tiny ((fun x => f (x+h)) - f) := by
  intro T hT c ε hε
  let B := |c| * C
  let g := T (c • f)
  have hb : ∀ x, |(c • f) x| ≤ B := by
    intro x
    change |c * f x| ≤ |c| * C
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg c)
  have hu : ∀ x, g x ≤ B := hT.1 (c • f) B fun x => (abs_le.mp (hb x)).2
  have hl : ∀ x, -g x ≤ B := by
    intro x
    have ht := hT.1 (-(c • f)) B (fun y => neg_le.mpr (abs_le.mp (hb y)).1) x
    simpa only [map_neg, Pi.neg_apply, g] using ht
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 ((B+B) / ε))
  have hn : 0 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hn' : B+B < (N : ℝ) * ε := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hN)
  refine ⟨avg N h, goodAvg N h hn, ?_⟩
  intro x
  have hd : T (c • ((fun y => f (y+h)) - f)) = (fun y => g (y+h)) - g := by
    rw [smul_sub, map_sub]
    exact congrArg (fun F : ℝ → ℝ => F - g) (hT.2 (c • f) h)
  rw [hd]
  change (∑ k ∈ range N, (g (x + k • h + h) - g (x + k • h))) / (N : ℝ) ≤ ε
  rw [div_le_iff₀ hn, mul_comm ε]
  have he := sum_range_sub (fun k : ℕ => g (x + k • h)) N
  simp only [succ_nsmul, ← add_assoc, zero_smul, add_zero] at he
  rw [he, sub_eq_add_neg]
  exact (add_le_add (hu _) (hl _)).trans hn'.le

private def bounded : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ x, |f x| ≤ C}
  zero_mem' := ⟨0, fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨A, ha⟩ ⟨B, hb⟩
    exact ⟨A+B, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (ha x) (hb x))⟩
  smul_mem' := by
    rintro c f ⟨A, ha⟩
    refine ⟨|c| * A, fun x => ?_⟩
    change |c * f x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha x) (abs_nonneg c)

private def small : Submodule ℝ bounded where
  carrier := {f | Tiny f.val}
  zero_mem' := by
    change Tiny 0
    intro T _ c ε hε
    exact ⟨LinearMap.id, goodId, fun x => by simpa using hε.le⟩
  add_mem' := fun f g hf hg => tinyAdd (f := f.val) (g := g.val) hf hg
  smul_mem' := by
    intro a f hf
    change Tiny f.val at hf
    change Tiny (a • f.val)
    intro T hT c ε hε
    rw [smul_smul]
    exact hf T hT (c*a) ε hε

private def upper (f : bounded) : ℝ := sSup (Set.range f.val)

private theorem leUpper (f : bounded) (x : ℝ) : f.val x ≤ upper f := by
  obtain ⟨C, hC⟩ := f.property
  unfold upper
  refine le_csSup ?_ (Set.mem_range_self x)
  refine ⟨C, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (abs_le.mp (hC y)).2

private theorem upperLe (f : bounded) (u : ℝ) (h : ∀ x, f.val x ≤ u) : upper f ≤ u := by
  unfold upper
  apply csSup_le (Set.range_nonempty f.val)
  rintro _ ⟨x, rfl⟩
  exact h x

private theorem upperSmul (c : ℝ) (hc : 0 < c) (f : bounded) :
    upper (c • f) = c * upper f := by
  apply le_antisymm
  · exact upperLe _ _ fun x => mul_le_mul_of_nonneg_left (leUpper f x) hc.le
  · apply (le_div_iff₀' hc).mp
    exact upperLe _ _ fun x => (le_div_iff₀' hc).mpr (leUpper (c • f) x)

private theorem upperAdd (f g : bounded) : upper (f+g) ≤ upper f + upper g :=
  upperLe _ _ fun x => add_le_add (leUpper f x) (leUpper g x)

private theorem upperSmall (f : small) : 0 ≤ upper f.val := by
  by_contra! h
  have ht : Tiny f.val.val := f.property
  obtain ⟨S, hS, hs⟩ := ht LinearMap.id goodId (-1) (-upper f.val / 2)
    (half_pos (neg_pos.mpr h))
  have hlo : -(S f.val.val 0) ≤ -upper f.val / 2 := by
    simpa only [LinearMap.id_apply, neg_one_smul, map_neg, Pi.neg_apply] using hs 0
  have hhi := hS.1 _ _ (leUpper f.val) 0
  linarith

private theorem makeMean : ∃ M : (ℝ → ℝ) →ₗ[ℝ] ℝ,
    (∀ f : ℝ → ℝ, ∀ l u : ℝ, (∀ x, l ≤ f x ∧ f x ≤ u) → l ≤ M f ∧ M f ≤ u) ∧
    (∀ f : ℝ → ℝ, ∀ C : ℝ, (∀ x, |f x| ≤ C) → ∀ h : ℝ, M (fun x => f (x+h)) = M f) := by
  obtain ⟨F, hF, hle⟩ := exists_extension_of_le_sublinear (E := ↥bounded)
    ⟨small, (0 : small →ₗ[ℝ] ℝ)⟩ upper upperSmul upperAdd upperSmall
  obtain ⟨M, hM⟩ := LinearMap.exists_extend (p := bounded) F
  have he : ∀ g : bounded, M g.val = F g := fun g => DFunLike.congr_fun hM g
  refine ⟨M, ?_, ?_⟩
  · intro f l u hf
    have hb : f ∈ bounded := by
      refine ⟨max (-l) u, fun x => abs_le.mpr ⟨?_, (hf x).2.trans (le_max_right _ _)⟩⟩
      exact (neg_le.mpr (le_max_left (-l) u)).trans (hf x).1
    let g : bounded := ⟨f, hb⟩
    have hneg : M (-f) ≤ -l := (he (-g)).le.trans ((hle (-g)).trans
      (upperLe _ _ fun x => neg_le_neg (hf x).1))
    rw [map_neg] at hneg
    exact ⟨neg_le_neg_iff.mp hneg,
      (he g).le.trans ((hle g).trans (upperLe _ _ fun x => (hf x).2))⟩
  · intro f C hf h
    let f' := fun x => f (x+h)
    have hb' : f' ∈ bounded := ⟨C, fun x => hf (x+h)⟩
    have hb : f' - f ∈ bounded := bounded.sub_mem hb' (show f ∈ bounded from ⟨C, hf⟩)
    let g : bounded := ⟨f'-f, hb⟩
    have hg : g ∈ small := tinyDiff f C hf h
    have hz : M (f'-f) = 0 := (he g).trans (hF ⟨g, hg⟩)
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz

end InterceptMean

private theorem qMean : ∃ M : (ℝ → ℝ) →ₗ[ℚ] ℝ,
    (∀ c : ℝ, M (fun _ => c) = c) ∧
    (∀ f : ℝ → ℝ, ∀ l u : ℝ, (∀ x, l ≤ f x ∧ f x ≤ u) → l ≤ M f ∧ M f ≤ u) ∧
    (∀ f : ℝ → ℝ, ∀ C : ℝ, (∀ x, |f x| ≤ C) → ∀ h : ℝ, M (fun x => f (x+h)) = M f) := by
  obtain ⟨M, hb, ht⟩ := InterceptMean.makeMean
  refine ⟨M.restrictScalars ℚ, ?_, hb, ht⟩
  intro c
  have h := hb (fun _ => c) c c (fun _ => ⟨le_rfl, le_rfl⟩)
  exact le_antisymm h.2 h.1

/- uncompiled_source. Growth strips the terms of degree greater than two
by applying a dilation to all increments of a mixed difference together. -/
section QuadraticDescent

private def qEnergy (x : Row d) : ℝ := ∑ j, (x (some j))^2

private theorem qEnergy_smul (r : ℝ) (x : Row d) :
    qEnergy (r • x) = r^2 * qEnergy x := by
  simp only [qEnergy, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]

private theorem qEnergy_add (x y : Row d) :
    qEnergy (x + y) ≤ 2 * qEnergy x + 2 * qEnergy y := by
  simp only [qEnergy, Pi.add_apply, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith [sq_nonneg (x (some i) - y (some i))]

private theorem qGrowth (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (u : ℕ → ℝ) (hu : ∀ k, b * u k = u (k+1))
    (C : ℝ) (hc : ∀ k, |u k| ≤ a^k * C) : u 0 = 0 := by
  have hb := ha.trans hab
  have he (k : ℕ) : |u k| = b^k * |u 0| := by
    induction k with
    | zero => simp
    | succ k ih => rw [← hu k, abs_mul, abs_of_pos hb, ih, pow_succ', mul_assoc]
  by_contra h
  have hpos := abs_pos.mpr h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / |u 0|) ((one_lt_div ha).mpr hab)
  rw [div_pow, div_lt_iff₀ hpos, div_mul_eq_mul_div₀, lt_div_iff₀ (pow_pos ha k),
    mul_comm C, ← he k] at hk
  exact (hc k).not_gt hk

private theorem qGrowthDiff (b : ℝ) (hb : 4 < b) (m : ℕ) (F : ℕ → Row d → ℝ)
    (hs : ∀ k, Van m (fun x => b * F k x - F (k+1) x))
    (hc : ∀ x, ∃ C : ℝ, ∀ k, |F k x| ≤ 4^k * C) : Van m (F 0) := by
  induction m generalizing F with
  | zero =>
    intro x
    obtain ⟨C, hC⟩ := hc x
    exact qGrowth 4 b (by norm_num) hb (fun k => F k x)
      (fun k => sub_eq_zero.mp (hs k x)) C hC
  | succ m ih =>
    intro z
    apply ih (fun k => step (F k) z)
    · intro k
      have he : (fun x => b * step (F k) z x - step (F (k+1)) z x) =
          step (fun x => b * F k x - F (k+1) x) z := by
        funext x
        unfold step
        ring
      rw [he]
      exact hs k z
    · intro x
      obtain ⟨C, hC⟩ := hc (x+z)
      obtain ⟨D, hD⟩ := hc x
      refine ⟨C+D, fun k => ?_⟩
      rw [mul_add]
      exact (abs_sub _ _).trans (add_le_add (hC k) (hD k))

private theorem qDegree (g : Row d → ℝ) (n : ℕ) (hv : Van (3+n) g)
    (hb : ∀ x, |g x| ≤ qEnergy x) : Van 3 g := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    apply ih
    let F : ℕ → Row d → ℝ := fun k x => g ((2 : ℝ)^k • x)
    have hshift (k : ℕ) (x : Row d) : F (k+1) x = F k (x+x) := by
      simp only [F, pow_succ, mul_smul, two_smul]
    have hvF (k : ℕ) : Van ((3+n)+1) (F k) := by
      induction k with
      | zero => simpa only [F, pow_zero, one_smul] using hv
      | succ k hk =>
        rw [show F (k+1) = fun x => F k (x+x) from funext (hshift k)]
        exact vanDouble hk
    have hpow : (4 : ℝ) < 2^(3+n) := by
      rw [pow_add]
      have h := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n)
      linarith
    have hF : Van (3+n) (F 0) := by
      apply qGrowthDiff _ hpow (3+n) F
      · intro k
        have he : trim (3+n) (F k) = fun x =>
            (2 : ℝ)^(3+n) * F k x - F (k+1) x := by
          funext x
          simp only [trim, Rat.smul_def, Rat.cast_pow, Rat.cast_ofNat, hshift]
        rw [← he]
        exact vanTrim (hvF k)
      · intro x
        refine ⟨qEnergy x, fun k => ?_⟩
        have h := hb ((2 : ℝ)^k • x)
        rw [qEnergy_smul, ← pow_mul, Nat.mul_comm k 2, pow_mul] at h
        norm_num at h
        exact h
    simpa only [F, pow_zero, one_smul] using hF

/-- At the origin the same growth condition removes the linear term. -/
private theorem qDouble (g : Row d → ℝ) (hv : Van 3 g)
    (hb : ∀ x, |g x| ≤ qEnergy x) (h0 : g 0 = 0) (x : Row d) :
    g (x+x) = 4 * g x := by
  let D : Row d → ℝ := fun y => 4 * g y - g (y+y)
  have hvD : Van 2 D := by
    have he : D = trim 2 g := by
      funext z
      norm_num [D, trim, Rat.smul_def]
    rw [he]
    exact vanTrim (n := 2) hv
  have hD0 : D 0 = 0 := by simp [D, h0]
  have hd (y : Row d) : D (y+y) = 2 * D y := by
    have h := hvD y y 0
    simp only [step, zero_add, hD0] at h
    linarith
  have hbD (y : Row d) : |D y| ≤ 8 * qEnergy y := by
    have h := (abs_sub (4 * g y) (g (y+y))).trans
      (add_le_add (le_of_eq (abs_mul _ _)) (hb (y+y)))
    rw [abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at h
    exact h.trans (by linarith [hb y, qEnergy_add y y])
  let v : ℕ → Row d := fun k => ((1/2 : ℝ)^k) • x
  have hv' (k : ℕ) : v (k+1) + v (k+1) = v k := by
    rw [← two_smul ℝ]
    simp only [v, ← mul_smul, pow_succ]
    congr 1
    ring
  have he : D (v 0) = 0 := by
    refine qGrowth (1/4) (1/2) (by norm_num) (by norm_num)
      (fun k => D (v k)) ?_ (8 * qEnergy x) ?_
    · intro k
      have h := hd (v (k+1))
      rw [hv'] at h
      linarith
    · intro k
      apply (hbD (v k)).trans
      unfold v
      rw [qEnergy_smul, ← pow_mul, Nat.mul_comm k 2, pow_mul]
      rw [show (1/2 : ℝ)^2 = 1/4 by norm_num]
      exact le_of_eq (by ring)
  simp only [D, v, pow_zero, one_smul] at he
  exact (sub_eq_zero.mp he).symm

/-- Additivity and local boundedness turn a mixed difference into a
continuous real linear functional. No continuity of the input is assumed. -/
private theorem qExpand (g : Row d → ℝ) (hv : Van 3 g)
    (hb : ∀ x, |g x| ≤ qEnergy x) (h0 : g 0 = 0) (y : Row d) :
    ∃ B : Row d →ₗ[ℝ] ℝ, (∀ x, B x = g (x+y) - g x - g y) ∧
      ∀ x, B x = ∑ i, x (some i) * B (axis (some i) 1) := by
  let f : Row d →+ ℝ := {
    toFun x := g (x+y) - g x - g y
    map_zero' := by simp [h0]
    map_add' := by
      intro x z
      have h := hv y z x 0
      simp only [step, zero_add, h0] at h
      linarith }
  have hf (x : Row d) : |f x| ≤ 3 * qEnergy x + 3 * qEnergy y := by
    change |g (x+y) - g x - g y| ≤ _
    apply (abs_sub _ _).trans
    apply (add_le_add ((abs_sub _ _).trans (add_le_add (hb (x+y)) (hb x))) (hb y)).trans
    linarith [qEnergy_add x y]
  have hEc : Continuous (qEnergy (d := d)) := by
    change Continuous (fun x : Row d => ∑ j, (x (some j))^2)
    fun_prop
  have hcont : Continuous f := by
    have hs : {x : Row d | qEnergy x < 1} ∈ nhds (0 : Row d) :=
      (isOpen_lt hEc continuous_const).mem_nhds (by simp [qEnergy])
    apply f.continuous_of_isBounded_nhds_zero hs
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr
      ⟨3 + 3 * qEnergy y, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    change qEnergy x < 1 at hx
    linarith [hf x]
  let B := (f.toRealLinearMap hcont).toLinearMap
  have hzero : B (axis none 1) = 0 := by
    by_contra hn
    let t := (3 * qEnergy y + 1) / B (axis none 1)
    have h : |B (t • axis none 1)| ≤ 3 * qEnergy (t • axis (d := d) none 1) + 3 * qEnergy y :=
      hf _
    have hE : qEnergy (axis (d := d) none 1) = 0 := by simp [qEnergy, axis, Pi.single_apply]
    rw [map_smul, smul_eq_mul, qEnergy_smul, hE] at h
    have ht : t * B (axis none 1) = 3 * qEnergy y + 1 := div_mul_cancel₀ _ hn
    linarith [(le_abs_self _).trans h]
  refine ⟨B, fun _ => rfl, ?_⟩
  intro x
  have hx : (∑ j, x j • axis j 1) = x := by
    funext i
    simp [sum_apply, Pi.smul_apply, axis, Pi.single_apply, mul_ite]
  calc
    B x = B (∑ j, x j • axis j 1) := congrArg B hx.symm
    _ = _ := by simp only [map_sum, map_smul, Fintype.sum_option, hzero,
      smul_zero, zero_add, add_zero, smul_eq_mul, mul_zero]

private theorem qMoment (μ : Row d →₀ ℚ)
    (hm : μ.sum (fun w c => c • quad w) = target d) (i j : Fin d) :
    (∑ w ∈ μ.support, (μ w : ℝ) * (w (some i) * w (some j))) =
      if i = j then 1 else 0 := by
  have he (x : Fin d → ℝ) :
      (∑ w ∈ μ.support, (μ w : ℝ) * (dir w x)^2) = ∑ k, (x k)^2 := by
    simpa only [Finsupp.sum, sum_apply, Pi.smul_apply, Rat.smul_def, quad, target]
      using congrFun hm x
  have hp (x y : Fin d → ℝ) :
      (∑ w ∈ μ.support, (μ w : ℝ) * (dir w x * dir w y)) = ∑ k, x k * y k := by
    have hadd (w : Row d) : dir w (x+y) = dir w x + dir w y := by
      simp only [dir, Pi.add_apply, mul_add, sum_add_distrib]
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    calc
      _ = (∑ w ∈ μ.support, (μ w : ℝ) * (dir w (x+y))^2) -
          (∑ w ∈ μ.support, (μ w : ℝ) * (dir w x)^2) -
          (∑ w ∈ μ.support, (μ w : ℝ) * (dir w y)^2) := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun w _ => by rw [hadd]; ring
      _ = _ := by
        rw [he, he, he, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by rw [Pi.add_apply]; ring
  have hs (w : Row d) (k : Fin d) : dir w (Pi.single k 1) = w (some k) := by
    simp [dir, Pi.single_apply, mul_ite]
  have ht : (∑ k, Pi.single i (1 : ℝ) k * Pi.single j (1 : ℝ) k) =
      if i = j then 1 else 0 := by
    rw [sum_eq_single i]
    · simp [Pi.single_apply, eq_comm]
    · intro k _ hk
      simp [Pi.single_apply, hk, Ne.symm hk]
    · simp
  simpa only [hs, ht] using hp (Pi.single i 1) (Pi.single j 1)

private theorem qDescent (g : Row d → ℝ) (n : ℕ) (hv : Van (3+n) g)
    (hb : ∀ w, -(∑ j, (w (some j))^2) ≤ g w ∧ g w ≤ 0)
    (μ : Row d →₀ ℚ) (hm : μ.sum (fun w c => c • quad w) = target d) :
    μ.sum (fun w c => (c : ℝ) * g w) ≤ 0 := by
  have h0 : g 0 = 0 :=
    le_antisymm (hb 0).2 (by simpa using (hb 0).1)
  have hbound (x : Row d) : |g x| ≤ qEnergy x := by
    rw [abs_of_nonpos (hb x).2]
    change -g x ≤ ∑ j, (x (some j))^2
    linarith [(hb x).1]
  have h3 := qDegree g n hv hbound
  choose B hB hexp using qExpand g h3 hbound h0
  have hsym (x y : Row d) : B x y = B y x := by
    rw [hB, hB, add_comm y x]
    ring
  have hdiag (x : Row d) : B x x = 2 * g x := by
    rw [hB, qDouble g h3 hbound h0]
    ring
  let e : Fin d → Row d := fun i => axis (some i) 1
  have hrepr (w : Row d) : (μ w : ℝ) * (2 * g w) =
      ∑ i, ∑ j, ((μ w : ℝ) * (w (some i) * w (some j))) * B (e i) (e j) := by
    rw [← hdiag, hexp, mul_sum]
    apply sum_congr rfl
    intro i _
    change (μ w : ℝ) * (w (some i) * B w (e i)) = _
    rw [hsym w, hexp (e i) w, mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by unfold e; ring
  have htrace : 2 * μ.sum (fun w c => (c : ℝ) * g w) = ∑ i, B (e i) (e i) := by
    rw [Finsupp.sum, mul_sum]
    calc
      _ = ∑ w ∈ μ.support, ∑ i, ∑ j,
          ((μ w : ℝ) * (w (some i) * w (some j))) * B (e i) (e j) := by
        exact sum_congr rfl fun w _ => by rw [← hrepr]; ring
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        simp only [← sum_mul, qMoment μ hm, ite_mul, one_mul, zero_mul,
          sum_ite_eq, mem_univ, if_true]
  have ht : (∑ i, B (e i) (e i)) ≤ 0 := by
    apply sum_nonpos
    intro i _
    rw [hdiag]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hb _).2
  linarith

end QuadraticDescent

/- uncompiled_source. Separation on a graph avoids the need to attain an infimum. -/
private theorem loss_nonneg (μ : Row d →₀ ℚ) : 0 ≤ loss μ :=
  sum_nonneg fun _ _ => mul_nonneg (le_max_right _ _) (sum_nonneg fun _ _ => sq_nonneg _)

private theorem loss_single (w : Row d) (q : ℚ) :
    loss (Finsupp.single w q) = max (-(q : ℝ)) 0 * ∑ j, (w (some j))^2 := by
  unfold loss
  rw [Finsupp.sum_single_index] <;> simp

private theorem loss_add (μ ν : Row d →₀ ℚ) : loss (μ+ν) ≤ loss μ + loss ν := by
  classical
  let S := μ.support ∪ ν.support
  have restrictLoss (τ : Row d →₀ ℚ) (ht : τ.support ⊆ S) :
      loss τ = ∑ w ∈ S, max (-(τ w : ℝ)) 0 * ∑ j, (w (some j))^2 := by
    unfold loss
    exact Finsupp.sum_of_support_subset τ ht _ (by intros; simp)
  rw [restrictLoss (μ + ν) Finsupp.support_add,
    restrictLoss μ subset_union_left, restrictLoss ν subset_union_right, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [Finsupp.add_apply, Rat.cast_add, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [show -((μ w : ℝ) + (ν w : ℝ)) = -(μ w : ℝ) + -(ν w : ℝ) by ring]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

private theorem loss_smul (q : ℚ) (μ : Row d →₀ ℚ) (hq : 0 < q) :
    loss (q • μ) = (q : ℝ) * loss μ := by
  have hr : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
  unfold loss
  rw [Finsupp.sum_smul_index (h := fun (w : Row d) (r : ℚ) =>
    max (-(r : ℝ)) 0 * ∑ j, (w (some j))^2) (by intros; simp)]
  unfold Finsupp.sum
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  rw [Rat.cast_mul, ← mul_assoc, mul_max_of_nonneg _ _ hr, mul_neg, mul_zero]

private theorem qFactor {V E : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup E] [Module ℚ E] (T : V →ₗ[ℚ] E) (F : V →ₗ[ℚ] ℝ)
    (h : LinearMap.ker T ≤ LinearMap.ker F) :
    ∃ P : E →ₗ[ℚ] ℝ, ∀ x, P (T x) = F x := by
  let B := ((LinearMap.ker T).liftQ F h).comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨P, hP⟩ := B.exists_extend
  refine ⟨P, fun x => ?_⟩
  let y := T.quotKerEquivRange ((LinearMap.ker T).mkQ x)
  change (P.comp (LinearMap.range T).subtype) y = F x
  rw [hP]
  change (LinearMap.ker T).liftQ F h (T.quotKerEquivRange.symm
    (T.quotKerEquivRange ((LinearMap.ker T).mkQ x))) = F x
  rw [LinearEquiv.symm_apply_apply] <;> rfl

/-- Separate a hypothetical strictly positive lower bound on the cost.
The extra scalar records the multiple of the target, even for a zero target. -/
private theorem qSeparate (a : Fin s → Space d) (ε : ℝ) (hε : 0 < ε)
    (hcost : ∀ ν : Row d →₀ ℚ, ν.sum (fun w c => c • atom a w) = (target d, 0) →
      ε ≤ loss ν) :
    ∃ P : Form d × Marginal s →ₗ[ℚ] ℝ, P (target d, 0) = ε ∧
      ∀ w, -(∑ j, (w (some j))^2) ≤ P (atom a w) ∧ P (atom a w) ≤ 0 := by
  let A := Finsupp.linearCombination ℚ (atom a)
  let t : Form d × Marginal s := (target d, 0)
  let X := (Row d →₀ ℚ) × ℚ
  let T : X →ₗ[ℚ] Form d × Marginal s :=
    { toFun := fun x => A x.1 - x.2 • t
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
        abel
      map_smul' := by
        intro r x
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, smul_assoc,
          RingHom.id_apply] }
  let f : X →ₗ[ℚ] ℝ := (LinearMap.snd ℚ (Row d →₀ ℚ) ℚ).smulRight ε
  let p : X → ℝ := fun x => loss x.1
  have hd : ∀ x ∈ LinearMap.ker T, f x ≤ p x := by
    intro x hx
    change A x.1 - x.2 • t = 0 at hx
    change x.2 • ε ≤ loss x.1
    rw [Rat.smul_def]
    by_cases hq : 0 < x.2
    · have hrep : A (x.2⁻¹ • x.1) = t := by
        rw [map_smul, sub_eq_zero.mp hx, inv_smul_smul₀ hq.ne']
      have h := hcost (x.2⁻¹ • x.1) hrep
      rw [loss_smul _ _ (inv_pos.mpr hq), Rat.cast_inv] at h
      exact (le_inv_mul_iff₀ (by exact_mod_cast hq : (0 : ℝ) < x.2)).mp h
    · have hq' : (x.2 : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hq
      exact (mul_nonpos_of_nonpos_of_nonneg hq' hε.le).trans (loss_nonneg _)
  obtain ⟨F, hF, hle⟩ := qExtend p (by simp [p, loss])
    (fun x y => loss_add x.1 y.1) (fun q x => loss_smul q x.1) (LinearMap.ker T) f hd
  have hker : LinearMap.ker T ≤ LinearMap.ker (F - f) := by
    intro x hx
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hF x hx))
  obtain ⟨P, hP⟩ := qFactor T (F - f) hker
  have bound (ν : Row d →₀ ℚ) (q : ℚ) :
      P (A ν - q • t) + (q : ℝ) * ε ≤ loss ν := by
    have hx := hP (ν, q)
    change P (A ν - q • t) = F (ν, q) - q • ε at hx
    rw [Rat.smul_def] at hx
    rw [hx, sub_add_cancel]
    exact hle (ν, q)
  have htop : P t = ε := by
    have hu := bound 0 (-1)
    have hl := bound 0 1
    simp [loss] at hu hl
    linarith
  refine ⟨P, htop, fun w => ?_⟩
  have hu := bound (Finsupp.single w 1) 0
  have hl := bound (Finsupp.single w (-1)) 0
  rw [loss_single] at hu hl
  simp [A] at hu hl
  constructor <;> linarith

/-- Coarsening or translating the values in every marginal preserves cancellation. -/
private theorem qMarginals (a : Fin s → Space d) (μ : Row d →₀ ℚ)
    (hμ : μ.sum (fun w c => c • atom a w) = (target d, 0)) (σ : ℝ → ℝ) :
    (∑ w ∈ μ.support, μ w • ∑ i, Finsupp.single (i, σ (ev a i w)) (1 : ℚ)) = 0 := by
  let B : Marginal s →ₗ[ℚ] Marginal s :=
    Finsupp.lmapDomain ℚ ℚ (fun z : Fin s × ℝ => (z.1, σ z.2))
  have h := congrArg (fun p : Form d × Marginal s => B p.2) hμ
  simp only [Finsupp.sum, Prod.snd_sum, Prod.smul_snd, atom, map_sum, map_smul,
    map_zero] at h
  simpa only [B, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] using h

private theorem qFirst (a : Fin s → Space d) (μ : Row d →₀ ℚ)
    (hμ : μ.sum (fun w c => c • atom a w) = (target d, 0)) :
    μ.sum (fun w c => c • quad w) = target d := by
  simpa only [Finsupp.sum, Prod.fst_sum, Prod.smul_fst, atom] using congrArg Prod.fst hμ

/-- A mass correction at zero has no loss. This includes empty label sets. -/
private theorem qNormalize (a : Fin s → Space d) (μ : Row d →₀ ℚ)
    (hμ : μ.sum (fun w c => c • atom a w) = (target d, 0)) :
    ∃ ν : Row d →₀ ℚ, ν.sum (fun w c => c • atom a w) = (target d, 0) ∧
      ν.sum (fun _ c => c) = 0 ∧ loss ν ≤ loss μ := by
  let b := μ.sum fun _ c => c
  have hz : b • atom a 0 = 0 := by
    apply Prod.ext
    · funext x
      simp [atom, quad, dir]
    · have h := qMarginals a μ hμ (fun _ => 0)
      simpa only [b, Finsupp.sum, Prod.smul_snd, atom, map_zero, Finset.sum_smul,
        Prod.snd_zero] using h
  refine ⟨μ + Finsupp.single 0 (-b), ?_, ?_, (loss_add _ _).trans ?_⟩
  · change Finsupp.linearCombination ℚ (atom a) (μ + Finsupp.single 0 (-b)) = _
    rw [map_add, Finsupp.linearCombination_single, neg_smul, hz, neg_zero, add_zero]
    exact hμ
  · have hadd : (μ + Finsupp.single 0 (-b)).sum (fun _ c => c) =
        b + (Finsupp.single (0 : Row d) (-b)).sum (fun _ c => c) :=
      Finsupp.sum_add_index' (h := fun (_ : Row d) (c : ℚ) => c)
        (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hadd, Finsupp.sum_single_index (h := fun (_ : Row d) (c : ℚ) => c) rfl]
    exact add_neg_cancel b
  · rw [loss_single]
    simp

/- uncompiled_source. Average the complete functional, since its separate
marginal summands need not be bounded. -/
private def qAvg (M : (ℝ → ℝ) →ₗ[ℚ] ℝ) (F : Row d → ℝ) (w : Row d) : ℝ :=
  M (fun t => F (w + axis none t))

private theorem qAvgStep (M : (ℝ → ℝ) →ₗ[ℚ] ℝ) (F : Row d → ℝ) (v : Row d) :
    step (qAvg M F) v = qAvg M (step F v) := by
  funext w
  change M (fun t => F (w + v + axis none t)) - M (fun t => F (w + axis none t)) =
    M (fun t => F (w + axis none t + v) - F (w + axis none t))
  rw [← map_sub]
  apply congrArg M
  funext t
  rw [Pi.sub_apply, add_right_comm w v]

private theorem qAvgVan (M : (ℝ → ℝ) →ₗ[ℚ] ℝ) (F : Row d → ℝ)
    (n : ℕ) (hf : Van n F) : Van n (qAvg M F) := by
  induction n generalizing F with
  | zero =>
    intro w
    have hz : ∀ x, F x = 0 := hf
    have h : (fun t => F (w + axis none t)) = 0 := funext fun t => hz _
    exact (congrArg M h).trans (map_zero M)
  | succ n ih =>
    intro v
    rw [qAvgStep]
    exact ih _ (hf v)

private def qBound (F : Row d → ℝ) : Prop :=
  ∀ w, ∃ C : ℝ, ∀ t, |F (w + axis none t)| ≤ C

private theorem qBoundStep (F : Row d → ℝ) (hf : qBound F) (v : Row d) :
    qBound (step F v) := by
  intro w
  obtain ⟨B, hb⟩ := hf (w+v)
  obtain ⟨C, hc⟩ := hf w
  refine ⟨B+C, fun t => ?_⟩
  unfold step
  rw [add_right_comm w _ v]
  exact (abs_sub _ _).trans (add_le_add (hb t) (hc t))

private theorem qShift (M : (ℝ → ℝ) →ₗ[ℚ] ℝ)
    (ht : ∀ f : ℝ → ℝ, ∀ C : ℝ, (∀ x, |f x| ≤ C) → ∀ h : ℝ, M (fun x => f (x+h)) = M f)
    (F : Row d → ℝ) (hf : qBound F) (w : Row d) (r : ℝ) :
    qAvg M F (w + axis none r) = qAvg M F w := by
  obtain ⟨C, hc⟩ := hf w
  refine Eq.trans ?_ (ht (fun t => F (w + axis none t)) C hc r)
  unfold qAvg
  apply congrArg M
  funext t
  rw [add_assoc, add_comm (axis (d := d) none r)]
  have ha : axis (d := d) none t + axis none r = axis none (t+r) := by
    funext k
    cases k <;> simp [axis, Pi.single_apply]
  rw [ha]

/-- A correction in the intercept moves each differencing direction
to the kernel of the next evaluation. -/
private theorem qEliminate (a : Fin s → Space d) (M : (ℝ → ℝ) →ₗ[ℚ] ℝ)
    (ht : ∀ f : ℝ → ℝ, ∀ C : ℝ, (∀ x, |f x| ≤ C) → ∀ h : ℝ, M (fun x => f (x+h)) = M f)
    (S : Finset (Fin s)) (F H : Row d → ℝ) (φ : Fin s → ℝ → ℝ)
    (hb : qBound F) (hh : Van 3 H)
    (hrep : ∀ w, F w = H w + ∑ i ∈ S, φ i (ev a i w)) :
    Van (3+S.card) (qAvg M F) := by
  induction S using Finset.induction_on generalizing F H φ with
  | empty =>
    have he : F = H := funext fun w => by simpa using hrep w
    rw [card_empty, Nat.add_zero, he]
    exact qAvgVan M H 3 hh
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, ← Nat.add_assoc]
    intro v
    let r := -ev a i v
    let u := v + axis none r
    have hu : ev a i u = 0 := by simp [u, r, ev_axis, realAug]
    have hstep : step (qAvg M F) v = qAvg M (step F u) := by
      rw [← qAvgStep]
      funext w
      unfold step u
      rw [← add_assoc, qShift M ht F hb]
    rw [hstep]
    apply ih (step F u) (step H u) (fun j => step (φ j) (ev a j u))
      (qBoundStep F hb u) (vanUp hh u)
    intro w
    simp only [step, hrep, sum_insert hi, map_add, hu, add_zero, sum_sub_distrib]
    abel

private theorem qTranslate (a : Fin s → Space d) (μ : Row d →₀ ℚ)
    (hμ : μ.sum (fun w c => c • atom a w) = (target d, 0)) (t : ℝ) :
    (∑ w ∈ μ.support, μ w • atom a (w + axis none t)) = (target d, 0) := by
  have hq (w : Row d) : quad (w + axis none t) = quad w := by
    funext x
    simp [quad, dir_add, dir_axis, coord]
  apply Prod.ext
  · simpa only [Finsupp.sum, Prod.fst_sum, Prod.smul_fst, atom, hq] using qFirst a μ hμ
  · simpa only [Prod.snd_sum, Prod.smul_snd, atom, map_add, ev_axis, realAug, one_mul]
      using qMarginals a μ hμ (fun x => x + t)

private theorem qNoGap (a : Fin s → Space d) (μ : Row d →₀ ℚ)
    (hμ : μ.sum (fun w c => c • atom a w) = (target d, 0))
    (P : Form d × Marginal s →ₗ[ℚ] ℝ)
    (hp : ∀ w, -(∑ j, (w (some j))^2) ≤ P (atom a w) ∧ P (atom a w) ≤ 0) :
    P (target d, 0) ≤ 0 := by
  obtain ⟨M, hc, hbound, ht⟩ := qMean
  let F := fun w => P (atom a w)
  let B := P.comp (LinearMap.inl ℚ (Form d) (Marginal s))
  let D := P.comp (LinearMap.inr ℚ (Form d) (Marginal s))
  let φ := fun (i : Fin s) (t : ℝ) => D (Finsupp.single (i,t) 1)
  have hr : ∀ w, F w = B (quad w) + ∑ i, φ i (ev a i w) := by
    intro w
    unfold φ
    rw [← map_sum]
    change P (atom a w) = P (quad w, 0) + P (0, ∑ i, Finsupp.single (i, ev a i w) 1)
    rw [← map_add]
    simp only [atom, Prod.mk_add_mk, zero_add, add_zero]
  have he (w : Row d) (t : ℝ) :
      -(∑ j, (w (some j))^2) ≤ F (w + axis none t) ∧ F (w + axis none t) ≤ 0 := by
    simpa only [F, Pi.add_apply, axis, Pi.single_apply, reduceCtorEq, if_false,
      add_zero] using hp (w + axis none t)
  have hb : qBound F := by
    intro w
    refine ⟨∑ j, (w (some j))^2, fun t => ?_⟩
    rw [abs_of_nonpos (he w t).2]
    exact neg_le.mp (he w t).1
  have hv := qEliminate a M ht univ F (fun w => B (quad w)) φ hb (quadOrder B) hr
  have hdes := qDescent (qAvg M F) _ hv
    (fun w => hbound _ _ _ (he w)) μ (qFirst a μ hμ)
  have heval : (∑ w ∈ μ.support, μ w • (fun t => F (w + axis none t))) =
      (fun _ : ℝ => P (target d, 0)) := by
    funext t
    have h := congrArg P (qTranslate a μ hμ t)
    simpa only [sum_apply, Pi.smul_apply, F, map_sum, map_smul] using h
  have hh := congrArg M heval
  rw [hc] at hh
  simp only [map_sum, map_smul, Rat.smul_def] at hh
  exact hh.symm.le.trans hdes

/-- A positive lower bound would separate the target from its
representations. Averaging and the nonpositive trace rule this out. -/
theorem halving : Halving := by
  intro s d a μ hμ
  by_cases hpos : 0 < loss μ
  · have he := half_pos hpos
    have hex : ∃ ν : Row d →₀ ℚ, ν.sum (fun w c => c • atom a w) = (target d, 0) ∧
        loss ν < loss μ / 2 := by
      by_contra! hn
      obtain ⟨P, heq, hp⟩ := qSeparate a _ he hn
      have hle := qNoGap a μ hμ P hp
      rw [heq] at hle
      exact he.not_ge hle
    obtain ⟨ν, hν, hlt⟩ := hex
    obtain ⟨τ, hτ, hz, hle⟩ := qNormalize a ν hν
    exact ⟨τ, hτ, hz, hle.trans hlt.le⟩
  · obtain ⟨ν, hν, hz, hle⟩ := qNormalize a μ hμ
    exact ⟨ν, hν, hz, by linarith [le_of_not_gt hpos]⟩

theorem tensorToScales : TensorToScales :=
  tensorToScales_of_smoothing (smoothing_of_halving halving)

end AffineLift

private abbrev Copies {m : ℕ} (p : Fin m → ℕ) := Σ k, Fin (p k)

private def values {m d : ℕ} (p : Fin m → ℕ) (c : Fin m → ℝ)
    (u : Fin m → Fin d → ℝ) (x : Space d) (b : Copies p) : ℝ :=
  c b.1 + ∑ j, u b.1 j * x j

private theorem valueCount {m d : ℕ} (p : Fin m → ℕ) (c : Fin m → ℝ)
    (u : Fin m → Fin d → ℝ) (x : Space d) (y : ℝ) :
    Fintype.card {b : Copies p // values p c u x b = y} =
      ∑ k, if c k + (∑ j, u k j * x j) = y then p k else 0 := by
  classical
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, Fintype.sum_sigma]
  apply sum_congr rfl
  intro k _
  by_cases h : c k + (∑ j, u k j * x j) = y <;> simp [values, h]

private def energy {m d : ℕ} (p : Fin m → ℕ) (u : Fin m → Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ k, (p k : ℝ) * (∑ j, u k j * x j)^2

private def massTrace {m d : ℕ} (p : Fin m → ℕ) (u : Fin m → Fin d → ℝ) : ℝ :=
  ∑ k, (p k : ℝ) * ∑ j, (u k j)^2

private theorem valueEnergy {m d : ℕ} (p : Fin m → ℕ) (c : Fin m → ℝ)
    (u : Fin m → Fin d → ℝ) (x y : Space d) :
    (∑ b, (values p c u x b - values p c u y b)^2) =
      energy p u (fun j => x j - y j) := by
  rw [Fintype.sum_sigma]
  unfold energy
  apply sum_congr rfl
  intro k _
  simp only [values, add_sub_add_left_eq_sub, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, sum_sub_distrib]

/-- Lagrange's identity gives the trace correction without a spectral choice. -/
private theorem lagrangeRows {d : ℕ} (u x : Fin d → ℝ) :
    (∑ i, ∑ j, ((u i * x j - u j * x i) / Real.sqrt 2)^2) =
      (∑ i, (u i)^2) * (∑ j, (x j)^2) - (∑ i, u i * x i)^2 := by
  calc
    _ = ∑ i, ∑ j, (((u i)^2 * (x j)^2 + (x i)^2 * (u j)^2) / 2 -
        (u i * x i) * (u j * x j)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ = _ := by
      simp only [sum_sub_distrib, ← sum_div, sum_add_distrib, ← sum_mul_sum]
      ring

private abbrev CorrIndex {m : ℕ} (p : Fin m → ℕ) (d : ℕ) :=
  Copies p × Fin d × Fin d

private def correction {m d : ℕ} (p : Fin m → ℕ)
    (u : Fin m → Fin d → ℝ) (x : Space d) (z : CorrIndex p d) : ℝ :=
  (u z.1.1 z.2.1 * x z.2.2 - u z.1.1 z.2.2 * x z.2.1) / Real.sqrt 2

private theorem correctionEnergy {m d : ℕ} (p : Fin m → ℕ)
    (u : Fin m → Fin d → ℝ) (x y : Space d) :
    (∑ z, (correction p u x z - correction p u y z)^2) =
      massTrace p u * dist x y ^ 2 - energy p u (fun j => x j - y j) := by
  let v : Fin d → ℝ := fun j => x j - y j
  have hs : dist x y ^ 2 = ∑ j, (v j)^2 := by
    simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, v]
  have hδ : ∀ (b : Copies p) (i j : Fin d),
      correction p u x (b, i, j) - correction p u y (b, i, j) =
        (u b.1 i * v j - u b.1 j * v i) / Real.sqrt 2 := by
    intro b i j
    simp only [correction, v]
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_sigma, hs]
  unfold massTrace energy
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  simp only [Fintype.sum_prod_type, hδ, lagrangeRows, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, v]
  ring

private theorem normalizedJoin {I J : Type} [Fintype I] [Fintype J]
    (l : ℝ) (hl : 0 < l) (x y : I → ℝ) (u v : J → ℝ) :
    (∑ z : I ⊕ J, (Sum.elim x u z / Real.sqrt l - Sum.elim y v z / Real.sqrt l)^2) =
      ((∑ i, (x i - y i)^2) + ∑ j, (u j - v j)^2) / l := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← sub_div, div_pow,
    Real.sq_sqrt hl.le, ← sum_div, add_div]

private theorem rowsToScales {s d : ℕ} (a : Fin s → Space d)
    (hlaws : ∀ ε : ℝ, 0 < ε → Nonempty (SignedRows a ε)) : TwoScales a := by
  classical
  intro N
  let ε := 1 / ((N : ℝ) + 1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨R⟩ := hlaws ε he
  let T := massTrace R.n R.u
  have hT : 0 ≤ T := by unfold T massTrace; positivity
  have hD : 0 < R.L + T := add_pos_of_pos_of_nonneg R.scale_pos hT
  have hq : T / (R.L + T) < ε := (div_lt_iff₀ hD).mpr <| by
    rw [mul_add]
    exact lt_of_lt_of_le R.tiny (le_add_of_nonneg_right (mul_nonneg he.le hT))
  let P := Copies R.p
  let M := Copies R.n
  let U : Fin s → P → ℝ := fun i => values R.p R.c R.u (a i)
  let V : Fin s → M → ℝ := fun i => values R.n R.c R.u (a i)
  let W := fun i => correction R.n R.u (a i)
  have hsize : Fintype.card P = Fintype.card M := by
    simp only [P, M, Copies, Fintype.card_sigma, Fintype.card_fin, R.balance]
  let e : P ≃ M := Fintype.equivOfCardEq hsize
  have hmatch : ∀ i, ∃ τ : Equiv.Perm P, ∀ k, U i (τ k) = V i (e k) := by
    intro i
    have hcounts : ∀ y, Fintype.card {k : M // V i k = y} =
        Fintype.card {k : P // U i k = y} := by
      intro y
      unfold V U
      rw [valueCount, valueCount]
      exact R.fibers i y
    let E : ∀ y, {k : M // V i k = y} ≃ {k : P // U i k = y} :=
      fun y => Fintype.equivOfCardEq (hcounts y)
    exact ⟨e.trans (Equiv.ofFiberEquiv E), fun k => Equiv.ofFiberEquiv_map E (e k)⟩
  choose τ hτ using hmatch
  let K := P ⊕ CorrIndex R.n d
  let f : Fin s → K → ℝ := fun i z => Sum.elim (U i) (W i) z / Real.sqrt (R.L + T)
  let σ : Fin s → Equiv.Perm K := fun i => Equiv.sumCongr (τ i) (Equiv.refl _)
  refine ⟨K, inferInstance, T / (R.L + T), hq, f, σ, ?_, ?_⟩
  · intro i j
    have hmoment : energy R.p R.u (fun k => a i k - a j k) -
        energy R.n R.u (fun k => a i k - a j k) = R.L * dist (a i) (a j)^2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      exact R.moment (fun k => a i k - a j k)
    change (∑ z : P ⊕ CorrIndex R.n d, (Sum.elim (U i) (W i) z / Real.sqrt (R.L + T) -
      Sum.elim (U j) (W j) z / Real.sqrt (R.L + T))^2) = _
    rw [normalizedJoin _ hD]
    unfold U W
    rw [valueEnergy, correctionEnergy, div_eq_iff hD.ne']
    unfold T
    linarith only [hmoment]
  · intro i j
    have hperm : ∀ i z, f i (σ i z) =
        Sum.elim (V i ∘ e) (W i) z / Real.sqrt (R.L + T) := by
      intro i z
      cases z with
      | inl k =>
        change U i (τ i k) / Real.sqrt (R.L + T) = V i (e k) / Real.sqrt (R.L + T)
        rw [hτ]
      | inr _ => rfl
    simp_rw [hperm]
    rw [normalizedJoin _ hD]
    have heq : (∑ k, ((V i ∘ e) k - (V j ∘ e) k)^2) =
        ∑ k, (V i k - V j k)^2 := e.sum_comp fun k => (V i k - V j k)^2
    rw [heq]
    unfold V W
    rw [valueEnergy, correctionEnergy]
    unfold T
    ring

theorem spherical_real_rows_ramsey_of_lift {s d : ℕ}
    (a : Fin s → Space d)
    (hsphere : ∃ c : Space d, ∃ r : ℝ, ∀ i, dist (a i) c = r)
    (hrows : LinearIndependent ℝ (fun i : Fin s => fun q : Option (Fin d) × Option (Fin d) =>
      realAug a i q.1 * realAug a i q.2))
    (hlift : TensorToScales) : Ramsey a :=
  lineSwitch (@OrbitWords.orbitImage) a (rowsToScales a (hlift a (rowLift a hsphere hrows)))

-- End real kernel
namespace CircleConsequence

/- uncompiled_source. Source: upstream ComparatorChallenges, EuclideanRamseyCircle.lean. -/
private lemma planeDist (x y : Space 2) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- The squared norm of B u - A v is A B times the squared third side.
With a common center, a vanishing determinant makes that vector zero. -/
private lemma noncollinear (x y z c : Space 2) (r : ℝ)
    (hx : dist x c = r) (hy : dist y c = r) (hz : dist z c = r)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) ≠ 0 := by
  intro h
  let A := dist y x ^ 2
  let B := dist z x ^ 2
  have sphere (t : Space 2) (ht : dist t c = r) :
      dist t x ^ 2 = 2 * ((c 0 - x 0) * (t 0 - x 0) + (c 1 - x 1) * (t 1 - x 1)) := by
    have eq : dist t c ^ 2 = dist x c ^ 2 := by rw [ht,hx]
    rw [planeDist, planeDist] at eq
    rw [planeDist]
    linear_combination eq
  have d₀ : B * (y 0 - x 0) - A * (z 0 - x 0) = 0 := by
    unfold A B
    rw [sphere z hz, sphere y hy]
    linear_combination 2 * (c 1 - x 1) * h
  have d₁ : B * (y 1 - x 1) - A * (z 1 - x 1) = 0 := by
    unfold A B
    rw [sphere z hz, sphere y hy]
    linear_combination -2 * (c 0 - x 0) * h
  have impossible : A * B * dist y z ^ 2 = 0 := by
    calc
      _ = (B * (y 0 - x 0) - A * (z 0 - x 0)) ^ 2 +
          (B * (y 1 - x 1) - A * (z 1 - x 1)) ^ 2 := by
        unfold A B
        rw [planeDist y x,planeDist z x,planeDist y z]
        ring
      _ = 0 := by rw [d₀,d₁]; norm_num
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (dist_ne_zero.mpr hxy.symm))
    (pow_ne_zero 2 (dist_ne_zero.mpr hxz.symm))) (pow_ne_zero 2 (dist_ne_zero.mpr hyz))) impossible

abbrev CoeffLine := Option (Fin 2) → ℝ

private def value {s : ℕ} (a : Fin s → Space 2) (b : CoeffLine) (j : Fin s) :=
  ∑ u, b u * realAug a j u

private def line (b u v : ℝ) : CoeffLine
  | none => b
  | some k => ![u,v] k

private lemma evalLine {s : ℕ} (a : Fin s → Space 2) (b u v : ℝ) (j : Fin s) :
    value a (line b u v) j = b + (u * a j 0 + v * a j 1) := by
  simp [value,Fintype.sum_option,Fin.sum_univ_two,line,realAug]

variable {s : ℕ}

private lemma separatePair (a : Fin s → Space 2) (ha : Function.Injective a)
    (hsphere : ∃ c : Space 2, ∃ r : ℝ, ∀ i, dist (a i) c = r)
    (i j k : Fin s) (hj : j ≠ i) (hk : k ≠ i) :
    ∃ b, value a b i ≠ 0 ∧ value a b j = 0 ∧ value a b k = 0 := by
  by_cases h : j = k
  · subst k
    let u := a i 0 - a j 0
    let v := a i 1 - a j 1
    refine ⟨line (-(u * a j 0 + v * a j 1)) u v, ?_, ?_, ?_⟩
    · rw [evalLine]
      have ne : dist (a i) (a j) ^ 2 ≠ 0 := pow_ne_zero _ (dist_ne_zero.mpr (ha.ne hj.symm))
      rw [planeDist] at ne
      intro hh
      apply ne
      unfold u v at hh
      linear_combination hh
    · rw [evalLine,neg_add_cancel]
    · rw [evalLine,neg_add_cancel]
  obtain ⟨c,r,hc⟩ := hsphere
  have det := noncollinear (a i) (a j) (a k) c r (hc i) (hc j) (hc k)
    (ha.ne hj.symm) (ha.ne hk.symm) (ha.ne h)
  let u := a j 1 - a k 1
  let v := a k 0 - a j 0
  refine ⟨line (-(u * a j 0 + v * a j 1)) u v, ?_, ?_, ?_⟩
  · rw [evalLine]
    intro hz
    apply det
    unfold u v at hz
    linear_combination hz
  · rw [evalLine,neg_add_cancel]
  · rw [evalLine]
    unfold u v
    ring

private lemma separateSmall (a : Fin s → Space 2) (ha : Function.Injective a)
    (hsphere : ∃ c : Space 2, ∃ r : ℝ, ∀ i, dist (a i) c = r)
    (i : Fin s) (t : Finset (Fin s)) (h : t.card ≤ 2) (hi : i ∉ t) :
    ∃ b, value a b i ≠ 0 ∧ ∀ j ∈ t, value a b j = 0 := by
  by_cases ht : t.Nonempty
  · obtain ⟨j,hj⟩ := ht
    have small : (t.erase j).card ≤ 1 := by rw [card_erase_of_mem hj]; omega
    obtain ⟨k,hk,hcover⟩ : ∃ k ∈ t, ∀ l ∈ t, l = j ∨ l = k := by
      by_cases hh : (t.erase j).Nonempty
      · obtain ⟨k,hk⟩ := hh
        exact ⟨k,(mem_erase.mp hk).2,fun l hl => or_iff_not_imp_left.mpr fun hlj =>
          card_le_one_iff.mp small (mem_erase.mpr ⟨hlj,hl⟩) hk⟩
      · exact ⟨j,hj,fun l hl => Or.inl (by
          by_contra hn
          exact hh ⟨l,mem_erase.mpr ⟨hn,hl⟩⟩)⟩
    obtain ⟨b,hb,bj,bk⟩ := separatePair a ha hsphere i j k
      (fun e => hi (e ▸ hj)) (fun e => hi (e ▸ hk))
    refine ⟨b,hb,?_⟩
    intro l hl
    rcases hcover l hl with rfl | rfl
    · exact bj
    · exact bk
  · exact ⟨line 1 0 0,by simp [evalLine],fun j hj => (ht ⟨j,hj⟩).elim⟩

/-- Test a dependence against the ordered tensor product of two lines. -/
private lemma productTest (a : Fin s → Space 2) (g : Fin s → ℝ)
    (hg : ∑ i, g i • (realRows a).row i = 0) (b c : CoeffLine) :
    (∑ i, g i * (value a b i * value a c i)) = 0 := by
  have coord (q : QuadIndex 2) :
      (∑ i, g i * (realAug a i q.1 * realAug a i q.2)) = 0 := by
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,realRows,
      Matrix.row,Matrix.of_apply] using congrFun hg q
  calc
    _ = ∑ i, ∑ q : QuadIndex 2, b q.1 * c q.2 *
        (g i * (realAug a i q.1 * realAug a i q.2)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      unfold value
      rw [sum_mul,mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      ring
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun q _ => by rw [← mul_sum,coord q,mul_zero]

theorem circle_rows (a : Fin s → Space 2) (hs5 : s ≤ 5) (ha : Function.Injective a)
    (hsphere : ∃ c : Space 2, ∃ r : ℝ, ∀ i, dist (a i) c = r) :
    LinearIndependent ℝ (realRows a).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let t := (univ : Finset (Fin s)).erase i
  have ht : t.card ≤ 4 := by
    simp only [t,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨u,hu,hsize⟩ := exists_subset_card_eq (min_le_right 2 t.card)
  have small : (t \ u).card ≤ 2 := by rw [card_sdiff_of_subset hu,hsize]; omega
  have hi : i ∉ t := notMem_erase _ _
  obtain ⟨b,hb,hbu⟩ := separateSmall a ha hsphere i u (by omega) (fun h => hi (hu h))
  obtain ⟨c,hc,hcu⟩ := separateSmall a ha hsphere i (t \ u) small
    (fun h => hi (mem_sdiff.mp h).1)
  have htest := productTest a g hg b c
  rw [sum_eq_single i] at htest
  · exact (mul_eq_zero.mp htest).resolve_right (mul_ne_zero hb hc)
  · intro j _ hji
    by_cases hj : j ∈ u
    · rw [hbu j hj,zero_mul,mul_zero]
    · rw [hcu j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hji,mem_univ _⟩,hj⟩),mul_zero,mul_zero]
  · simp

theorem at_most_five_circle_points_ramsey {s : ℕ} (a : Fin s → Space 2)
    (hs : 0 < s) (hs5 : s ≤ 5) (ha : Function.Injective a)
    (hsphere : ∃ c : Space 2, ∃ r : ℝ, ∀ i, dist (a i) c = r) : Ramsey a := by
  exact spherical_real_rows_ramsey_of_lift a hsphere (circle_rows a hs5 ha hsphere) AffineLift.tensorToScales

end CircleConsequence
end EuclideanRamsey

end

end OAI
