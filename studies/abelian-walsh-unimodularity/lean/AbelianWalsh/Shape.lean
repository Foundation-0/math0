import AbelianWalsh.Flats

/-
Every member of the five-rule family is constant on an affine hyperplane, or is a V-set, or is the
complement of a V-set.  Pulled back along a projection this describes `S ∩ (S + c)` for each `c`.
-/

namespace AbelianWalsh

/-- `Y` is constant on an affine hyperplane parallel to `c`, or it or its complement is a V-set whose
centre contains `c`. -/
inductive Shape {k : Nat} (c : V k) (Y : Subset k) : Prop
  | flat (l : V k → Bool) (v : V k) (e b : Bool) (hl : Lin l) (hv : l v = true) (hc : l c = false)
      (h : ∀ x, l x = e → Y x = b)
  | pos (x : V k) (A B : Subset k) (h : VP A B) (ha : A c = true) (hb : B c = true)
      (e : ∀ y, vset x A B y = Y y)
  | neg (x : V k) (A B : Subset k) (h : VP A B) (ha : A c = true) (hb : B c = true)
      (e : ∀ y, vset x A B y = !Y y)

theorem Shape.not {k : Nat} {c : V k} {Y : Subset k} (h : Shape c Y) : Shape c (fun x => !Y x) := by
  cases h with
  | flat l v e b hl hv hc h => exact .flat l v e (!b) hl hv hc (fun x hx => by rw [h x hx])
  | pos x A B h ha hb e => exact .neg x A B h ha hb (fun y => by rw [e, Bool.not_not])
  | neg x A B h ha hb e => exact .pos x A B h ha hb e

theorem Shape.congr {k : Nat} {c : V k} {Y Z : Subset k} (h : Shape c Y) (e : ∀ y, Y y = Z y) :
    Shape c Z := by
  rw [← show Y = Z from funext e]; exact h

/-- Pull back along a surjective linear map with fibres of size `2^j`. -/
structure Pull (m n : Nat) (q : V m → V n) (s : V n → V m) (d : Nat) : Prop where
  add : ∀ x y, q (x + y) = q x + q y
  sec : ∀ x, q (s x) = x
  card : ∀ S : Subset n, AbelianWalsh.card (fun x => S (q x)) = d * AbelianWalsh.card S

theorem Pull.zero {m n d : Nat} {q : V m → V n} {s : V n → V m} (h : Pull m n q s d) : q 0 = 0 := by
  have := h.add 0 0
  rw [AbelianWalsh.add_zero] at this
  exact add_left_eq_self.1 this.symm

theorem Pull.pow {m n d : Nat} {q : V m → V n} {s : V n → V m} (h : Pull m n q s d) :
    2 ^ m = d * 2 ^ n := by
  have := h.card (fun _ => true)
  rwa [card_univ, card_univ] at this

theorem Pull.sub {m n d : Nat} {q : V m → V n} {s : V n → V m} (h : Pull m n q s d) {A : Subset n}
    (hA : IsSub A) : IsSub (fun x => A (q x)) :=
  ⟨by show A (q 0) = true; rw [h.zero, hA.zero], fun x y hx hy => by
    show A (q (x + y)) = true; rw [h.add]; exact hA.add _ _ hx hy⟩

theorem Pull.quarter {m n d : Nat} {q : V m → V n} {s : V n → V m} (h : Pull m n q s d) {A : Subset n}
    (hA : 4 * AbelianWalsh.card A ≤ 2 ^ n) :
    4 * AbelianWalsh.card (fun x => A (q x)) ≤ 2 ^ m := by
  rw [h.card, h.pow, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left d hA

theorem Pull.vp {m n d : Nat} {q : V m → V n} {s : V n → V m} (h : Pull m n q s d) {A B : Subset n}
    (hAB : VP A B) : VP (fun x => A (q x)) (fun x => B (q x)) :=
  ⟨h.sub hAB.sa, h.sub hAB.sb, h.quarter hAB.ca, h.quarter hAB.cb, fun x => by
    obtain ⟨a, b, ha, hb, e⟩ := hAB.span (q x)
    refine ⟨s a, x + s a, by show A (q (s a)) = true; rw [h.sec, ha], ?_, by simp only [ac]⟩
    show B (q (x + s a)) = true
    rw [h.add, h.sec, e, show a + b + a = b by simp only [ac], hb]⟩

theorem Pull.vset {m n d : Nat} {q : V m → V n} {s : V n → V m} (h : Pull m n q s d) (x : V n)
    (A B : Subset n) (y : V m) :
    AbelianWalsh.vset (s x) (fun x => A (q x)) (fun x => B (q x)) y = AbelianWalsh.vset x A B (q y) := by
  unfold AbelianWalsh.vset
  show (A (q (y + s x)) || B (q (y + s x))) = _
  rw [h.add, h.sec]

theorem Pull.shape {m n d : Nat} {q : V m → V n} {s : V n → V m} (h : Pull m n q s d) {Y : Subset n}
    (hY : Shape 0 Y) {c : V m} (hc : q c = 0) : Shape c (fun x => Y (q x)) := by
  cases hY with
  | flat l v e b hl hv h0 h1 =>
    exact .flat (fun x => l (q x)) (s v) e b (fun x y => by show l (q (x + y)) = _; rw [h.add, hl])
      (by show l (q (s v)) = true; rw [h.sec, hv]) (by show l (q c) = false; rw [hc, hl.zero])
      (fun x hx => h1 _ hx)
  | pos x A B h1 ha hb e =>
    exact .pos (s x) _ _ (h.vp h1) (by show A (q c) = true; rw [hc]; exact ha)
      (by show B (q c) = true; rw [hc]; exact hb) (fun y => by rw [h.vset, e])
  | neg x A B h1 ha hb e =>
    exact .neg (s x) _ _ (h.vp h1) (by show A (q c) = true; rw [hc]; exact ha)
      (by show B (q c) = true; rw [hc]; exact hb) (fun y => by rw [h.vset, e])

/-- Linear isomorphisms preserve sizes. -/
theorem card_inj {m n : Nat} (f : V m → V n) (g : V n → V m) (h : ∀ x, g (f x) = x) (S : Subset m) :
    AbelianWalsh.card S ≤ AbelianWalsh.card (fun y => S (g y)) := by
  have h1 := nsum_card_swap (fun x y => S x && decide (f x = y))
  have h2 : ∀ x, 1 ≤ AbelianWalsh.card (fun y => S x && decide (f x = y)) + (if S x then 0 else 1) := by
    intro x
    cases hx : S x
    · exact Nat.le_add_left _ _
    · have := AbelianWalsh.card_pos (S := fun y => true && decide (f x = y)) (x := f x)
        (by show (true && decide (f x = f x)) = true; rw [Bool.true_and]; exact decide_eq_true rfl)
      exact Nat.le_trans this (Nat.le_add_right _ _)
  have h3 : ∀ y, AbelianWalsh.card (fun x => S x && decide (f x = y)) ≤ (S (g y)).toNat := by
    intro y
    cases hy : S (g y)
    · rw [card_congr (T := fun _ => false), card_empty]
      · exact Nat.le_refl _
      · intro x
        cases hx : S x
        · rfl
        · rw [Bool.true_and]
          refine decide_eq_false (fun e => ?_)
          rw [← e, h, hx] at hy; exact Bool.noConfusion hy
    · refine Nat.le_trans (card_mono (T := fun x => decide (x + g y = 0)) (fun x hx => ?_)) ?_
      · rw [Bool.and_eq_true] at hx
        refine decide_eq_true ?_
        rw [← of_decide_eq_true hx.2, h, AbelianWalsh.add_self]
      · rw [card_translate (fun x => decide (x = 0)) (g y)]
        rw [card_zero]; exact Nat.le_refl _
  have h4 : nsum (fun x => (S x).toNat) ≤
      nsum (fun x => AbelianWalsh.card (fun y => S x && decide (f x = y))) := by
    refine nsum_le (fun x => ?_)
    have := h2 x
    cases hx : S x
    · exact Nat.zero_le _
    · rw [hx] at this; exact this
  rw [card_eq_nsum, card_eq_nsum]
  exact Nat.le_trans h4 (h1 ▸ nsum_le h3)

theorem LinIso.pull {k : Nat} (f : LinIso k) : Pull k k f.to f.inv 1 :=
  ⟨f.map_add, f.to_inv, fun S => by
    rw [Nat.one_mul]
    refine Nat.le_antisymm ?_ (card_inj f.inv f.to f.to_inv S)
    have := card_inj f.to f.inv f.inv_to (fun x => S (f.to x))
    rwa [card_congr (S := fun y => S (f.to (f.inv y))) (T := S) (fun y => by rw [f.to_inv])] at this⟩

theorem tail_pull (k : Nat) : Pull (k + 1) k tail (cons false) 2 :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun S => by rw [card_succ, Nat.two_mul]; rfl⟩

theorem quo_pull {k : Nat} {a : V (k + 1)} (ha : a ≠ 0) : Pull (k + 1) k (quo a) (sec a) 2 :=
  ⟨quo_add ha, quo_sec ha, fun S => by
    rw [← (tail_pull k).card, ← Nat.one_mul (AbelianWalsh.card fun x => S (tail x)),
      ← (frame a ha).symm.pull.card]
    rfl⟩

theorem lin_head (k : Nat) : Lin (head : V (k + 1) → Bool) := fun _ _ => rfl

/-- Translation of the pulled back set. -/
theorem Shape.translate {k : Nat} {c : V k} {Y : Subset k} (h : Shape c Y) (b : V k) :
    Shape c (fun x => Y (x + b)) := by
  have hv : ∀ x A B y, vset (x + b) A B y = vset x A B (y + b) := fun x A B y => by
    unfold vset; rw [show y + (x + b) = y + b + x by simp only [ac]]
  cases h with
  | flat l v e d hl hv hc h =>
    refine .flat l v (e ^^ l b) d hl hv hc (fun x hx => h _ ?_)
    rw [hl, hx]; cases e <;> cases l b <;> rfl
  | pos x A B h ha hb e => exact .pos (x + b) A B h ha hb (fun y => by rw [hv, e])
  | neg x A B h ha hb e => exact .neg (x + b) A B h ha hb (fun y => by rw [hv, e])

theorem shape_const {k : Nat} (b : Bool) {Y : Subset (k + 1)} (h : ∀ x, Y x = b) : Shape 0 Y :=
  .flat head (cons true 0) false b (lin_head k) rfl rfl (fun x _ => h x)

theorem Complementary.shape {k : Nat} {A B : Subset (k + 1)} (h : Complementary A B) :
    Shape 0 (union A B) := by
  have big : ∀ {A : Subset (k + 1)}, IsSub A → 2 ^ (k + 1) < 4 * card A →
      ∀ {Y : Subset (k + 1)}, (∀ x, A x = true → Y x = true) → Shape 0 Y := by
    intro A hA h1 Y h2
    by_cases h3 : ∃ v, A v = false
    · obtain ⟨v, hv⟩ := h3
      refine .flat (fun x => !A x) v false true (lin_of_big hA h1) (by show (!A v) = true; rw [hv]; rfl)
        (by show (!A 0) = false; rw [hA.zero]; rfl) (fun x hx => h2 x ?_)
      cases h4 : A x
      · rw [h4] at hx; exact Bool.noConfusion hx
      · rfl
    · refine shape_const true (fun x => h2 x ?_)
      cases h4 : A x
      · exact (h3 ⟨x, h4⟩).elim
      · rfl
  by_cases h1 : 4 * card A ≤ 2 ^ (k + 1)
  · by_cases h2 : 4 * card B ≤ 2 ^ (k + 1)
    · refine .pos 0 A B ⟨h.left, h.right, h1, h2, h.span⟩ h.left.zero h.right.zero (fun y => ?_)
      unfold vset union; rw [AbelianWalsh.add_zero]
    · exact big h.right (by omega) (fun x hx => by unfold union; rw [hx, Bool.or_true])
  · exact big h.left (by omega) (fun x hx => by unfold union; rw [hx, Bool.true_or])

/-- **Shape of the members of the family.** -/
theorem U.shape {k : Nat} {S : Subset k} (h : U k S) : ∀ {m}, k = m + 1 → Shape 0 S := by
  induction h with
  | empty => intro m hm; exact absurd hm (by omega)
  | affine f b _ ih =>
    intro m hm
    exact f.pull.shape ((ih hm).translate b) f.map_zero
  | compl _ ih => intro m hm; exact (ih hm).not
  | @ghost k S _ _ =>
    intro m hm
    refine .flat head (cons true 0) true false (lin_head k) rfl rfl (fun x hx => ?_)
    unfold AbelianWalsh.ghost; rw [hx]; rfl
  | @cone k S _ ih =>
    intro m hm
    cases k with
    | zero => exact shape_const (S 0) (fun x => rfl)
    | succ k => exact (tail_pull _).shape (ih rfl) rfl
  | @wedge k A B h => intro m hm; subst hm; exact h.shape

/-- Shape of `S ∪ (S + c)` when the projection along `c` is in the family. -/
theorem U.shape_union {k : Nat} {S : Subset (k + 2)} {c : V (k + 2)} (hc : c ≠ 0)
    (h : U (k + 1) (proj c S)) : Shape c (fun y => S y || S (y + c)) :=
  ((quo_pull hc).shape (h.shape rfl) (quo_self hc)).congr (fun y => proj_quo hc S y)

end AbelianWalsh
