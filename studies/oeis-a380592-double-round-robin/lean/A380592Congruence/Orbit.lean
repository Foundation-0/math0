import A380592Congruence.Finite

/-!
# Counting modulo a prime by orbits

If a map on a finite type returns to the identity after a prime number `p` of steps, every point
that moves lies on an orbit of exactly `p` points. The size of the type is therefore congruent
modulo `p` to the number of fixed points. The same holds for the common fixed points of a finite
commuting family of such maps.
-/

namespace A380592

/-- A natural number is prime when it is at least two and has no divisors other than one and
itself. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- `iter f n x` applies `f` to `x` a total of `n` times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

section
variable {α : Type} (f : α → α)

theorem iter_add (m : Nat) (x : α) : ∀ n, iter f (n + m) x = iter f n (iter f m x)
  | 0 => by rw [Nat.zero_add]; rfl
  | n + 1 => by rw [Nat.succ_add]; exact congrArg f (iter_add m x n)

theorem iter_mul {p : Nat} {x : α} (h : iter f p x = x) : ∀ n, iter f (p * n) x = x
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, iter_add, h, iter_mul h n]

theorem iter_mod {p : Nat} {x : α} (h : iter f p x = x) (n : Nat) :
    iter f n x = iter f (n % p) x := by
  have := iter_add f (p * (n / p)) x (n % p)
  rwa [Nat.mod_add_div, iter_mul f h] at this

theorem iter_fixed {x : α} (h : f x = x) : ∀ n, iter f n x = x
  | 0 => rfl
  | n + 1 => by show f (iter f n x) = x; rw [iter_fixed h n, h]

/-- A return time strictly between zero and a prime period forces a fixed point. -/
theorem fixed_of_return {p : Nat} (hp : Prime p) {x : α} (h : iter f p x = x) :
    ∀ N d, d ≤ N → 0 < d → d < p → iter f d x = x → f x = x
  | 0, d, hN, hd, _, _ => absurd (Nat.lt_of_lt_of_le hd hN) (Nat.lt_irrefl 0)
  | N + 1, d, hN, hd, hdp, hx => by
    by_cases h1 : d = 1
    · subst h1; exact hx
    · have hr : p % d ≠ 0 := fun e => by
        rcases hp.2 d (Nat.dvd_of_mod_eq_zero e) with e | e
        · exact h1 e
        · exact absurd (e ▸ hdp) (Nat.lt_irrefl _)
      have hlt := Nat.mod_lt p hd
      refine fixed_of_return hp h N (p % d) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN))
        (Nat.pos_of_ne_zero hr) (Nat.lt_trans hlt hdp) ?_
      rw [← iter_mod f hx]; exact h

variable {f}

theorem iter_ne {p : Nat} (hp : Prime p) {x : α} (h : iter f p x = x) (hx : f x ≠ x) {i j : Nat}
    (hij : i < j) (hj : j < p) : iter f i x ≠ iter f j x := fun e => by
  -- apply `p - i` further steps to both sides
  have hip := Nat.le_of_lt (Nat.lt_trans hij hj)
  have h1 : iter f (p - i + i) x = iter f (p - i + j) x := by rw [iter_add, iter_add, e]
  rw [Nat.sub_add_cancel hip, h, show p - i + j = (j - i) + p by
    conv => lhs; rw [← Nat.sub_add_cancel (Nat.le_of_lt hij)]
    rw [Nat.add_left_comm, Nat.sub_add_cancel hip], iter_add, h] at h1
  exact hx (fixed_of_return f hp h (j - i) (j - i) (Nat.le_refl _) (Nat.sub_pos_of_lt hij)
    (Nat.lt_of_le_of_lt (Nat.sub_le j i) hj) h1.symm)

/-- The first `p` points of the orbit of `x`. -/
def orbit (f : α → α) (p : Nat) (x : α) : List α := (finList p).map fun i => iter f i.val x

theorem mem_orbit {p : Nat} (hp : 0 < p) {x : α} (h : iter f p x = x) {y : α} :
    y ∈ orbit f p x ↔ ∃ n, y = iter f n x := by
  constructor
  · intro hy
    obtain ⟨i, _, e⟩ := List.mem_map.mp hy
    exact ⟨i.val, e.symm⟩
  · rintro ⟨n, rfl⟩
    exact List.mem_map.mpr ⟨⟨n % p, Nat.mod_lt n hp⟩, mem_finList _, (iter_mod f h n).symm⟩

theorem nodup_orbit {p : Nat} (hp : Prime p) {x : α} (h : iter f p x = x) (hx : f x ≠ x) :
    (orbit f p x).Nodup := by
  refine nodup_map (fun i j e => ?_) (nodup_finList p)
  rcases Nat.lt_trichotomy i.val j.val with hl | he | hl
  · exact absurd e (iter_ne hp h hx hl j.isLt)
  · exact Fin.ext he
  · exact absurd e.symm (iter_ne hp h hx hl i.isLt)

theorem moved_of_mem_orbit {p : Nat} {x : α} (h : iter f p x = x) (hx : f x ≠ x)
    {y : α} (hy : y ∈ orbit f p x) : f y ≠ y := fun e => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  have h1 := iter_fixed f e (p - i.val)
  rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt i.isLt), h] at h1
  exact hx (by rw [h1]; exact e)

end

theorem length_filter_split {α : Type} (q : α → Bool) : ∀ l : List α,
    l.length = (l.filter q).length + (l.filter fun x => !q x).length
  | [] => rfl
  | x :: l => by
    cases h : q x
    · simp only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, length_filter_split q l, Nat.add_assoc]
    · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, length_filter_split q l, Nat.add_right_comm]

theorem list_fixed_congr {α : Type} [DecidableEq α] {p : Nat} (hp : Prime p) (f : α → α)
    (h : ∀ x, iter f p x = x) : ∀ (N : Nat) (l : List α), l.length ≤ N → l.Nodup →
      (∀ x, x ∈ l → f x ∈ l) →
      ∃ m, l.length = (l.filter fun x => decide (f x = x)).length + p * m
  | 0, l, hN, _, _ => ⟨0, by
      cases l with
      | nil => rfl
      | cons x t => exact absurd hN (Nat.not_succ_le_zero _)⟩
  | N + 1, l, hN, hl, hc => by
    have hp0 : 0 < p := Nat.lt_of_lt_of_le Nat.two_pos hp.1
    cases hm : l.filter fun x => !decide (f x = x) with
    | nil =>
      refine ⟨0, ?_⟩
      have := length_filter_split (fun x => decide (f x = x)) l
      rw [hm] at this
      exact this
    | cons x t =>
      have hx : x ∈ l ∧ f x ≠ x := by
        have := List.mem_filter.mp (hm ▸ List.mem_cons_self : x ∈ l.filter _)
        exact ⟨this.1, fun e => by simp only [e, decide_true, Bool.not_true, Bool.false_eq_true,
          and_false] at this⟩
      -- remove the orbit of `x`
      have hin : ∀ n, iter f n x ∈ l := fun n => by
        induction n with
        | zero => exact hx.1
        | succ n ih => exact hc _ ih
      have e1 : (l.filter fun y => decide (y ∈ orbit f p x)).length = p := by
        have hperm := perm_of_mem (List.Pairwise.filter (fun y => decide (y ∈ orbit f p x)) hl)
          (nodup_orbit hp (h x) hx.2) fun y => by
            rw [List.mem_filter, decide_eq_true_iff]
            refine ⟨fun h => h.2, fun hy => ⟨?_, hy⟩⟩
            obtain ⟨n, rfl⟩ := (mem_orbit hp0 (h x)).mp hy
            exact hin n
        rw [hperm.length_eq, orbit, List.length_map, length_finList]
      have e2 := length_filter_split (fun y => decide (y ∈ orbit f p x)) l
      rw [e1] at e2
      have e3 : ((l.filter fun y => !decide (y ∈ orbit f p x)).filter fun y => decide (f y = y)) =
          l.filter fun y => decide (f y = y) := by
        rw [List.filter_filter]
        refine List.filter_congr fun y _ => ?_
        by_cases hy : f y = y
        · have : y ∉ orbit f p x := fun ho => moved_of_mem_orbit (h x) hx.2 ho hy
          simp only [hy, this, decide_true, decide_false, Bool.not_false, Bool.and_self]
        · simp only [hy, decide_false, Bool.false_and]
      have hlt : (l.filter fun y => !decide (y ∈ orbit f p x)).length ≤ N := by
        refine Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ?_ hN)
        rw [e2]
        exact Nat.lt_add_of_pos_left hp0
      obtain ⟨m, hm⟩ := list_fixed_congr hp f h N _ hlt (List.Pairwise.filter _ hl) fun y hy => by
        rw [List.mem_filter] at hy ⊢
        refine ⟨hc y hy.1, ?_⟩
        have hy2 := hy.2
        by_cases ho : f y ∈ orbit f p x
        · -- step forward `p - 1` more times to return to `y`
          have : y ∈ orbit f p x := by
            obtain ⟨n, hn⟩ := (mem_orbit hp0 (h x)).mp ho
            refine (mem_orbit hp0 (h x)).mpr ⟨p - 1 + n, ?_⟩
            rw [iter_add, ← hn]
            have := iter_add f 1 y (p - 1)
            rw [Nat.sub_add_cancel hp0, h y] at this
            exact this
          simp only [this, decide_true, Bool.not_true, Bool.false_eq_true] at hy2
        · simp only [ho, decide_false, Bool.not_false]
      refine ⟨m + 1, ?_⟩
      rw [e3] at hm
      rw [e2, hm, Nat.mul_succ, Nat.add_comm, Nat.add_assoc]

/-- The number of points that move is divisible by the prime period, so the size of the type is
congruent to the number of fixed points. -/
theorem fixed_congr {α : Type} [Finite α] [DecidableEq α] {p : Nat} (hp : Prime p) (f : α → α)
    (h : ∀ x, iter f p x = x) : ∃ m, card α = card {x : α // f x = x} + p * m := by
  rw [card_subtype]
  exact list_fixed_congr hp f h _ _ (Nat.le_refl _) Finite.nodup fun x _ => Finite.complete _

/-- The points fixed by every map in a list of commuting maps of prime period `p`. -/
theorem fixed_family {α ι : Type} [Finite α] [DecidableEq α] {p : Nat} (hp : Prime p)
    (f : ι → α → α) (h : ∀ c x, iter (f c) p x = x) (hcomm : ∀ c d x, f c (f d x) = f d (f c x)) :
    ∀ cs : List ι, ∃ m, card α = card {x : α // ∀ c, c ∈ cs → f c x = x} + p * m
  | [] => ⟨0, card_congr (fun x => ⟨x, fun _ h => absurd h List.not_mem_nil⟩) (fun x => x.1)
      (fun _ => rfl) (fun _ => rfl)⟩
  | c :: cs => by
    obtain ⟨m, hm⟩ := fixed_family hp f h hcomm cs
    let g : {x : α // ∀ c, c ∈ cs → f c x = x} → {x : α // ∀ c, c ∈ cs → f c x = x} :=
      fun x => ⟨f c x.1, fun d hd => by rw [hcomm, x.2 d hd]⟩
    have hg : ∀ n x, (iter g n x).1 = iter (f c) n x.1 := fun n x => by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (f c) ih
    obtain ⟨m', hm'⟩ := fixed_congr hp g fun x => Subtype.ext ((hg p x).trans (h c x.1))
    have e : card {x // g x = x} = card {x : α // ∀ d, d ∈ c :: cs → f d x = x} :=
      card_congr
        (fun x => ⟨x.1.1, fun d hd => (List.mem_cons.mp hd).elim
          (fun e => by rw [e]; exact congrArg Subtype.val x.2) (x.1.2 d)⟩)
        (fun x => ⟨⟨x.1, fun d hd => x.2 d (List.mem_cons_of_mem _ hd)⟩,
          Subtype.ext (x.2 c List.mem_cons_self)⟩)
        (fun _ => rfl) (fun _ => rfl)
    refine ⟨m' + m, ?_⟩
    rw [hm, hm', e, Nat.mul_add, Nat.add_assoc]

/-- The common fixed points of a commuting family indexed by a finite type. -/
theorem fixed_all {α ι : Type} [Finite α] [DecidableEq α] [Finite ι] {p : Nat} (hp : Prime p)
    (f : ι → α → α) (h : ∀ c x, iter (f c) p x = x) (hcomm : ∀ c d x, f c (f d x) = f d (f c x)) :
    ∃ m, card α = card {x : α // ∀ c, f c x = x} + p * m := by
  obtain ⟨m, hm⟩ := fixed_family hp f h hcomm Finite.elems
  refine ⟨m, hm.trans (congrArg (· + p * m) ?_)⟩
  exact card_congr (fun x => ⟨x.1, fun c => x.2 c (Finite.complete c)⟩)
    (fun x => ⟨x.1, fun c _ => x.2 c⟩) (fun _ => rfl) (fun _ => rfl)

end A380592
