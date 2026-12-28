import FiniteGroupsSylow.Small

/-!
# Counting colourings up to symmetry

Pólya's formula for an arbitrary action, necklaces (colourings of a cycle up to rotation) and
bracelets (up to rotation and reflection) for every length and every number of colours, and Fermat's
little theorem as a consequence.
-/

namespace FiniteGroupsSylow

universe u v w

open Subgroup

/-! ## Pólya's formula -/

section Polya

variable {G : Type u} {X : Type v} {C : Type w} [Group G]

/-- An action on points gives an action on colourings: `(g f)(x) = f (g⁻¹ x)`. -/
def colourAction (A : GroupAction G X) (C : Type w) : GroupAction G (X → C) where
  smul g f x := f (A.smul g⁻¹ x)
  one_smul f := funext fun x => by rw [inv_one, A.one_smul]
  mul_smul a b f := funext fun x => by rw [mul_inv_rev, A.mul_smul]

variable [Fintype G] [Fintype X] [Fintype C]

/-- The number of cycles of `g` on the points: the orbits of the subgroup of powers of `g`. -/
noncomputable def cycles (A : GroupAction G X) (g : G) : Nat := size (A.comp (powers g).incl).Orbits

/-- Functions between finite types are counted by a power. -/
theorem size_functions (X : Type v) (C : Type w) [Fintype X] [Fintype C] :
    size (X → C) = size C ^ size X := by
  rw [← size_fun]
  obtain ⟨f, hi, hs⟩ := exists_fin_bij X
  refine (size_eq_of_bij (fun (c : Fin (size X) → C) x => c (f x)) (fun c d h => ?_) fun c => ?_).symm
  · funext i
    obtain ⟨x, rfl⟩ := hs i
    exact congrFun h x
  · exact ⟨fun i => c (hs i).choose, funext fun x => congrArg c (hi _ _ (hs (f x)).choose_spec)⟩

/-- A colouring is fixed by `g` exactly when it is constant on the cycles of `g`. -/
theorem card_fixed_colourings (A : GroupAction G X) (g : G) :
    card ((colourAction A C).fixedBy g) = size C ^ cycles A g := by
  let B := A.comp (powers g).incl
  rw [cycles, ← size_functions]
  refine card_image_eq_size (fun (c : B.Orbits → C) x => c (B.cls x)) (fun c d h => ?_) fun f => ?_
  · funext o
    obtain ⟨x, rfl⟩ := Quotient.exists_rep o
    exact congrFun h x
  · constructor
    · intro hf
      have h1 : ∀ h, (powers g).mem h → (colourAction A C).smul h f = f :=
        powers_le (H := (colourAction A C).stabilizer f) hf
      refine ⟨Quotient.lift f ?_, rfl⟩
      rintro x _ ⟨h, rfl⟩
      have h2 := congrFun (h1 _ ((powers g).inv_mem h.2)) x
      have h3 : f (A.smul h.1⁻¹⁻¹ x) = f x := h2
      rw [inv_inv] at h3; exact h3.symm
    · rintro ⟨c, rfl⟩
      funext x
      refine congrArg c (B.cls_eq.2 ⟨⟨g, mem_powers g⟩, ?_⟩)
      show A.smul g (A.smul g⁻¹ x) = x
      rw [← A.mul_smul, mul_inv, A.one_smul]

/-- **Pólya's formula**: the number of colourings up to symmetry, times `|G|`, is the sum of
`|C| ^ (number of cycles of g)`. -/
theorem polya (A : GroupAction G X) :
    size (colourAction A C).Orbits * size G = sum fun g => size C ^ cycles A g := by
  rw [GroupAction.burnside]; exact sum_congr fun g => card_fixed_colourings A g

end Polya

/-! ## Cycles of translations and reflections -/

/-- A group acts on itself by left multiplication. -/
def regular (G : Type u) [Group G] : GroupAction G G := ⟨(· * ·), one_mul, mul_assoc⟩

/-- The orbits of a subgroup on the group are counted by the index. -/
theorem size_orbits_regular {G : Type u} [Group G] [Fintype G] (H : Subgroup G) :
    size ((regular G).comp H.incl).Orbits = H.index := by
  let A := (regular G).comp H.incl
  have h1 : size G = H.order * size A.Orbits := by
    rw [A.size_eq_sum_orbits, Nat.mul_comm, ← sum_const]
    refine sum_congr fun c => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have h2 := A.orbit_stabilizer x
    have h3 : (A.stabilizer x).order = 1 := by
      rw [← order_bot (G := {x // H.mem x})]
      refine card_congr fun h => ⟨fun hx => Subtype.ext (mul_right_cancel (a := x) ?_), ?_⟩
      · exact (hx : h.1 * x = x).trans (one_mul x).symm
      · rintro rfl; exact A.one_smul x
    rw [h3, Nat.mul_one, size_eq_order] at h2
    exact (A.card_cls x).trans h2
  exact Nat.eq_of_mul_eq_mul_left H.order_pos (h1.symm.trans H.lagrange.symm)

theorem Z.pow_val {n : Nat} [NeZero n] (a : Z n) (k : Nat) : (a ^ k).val.1 = a.val.1 * k % n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Z.mul_val, ih, Nat.mod_add_mod, Nat.mul_succ]

/-- The order of `a` modulo `n` is `n / gcd(n, a)`. -/
theorem Z.orderOf_mul_gcd {n : Nat} [NeZero n] (a : Z n) : orderOf a * Nat.gcd n a.val.1 = n := by
  have hn := Nat.pos_of_neZero n
  have hg := Nat.gcd_pos_of_pos_left a.val.1 hn
  have h1 : ∀ k, a ^ k = 1 ↔ n ∣ a.val.1 * k := fun k => by
    rw [Nat.dvd_iff_mod_eq_zero, ← Z.pow_val]
    refine ⟨fun h => by rw [h]; exact Nat.zero_mod n, fun h => Z.ext (h.trans (Nat.zero_mod n).symm)⟩
  have h2 : orderOf a = n / Nat.gcd n a.val.1 := by
    refine Nat.dvd_antisymm (pow_eq_one_iff.1 ((h1 _).2 ?_)) ?_
    · rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left ..), Nat.mul_comm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right ..)]
      exact Nat.dvd_mul_right _ _
    · refine (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left ?_
      refine Nat.dvd_of_mul_dvd_mul_left hg ?_
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), ← Nat.mul_assoc,
        Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
      exact (h1 _).1 (pow_orderOf a)
  rw [h2, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]

/-- Translation by `a` on the integers modulo `n` has `gcd(n, a)` cycles. -/
theorem cycles_translation {n : Nat} [NeZero n] (a : Z n) :
    cycles (regular (Z n)) a = Nat.gcd n a.val.1 := by
  have h1 := (powers a).lagrange
  rw [order_powers, Z.size_eq] at h1
  rw [cycles, size_orbits_regular]
  exact Nat.eq_of_mul_eq_mul_left (orderOf_pos a) (h1.trans (Z.orderOf_mul_gcd a).symm)

/-- A sum over a group with two elements. -/
theorem sum_two {G : Type u} [Group G] [Fintype G] (h : size G = 2) {t : G} (ht : t ≠ 1) (f : G → Nat) :
    sum f = f 1 + f t := by
  classical
  have h1 : ∀ x : G, x = 1 ∨ x = t := by
    intro x
    refine Classical.byContradiction fun hx => ?_
    rw [not_or] at hx
    have h2 := length_le_card (s := fun _ : G => True) (l := [1, t, x])
      (by simp [Ne.symm ht, Ne.symm hx.1, Ne.symm hx.2]) fun _ _ => trivial
    rw [card_univ, h] at h2
    exact absurd h2 (by simp)
  have h2 : f = fun x => (if x = 1 then f 1 else 0) + if x = t then f t else 0 := by
    funext x
    rcases h1 x with rfl | rfl
    · simp [Ne.symm ht]
    · simp [ht]
  conv => lhs; rw [h2]
  rw [sum_add, sum_ite_const, sum_ite_const, card_eq_one, card_eq_one, Nat.mul_one, Nat.mul_one]

/-- An element of order two with `m` fixed points has `(|X| + m) / 2` cycles. -/
theorem cycles_involution {G : Type u} {X : Type v} [Group G] [Fintype G] [Fintype X]
    (A : GroupAction G X) {t : G} (h1 : t ≠ 1) (h2 : t * t = 1) :
    cycles A t * 2 = size X + card (A.fixedBy t) := by
  have h3 : size {x // (powers t).mem x} = 2 := by
    rw [size_eq_order, order_powers]
    exact orderOf_of_prime (by decide) (by rw [pow_two, h2]) h1
  have h4 := (A.comp (powers t).incl).burnside
  rw [h3, sum_two h3 (t := ⟨t, mem_powers t⟩) fun e => h1 (congrArg Subtype.val e)] at h4
  refine h4.trans (congrArg (· + _) ?_)
  rw [← card_univ]
  exact card_congr fun x => ⟨fun _ => trivial, fun _ => A.one_smul x⟩

/-! ## Necklaces -/

/-- Colourings of a cycle of length `n` with `k` colours, up to rotation. -/
noncomputable def necklaces (n k : Nat) [NeZero n] : Nat :=
  size (colourAction (regular (Z n)) (Fin k)).Orbits

/-- The sum of `k ^ gcd(n, i)` over all `i < n`. -/
def gcdSum (n k : Nat) : Nat := ((List.range n).map fun i => k ^ Nat.gcd n i).sum

theorem Z.sum_eq {n : Nat} (f : Nat → Nat) : (sum fun a : Z n => f a.val.1) = ((List.range n).map f).sum := by
  simp only [sum, Fintype.elems, List.map_map]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- **Necklaces.** `n * N(n, k) = ∑_{i < n} k ^ gcd(n, i)` for all `n ≥ 1` and all `k`. -/
theorem necklace_formula (n k : Nat) [NeZero n] : necklaces n k * n = gcdSum n k := by
  have h := polya (C := Fin k) (regular (Z n))
  rw [Z.size_eq, size_fin] at h
  rw [necklaces, h, gcdSum, ← Z.sum_eq]
  exact sum_congr fun a => by rw [cycles_translation]

/-- For a prime length, `p * N(p, k) = k ^ p + (p - 1) * k`. -/
theorem necklace_prime {p : Nat} [NeZero p] (hp : IsPrime p) (k : Nat) :
    necklaces p k * p = k ^ p + (p - 1) * k := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
  rw [necklace_formula, gcdSum, List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.gcd_zero_right,
    List.map_map, Nat.add_sub_cancel, ← List.length_range (n := m), ← list_sum_const, List.length_range]
  congr 1
  refine list_sum_congr fun i hi => ?_
  have h1 : Nat.gcd (m + 1) (i + 1) = 1 := hp.coprime fun hd => by
    have := Nat.le_of_dvd (Nat.succ_pos i) hd
    have := List.mem_range.1 hi
    omega
  show k ^ Nat.gcd (m + 1) (i + 1) = k
  rw [h1, Nat.pow_one]

/-- **Fermat's little theorem** from counting necklaces: `p` divides `k ^ p - k`. -/
theorem fermat_little {p : Nat} (hp : IsPrime p) (k : Nat) : p ∣ k ^ p - k := by
  haveI : NeZero p := ⟨by have := hp.1; omega⟩
  have h := necklace_prime hp k
  have h1 : k ^ p - k = necklaces p k * p - p * k := by
    have := hp.1
    have h2 : p * k = (p - 1) * k + k := by rw [← Nat.succ_mul]; congr 1; omega
    rw [h, h2]; omega
  rw [h1]
  exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)

/-- The same statement as a congruence, directly from the fixed-point congruence: the colourings
fixed by all rotations are the `k` constant ones. -/
theorem fermat_congruence {p : Nat} (hp : IsPrime p) (k : Nat) : k ^ p % p = k % p := by
  haveI : NeZero p := ⟨by have := hp.1; omega⟩
  have h := (colourAction (regular (Z p)) (Fin k)).card_fixed_mod (k := 1) hp (by rw [Z.size_eq, Nat.pow_one])
  rw [size_functions, Z.size_eq, size_fin] at h
  have h1 : card (colourAction (regular (Z p)) (Fin k)).Fixed = size (Fin k) := by
    refine card_image_eq_size (fun c _ => c) (fun c d h => congrFun h 1) fun f => ⟨fun hf => ⟨f 1, ?_⟩, ?_⟩
    · funext x
      have h2 : f (x⁻¹⁻¹ * 1) = f 1 := congrFun (hf x⁻¹) 1
      rw [inv_inv, mul_one] at h2; exact h2.symm
    · rintro ⟨c, rfl⟩ _; rfl
  rw [h, h1, size_fin]

/-! ## Bracelets -/

theorem setoid_ext {X : Type v} {r s : Setoid X} (h : ∀ a b, r.r a b ↔ s.r a b) : r = s := by
  cases r; cases s
  congr
  exact funext fun a => funext fun b => propext (h a b)

theorem smul_pow {G : Type u} {X : Type v} [Group G] (A : GroupAction G X) (g : G) (n : Nat) (x : X) :
    A.smul (g ^ n) x = iter (A.smul g) n x := by
  induction n generalizing x with
  | zero => exact A.one_smul x
  | succ n ih => rw [iter_add, pow_succ, A.mul_smul, ih]; rfl

/-- Two points lie on one cycle of `g` when some iterate of `x ↦ g x` moves one to the other. -/
theorem cycle_iff {G : Type u} {X : Type v} [Group G] [Fintype G] (A : GroupAction G X) (g : G) (x y : X) :
    (A.comp (powers g).incl).orbitSetoid.r x y ↔ ∃ n, iter (A.smul g) n x = y := by
  constructor
  · rintro ⟨⟨_, n, rfl⟩, h⟩; exact ⟨n, (smul_pow A g n x).symm.trans h⟩
  · rintro ⟨n, h⟩; exact ⟨⟨g ^ n, n, rfl⟩, (smul_pow A g n x).trans h⟩

/-- The number of cycles depends only on the map `x ↦ g x`. -/
theorem cycles_congr {G : Type u} {H : Type w} {X : Type v} [Group G] [Fintype G] [Group H] [Fintype H]
    [Fintype X] (A : GroupAction G X) (B : GroupAction H X) {g : G} {h : H}
    (e : ∀ x, A.smul g x = B.smul h x) : cycles A g = cycles B h := by
  have e' : A.smul g = B.smul h := funext e
  refine congrArg (fun s : Setoid X => size (Quotient s)) (setoid_ext fun x y => ?_)
  rw [cycle_iff, cycle_iff, e']

/-- Colourings of a cycle of length `n` with `k` colours, up to rotation and reflection. -/
noncomputable def bracelets (n k : Nat) [NeZero n] : Nat :=
  size (colourAction (Dih.action n) (Fin k)).Orbits

theorem cycles_rotation {n : Nat} [NeZero n] (a : Z n) :
    cycles (Dih.action n) ⟨a, false⟩ = Nat.gcd n a.val.1 :=
  (cycles_congr (Dih.action n) (regular (Z n)) fun _ => rfl).trans (cycles_translation a)

theorem cycles_reflection {n : Nat} [NeZero n] (a : Z n) :
    cycles (Dih.action n) ⟨a, true⟩ * 2 = n + card fun x : Z n => (x.val.1 + x.val.1) % n = a.val.1 := by
  rw [cycles_involution (Dih.action n) (t := ⟨a, true⟩) (fun e => Bool.noConfusion (Dih.mk.inj e).2)
    (by show Dih.mk (a * a⁻¹) (true ^^ true) = Dih.mk 1 false; rw [mul_inv]; rfl), Z.size_eq]
  congr 1
  refine card_congr fun x => ?_
  have h1 : (Dih.action n).fixedBy ⟨a, true⟩ x ↔ x * x = a := by
    show a * x⁻¹ = x ↔ _
    constructor
    · intro h
      have := congrArg (· * x) h
      simpa [mul_assoc] using this.symm
    · rintro rfl; simp [mul_assoc]
  rw [h1]
  exact ⟨fun h => by rw [← h]; rfl, fun h => Z.ext h⟩

theorem mod_of_lt_two_mul {m n : Nat} (h : m < 2 * n) : m % n = if m < n then m else m - n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- For odd `n = 2 c + 1` every reflection has `c + 1` cycles. -/
theorem cycles_reflection_odd {c : Nat} (a : Z (2 * c + 1)) :
    cycles (Dih.action (2 * c + 1)) ⟨a, true⟩ = c + 1 := by
  have h := cycles_reflection a
  have ha := a.val.2
  have h1 : card (fun x : Z (2 * c + 1) => (x.val.1 + x.val.1) % (2 * c + 1) = a.val.1) = 1 := by
    obtain ⟨v, hv, e⟩ : ∃ v, v < 2 * c + 1 ∧ (2 * v = a.val.1 ∨ 2 * v = a.val.1 + (2 * c + 1)) := by
      by_cases h : a.val.1 % 2 = 0
      · exact ⟨a.val.1 / 2, by omega, by omega⟩
      · exact ⟨a.val.1 / 2 + c + 1, by omega, by omega⟩
    refine Eq.trans (card_congr fun x => ?_) (card_eq_one (⟨⟨v, hv⟩⟩ : Z (2 * c + 1)))
    have hx := x.val.2
    rw [mod_of_lt_two_mul (by omega)]
    constructor
    · intro h
      refine Z.ext ?_
      show x.val.1 = v
      split at h <;> omega
    · rintro rfl
      show (if v + v < 2 * c + 1 then v + v else v + v - (2 * c + 1)) = _
      split <;> omega
  omega

/-- For even `n = 2 c` a reflection has `c + 1` cycles when `a` is even and `c` cycles when `a` is odd. -/
theorem cycles_reflection_even {c : Nat} [NeZero (2 * c)] (a : Z (2 * c)) :
    cycles (Dih.action (2 * c)) ⟨a, true⟩ = if a.val.1 % 2 = 0 then c + 1 else c := by
  have h := cycles_reflection a
  have ha := a.val.2
  split
  · have h1 : card (fun x : Z (2 * c) => (x.val.1 + x.val.1) % (2 * c) = a.val.1) = 2 := by
      let b : Z (2 * c) := ⟨⟨a.val.1 / 2, by omega⟩⟩
      let d : Z (2 * c) := ⟨⟨a.val.1 / 2 + c, by omega⟩⟩
      have hbd : b ≠ d := fun e => by
        have : a.val.1 / 2 = a.val.1 / 2 + c := congrArg (fun z : Z (2 * c) => z.val.1) e
        omega
      refine card_eq_length (l := [b, d]) (by simp [hbd]) fun x => ?_
      have hx := x.val.2
      rw [mod_of_lt_two_mul (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl)
        · show (if a.val.1 / 2 + a.val.1 / 2 < 2 * c then a.val.1 / 2 + a.val.1 / 2 else
            a.val.1 / 2 + a.val.1 / 2 - 2 * c) = _
          split <;> omega
        · show (if a.val.1 / 2 + c + (a.val.1 / 2 + c) < 2 * c then a.val.1 / 2 + c + (a.val.1 / 2 + c) else
            a.val.1 / 2 + c + (a.val.1 / 2 + c) - 2 * c) = _
          split <;> omega
      · intro h
        split at h
        · exact .inl (Z.ext (by show x.val.1 = a.val.1 / 2; omega))
        · exact .inr (Z.ext (by show x.val.1 = a.val.1 / 2 + c; omega))
    omega
  · have h1 : card (fun x : Z (2 * c) => (x.val.1 + x.val.1) % (2 * c) = a.val.1) = 0 := by
      refine card_empty fun x hx => ?_
      have := x.val.2
      rw [mod_of_lt_two_mul (by omega)] at hx
      split at hx <;> omega
    omega

theorem bracelet_sum (n k : Nat) [NeZero n] : bracelets n k * (2 * n) =
    gcdSum n k + sum fun a : Z n => k ^ cycles (Dih.action n) ⟨a, true⟩ := by
  have h := polya (C := Fin k) (Dih.action n)
  rw [Dih.size_eq, size_fin, Dih.sum_eq] at h
  rw [bracelets, h, gcdSum, ← Z.sum_eq]
  congr 1
  exact sum_congr fun a => by rw [cycles_rotation]

/-- **Bracelets of odd length** `n = 2 c + 1`: `2 n * B(n, k) = ∑ k ^ gcd(n, i) + n * k ^ (c + 1)`. -/
theorem bracelet_formula_odd (c k : Nat) :
    bracelets (2 * c + 1) k * (2 * (2 * c + 1)) = gcdSum (2 * c + 1) k + (2 * c + 1) * k ^ (c + 1) := by
  rw [bracelet_sum, sum_congr (g := fun _ => k ^ (c + 1)) fun a => by rw [cycles_reflection_odd],
    sum_const, Z.size_eq]

theorem sum_parity (c x y : Nat) :
    ((List.range (2 * c)).map fun i => if i % 2 = 0 then x else y).sum = c * (x + y) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, List.range_succ, List.range_succ, List.map_append, List.map_append, List.sum_append,
      List.sum_append, ih, Nat.succ_mul c (x + y)]
    have h1 : 2 * c % 2 = 0 := by omega
    have h2 : (2 * c + 1) % 2 = 1 := by omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2, ↓reduceIte,
      Nat.one_ne_zero]
    omega

/-- **Bracelets of even length** `n = 2 c`:
`2 n * B(n, k) = ∑ k ^ gcd(n, i) + c * (k ^ (c + 1) + k ^ c)`. -/
theorem bracelet_formula_even (c k : Nat) [NeZero (2 * c)] :
    bracelets (2 * c) k * (2 * (2 * c)) = gcdSum (2 * c) k + c * (k ^ (c + 1) + k ^ c) := by
  rw [bracelet_sum, ← sum_parity, ← Z.sum_eq fun i => if i % 2 = 0 then k ^ (c + 1) else k ^ c]
  congr 1
  refine sum_congr fun a => ?_
  rw [cycles_reflection_even]
  split <;> rfl

/-! ## Closed forms for lengths up to twelve -/

/-- `n * N(n, k)` as a polynomial in `k`, for `n = 1, …, 12`. -/
theorem necklace_table (k : Nat) :
    necklaces 1 k * 1 = k ∧
    necklaces 2 k * 2 = k ^ 2 + k ∧
    necklaces 3 k * 3 = k ^ 3 + 2 * k ∧
    necklaces 4 k * 4 = k ^ 4 + k ^ 2 + 2 * k ∧
    necklaces 5 k * 5 = k ^ 5 + 4 * k ∧
    necklaces 6 k * 6 = k ^ 6 + k ^ 3 + 2 * k ^ 2 + 2 * k ∧
    necklaces 7 k * 7 = k ^ 7 + 6 * k ∧
    necklaces 8 k * 8 = k ^ 8 + k ^ 4 + 2 * k ^ 2 + 4 * k ∧
    necklaces 9 k * 9 = k ^ 9 + 2 * k ^ 3 + 6 * k ∧
    necklaces 10 k * 10 = k ^ 10 + k ^ 5 + 4 * k ^ 2 + 4 * k ∧
    necklaces 11 k * 11 = k ^ 11 + 10 * k ∧
    necklaces 12 k * 12 = k ^ 12 + k ^ 6 + 2 * k ^ 4 + 2 * k ^ 3 + 2 * k ^ 2 + 4 * k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [necklace_formula] <;>
    simp [gcdSum, List.range, List.range.loop] <;> omega

/-- `2 n * B(n, k)` as a polynomial in `k`, for `n = 1, …, 12`. -/
theorem bracelet_table (k : Nat) :
    bracelets 1 k * 2 = 2 * k ∧
    bracelets 2 k * 4 = 2 * k ^ 2 + 2 * k ∧
    bracelets 3 k * 6 = k ^ 3 + 3 * k ^ 2 + 2 * k ∧
    bracelets 4 k * 8 = k ^ 4 + 2 * k ^ 3 + 3 * k ^ 2 + 2 * k ∧
    bracelets 5 k * 10 = k ^ 5 + 5 * k ^ 3 + 4 * k ∧
    bracelets 6 k * 12 = k ^ 6 + 3 * k ^ 4 + 4 * k ^ 3 + 2 * k ^ 2 + 2 * k ∧
    bracelets 7 k * 14 = k ^ 7 + 7 * k ^ 4 + 6 * k ∧
    bracelets 8 k * 16 = k ^ 8 + 4 * k ^ 5 + 5 * k ^ 4 + 2 * k ^ 2 + 4 * k ∧
    bracelets 9 k * 18 = k ^ 9 + 9 * k ^ 5 + 2 * k ^ 3 + 6 * k ∧
    bracelets 10 k * 20 = k ^ 10 + 5 * k ^ 6 + 6 * k ^ 5 + 4 * k ^ 2 + 4 * k ∧
    bracelets 11 k * 22 = k ^ 11 + 11 * k ^ 6 + 10 * k ∧
    bracelets 12 k * 24 = k ^ 12 + 6 * k ^ 7 + 7 * k ^ 6 + 2 * k ^ 4 + 2 * k ^ 3 + 2 * k ^ 2 + 4 * k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := bracelet_formula_odd 0 k
    simp [gcdSum, List.range, List.range.loop] at h ⊢; omega
  · have h := bracelet_formula_even 1 k
    simp [gcdSum, List.range, List.range.loop] at h ⊢; omega
  · have h := bracelet_formula_odd 1 k
    simp [gcdSum, List.range, List.range.loop] at h ⊢; omega
  · have h := bracelet_formula_even 2 k
    simp [gcdSum, List.range, List.range.loop] at h ⊢; omega
  · have h := bracelet_formula_odd 2 k
    simp [gcdSum, List.range, List.range.loop] at h ⊢; omega
  · have h := bracelet_formula_even 3 k
    simp [gcdSum, List.range, List.range.loop] at h ⊢; omega
  · have h := bracelet_formula_odd 3 k
    simp [gcdSum, List.range, List.range.loop] at h ⊢; omega
  · have h := bracelet_formula_even 4 k
    simp [gcdSum, List.range, List.range.loop] at h ⊢; omega
  · have h := bracelet_formula_odd 4 k
    simp [gcdSum, List.range, List.range.loop] at h ⊢; omega
  · have h := bracelet_formula_even 5 k
    simp [gcdSum, List.range, List.range.loop] at h ⊢; omega
  · have h := bracelet_formula_odd 5 k
    simp [gcdSum, List.range, List.range.loop] at h ⊢; omega
  · have h := bracelet_formula_even 6 k
    simp [gcdSum, List.range, List.range.loop] at h ⊢; omega

end FiniteGroupsSylow
