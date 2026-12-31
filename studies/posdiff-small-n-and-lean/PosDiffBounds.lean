/-!
# Positive-part difference sets: the optimal exponent is 1/2

`V k` is the lattice `Z^(2^k)`, organised as a binary tree of integer coordinates.
`pd x y` is the coordinatewise positive part `(x - y)_+`.
`Covers S D` says that the list `D` contains every element of `D_+(S)`,
so `D.length` is an upper bound for the size of `D_+(S)`.
No imports, no unfinished proofs.
-/

namespace PosDiff

/-! ## Finite list tools -/

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (l t : List α), l.Nodup → (∀ x ∈ l, x ∈ t) → l.length ≤ t.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, t, hn, hs => by
    have hn' := List.nodup_cons.mp hn
    have ha : a ∈ t := hs a (List.mem_cons_self ..)
    have h1 : l.length ≤ (t.erase a).length :=
      length_le_of_nodup_subset l (t.erase a) hn'.2 (fun x hx =>
        (List.mem_erase_of_ne (by rintro rfl; exact hn'.1 hx)).mpr (hs x (List.mem_cons_of_mem _ hx)))
    have h2 := List.length_erase_of_mem ha
    have h3 := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- All pairs. -/
def pairs {α β : Type} (A : List α) (B : List β) : List (α × β) :=
  A.flatMap (fun a => B.map (fun b => (a, b)))

theorem mem_pairs {α β : Type} {A : List α} {B : List β} {p : α × β} :
    p ∈ pairs A B ↔ p.1 ∈ A ∧ p.2 ∈ B := by
  obtain ⟨a, b⟩ := p
  simp [pairs]

theorem length_pairs {α β : Type} (A : List α) (B : List β) :
    (pairs A B).length = A.length * B.length := by
  induction A with
  | nil => simp [pairs]
  | cons a A ih =>
    have : pairs (a :: A) B = B.map (fun b => (a, b)) ++ pairs A B := by simp [pairs]
    rw [this, List.length_append, ih, List.length_map, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem nodup_map_of_inj {α β : Type} (f : α → β) :
    ∀ (l : List α), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, hn, hf => by
    have hn' := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj f l hn'.2 (fun x hx y hy =>
      hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hm
    obtain ⟨x, hx, hxa⟩ := List.mem_map.mp hm
    have := hf x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) hxa
    exact hn'.1 (this ▸ hx)

theorem nodup_pairs {α β : Type} (A : List α) (B : List β) (hA : A.Nodup) (hB : B.Nodup) :
    (pairs A B).Nodup := by
  induction A with
  | nil => simp [pairs]
  | cons a A ih =>
    have e : pairs (a :: A) B = B.map (fun b => (a, b)) ++ pairs A B := by simp [pairs]
    have hA' := List.nodup_cons.mp hA
    rw [e, List.nodup_append]
    refine ⟨nodup_map_of_inj _ B hB (fun x _ y _ h => (Prod.mk.inj h).2), ih hA'.2, ?_⟩
    intro p hp q hq hpq
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    have := (mem_pairs.mp hq).1
    rw [← hpq] at this
    exact hA'.1 this

/-! ## The lattices -/

/-- The lattice `Z^(2^k)`. -/
def V : Nat → Type
  | 0 => Int
  | k + 1 => V k × V k

def decV : (k : Nat) → DecidableEq (V k)
  | 0 => inferInstanceAs (DecidableEq Int)
  | k + 1 => by
    have := decV k
    exact inferInstanceAs (DecidableEq (V k × V k))

instance (k : Nat) : DecidableEq (V k) := decV k

/-- Coordinatewise positive part of `x - y`. -/
def pd : (k : Nat) → V k → V k → V k
  | 0 => fun (x y : Int) => (max 0 (x - y) : Int)
  | k + 1 => fun x y => (pd k x.1 y.1, pd k x.2 y.2)

/-- Coordinatewise difference. -/
def sb : (k : Nat) → V k → V k → V k
  | 0 => fun (x y : Int) => (x - y : Int)
  | k + 1 => fun x y => (sb k x.1 y.1, sb k x.2 y.2)

/-- Add the integer `t` to every coordinate. -/
def sh : (k : Nat) → V k → Int → V k
  | 0 => fun (x t : Int) => (x + t : Int)
  | k + 1 => fun x t => (sh k x.1 t, sh k x.2 t)

def zero : (k : Nat) → V k
  | 0 => (0 : Int)
  | k + 1 => (zero k, zero k)

/-- Every coordinate lies in `[0, N)`. -/
def Box : (k : Nat) → Int → V k → Prop
  | 0 => fun (N x : Int) => 0 ≤ x ∧ x < N
  | k + 1 => fun N x => Box k N x.1 ∧ Box k N x.2

/-- `D` contains the whole set `D_+(S)`. -/
def Covers (k : Nat) (S D : List (V k)) : Prop := ∀ x ∈ S, ∀ y ∈ S, pd k x y ∈ D

/-! ## Universal lower bound -/

theorem pd_inj : ∀ (k : Nat) (x x' y : V k),
    pd k x y = pd k x' y → pd k y x = pd k y x' → x = x'
  | 0, x, x', y, h1, h2 => by
    change Int at x x' y
    have h1' : max 0 (x - y) = max 0 (x' - y) := h1
    have h2' : max 0 (y - x) = max 0 (y - x') := h2
    show x = x'
    omega
  | k + 1, x, x', y, h1, h2 => by
    have a := Prod.mk.inj h1
    have b := Prod.mk.inj h2
    exact Prod.ext (pd_inj k _ _ _ a.1 b.1) (pd_inj k _ _ _ a.2 b.2)

/-- In every dimension, `|S| <= |D_+(S)|^2`. -/
theorem lower_bound (k : Nat) (S D : List (V k)) (hS : S.Nodup) (hD : Covers k S D) :
    S.length ≤ D.length ^ 2 := by
  cases S with
  | nil => simp
  | cons y T =>
    have hy : y ∈ y :: T := List.mem_cons_self ..
    have h := length_le_of_nodup_subset
      ((y :: T).map (fun x => (pd k x y, pd k y x))) (pairs D D)
      (nodup_map_of_inj _ _ hS (fun a _ b _ h =>
        pd_inj k a b y (Prod.mk.inj h).1 (Prod.mk.inj h).2))
      (fun p hp => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        exact mem_pairs.mpr ⟨hD x hx y hy, hD y hy x hx⟩)
    rw [List.length_map, length_pairs] at h
    rw [Nat.pow_two]
    exact h

/-! ## Dimension one: `h_1(n) = n` -/

theorem dim_one_lower (S D : List (V 0)) (hS : S.Nodup) (hD : Covers 0 S D) :
    S.length ≤ D.length := by
  have hmax : ∀ l : List Int, l ≠ [] → ∃ M ∈ l, ∀ x ∈ l, x ≤ M := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a l ih =>
      intro _
      by_cases hl : l = []
      · subst hl
        exact ⟨a, by simp, by simp⟩
      · obtain ⟨M, hM, hb⟩ := ih hl
        by_cases hc : a ≤ M
        · refine ⟨M, List.mem_cons_of_mem _ hM, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hc
          · exact hb x hx
        · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Int.le_refl _
          · have := hb x hx
            omega
  by_cases h0 : S = []
  · subst h0; simp
  · obtain ⟨M, hM, hb⟩ := hmax S h0
    have h := length_le_of_nodup_subset (S.map (fun x => pd 0 M x)) D
      (nodup_map_of_inj _ _ hS (fun a ha b hb' h => by
        change Int at a b
        have h' : max 0 (M - a) = max 0 (M - b) := h
        have h1 := hb a ha
        have h2 := hb b hb'
        show a = b
        omega))
      (fun p hp => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        exact hD M hM x hx)
    rwa [List.length_map] at h

/-! ## The twisted doubling construction -/

theorem pd_sh_same : ∀ (k : Nat) (a b : V k) (s : Int),
    pd k (sh k a s) (sh k b s) = pd k a b
  | 0, a, b, s => by
    change Int at a b
    show max 0 ((a + s) - (b + s)) = max 0 (a - b)
    omega
  | k + 1, a, b, s => Prod.ext (pd_sh_same k _ _ s) (pd_sh_same k _ _ s)

theorem pd_sh_far : ∀ (k : Nat) (N : Int) (a b : V k) (s t : Int), Box k N a → Box k N b →
    t + N ≤ s → pd k (sh k a s) (sh k b t) = sh k (sb k a b) (s - t)
  | 0, N, a, b, s, t, ha, hb, h => by
    change Int at a b
    have ha' : 0 ≤ a ∧ a < N := ha
    have hb' : 0 ≤ b ∧ b < N := hb
    show max 0 ((a + s) - (b + t)) = (a - b) + (s - t)
    omega
  | k + 1, N, _, _, s, t, ha, hb, h =>
    Prod.ext (pd_sh_far k N _ _ s t ha.1 hb.1 h) (pd_sh_far k N _ _ s t ha.2 hb.2 h)

theorem pd_sh_below : ∀ (k : Nat) (N : Int) (a b : V k) (s t : Int), Box k N a → Box k N b →
    s + N ≤ t → pd k (sh k a s) (sh k b t) = zero k
  | 0, N, a, b, s, t, ha, hb, h => by
    change Int at a b
    have ha' : 0 ≤ a ∧ a < N := ha
    have hb' : 0 ≤ b ∧ b < N := hb
    show max 0 ((a + s) - (b + t)) = 0
    omega
  | k + 1, N, _, _, s, t, ha, hb, h =>
    Prod.ext (pd_sh_below k N _ _ s t ha.1 hb.1 h) (pd_sh_below k N _ _ s t ha.2 hb.2 h)

theorem sb_sh : ∀ (k : Nat) (a b : V k) (s t : Int),
    sb k (sh k a s) (sh k b t) = sh k (sb k a b) (s - t)
  | 0, a, b, s, t => by
    change Int at a b
    show (a + s) - (b + t) = (a - b) + (s - t)
    omega
  | k + 1, _, _, s, t => Prod.ext (sb_sh k _ _ s t) (sb_sh k _ _ s t)

theorem box_sh : ∀ (k : Nat) (N M : Int) (a : V k) (s : Int), Box k N a → 0 ≤ s → s + N ≤ M →
    Box k M (sh k a s)
  | 0, N, M, a, s, ha, h0, h1 => by
    change Int at a
    have ha' : 0 ≤ a ∧ a < N := ha
    show 0 ≤ a + s ∧ a + s < M
    omega
  | k + 1, N, M, _, s, ha, h0, h1 => ⟨box_sh k N M _ s ha.1 h0 h1, box_sh k N M _ s ha.2 h0 h1⟩

theorem sh_inj : ∀ (k : Nat) (a b : V k) (s : Int), sh k a s = sh k b s → a = b
  | 0, a, b, s, h => by
    change Int at a b
    have h' : a + s = b + s := h
    show a = b
    omega
  | k + 1, _, _, s, h => Prod.ext (sh_inj k _ _ s (Prod.mk.inj h).1) (sh_inj k _ _ s (Prod.mk.inj h).2)

theorem sh_ne : ∀ (k : Nat) (N : Int) (a b : V k) (s t : Int), Box k N a → Box k N b →
    s + N ≤ t → sh k a s ≠ sh k b t
  | 0, N, a, b, s, t, ha, hb, h => by
    change Int at a b
    have ha' : 0 ≤ a ∧ a < N := ha
    have hb' : 0 ≤ b ∧ b < N := hb
    intro he
    have he' : a + s = b + t := he
    omega
  | k + 1, N, _, _, s, t, ha, hb, h => fun he =>
    sh_ne k N _ _ s t ha.1 hb.1 h (Prod.mk.inj he).1

/-- Block spacing at level `k`: `N_k = m^(k+1)`. -/
def N (m : Nat) : Nat → Nat
  | 0 => m
  | k + 1 => m * N m k

/-- The set at level `k + 1` consists of `m` blocks, shifted up in the first half and
down in the second half. -/
def S (m : Nat) : (k : Nat) → List (V k)
  | 0 => (List.range m).map (fun i => (Int.ofNat i : Int))
  | k + 1 => (pairs (List.range m) (pairs (S m k) (S m k))).map (fun p =>
      (sh k p.2.1 ((p.1 * N m k : Nat) : Int), sh k p.2.2 (((m - 1 - p.1) * N m k : Nat) : Int)))

/-- A list containing all differences `x - y`. -/
def E (m : Nat) : (k : Nat) → List (V k)
  | 0 => (List.range (2 * m - 1)).map (fun (i : Nat) => ((i : Int) - ((m - 1 : Nat) : Int) : Int))
  | k + 1 => (pairs (List.range (2 * m - 1)) (pairs (E m k) (E m k))).map (fun p =>
      (sh k p.2.1 (((p.1 : Int) - ((m - 1 : Nat) : Int)) * (N m k : Int)),
       sh k p.2.2 ((((m - 1 : Nat) : Int) - (p.1 : Int)) * (N m k : Int))))

/-- A list containing all of `D_+`. -/
def D (m : Nat) : (k : Nat) → List (V k)
  | 0 => (List.range m).map (fun i => (Int.ofNat i : Int))
  | k + 1 => pairs (D m k) (D m k) ++
      ((pairs (List.range (m - 1)) (E m k)).map (fun p =>
        (sh k p.2 (((p.1 + 1) * N m k : Nat) : Int), zero k)) ++
       (pairs (List.range (m - 1)) (E m k)).map (fun p =>
        (zero k, sh k p.2 (((p.1 + 1) * N m k : Nat) : Int))))

theorem step_le {z w q : Nat} (h : z < w) : z * q + q ≤ w * q := by
  have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

theorem box_S (m : Nat) : ∀ (k : Nat), ∀ x ∈ S m k, Box k (N m k : Int) x
  | 0, x, hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    show 0 ≤ Int.ofNat i ∧ Int.ofNat i < (m : Int)
    simp only [Int.ofNat_eq_natCast]
    omega
  | k + 1, x, hx => by
    obtain ⟨⟨z, a, b⟩, hp, rfl⟩ := List.mem_map.mp hx
    have h1 := mem_pairs.mp hp
    have h2 := mem_pairs.mp h1.2
    have hz : z < m := List.mem_range.mp h1.1
    have e1 := step_le (q := N m k) hz
    have e2 := step_le (q := N m k) (show m - 1 - z < m by omega)
    refine ⟨box_sh k (N m k) _ a _ (box_S m k a h2.1) (by omega) ?_,
      box_sh k (N m k) _ b _ (box_S m k b h2.2) (by omega) ?_⟩
    · show _ ≤ ((m * N m k : Nat) : Int)
      dsimp only
      omega
    · show _ ≤ ((m * N m k : Nat) : Int)
      dsimp only
      omega

theorem nodup_S (m : Nat) : ∀ k, (S m k).Nodup
  | 0 => nodup_map_of_inj _ _ List.nodup_range (fun _ _ _ _ h => Int.ofNat.inj h)
  | k + 1 => by
    refine nodup_map_of_inj _ _ (nodup_pairs _ _ List.nodup_range
      (nodup_pairs _ _ (nodup_S m k) (nodup_S m k))) ?_
    rintro ⟨z, a, b⟩ hp ⟨w, c, d⟩ hq h
    have p1 := mem_pairs.mp hp
    have p2 := mem_pairs.mp p1.2
    have q1 := mem_pairs.mp hq
    have q2 := mem_pairs.mp q1.2
    have hh := Prod.mk.inj h
    dsimp only at hh
    have hzw : z = w := by
      rcases Nat.lt_trichotomy z w with hl | he | hl
      · exact absurd hh.1 (sh_ne k (N m k) a c _ _ (box_S m k a p2.1) (box_S m k c q2.1)
          (by have := step_le (q := N m k) hl; omega))
      · exact he
      · exact absurd hh.1.symm (sh_ne k (N m k) c a _ _ (box_S m k c q2.1) (box_S m k a p2.1)
          (by have := step_le (q := N m k) hl; omega))
    subst hzw
    have e1 := sh_inj k _ _ _ hh.1
    have e2 := sh_inj k _ _ _ hh.2
    subst e1
    subst e2
    rfl

theorem mem_E (m : Nat) : ∀ k, ∀ x ∈ S m k, ∀ y ∈ S m k, sb k x y ∈ E m k
  | 0, x, hx, y, hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    refine List.mem_map.mpr ⟨i + (m - 1) - j, List.mem_range.mpr (by omega), ?_⟩
    show (((i + (m - 1) - j : Nat) : Int) - ((m - 1 : Nat) : Int)) = Int.ofNat i - Int.ofNat j
    simp only [Int.ofNat_eq_natCast]
    omega
  | k + 1, x, hx, y, hy => by
    obtain ⟨⟨z, a, b⟩, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨w, c, d⟩, hq, rfl⟩ := List.mem_map.mp hy
    have p1 := mem_pairs.mp hp
    have p2 := mem_pairs.mp p1.2
    have q1 := mem_pairs.mp hq
    have q2 := mem_pairs.mp q1.2
    have hz : z < m := List.mem_range.mp p1.1
    have hw : w < m := List.mem_range.mp q1.1
    refine List.mem_map.mpr ⟨(z + (m - 1) - w, sb k a c, sb k b d),
      mem_pairs.mpr ⟨List.mem_range.mpr (by omega),
        mem_pairs.mpr ⟨mem_E m k a p2.1 c q2.1, mem_E m k b p2.2 d q2.2⟩⟩, ?_⟩
    have c1 : ((z + (m - 1) - w : Nat) : Int) - ((m - 1 : Nat) : Int) = (z : Int) - (w : Int) := by
      omega
    have c2 : ((m - 1 : Nat) : Int) - ((z + (m - 1) - w : Nat) : Int) =
        ((m - 1 - z : Nat) : Int) - ((m - 1 - w : Nat) : Int) := by omega
    refine Prod.ext ?_ ?_
    · show sh k (sb k a c) _ = sb k (sh k a _) (sh k c _)
      rw [sb_sh, c1, Int.sub_mul, Int.natCast_mul, Int.natCast_mul]
    · show sh k (sb k b d) _ = sb k (sh k b _) (sh k d _)
      rw [sb_sh, c2, Int.sub_mul, Int.natCast_mul, Int.natCast_mul]

theorem covers_SD (m : Nat) : ∀ k, Covers k (S m k) (D m k)
  | 0, x, hx, y, hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have := List.mem_range.mp hi
    refine List.mem_map.mpr ⟨i - j, List.mem_range.mpr (by omega), ?_⟩
    show Int.ofNat (i - j) = max 0 (Int.ofNat i - Int.ofNat j)
    simp only [Int.ofNat_eq_natCast]
    omega
  | k + 1, x, hx, y, hy => by
    obtain ⟨⟨z, a, b⟩, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨w, c, d⟩, hq, rfl⟩ := List.mem_map.mp hy
    have p1 := mem_pairs.mp hp
    have p2 := mem_pairs.mp p1.2
    have q1 := mem_pairs.mp hq
    have q2 := mem_pairs.mp q1.2
    have hz : z < m := List.mem_range.mp p1.1
    have hw : w < m := List.mem_range.mp q1.1
    have ba := box_S m k a p2.1
    have bb := box_S m k b p2.2
    have bc := box_S m k c q2.1
    have bd := box_S m k d q2.2
    show (pd k (sh k a _) (sh k c _), pd k (sh k b _) (sh k d _)) ∈ _
    rcases Nat.lt_trichotomy z w with hl | he | hl
    · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨(w - z - 1, sb k b d), mem_pairs.mpr ⟨List.mem_range.mpr (by omega),
          mem_E m k b p2.2 d q2.2⟩, ?_⟩))
      have s1 := step_le (q := N m k) hl
      have s2 := step_le (q := N m k) (show m - 1 - w < m - 1 - z by omega)
      have e : (w - z - 1 + 1) * N m k + (m - 1 - w) * N m k = (m - 1 - z) * N m k := by
        rw [← Nat.add_mul]
        congr 1
        omega
      dsimp only
      rw [pd_sh_below k (N m k) a c _ _ ba bc (by omega),
        pd_sh_far k (N m k) b d _ _ bb bd (by omega)]
      refine Prod.ext rfl ?_
      show sh k _ _ = sh k _ _
      congr 1
      omega
    · subst he
      rw [pd_sh_same, pd_sh_same]
      exact List.mem_append_left _ (mem_pairs.mpr
        ⟨covers_SD m k a p2.1 c q2.1, covers_SD m k b p2.2 d q2.2⟩)
    · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
        ⟨(z - w - 1, sb k a c), mem_pairs.mpr ⟨List.mem_range.mpr (by omega),
          mem_E m k a p2.1 c q2.1⟩, ?_⟩))
      have s1 := step_le (q := N m k) hl
      have s2 := step_le (q := N m k) (show m - 1 - z < m - 1 - w by omega)
      have e : (z - w - 1 + 1) * N m k + w * N m k = z * N m k := by
        rw [← Nat.add_mul]
        congr 1
        omega
      dsimp only
      rw [pd_sh_below k (N m k) b d _ _ bb bd (by omega),
        pd_sh_far k (N m k) a c _ _ ba bc (by omega)]
      refine Prod.ext ?_ rfl
      show sh k _ _ = sh k _ _
      congr 1
      omega

/-! ## Sizes -/

/-- `m * |S_k| = m^(2^(k+1))`, that is `|S_k| = m^(2^(k+1) - 1)`. -/
theorem card_S (m : Nat) : ∀ k, m * (S m k).length = m ^ (2 ^ (k + 1))
  | 0 => by
    have : (S m 0).length = m := (List.length_map _).trans List.length_range
    rw [this]
    simp [Nat.pow_two]
  | k + 1 => by
    have ih := card_S m k
    have : (S m (k + 1)).length = m * ((S m k).length * (S m k).length) :=
      (List.length_map _).trans ((length_pairs _ _).trans (by rw [length_pairs, List.length_range]))
    rw [this, Nat.pow_succ 2 (k + 1), Nat.pow_mul, ← ih, Nat.pow_two]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem card_E (m : Nat) : ∀ k, (2 * m) * (E m k).length ≤ (2 * m) ^ (2 ^ (k + 1))
  | 0 => by
    have : (E m 0).length = 2 * m - 1 := (List.length_map _).trans List.length_range
    rw [this]
    have : (2 * m) ^ (2 ^ (0 + 1)) = (2 * m) * (2 * m) := by simp [Nat.pow_two]
    rw [this]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  | k + 1 => by
    have ih := card_E m k
    have : (E m (k + 1)).length = (2 * m - 1) * ((E m k).length * (E m k).length) :=
      (List.length_map _).trans ((length_pairs _ _).trans (by rw [length_pairs, List.length_range]))
    rw [this, Nat.pow_succ 2 (k + 1), Nat.pow_mul, Nat.pow_two]
    refine Nat.le_trans ?_ (Nat.mul_le_mul ih ih)
    have h : (2 * m - 1) * ((E m k).length * (E m k).length) ≤
        (2 * m) * ((E m k).length * (E m k).length) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    refine Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq ?_)
    simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem sq_aux (d a b : Nat) (hab : b ≤ a) (h : d + b ≤ a) (h3 : 3 * b ≤ 2 * a) :
    d * d + b * b + b * b ≤ a * a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hd : d ≤ c := by omega
  have h1 : d * d ≤ c * c := Nat.mul_le_mul hd hd
  have h2 : b ≤ 2 * c := by omega
  have h4 : b * b ≤ b * (2 * c) := Nat.mul_le_mul_left _ h2
  have e : (b + c) * (b + c) = b * b + b * (2 * c) + c * c := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm c b]
    have : b * (2 * c) = b * c + b * c := by rw [Nat.mul_left_comm, Nat.two_mul]
    omega
  omega

theorem pow_three_two (m : Nat) : ∀ q, 0 < q → 3 * (2 * m) ^ q ≤ 2 * (3 * m) ^ q
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by simp only [Nat.pow_one]; omega
  | q + 2, _ => by
    have ih := pow_three_two m (q + 1) (Nat.succ_pos q)
    have h := Nat.mul_le_mul ih (show 2 * m ≤ 3 * m by omega)
    rw [Nat.pow_succ (2 * m) (q + 1), Nat.pow_succ (3 * m) (q + 1)]
    rwa [Nat.mul_assoc, Nat.mul_assoc 2] at h

/-- `|D_+(S_k)| + (2m)^(2^k) <= (3m)^(2^k)`. -/
theorem card_D (m : Nat) : ∀ k, (D m k).length + (2 * m) ^ (2 ^ k) ≤ (3 * m) ^ (2 ^ k)
  | 0 => by
    have : (D m 0).length = m := (List.length_map _).trans List.length_range
    rw [this]
    simp only [Nat.pow_zero, Nat.pow_one]
    omega
  | k + 1 => by
    have ih := card_D m k
    have hE := card_E m k
    have hl : (D m (k + 1)).length = (D m k).length * (D m k).length +
        ((m - 1) * (E m k).length + (m - 1) * (E m k).length) := by
      refine List.length_append.trans (congr (congrArg HAdd.hAdd (length_pairs _ _)) ?_)
      refine List.length_append.trans (congr (congrArg HAdd.hAdd ?_) ?_) <;>
        exact (List.length_map _).trans ((length_pairs _ _).trans (by rw [List.length_range]))
    have h1 : (m - 1) * (E m k).length ≤ m * (E m k).length :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : (2 * m) * (E m k).length = m * (E m k).length + m * (E m k).length := by
      rw [Nat.mul_assoc, Nat.two_mul]
    have hq : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have h3 := pow_three_two m (2 ^ k) hq
    have hs := sq_aux (D m k).length ((3 * m) ^ (2 ^ k)) ((2 * m) ^ (2 ^ k)) (by omega) ih h3
    have e2 : (2 * m) ^ (2 ^ (k + 1)) = (2 * m) ^ (2 ^ k) * (2 * m) ^ (2 ^ k) := by
      rw [Nat.pow_succ 2 k, Nat.pow_mul, Nat.pow_two]
    have e3 : (3 * m) ^ (2 ^ (k + 1)) = (3 * m) ^ (2 ^ k) * (3 * m) ^ (2 ^ k) := by
      rw [Nat.pow_succ 2 k, Nat.pow_mul, Nat.pow_two]
    rw [hl, e3]
    rw [e2] at hE ⊢
    omega

/-- Upper bound in dimension `q = 2^k`: a set of size `m^(2q-1)` with `|D_+| <= (3m)^q`. -/
theorem upper_bound (m k : Nat) : ∃ A B : List (V k), A.Nodup ∧ Covers k A B ∧
    m * A.length = m ^ (2 ^ (k + 1)) ∧ B.length ≤ (3 * m) ^ (2 ^ k) :=
  ⟨S m k, D m k, nodup_S m k, covers_SD m k, card_S m k, by have := card_D m k; omega⟩

/-- Dimension one, upper bound: an `m`-element set with `|D_+| <= m`. -/
theorem dim_one_upper (m : Nat) : ∃ A B : List (V 0), A.Nodup ∧ Covers 0 A B ∧
    A.length = m ∧ B.length = m :=
  ⟨S m 0, D m 0, nodup_S m 0, covers_SD m 0, (List.length_map _).trans List.length_range,
    (List.length_map _).trans List.length_range⟩

/-- The exponent 1/2 is optimal. For all `p >= 1` there are arbitrarily large sets with
`|D_+(A)|^(2p) <= |A|^(p+1)`, that is, exponent at most `1/2 + 1/(2p)`. -/
theorem exponent_half (p t : Nat) (hp : 0 < p) : ∃ k, ∃ A B : List (V k), A.Nodup ∧
    Covers k A B ∧ t ≤ A.length ∧ B.length ^ (2 * p) ≤ A.length ^ (p + 1) := by
  -- dimension q = 2^k with k = 2p, and side m = 3^(2pq) * (t+1)
  let k := 2 * p
  let q := 2 ^ k
  let m := 3 ^ (2 * p * q) * (t + 1)
  have hq : 2 * p < q := Nat.lt_two_pow_self
  have hm3 : 3 ^ (2 * p * q) ≤ m := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  have hmt : t + 1 ≤ m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hmp : 0 < m := by omega
  have hS : (S m k).length = m ^ (2 * q - 1) := by
    have h := card_S m k
    have e : 2 ^ (k + 1) = (2 * q - 1) + 1 := by
      have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      show 2 ^ (k + 1) = (2 * 2 ^ k - 1) + 1
      have : 0 < 2 ^ k := Nat.pow_pos (by omega)
      omega
    rw [e, Nat.pow_succ, Nat.mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_right hmp h
  refine ⟨k, S m k, D m k, nodup_S m k, covers_SD m k, ?_, ?_⟩
  · rw [hS]
    have : m ^ 1 ≤ m ^ (2 * q - 1) := Nat.pow_le_pow_right hmp (by omega)
    rw [Nat.pow_one] at this
    omega
  · have hD : (D m k).length ≤ (3 * m) ^ q := by
      have h := card_D m k
      show (D m k).length ≤ (3 * m) ^ (2 ^ k)
      omega
    refine Nat.le_trans (Nat.pow_le_pow_left hD (2 * p)) ?_
    rw [hS, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow]
    have h1 : 3 ^ (q * (2 * p)) ≤ m := by rw [Nat.mul_comm q]; exact hm3
    refine Nat.le_trans (Nat.mul_le_mul_right _ h1) ?_
    rw [← Nat.pow_succ']
    refine Nat.pow_le_pow_right hmp ?_
    -- 2pq + 1 <= (2q-1)(p+1)
    have e : (2 * q - 1) * (p + 1) + (p + 1) = 2 * q * (p + 1) := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have e2 : 2 * q * (p + 1) = q * (2 * p) + 2 * q := by
      rw [Nat.mul_add, Nat.mul_one]
      congr 1
      rw [Nat.mul_comm 2 q, Nat.mul_assoc]
    omega

/-! ## Products and the hexagon witness (earlier results) -/

/-- Submultiplicativity: concatenation products multiply sizes of both `S` and `D_+`. -/
theorem product_bound (k : Nat) (A B DA DB : List (V k)) (hA : A.Nodup) (hB : B.Nodup)
    (cA : Covers k A DA) (cB : Covers k B DB) :
    (pairs A B).Nodup ∧ Covers (k + 1) (pairs A B) (pairs DA DB) ∧
    (pairs A B).length = A.length * B.length ∧
    (pairs DA DB).length = DA.length * DB.length := by
  refine ⟨nodup_pairs A B hA hB, ?_, length_pairs A B, length_pairs DA DB⟩
  intro x hx y hy
  have h1 := mem_pairs.mp hx
  have h2 := mem_pairs.mp hy
  exact mem_pairs.mpr ⟨cA _ h1.1 _ h2.1, cB _ h1.2 _ h2.2⟩

def mk (a b : Int) : V 1 := ((a : V 0), (b : V 0))

def S7 : List (V 1) := [mk 1 0, mk 2 0, mk 0 1, mk 1 1, mk 2 1, mk 0 2, mk 1 2]
def T2 : List (V 1) := [mk 0 0, mk 1 0, mk 2 0, mk 0 1, mk 1 1, mk 0 2]

theorem hexagon : S7.Nodup ∧ (∀ x ∈ S7, ∀ y ∈ S7, pd 1 x y ∈ T2) ∧
    S7.length = 7 ∧ T2.length = 6 := by decide

/-! ## Axiom audit -/

#print axioms lower_bound
#print axioms dim_one_lower
#print axioms dim_one_upper
#print axioms upper_bound
#print axioms exponent_half
#print axioms product_bound
#print axioms hexagon

end PosDiff
