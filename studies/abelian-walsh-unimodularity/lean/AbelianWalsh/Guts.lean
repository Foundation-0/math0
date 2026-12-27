import AbelianWalsh.Pairs

/-
The binary interface lemma: realising guts points by a projection. Columns are `v : Fin n → E` over
`GF(2)`, a set of columns is a vector `C : V n`, and symmetric difference is `+`.
-/

namespace AbelianWalsh

/-! ## Sets of columns as bit vectors -/

/-- Whether column `i` belongs to `C`. -/
def bit : {n : Nat} → V n → Fin n → Bool
  | 0, _, i => i.elim0
  | _ + 1, x, i => Fin.cases (head x) (fun j => bit (tail x) j) i

/-- The set with the given indicator. -/
def mk : {n : Nat} → (Fin n → Bool) → V n
  | 0, _ => ()
  | _ + 1, f => cons (f 0) (mk (fun i => f i.succ))

theorem bit_mk {n : Nat} (f : Fin n → Bool) (i : Fin n) : bit (mk f) i = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (fun i => f i.succ) j

theorem vext {n : Nat} {x y : V n} (h : ∀ i, bit x i = bit y i) : x = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← cons_head_tail x, ← cons_head_tail y]
    have h0 : head x = head y := h 0
    have t : tail x = tail y := ih (fun i => h i.succ)
    rw [h0, t]

theorem bit_add {n : Nat} (x y : V n) (i : Fin n) : bit (x + y) i = (bit x i ^^ bit y i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (tail x) (tail y) j

theorem bit_zero {n : Nat} (i : Fin n) : bit (0 : V n) i = false := by
  have h := bit_add (0 : V n) 0 i
  rw [AbelianWalsh.add_zero, Bool.xor_self] at h; exact h

/-- Intersection. -/
def meet {n : Nat} (C D : V n) : V n := mk (fun i => bit C i && bit D i)
/-- Union. -/
def join {n : Nat} (C D : V n) : V n := mk (fun i => bit C i || bit D i)
/-- All columns. -/
def full (n : Nat) : V n := mk (fun _ => true)
/-- One column. -/
def single {n : Nat} (b : Fin n) : V n := mk (fun i => decide (i = b))

/-- Inclusion of sets of columns. -/
def Sub {n : Nat} (C D : V n) : Prop := ∀ i, bit C i = true → bit D i = true

theorem sub_iff {n : Nat} (C D : V n) : meet C D = C ↔ Sub C D := by
  constructor
  · intro h i hi
    have k := congrArg (fun z => bit z i) h
    simp only [meet, bit_mk, hi, Bool.true_and] at k
    exact k
  · intro h
    refine vext (fun i => ?_)
    rw [meet, bit_mk]
    cases hi : bit C i
    · rfl
    · rw [h i hi]; rfl

instance {n : Nat} (C D : V n) : Decidable (Sub C D) := decidable_of_iff _ (sub_iff C D)

theorem exists_bit {n : Nat} {x : V n} (h : x ≠ 0) : ∃ i, bit x i = true := by
  induction n with
  | zero => exact absurd rfl h
  | succ n ih =>
    cases h0 : head x
    · have t : tail x ≠ 0 := fun e => h (by rw [← cons_head_tail x, h0, e]; rfl)
      obtain ⟨i, hi⟩ := ih t
      exact ⟨i.succ, hi⟩
    · exact ⟨0, h0⟩

/-! ## Weights -/

/-- Number of columns in a set. -/
def wt : {n : Nat} → V n → Nat
  | 0, _ => 0
  | _ + 1, x => (head x).toNat + wt (tail x)

theorem wt_le {n : Nat} (x : V n) : wt x ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have := ih (tail x)
    have h := Bool.toNat_le (head x)
    show (head x).toNat + wt (tail x) ≤ n + 1
    omega

theorem wt_mono {n : Nat} {C D : V n} (h : Sub C D) : wt C ≤ wt D := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have t : wt (tail C) ≤ wt (tail D) := ih (fun i => h i.succ)
    have h0 : head C = true → head D = true := h 0
    show (head C).toNat + wt (tail C) ≤ (head D).toNat + wt (tail D)
    cases hc : head C
    · show 0 + wt (tail C) ≤ (head D).toNat + wt (tail D)
      omega
    · rw [h0 hc]; omega

theorem eq_of_wt {n : Nat} {C D : V n} (h : Sub C D) (le : wt D ≤ wt C) : C = D := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ts : Sub (tail C) (tail D) := fun i => h i.succ
    have h0 : head C = true → head D = true := h 0
    have m := wt_mono ts
    change (head D).toNat + wt (tail D) ≤ (head C).toNat + wt (tail C) at le
    have e : head C = head D := by
      cases hc : head C
      · cases hd : head D
        · rfl
        · rw [hc, hd] at le
          change 1 + wt (tail D) ≤ 0 + wt (tail C) at le
          omega
      · exact (h0 hc).symm
    rw [e] at le
    rw [← cons_head_tail C, ← cons_head_tail D, e, ih ts (by omega)]

theorem wt_compl {n : Nat} (C : V n) : wt C + wt (C + full n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t : wt (tail C) + wt (tail C + full n) = n := ih (tail C)
    show ((head C).toNat + wt (tail C)) + ((head C ^^ true).toNat + wt (tail C + full n)) = n + 1
    cases head C
    · show (0 + wt (tail C)) + (1 + wt (tail C + full n)) = n + 1
      omega
    · show (1 + wt (tail C)) + (0 + wt (tail C + full n)) = n + 1
      omega

/-- A decidable nonempty family of column sets has a member of least weight. -/
theorem exists_min {n : Nat} (P : V n → Prop) [DecidablePred P] (w : V n → Nat) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → w x ≤ w y := by
  obtain ⟨x, hx⟩ := h
  have main : ∀ m (x : V n), w x = m → P x → ∃ x, P x ∧ ∀ y, P y → w x ≤ w y := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro x hm hx
      by_cases q : ∃ y, P y ∧ w y < w x
      · obtain ⟨y, hy, lt⟩ := q
        exact ih (w y) (by omega) y rfl hy
      · exact ⟨x, hx, fun y hy => Nat.le_of_not_lt (fun lt => q ⟨y, hy, lt⟩)⟩
  exact main _ x rfl hx

/-! ## Column sums -/

variable {E : Type} [EA E]

/-- Sum of the columns in `C`. -/
def sig : {n : Nat} → (Fin n → E) → V n → E
  | 0, _, _ => 0
  | _ + 1, v, C => (if head C then v 0 else 0) + sig (fun i => v i.succ) (tail C)

theorem sig_add {n : Nat} (v : Fin n → E) (C D : V n) : sig v (C + D) = sig v C + sig v D := by
  induction n with
  | zero => exact (EA.zero_add _).symm
  | succ n ih =>
    show (if (head C ^^ head D) then v 0 else 0) + sig (fun i => v i.succ) (tail C + tail D) =
      ((if head C then v 0 else 0) + sig (fun i => v i.succ) (tail C)) +
      ((if head D then v 0 else 0) + sig (fun i => v i.succ) (tail D))
    rw [ih, EA.add4]
    refine congrArg (· + _) ?_
    cases head C <;> cases head D
    · exact (EA.zero_add _).symm
    · exact (EA.zero_add _).symm
    · exact (EA.add_zero _).symm
    · exact (EA.add_self _).symm

theorem sig_zero {n : Nat} (v : Fin n → E) : sig v (0 : V n) = 0 := by
  have h := sig_add v (0 : V n) 0
  rw [AbelianWalsh.add_zero, EA.add_self] at h; exact h

theorem sig_single {n : Nat} (v : Fin n → E) (b : Fin n) : sig v (single b) = v b := by
  induction n with
  | zero => exact b.elim0
  | succ n ih =>
    show (if decide (0 = b) then v 0 else 0) +
      sig (fun i => v i.succ) (mk (fun i => decide (i.succ = b))) = v b
    induction b using Fin.cases with
    | zero =>
      have z : (mk (fun i : Fin n => decide (i.succ = (0 : Fin (n + 1))))) = (0 : V n) :=
        vext (fun i => by
          rw [bit_mk, bit_zero]; exact decide_eq_false (Fin.succ_ne_zero i))
      rw [z, sig_zero, EA.add_zero]; rfl
    | succ j =>
      have z : (mk (fun i : Fin n => decide (i.succ = j.succ))) = single j :=
        vext (fun i => by
          rw [single, bit_mk, bit_mk]
          exact decide_eq_decide.2 Fin.succ_inj)
      have f : decide ((0 : Fin (n + 1)) = j.succ) = false :=
        decide_eq_false (fun e => Fin.succ_ne_zero j e.symm)
      rw [z, ih, f]
      exact EA.zero_add _

/-! ## Minimal representations -/

variable [DecidableEq E] {n : Nat} (v : Fin n → E)

/-- `C` has sum `f` and no proper subset of it does. -/
def MinimalRep (f : E) (C : V n) : Prop :=
  sig v C = f ∧ ∀ H, Sub H C → sig v H = f → Sub C H

instance (f : E) (C : V n) : Decidable (MinimalRep v f C) := by unfold MinimalRep; infer_instance

/-- The columns that occur in some minimal representation of `f`. -/
def Active (f : E) : V n := mk (fun i => decide (∃ C, MinimalRep v f C ∧ bit C i = true))

theorem active_mem (f : E) (i : Fin n) :
    bit (Active v f) i = true ↔ ∃ C, MinimalRep v f C ∧ bit C i = true := by
  rw [Active, bit_mk, decide_eq_true_iff]

theorem active_sub {f : E} {C : V n} (h : MinimalRep v f C) : Sub C (Active v f) :=
  fun i hi => (active_mem v f i).2 ⟨C, h, hi⟩

theorem get_min {S : V n} {f : E} (h : sig v S = f) : ∃ C, Sub C S ∧ MinimalRep v f C := by
  have main : ∀ m (S : V n), wt S = m → sig v S = f → ∃ C, Sub C S ∧ MinimalRep v f C := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro S hm h
      by_cases q : ∃ H, Sub H S ∧ sig v H = f ∧ ¬ Sub S H
      · obtain ⟨H, hs, hh, ns⟩ := q
        have lt : wt H < wt S := by
          refine Nat.lt_of_le_of_ne (wt_mono hs) (fun e => ns ?_)
          rw [eq_of_wt hs (Nat.le_of_eq e.symm)]; exact fun _ h => h
        obtain ⟨C, cs, hc⟩ := ih (wt H) (by omega) H rfl hh
        exact ⟨C, fun i hi => hs i (cs i hi), hc⟩
      · refine ⟨S, fun _ h => h, h, fun H hs hh => ?_⟩
        by_cases k : Sub S H
        · exact k
        · exact absurd ⟨H, hs, hh, k⟩ q
  exact main _ S rfl h

omit [DecidableEq E] in
theorem sig_meet_add (A C D : V n) : sig v (meet (C + D) A) = sig v (meet C A) + sig v (meet D A) := by
  rw [← sig_add]
  refine congrArg (sig v) (vext (fun i => ?_))
  simp only [meet, bit_mk, bit_add]
  cases bit C i <;> cases bit D i <;> cases bit A i <;> rfl

theorem meet_of_sub {C D : V n} (h : Sub C D) : meet C D = C := (sub_iff C D).2 h

/-- If every representation of `f + g` contains one of `f`, the support of all minimal representations
of `f` splits off. -/
theorem split_zero {f g : E} (bad : ∀ S, sig v S = f + g → ∃ H, Sub H S ∧ sig v H = f)
    (D : V n) (hd : sig v D = 0 ∨ sig v D = g) : sig v (meet D (Active v f)) = 0 := by
  have main : ∀ m (D : V n), wt D = m → sig v D = 0 ∨ sig v D = g →
      sig v (meet D (Active v f)) = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro D hm hd
      by_cases hn : sig v (meet D (Active v f)) = 0
      · exact hn
      have nz : ∀ J, Sub J D → sig v J = 0 → J = 0 ∨ J = D := by
        intro J hj hz
        by_cases e : J = 0
        · exact .inl e
        by_cases ne : J = D
        · exact .inr ne
        have lt : wt J < wt D :=
          Nat.lt_of_le_of_ne (wt_mono hj) (fun k => ne (eq_of_wt hj (Nat.le_of_eq k.symm)))
        have a := ih (wt J) (by omega) J rfl (.inl hz)
        have dj : Sub (D + J) D := fun i hi => by
          rw [bit_add] at hi
          cases hD : bit D i
          · cases hJ : bit J i
            · rw [hD, hJ] at hi; exact Bool.noConfusion hi
            · rw [hj i hJ] at hD; exact Bool.noConfusion hD
          · rfl
        have lt' : wt (D + J) < wt D := by
          refine Nat.lt_of_le_of_ne (wt_mono dj) (fun k => e ?_)
          have q := eq_of_wt dj (Nat.le_of_eq k.symm)
          exact add_left_eq_self.1 q
        have b := ih (wt (D + J)) (by omega) (D + J) rfl (by
          rw [sig_add, hz, EA.add_zero]; exact hd)
        rw [sig_meet_add, a, EA.add_zero] at b
        exact absurd b hn
      have mne : meet D (Active v f) ≠ 0 := fun e => hn (by rw [e, sig_zero])
      obtain ⟨x, hx⟩ := exists_bit mne
      rw [meet, bit_mk, Bool.and_eq_true] at hx
      obtain ⟨xd, xa⟩ := hx
      obtain ⟨C0, h0, hx0⟩ := (active_mem v f x).1 xa
      have c0 : meet C0 D ≠ 0 := fun e => by
        have k := congrArg (fun z => bit z x) e
        simp only [meet, bit_mk, hx0, xd, bit_zero] at k
        exact Bool.noConfusion k
      obtain ⟨C, ⟨hc, cne⟩, hmin⟩ := exists_min (fun C => MinimalRep v f C ∧ meet C D ≠ 0)
        (fun C => wt (join C D)) ⟨C0, h0, c0⟩
      obtain ⟨y, hy⟩ := exists_bit cne
      rw [meet, bit_mk, Bool.and_eq_true] at hy
      obtain ⟨yc, yd⟩ := hy
      obtain ⟨H, hs, hh⟩ : ∃ H, Sub H (C + D) ∧ MinimalRep v f H := by
        have h : sig v (C + D) = f + sig v D := by rw [sig_add, hc.1]
        rcases hd with d | d
        · rw [d, EA.add_zero] at h; exact get_min v h
        · rw [d] at h
          obtain ⟨J, hj, hj'⟩ := bad _ h
          obtain ⟨K, hk, hk'⟩ := get_min v hj'
          exact ⟨K, fun i hi => hj i (hk i hi), hk'⟩
      have hmeet : meet H D ≠ 0 := fun he => by
        have sub : Sub H C := fun z hz => by
          have a := hs z hz
          rw [bit_add] at a
          have k := congrArg (fun w => bit w z) he
          simp only [meet, bit_mk, hz, Bool.true_and, bit_zero] at k
          rw [k, Bool.xor_false] at a; exact a
        have yH := hc.2 H sub hh.1 y yc
        have a := hs y yH
        rw [bit_add, yc, yd] at a; exact Bool.noConfusion a
      have sub : Sub (join H D) (join C D) := fun z hz => by
        rw [join, bit_mk] at hz ⊢
        cases hD : bit D z
        · rw [hD, Bool.or_false] at hz
          have a := hs z hz
          rw [bit_add, hD, Bool.xor_false] at a
          rw [a]; rfl
        · rw [Bool.or_true]
      have eq : join H D = join C D := eq_of_wt sub (hmin H ⟨hh, hmeet⟩)
      have j : Sub (C + H) D := fun z hz => by
        rw [bit_add] at hz
        cases hD : bit D z
        · have k := congrArg (fun w => bit w z) eq
          simp only [join, bit_mk, hD, Bool.or_false] at k
          rw [k, Bool.xor_self] at hz; exact Bool.noConfusion hz
        · rfl
      have z : sig v (C + H) = 0 := by rw [sig_add, hc.1, hh.1, EA.add_self]
      rcases nz _ j z with e | e
      · have q : C = H := add_eq_zero.1 e
        have a := hs y (q ▸ yc)
        rw [bit_add, yc, yd] at a; exact Bool.noConfusion a
      · have da : Sub D (Active v f) := fun p hp => by
          rw [← e, bit_add] at hp
          cases hC : bit C p
          · cases hH : bit H p
            · rw [hC, hH] at hp; exact Bool.noConfusion hp
            · exact active_sub v hh p hH
          · exact active_sub v hc p hC
        rw [e] at z
        exact absurd (by rw [meet_of_sub da, z]) hn
  exact main _ D rfl hd

/-! ## Realisation and projection -/

/-- `x` lies in the plane `{0, f, g, f + g}`. -/
def Plane (f g x : E) : Prop := x = 0 ∨ x = f ∨ x = g ∨ x = f + g

instance (f g x : E) : Decidable (Plane f g x) := by unfold Plane; infer_instance

/-- The connectivity hypothesis: if all sums over `A` of dependencies modulo the plane lie in `{0, z}`,
then `A` has at most one column. -/
def CutBound (f g : E) : Prop :=
  ∀ (A : V n) (z : E),
    (∀ D, Plane f g (sig v D) → sig v (meet D A) = 0 ∨ sig v (meet D A) = z) → wt A ≤ 1

/-- Some representation of `f + g` contains no representation of `f`. -/
theorem realize {f g : E} (hf : ∃ C, sig v C = f) (big : 3 ≤ n) (conn : CutBound v f g) :
    ∃ S, sig v S = f + g ∧ ∀ H, Sub H S → sig v H ≠ f := by
  by_cases goal : ∃ S, sig v S = f + g ∧ ∀ H, Sub H S → sig v H ≠ f
  · exact goal
  exfalso
  have bad : ∀ S, sig v S = f + g → ∃ H, Sub H S ∧ sig v H = f := by
    intro S hS
    by_cases q : ∃ H, Sub H S ∧ sig v H = f
    · exact q
    · exact absurd ⟨S, hS, fun H hs hh => q ⟨H, hs, hh⟩⟩ goal
  obtain ⟨S, hs⟩ := hf
  obtain ⟨C, _, hc⟩ := get_min v hs
  have c : meet C (Active v f) = C := meet_of_sub (active_sub v hc)
  have ai : ∀ D, Plane f g (sig v D) →
      (sig v (meet D (Active v f)) = 0 ∧ (sig v D = 0 ∨ sig v D = g)) ∨
      (sig v (meet D (Active v f)) = f ∧ (sig v D = f ∨ sig v D = f + g)) := by
    intro D h
    by_cases d : sig v D = 0 ∨ sig v D = g
    · exact .inl ⟨split_zero v bad D d, d⟩
    have u : sig v D = f ∨ sig v D = f + g := by
      rcases h with h | h | h | h
      · exact absurd (.inl h) d
      · exact .inl h
      · exact absurd (.inr h) d
      · exact .inr h
    have k := split_zero v bad (D + C) (by
      rw [sig_add, hc.1]
      rcases u with e | e
      · left; rw [e, EA.add_self]
      · right; rw [e, EA.add_comm f g, EA.add_right_cancel])
    rw [sig_meet_add, c, hc.1] at k
    exact .inr ⟨EA.add_eq_zero k, u⟩
  have a := conn (Active v f) f (fun D h => (ai D h).imp And.left And.left)
  have b := conn (Active v f + full n) g (by
    intro D h
    have eq : sig v (meet D (Active v f + full n)) = sig v (meet D (Active v f)) + sig v D := by
      rw [← sig_add]
      refine congrArg (sig v) (vext (fun i => ?_))
      simp only [meet, full, bit_mk, bit_add]
      cases bit D i <;> cases bit (Active v f) i <;> rfl
    rw [eq]
    rcases ai D h with ⟨u, p | p⟩ | ⟨u, p | p⟩
    · exact .inl (by rw [u, p, EA.add_self])
    · exact .inr (by rw [u, p, EA.zero_add])
    · exact .inl (by rw [u, p, EA.add_self])
    · exact .inr (by rw [u, p, EA.add_cancel]))
  have := wt_compl (Active v f)
  omega

/-- No nonempty subset of `Y` has its sum in the plane. -/
def Skew (f g : E) (Y : V n) : Prop := ∀ J, Sub J Y → Plane f g (sig v J) → J = 0

instance (f g : E) (Y : V n) : Decidable (Skew v f g Y) := by unfold Skew; infer_instance

/-- **Binary subset-sum projection.** There are a set `Y` of columns, maximal among those independent
modulo the plane, and a column `b` outside `Y`, with `v b + (a sum of columns of Y) = f + g`. -/
theorem projection {f g : E} (hne : f ≠ g) (hf : ∃ C, sig v C = f) (big : 3 ≤ n)
    (conn : CutBound v f g) :
    ∃ (Y : V n) (b : Fin n), Skew v f g Y ∧ (∀ Z, Sub Y Z → Skew v f g Z → Z = Y) ∧
      bit Y b = false ∧ ∃ J, Sub J Y ∧ v b + sig v J = f + g := by
  obtain ⟨S, hs, avoid⟩ := realize v hf big conn
  obtain ⟨C, hcs, hc⟩ := get_min v hs
  have ne : C ≠ 0 := fun e => by
    have eq := hc.1
    rw [e, sig_zero] at eq
    exact hne (EA.add_eq_zero eq.symm)
  obtain ⟨b, hb⟩ := exists_bit ne
  have bs : sig v (C + single b) = v b + (f + g) := by
    rw [sig_add, hc.1, sig_single, EA.add_comm]
  have inC : Sub (C + single b) C := fun i hi => by
    rw [bit_add, single, bit_mk] at hi
    by_cases e : i = b
    · rw [e]; exact hb
    · rw [decide_eq_false e, Bool.xor_false] at hi; exact hi
  have nb : bit (C + single b) b = false := by
    rw [bit_add, single, bit_mk, hb, decide_eq_true rfl]; rfl
  have sk : Skew v f g (C + single b) := by
    intro J hj h
    have jc : Sub J C := fun i hi => inC i (hj i hi)
    have bj : bit J b = false := by
      cases k : bit J b
      · rfl
      · have q := hj b k
        rw [nb] at q; exact Bool.noConfusion q
    have dsub : Sub (C + J) C := fun i hi => by
      rw [bit_add] at hi
      cases hC : bit C i
      · cases hJ : bit J i
        · rw [hC, hJ] at hi; exact Bool.noConfusion hi
        · rw [jc i hJ] at hC; exact Bool.noConfusion hC
      · rfl
    have inS : Sub (C + J) S := fun i hi => hcs i (dsub i hi)
    rcases h with e | e | e | e
    · have le := hc.2 (C + J) dsub (by rw [sig_add, hc.1, e, EA.add_zero])
      refine vext (fun i => ?_)
      rw [bit_zero]
      cases hJ : bit J i
      · rfl
      · have q := le i (jc i hJ)
        rw [bit_add, jc i hJ, hJ] at q; exact Bool.noConfusion q
    · exact absurd e (avoid J (fun i hi => hcs i (jc i hi)))
    · exact absurd (show sig v (C + J) = f by rw [sig_add, hc.1, e, EA.add_right_cancel])
        (avoid _ inS)
    · have q := hc.2 J jc e b hb
      rw [bj] at q; exact Bool.noConfusion q
  obtain ⟨Y, ⟨hy, ysk⟩, hmax⟩ := exists_min (fun Y => Sub (C + single b) Y ∧ Skew v f g Y)
    (fun Y => n - wt Y) ⟨C + single b, fun _ h => h, sk⟩
  refine ⟨Y, b, ysk, fun Z h k => ?_, ?_, C + single b, hy, ?_⟩
  · have le := hmax Z ⟨fun i hi => h i (hy i hi), k⟩
    have := wt_le Z
    have := wt_le Y
    exact (eq_of_wt h (by omega)).symm
  · cases by' : bit Y b
    · rfl
    · have cy : Sub C Y := fun i hi => by
        by_cases e : i = b
        · rw [e]; exact by'
        · refine hy i ?_
          rw [bit_add, single, bit_mk, hi, decide_eq_false e]; rfl
      exact absurd (ysk C cy (.inr (.inr (.inr hc.1)))) ne
  · rw [bs, EA.add_cancel]

end AbelianWalsh
