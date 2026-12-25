import ContractingMemory.TaskQuotient
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Contracting integer boxes and the autonomous minimum

A grid consists of an integer span `L ≥ 1` and a real factor `0 < q < 1`. Its integer distances are
`d 0 = L` and `d (j + 1) = ⌊q * d j⌋`, and its horizon `H` is the first index with `d H = 0`.

A realization of an automaton `(Q, T)` has joint states `(c, w)` with a core `c` and a point `w` of
the box `{0, …, L} ^ m`. For a common letter, the box parts of reachable states with equal cores
contract by the factor `q` in the maximum distance.

The main result is `autonomous_minimum`. When the core moves independently of the box part, the
least number of core values is the number of classes of `E H`. The minimum is attained with `|Q|`
reachable joint states.
-/

namespace ContractingMemory

variable {S Q X O C C' ι κ : Type*}

/-! ## Integer distances -/

/-- An integer span and a contraction factor. -/
structure Grid where
  /-- the span of the box -/
  L : ℕ
  /-- the contraction factor -/
  q : ℝ
  one_le : 1 ≤ L
  q_pos : 0 < q
  q_lt : q < 1

namespace Grid

variable (G : Grid)

/-- The integer contraction sequence. -/
noncomputable def d : ℕ → ℕ
  | 0 => G.L
  | j + 1 => ⌊G.q * d j⌋₊

@[simp] theorem d_zero : G.d 0 = G.L := rfl

theorem d_succ (j : ℕ) : G.d (j + 1) = ⌊G.q * G.d j⌋₊ := rfl

theorem d_succ_le_mul (j : ℕ) : (G.d (j + 1) : ℝ) ≤ G.q * G.d j :=
  Nat.floor_le (mul_nonneg G.q_pos.le (Nat.cast_nonneg _))

/-- An integer bounded by `q * d j` is bounded by `d (j + 1)`. -/
theorem le_d_succ {n k j : ℕ} (h : (n : ℝ) ≤ G.q * k) (hk : k ≤ G.d j) : n ≤ G.d (j + 1) := by
  refine Nat.le_floor (h.trans ?_)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) G.q_pos.le

theorem d_succ_lt {j : ℕ} (h : 0 < G.d j) : G.d (j + 1) < G.d j := by
  have h1 := G.d_succ_le_mul j
  have h2 : (0 : ℝ) < G.d j := by exact_mod_cast h
  have h3 : (G.d (j + 1) : ℝ) < G.d j := by nlinarith [G.q_lt]
  exact_mod_cast h3

theorem d_antitone : Antitone G.d := by
  refine antitone_nat_of_succ_le fun j => ?_
  rcases Nat.eq_zero_or_pos (G.d j) with h | h
  · have := G.d_succ_le_mul j
    rw [h] at this ⊢
    have h0 : (G.d (j + 1) : ℝ) ≤ 0 := by simpa using this
    exact_mod_cast h0
  · exact (G.d_succ_lt h).le

theorem d_add_le (j : ℕ) : G.d j + j ≤ G.L ∨ G.d j = 0 := by
  induction j with
  | zero => left; simp
  | succ j ih =>
    rcases Nat.eq_zero_or_pos (G.d j) with h | h
    · right; exact Nat.le_zero.1 (h ▸ G.d_antitone (Nat.le_succ j))
    · have := G.d_succ_lt h
      left; omega

theorem exists_d_eq_zero : ∃ j, G.d j = 0 :=
  ⟨G.L, by rcases G.d_add_le G.L with h | h <;> omega⟩

open Classical in
/-- The integer horizon, the first index at which the distance is zero. -/
noncomputable def H : ℕ := Nat.find G.exists_d_eq_zero

@[simp] theorem d_H : G.d G.H = 0 := by
  classical exact Nat.find_spec G.exists_d_eq_zero

theorem d_pos {j : ℕ} (h : j < G.H) : 0 < G.d j := by
  classical exact Nat.pos_of_ne_zero (Nat.find_min G.exists_d_eq_zero h)

theorem H_eq_iff {n : ℕ} : G.H = n ↔ G.d n = 0 ∧ ∀ j < n, G.d j ≠ 0 := by
  classical exact Nat.find_eq_iff G.exists_d_eq_zero

theorem H_pos : 0 < G.H := by
  rcases Nat.eq_zero_or_pos G.H with h | h
  · have h1 := G.d_H
    rw [h, d_zero] at h1
    have := G.one_le
    omega
  · exact h

theorem H_le : G.H ≤ G.L := by
  classical
  exact Nat.find_min' G.exists_d_eq_zero (by rcases G.d_add_le G.L with h | h <;> omega)

/-- For the factor `1 / 2` the distances are integer quotients by powers of two. -/
theorem d_of_half (h : G.q = 1 / 2) (j : ℕ) : G.d j = G.L / 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [d_succ, h, ih, pow_succ, ← Nat.div_div_eq_div_mul]
    have : (1 / 2 : ℝ) * ((G.L / 2 ^ j : ℕ) : ℝ) = ((G.L / 2 ^ j : ℕ) : ℝ) / (2 : ℕ) := by
      push_cast; ring
    rw [this, Nat.floor_div_natCast, Nat.floor_natCast]

end Grid

/-- The grid with span `254` and factor `1 / 2`. -/
noncomputable def gridA8 : Grid := ⟨254, 1 / 2, by norm_num, by norm_num, by norm_num⟩

theorem gridA8_d (j : ℕ) : gridA8.d j = 254 / 2 ^ j := gridA8.d_of_half rfl j

/-- The integer distances of `gridA8` are `254, 127, 63, 31, 15, 7, 3, 1, 0`. -/
theorem gridA8_distances :
    (List.range 9).map gridA8.d = [254, 127, 63, 31, 15, 7, 3, 1, 0] := by
  simp only [funext gridA8_d]; decide

theorem gridA8_H : gridA8.H = 8 := by
  rw [Grid.H_eq_iff]
  simp only [gridA8_d]
  decide

/-- The grid with span `2 ^ n - 1` and factor `1 / 2`. -/
noncomputable def halfGrid (n : ℕ) (hn : 0 < n) : Grid :=
  ⟨2 ^ n - 1, 1 / 2, by have := Nat.one_lt_two_pow hn.ne'; omega, by norm_num, by norm_num⟩

/-- Every positive integer is the horizon of a grid. -/
theorem halfGrid_H (n : ℕ) (hn : 0 < n) : (halfGrid n hn).H = n := by
  rw [Grid.H_eq_iff]
  simp only [(halfGrid n hn).d_of_half rfl]
  have h2 : 0 < 2 ^ n := by positivity
  refine ⟨Nat.div_eq_of_lt (Nat.sub_lt h2 one_pos), fun j hj => ?_⟩
  refine (Nat.div_pos ?_ (by positivity)).ne'
  exact Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by norm_num) hj)

/-! ## The box and its distance -/

/-- Integer points with coordinates in `{0, …, L}`. -/
abbrev Box (ι : Type*) (L : ℕ) := ι → Fin (L + 1)

/-- The maximum distance on the box. -/
def boxDist [Fintype ι] {L : ℕ} (w v : Box ι L) : ℕ :=
  Finset.univ.sup fun i => ((w i : ℤ) - v i).natAbs

section BoxDist

variable [Fintype ι] [Fintype κ] {L : ℕ}

theorem dist_le_boxDist (w v : Box ι L) (i : ι) : ((w i : ℤ) - v i).natAbs ≤ boxDist w v :=
  Finset.le_sup (f := fun i => ((w i : ℤ) - v i).natAbs) (Finset.mem_univ i)

theorem boxDist_le_iff {w v : Box ι L} {n : ℕ} :
    boxDist w v ≤ n ↔ ∀ i, ((w i : ℤ) - v i).natAbs ≤ n := by
  simp [boxDist]

/-- `boxDist` is the distance induced by the supremum metric on integer vectors. -/
theorem boxDist_eq_dist (w v : Box ι L) :
    (boxDist w v : ℝ) = dist (fun i => ((w i : ℕ) : ℤ)) (fun i => ((v i : ℕ) : ℤ)) := by
  have key : ∀ a b : ℤ, dist a b = ((a - b).natAbs : ℝ) := by
    intro a b
    rw [Int.dist_eq, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs]
    push_cast
    rfl
  apply le_antisymm
  · rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
    · simp [boxDist]
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩
        fun i => ((w i : ℤ) - v i).natAbs
      rw [boxDist, hi, ← key]
      exact dist_le_pi_dist (fun i => ((w i : ℕ) : ℤ)) (fun i => ((v i : ℕ) : ℤ)) i
  · refine (dist_pi_le_iff (Nat.cast_nonneg _)).2 fun i => ?_
    rw [key]
    exact_mod_cast dist_le_boxDist w v i

@[simp] theorem boxDist_self (w : Box ι L) : boxDist w w = 0 :=
  Nat.le_zero.1 (boxDist_le_iff.2 fun i => by simp)

theorem boxDist_comm (w v : Box ι L) : boxDist w v = boxDist v w := by
  unfold boxDist
  congr 1
  funext i
  omega

theorem boxDist_eq_zero {w v : Box ι L} : boxDist w v = 0 ↔ w = v := by
  constructor
  · intro h
    funext i
    have := boxDist_le_iff.1 h.le i
    exact Fin.ext (by omega)
  · rintro rfl; simp

theorem boxDist_le_span (w v : Box ι L) : boxDist w v ≤ L :=
  boxDist_le_iff.2 fun i => by
    have h1 := (w i).2
    have h2 := (v i).2
    omega

theorem boxDist_comp (e : κ ≃ ι) (w v : Box ι L) :
    boxDist (fun k => w (e k)) (fun k => v (e k)) = boxDist w v := by
  apply le_antisymm
  · exact boxDist_le_iff.2 fun k => dist_le_boxDist w v (e k)
  · refine boxDist_le_iff.2 fun i => ?_
    simpa using dist_le_boxDist (fun k => w (e k)) (fun k => v (e k)) (e.symm i)

/-- A set of box points with diameter at most `n` has at most `(n + 1) ^ |ι|` elements. -/
theorem card_le_of_boxDist_le (A : Set (Box ι L)) (n : ℕ)
    (hA : ∀ w ∈ A, ∀ v ∈ A, boxDist w v ≤ n) : Nat.card A ≤ (n + 1) ^ Fintype.card ι := by
  classical
  obtain rfl | ⟨w₀, hw₀⟩ := A.eq_empty_or_nonempty
  · simp
  have hmin : ∀ i, ∃ v ∈ A, ∀ w ∈ A, (v i : ℕ) ≤ w i := by
    intro i
    obtain ⟨v, hv, hm⟩ := Set.exists_min_image A (fun w => (w i : ℕ)) A.toFinite ⟨w₀, hw₀⟩
    exact ⟨v, hv, hm⟩
  choose lo hlo hle using hmin
  let f : A → (ι → Fin (n + 1)) := fun w i => ⟨(w.1 i : ℕ) - lo i i, by
    have h1 := boxDist_le_iff.1 (hA w.1 w.2 (lo i) (hlo i)) i
    omega⟩
  have hf : Function.Injective f := by
    intro w v h
    refine Subtype.ext (funext fun i => Fin.ext ?_)
    have h1 := congrArg Fin.val (congrFun h i)
    have h2 := hle i w.1 w.2
    have h3 := hle i v.1 v.2
    simp only [f] at h1
    omega
  calc Nat.card A ≤ Nat.card (ι → Fin (n + 1)) := Nat.card_le_card_of_injective f hf
    _ = (n + 1) ^ Fintype.card ι := by simp

/-- Contraction with factor below one on the entire box forces a constant map. -/
theorem full_box_const {L' : ℕ} {q : ℝ} (hq : q < 1) (f : Box ι L → Box κ L')
    (h : ∀ w v, (boxDist (f w) (f v) : ℝ) ≤ q * boxDist w v) (w v : Box ι L) : f w = f v := by
  have step : ∀ w v, boxDist w v ≤ 1 → f w = f v := by
    intro w v h1
    have h2 := h w v
    rw [← boxDist_eq_zero]
    have h3 : (boxDist w v : ℝ) ≤ 1 := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ boxDist w v := Nat.cast_nonneg _
    have h5 : (boxDist (f w) (f v) : ℝ) < 1 := by
      rcases le_or_gt q 0 with hq0 | hq0 <;> nlinarith
    exact Nat.lt_one_iff.1 (by exact_mod_cast h5)
  suffices H : ∀ n w v, boxDist w v ≤ n → f w = f v from H _ w v le_rfl
  intro n
  induction n with
  | zero => intro w v h0; exact step w v (h0.trans zero_le_one)
  | succ n ih =>
    intro w v hn
    let u : Box ι L := fun i =>
      if h : (w i : ℕ) < v i then ⟨w i + 1, by have := (v i).2; omega⟩
      else if (v i : ℕ) < w i then ⟨w i - 1, by have := (w i).2; omega⟩ else w i
    have hu : ∀ i, ((w i : ℤ) - u i).natAbs ≤ 1 ∧ ((u i : ℤ) - v i).natAbs ≤ n := by
      intro i
      have h1 := boxDist_le_iff.1 hn i
      simp only [u]
      split_ifs <;> (try simp only) <;> omega
    exact (step w u (boxDist_le_iff.2 fun i => (hu i).1)).trans
      (ih u v (boxDist_le_iff.2 fun i => (hu i).2))

end BoxDist

/-! ## Realizations -/

/-- The joint update of a core and a box point. -/
def jointStep {W : Type*} (g : S → C → W → C) (f : S → C → W → W) (a : S) (x : C × W) : C × W :=
  (g a x.1 x.2, f a x.1 x.2)

/-- The set of endpoints of words from a given start. -/
def reachSet (F : S → X → X) (x₀ : X) : Set X := {x | ∃ u, run F u x₀ = x}

theorem init_mem_reachSet (F : S → X → X) (x₀ : X) : x₀ ∈ reachSet F x₀ := ⟨[], rfl⟩

theorem step_mem_reachSet {F : S → X → X} {x₀ x : X} (h : x ∈ reachSet F x₀) (a : S) :
    F a x ∈ reachSet F x₀ := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u ++ [a], run_concat F u a x₀⟩

theorem run_mem_reachSet {F : S → X → X} {x₀ x : X} (h : x ∈ reachSet F x₀) (u : List S) :
    run F u x ∈ reachSet F x₀ := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨v ++ u, run_append F v u x₀⟩

/-- A realization of the automaton `(Q, T, q₀)` by a core `C` and a box `{0, …, L} ^ ι`. All
requirements concern joint states reachable from `init`. -/
structure Realization (T : S → Q → Q) (q₀ : Q) (G : Grid) (C ι : Type*) [Fintype ι] where
  /-- core update -/
  g : S → C → Box ι G.L → C
  /-- box update -/
  f : S → C → Box ι G.L → Box ι G.L
  /-- initial joint state -/
  init : C × Box ι G.L
  /-- the state represented by a joint state -/
  π : C × Box ι G.L → Q
  π_init : π init = q₀
  π_step : ∀ x ∈ reachSet (jointStep g f) init, ∀ a, π (jointStep g f a x) = T a (π x)
  contraction : ∀ a c w v, (c, w) ∈ reachSet (jointStep g f) init →
    (c, v) ∈ reachSet (jointStep g f) init →
      (boxDist (f a c w) (f a c v) : ℝ) ≤ G.q * boxDist w v

/-- The cores before each letter of a word agree. -/
def SameCores (F : S → X → X) (c : X → C) : List S → X → X → Prop
  | [], _, _ => True
  | a :: u, x, y => c x = c y ∧ SameCores F c u (F a x) (F a y)

namespace Realization

variable [Fintype ι] [Fintype κ] {T : S → Q → Q} {q₀ : Q} {G : Grid}

/-- The joint transition. -/
abbrev step (R : Realization T q₀ G C ι) : S → C × Box ι G.L → C × Box ι G.L := jointStep R.g R.f

/-- The set of reachable joint states. -/
def reach (R : Realization T q₀ G C ι) : Set (C × Box ι G.L) := reachSet R.step R.init

theorem π_run (R : Realization T q₀ G C ι) {x : C × Box ι G.L} (hx : x ∈ R.reach) (u : List S) :
    R.π (run R.step u x) = run T u (R.π x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    rw [run_cons, run_cons, ih (step_mem_reachSet hx a)]
    exact congrArg _ (R.π_step x hx a)

/-- When all states are reachable, `π` maps the reachable joint states onto `Q`. -/
theorem exists_rep (R : Realization T q₀ G C ι) (hT : Reachable T q₀) (s : Q) :
    ∃ x ∈ R.reach, R.π x = s := by
  obtain ⟨u, rfl⟩ := hT s
  exact ⟨run R.step u R.init, ⟨u, rfl⟩, by
    rw [R.π_run (init_mem_reachSet _ _), R.π_init]⟩

/-- One common letter moves box parts at distance at most `d j` to distance at most `d (j + 1)`. -/
theorem dist_step_le (R : Realization T q₀ G C ι) {x y : C × Box ι G.L} (hx : x ∈ R.reach)
    (hy : y ∈ R.reach) (hc : x.1 = y.1) {j : ℕ} (h : boxDist x.2 y.2 ≤ G.d j) (a : S) :
    boxDist (R.step a x).2 (R.step a y).2 ≤ G.d (j + 1) := by
  obtain ⟨c, w⟩ := x
  obtain ⟨c', v⟩ := y
  obtain rfl : c = c' := hc
  exact G.le_d_succ (R.contraction a c w v hx hy) h

theorem dist_run_le' (R : Realization T q₀ G C ι) (u : List S) {x y : C × Box ι G.L}
    (hx : x ∈ R.reach) (hy : y ∈ R.reach) (hc : SameCores R.step Prod.fst u x y) {j : ℕ}
    (h : boxDist x.2 y.2 ≤ G.d j) :
    boxDist (run R.step u x).2 (run R.step u y).2 ≤ G.d (j + u.length) := by
  induction u generalizing x y j with
  | nil => simpa using h
  | cons a u ih =>
    have := ih (step_mem_reachSet hx a) (step_mem_reachSet hy a) hc.2
      (R.dist_step_le hx hy hc.1 h a)
    rw [run_cons, run_cons, List.length_cons]
    convert this using 2
    omega

/-- **Integer distance induction.** After `j` common letters with equal cores before each letter,
the box parts are at distance at most `d j`. -/
theorem dist_run_le (R : Realization T q₀ G C ι) (u : List S) {x y : C × Box ι G.L}
    (hx : x ∈ R.reach) (hy : y ∈ R.reach) (hc : SameCores R.step Prod.fst u x y) :
    boxDist (run R.step u x).2 (run R.step u y).2 ≤ G.d u.length := by
  simpa using R.dist_run_le' u hx hy hc (j := 0) (boxDist_le_span _ _)

/-- At the horizon the box parts agree. -/
theorem box_eq_of_sameCores (R : Realization T q₀ G C ι) (u : List S) (hu : u.length = G.H)
    {x y : C × Box ι G.L} (hx : x ∈ R.reach) (hy : y ∈ R.reach)
    (hc : SameCores R.step Prod.fst u x y) : (run R.step u x).2 = (run R.step u y).2 := by
  have := R.dist_run_le u hx hy hc
  rw [hu, G.d_H] at this
  exact boxDist_eq_zero.1 (Nat.le_zero.1 this)

/-- The core update does not depend on the box part of reachable states. -/
def Autonomous (R : Realization T q₀ G C ι) : Prop :=
  ∃ g' : S → C → C, ∀ a, ∀ x ∈ R.reach, R.g a x.1 x.2 = g' a x.1

theorem Autonomous.core_run {R : Realization T q₀ G C ι} (hR : R.Autonomous) (u : List S)
    {x y : C × Box ι G.L} (hx : x ∈ R.reach) (hy : y ∈ R.reach) (hc : x.1 = y.1) :
    SameCores R.step Prod.fst u x y ∧ (run R.step u x).1 = (run R.step u y).1 := by
  obtain ⟨g', hg⟩ := hR
  induction u generalizing x y with
  | nil => exact ⟨trivial, hc⟩
  | cons a u ih =>
    have h1 : (R.step a x).1 = (R.step a y).1 := by
      change R.g a x.1 x.2 = R.g a y.1 y.2
      rw [hg a x hx, hg a y hy, hc]
    have h2 := ih (step_mem_reachSet hx a) (step_mem_reachSet hy a) h1
    exact ⟨⟨hc, h2.1⟩, h2.2⟩

/-- **Lower bound.** An autonomous core has at least `|Q / E H|` values. -/
theorem Autonomous.classes_le [Finite C] {R : Realization T q₀ G C ι} (hR : R.Autonomous)
    (hT : Reachable T q₀) : classes T G.H ≤ Nat.card C := by
  choose rep hrep hπ using R.exists_rep hT
  refine Nat.card_le_card_of_injective
    (fun k : Quotient (E T G.H) => (rep k.out).1) fun k l h => ?_
  have : E T G.H k.out l.out := by
    refine (E_iff_run T _ _ _).2 fun u hu => ?_
    obtain ⟨h1, h2⟩ := hR.core_run u (hrep k.out) (hrep l.out) h
    have h3 := R.box_eq_of_sameCores u hu (hrep k.out) (hrep l.out) h1
    have h4 := congrArg R.π (Prod.ext h2 h3)
    rwa [R.π_run (hrep _), R.π_run (hrep _), hπ, hπ] at h4
  simpa using Quotient.sound this

/-! ### Constructions -/

/-- A realization from an injective encoding of a system that covers the automaton. -/
noncomputable def ofSystem (T : S → Q → Q) (q₀ : Q) (G : Grid) (F : S → X → X) (x₀ : X) (p : X → Q)
    (hp₀ : p x₀ = q₀) (hp : ∀ x ∈ reachSet F x₀, ∀ a, p (F a x) = T a (p x))
    (enc : X → C × Box ι G.L) (henc : Function.Injective enc)
    (hcon : ∀ a, ∀ x ∈ reachSet F x₀, ∀ y ∈ reachSet F x₀, (enc x).1 = (enc y).1 →
      (boxDist (enc (F a x)).2 (enc (F a y)).2 : ℝ) ≤ G.q * boxDist (enc x).2 (enc y).2) :
    Realization T q₀ G C ι :=
  haveI : Nonempty X := ⟨x₀⟩
  let dec := Function.invFun enc
  have hdec : ∀ x, dec (enc x) = x := Function.leftInverse_invFun henc
  let g : S → C → Box ι G.L → C := fun a c w => (enc (F a (dec (c, w)))).1
  let f : S → C → Box ι G.L → Box ι G.L := fun a c w => (enc (F a (dec (c, w)))).2
  have hstep : ∀ a x, jointStep g f a (enc x) = enc (F a x) := by
    intro a x
    simp only [jointStep, g, f, Prod.mk.eta, hdec]
  have hreach : ∀ y ∈ reachSet (jointStep g f) (enc x₀), ∃ x ∈ reachSet F x₀, enc x = y := by
    rintro _ ⟨u, rfl⟩
    refine ⟨run F u x₀, ⟨u, rfl⟩, ?_⟩
    generalize x₀ = x
    induction u generalizing x with
    | nil => rfl
    | cons a u ih => rw [run_cons, run_cons, ih, hstep]
  { g := g
    f := f
    init := enc x₀
    π := fun y => p (dec y)
    π_init := by simp only [hdec, hp₀]
    π_step := by
      intro y hy a
      obtain ⟨x, hx, rfl⟩ := hreach y hy
      rw [hstep, hdec, hdec, hp x hx]
    contraction := by
      intro a c w v hw hv
      obtain ⟨x, hx, hxw⟩ := hreach _ hw
      obtain ⟨y, hy, hyv⟩ := hreach _ hv
      have := hcon a x hx y hy (by rw [hxw, hyv])
      simp only [f, ← hxw, ← hyv, hdec]
      rwa [hxw, hyv] at this }

section ofSystem

variable {F : S → X → X} {x₀ : X} {p : X → Q} {hp₀ : p x₀ = q₀}
  {hp : ∀ x ∈ reachSet F x₀, ∀ a, p (F a x) = T a (p x)} {enc : X → C × Box ι G.L}
  {henc : Function.Injective enc}
  {hcon : ∀ a, ∀ x ∈ reachSet F x₀, ∀ y ∈ reachSet F x₀, (enc x).1 = (enc y).1 →
      (boxDist (enc (F a x)).2 (enc (F a y)).2 : ℝ) ≤ G.q * boxDist (enc x).2 (enc y).2}

theorem ofSystem_step (a : S) (x : X) :
    (ofSystem T q₀ G F x₀ p hp₀ hp enc henc hcon).step a (enc x) = enc (F a x) := by
  have : Nonempty X := ⟨x₀⟩
  have hdec : ∀ x, Function.invFun enc (enc x) = x := Function.leftInverse_invFun henc
  simp only [step, ofSystem, jointStep, Prod.mk.eta, hdec]

theorem ofSystem_reach :
    (ofSystem T q₀ G F x₀ p hp₀ hp enc henc hcon).reach = enc '' reachSet F x₀ := by
  have hrun : ∀ (u : List S) (x : X),
      run (ofSystem T q₀ G F x₀ p hp₀ hp enc henc hcon).step u (enc x) = enc (run F u x) := by
    intro u
    induction u with
    | nil => intro x; rfl
    | cons a u ih => intro x; rw [run_cons, run_cons, ofSystem_step, ih]
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨u, rfl⟩, (hrun u x₀).symm⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, hrun u x₀⟩

theorem ofSystem_autonomous (g' : S → C → C)
    (h : ∀ a, ∀ x ∈ reachSet F x₀, (enc (F a x)).1 = g' a (enc x).1) :
    (ofSystem T q₀ G F x₀ p hp₀ hp enc henc hcon).Autonomous := by
  refine ⟨g', fun a y hy => ?_⟩
  rw [ofSystem_reach] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [← h a x hx]
  exact congrArg Prod.fst (ofSystem_step (hp₀ := hp₀) (hp := hp) (henc := henc) (hcon := hcon) a x)

end ofSystem

/-- Relabel the core and the coordinates. -/
theorem relabel (R : Realization T q₀ G C ι) (ec : C ≃ C') (ei : κ ≃ ι) :
    ∃ R' : Realization T q₀ G C' κ, (R.Autonomous → R'.Autonomous) ∧
      Nat.card R'.reach = Nat.card R.reach := by
  let enc : C × Box ι G.L → C' × Box κ G.L := fun x => (ec x.1, fun k => x.2 (ei k))
  have henc : Function.Injective enc := by
    rintro ⟨c, w⟩ ⟨c', v⟩ h
    refine Prod.ext (ec.injective (congrArg Prod.fst h)) (funext fun i => ?_)
    simpa [enc] using congrFun (congrArg Prod.snd h) (ei.symm i)
  refine ⟨ofSystem T q₀ G R.step R.init R.π R.π_init R.π_step enc henc ?_, ?_, ?_⟩
  · rintro a ⟨c, w⟩ hx ⟨c', v⟩ hy h
    obtain rfl : c = c' := ec.injective h
    simp only [enc]
    rw [boxDist_comp, boxDist_comp]
    exact R.contraction a c w v hx hy
  · rintro ⟨g', hg⟩
    refine ofSystem_autonomous (fun a c => ec (g' a (ec.symm c))) fun a x hx => ?_
    simp only [enc, Equiv.symm_apply_apply]
    exact congrArg ec (hg a x hx)
  · rw [ofSystem_reach]
    exact Nat.card_image_of_injective henc _

end Realization

/-- A contracting joint system with the behaviour of a minimal transducer is a realization of it. -/
theorem Realization.exists_of_behaviour [Fintype ι] {G : Grid} {M : Transducer S Q O}
    (hM : M.Minimal) (g : S → C → Box ι G.L → C) (f : S → C → Box ι G.L → Box ι G.L)
    (x₀ : C × Box ι G.L) (out : C × Box ι G.L → O)
    (hb : (Transducer.mk (jointStep g f) x₀ out).behaviour = M.behaviour)
    (hcon : ∀ a c w v, (c, w) ∈ reachSet (jointStep g f) x₀ →
      (c, v) ∈ reachSet (jointStep g f) x₀ →
        (boxDist (f a c w) (f a c v) : ℝ) ≤ G.q * boxDist w v) :
    ∃ R : Realization M.step M.init G C ι, R.g = g ∧ R.f = f ∧ R.init = x₀ ∧
      ∀ x ∈ R.reach, M.out (R.π x) = out x := by
  obtain ⟨π, h0, h1, h2, _⟩ := hM.exists_factor _ hb
  refine ⟨⟨g, f, x₀, π, h0 [], ?_, hcon⟩, rfl, rfl, rfl, ?_⟩
  · rintro _ ⟨u, rfl⟩ a; exact h1 u a
  · rintro _ ⟨u, rfl⟩; exact h2 u

/-! ## The nested index code -/

/-- Fibres of a map can be numbered below a common bound. -/
theorem exists_fibre_index {A B : Type*} [Finite A] (φ : A → B) :
    ∃ n : A → ℕ, (∀ x, n x < Nat.card A) ∧ ∀ x y, φ x = φ y → n x = n y → x = y := by
  classical
  have e := fun b => Finite.equivFin {x // φ x = b}
  refine ⟨fun x => (e (φ x) ⟨x, rfl⟩ : ℕ), fun x => ?_, fun x y hxy h => ?_⟩
  · exact (e (φ x) ⟨x, rfl⟩).2.trans_le
      (Nat.card_le_card_of_injective _ Subtype.val_injective)
  · have : ∀ b (hb : φ y = b), ((e b ⟨y, hb⟩ : Fin _) : ℕ) = e (φ y) ⟨y, rfl⟩ := by
      rintro _ rfl; rfl
    have h' : ((e (φ x) ⟨x, rfl⟩ : Fin _) : ℕ) = e (φ x) ⟨y, hxy.symm⟩ := by
      rw [this _ hxy.symm]; exact h
    exact congrArg Subtype.val ((e (φ x)).injective (Fin.ext h'))

/-- Inside every class of `E (j + 1)` the classes of `E j` carry distinct binary words. -/
theorem exists_nested_index [Finite Q] (T : S → Q → Q) :
    ∃ idx : ℕ → Q → Fin (Nat.card Q) → Bool,
      (∀ j s t, E T j s t → idx j s = idx j t) ∧
      ∀ j s t, E T (j + 1) s t → idx j s = idx j t → E T j s t := by
  classical
  have h := fun j => exists_fibre_index
    (Quotient.map id fun _ _ h => E_le_succ T j h : Quotient (E T j) → Quotient (E T (j + 1)))
  choose n hn hinj using h
  refine ⟨fun j s b => (n j (Quotient.mk _ s)).testBit b, fun j s t hst => ?_,
    fun j s t hst hi => ?_⟩
  · have : (Quotient.mk (E T j) s) = Quotient.mk _ t := Quotient.sound hst
    simp only [this]
  · refine Quotient.exact (hinj j _ _ (Quotient.sound hst) (Nat.eq_of_testBit_eq fun b => ?_))
    have hc : Nat.card (Quotient (E T j)) ≤ Nat.card Q :=
      Nat.card_le_card_of_surjective _ Quotient.mk_surjective
    have hlt : ∀ s, n j (Quotient.mk _ s) < 2 ^ Nat.card Q := fun s =>
      ((hn j _).trans_le hc).trans Nat.lt_two_pow_self
    rcases lt_or_ge b (Nat.card Q) with hb | hb
    · exact congrFun hi ⟨b, hb⟩
    · have h2 : 2 ^ Nat.card Q ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
      rw [Nat.testBit_lt_two_pow ((hlt s).trans_le h2),
        Nat.testBit_lt_two_pow ((hlt t).trans_le h2)]

section Nested

variable {T : S → Q → Q} {G : Grid} {idx : ℕ → Q → Fin (Nat.card Q) → Bool}

/-- The box part of the nested code. The binary word of level `j` is written at scale
`d (H - 1 - j)`. -/
noncomputable def nestedBox (G : Grid) (idx : ℕ → Q → Fin (Nat.card Q) → Bool) (s : Q) :
    Box (Fin G.H × Fin (Nat.card Q)) G.L := fun i =>
  if idx i.1 s i.2 then ⟨G.d (G.H - 1 - i.1), Nat.lt_succ_of_le (G.d_antitone (Nat.zero_le _))⟩
  else 0

theorem nestedBox_dist_le (hinv : ∀ j s t, E T j s t → idx j s = idx j t) {k : ℕ} {s t : Q}
    (h : E T k s t) : boxDist (nestedBox G idx s) (nestedBox G idx t) ≤ G.d (G.H - k) := by
  refine boxDist_le_iff.2 fun i => ?_
  rcases le_or_gt k i.1 with hk | hk
  · have : idx i.1 s = idx i.1 t := hinv _ _ _ (E_mono T hk h)
    simp [nestedBox, this]
  · have : G.d (G.H - 1 - i.1) ≤ G.d (G.H - k) := G.d_antitone (by omega)
    unfold nestedBox
    split_ifs <;> simp <;> omega

theorem le_nestedBox_dist (hsep : ∀ j s t, E T (j + 1) s t → idx j s = idx j t → E T j s t)
    {k : ℕ} (hk : k < G.H) {s t : Q} (h : E T (k + 1) s t) (h' : ¬E T k s t) :
    G.d (G.H - (k + 1)) ≤ boxDist (nestedBox G idx s) (nestedBox G idx t) := by
  have hne : idx k s ≠ idx k t := fun he => h' (hsep k s t h he)
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
  refine le_trans ?_ (dist_le_boxDist _ _ ((⟨k, hk⟩, b) : Fin G.H × Fin (Nat.card Q)))
  have : G.H - (k + 1) = G.H - 1 - k := by omega
  rw [this]
  unfold nestedBox
  cases h1 : idx k s b <;> cases h2 : idx k t b <;> simp_all

/-- The first level of agreement drops under every letter, so the nested code contracts. -/
theorem nestedBox_contraction (hinv : ∀ j s t, E T j s t → idx j s = idx j t)
    (hsep : ∀ j s t, E T (j + 1) s t → idx j s = idx j t → E T j s t) (a : S) {s t : Q}
    (h : E T G.H s t) :
    (boxDist (nestedBox G idx (T a s)) (nestedBox G idx (T a t)) : ℝ) ≤
      G.q * boxDist (nestedBox G idx s) (nestedBox G idx t) := by
  classical
  have hex : ∃ k, E T k s t := ⟨_, h⟩
  have hk := Nat.find_spec hex
  have hkH : Nat.find hex ≤ G.H := Nat.find_min' hex h
  rcases hk0 : Nat.find hex with _ | k
  · rw [hk0] at hk
    rw [(E_zero_iff T s t).1 hk]; simp
  · rw [hk0] at hk hkH
    have hk' : ¬E T k s t := Nat.find_min hex (by omega)
    have h1 : boxDist (nestedBox G idx (T a s)) (nestedBox G idx (T a t)) ≤ G.d (G.H - k) :=
      nestedBox_dist_le hinv (hk a)
    have h2 := le_nestedBox_dist (G := G) hsep hkH hk hk'
    have h3 := G.d_succ_le_mul (G.H - (k + 1))
    rw [show G.H - (k + 1) + 1 = G.H - k by omega] at h3
    calc _ ≤ (G.d (G.H - k) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast h2) G.q_pos.le

theorem nestedBox_injective (hsep : ∀ j s t, E T (j + 1) s t → idx j s = idx j t → E T j s t)
    {s t : Q} (h : E T G.H s t) (hb : nestedBox G idx s = nestedBox G idx t) : s = t := by
  have : ∀ k ≤ G.H, E T (G.H - k) s t := by
    intro k
    induction k with
    | zero => intro _; exact h
    | succ k ih =>
      intro hk
      by_contra hcon
      have h1 := ih (by omega)
      have h2 := le_nestedBox_dist (G := G) (idx := idx) hsep (k := G.H - (k + 1)) (by omega)
        (by rwa [show G.H - (k + 1) + 1 = G.H - k by omega]) hcon
      rw [hb, boxDist_self] at h2
      have h3 := G.d_pos (j := G.H - (G.H - (k + 1) + 1)) (by omega)
      omega
  have h0 := this G.H le_rfl
  rw [Nat.sub_self] at h0
  exact h0

end Nested

/-! ## The autonomous minimum -/

/-- `K` core values suffice for some finite box dimension. -/
def Feasible (T : S → Q → Q) (q₀ : Q) (G : Grid) (K : ℕ) : Prop :=
  ∃ m, Nonempty (Realization T q₀ G (Fin K) (Fin m))

/-- `K` core values suffice when the core moves independently of the box part. -/
def AutFeasible (T : S → Q → Q) (q₀ : Q) (G : Grid) (K : ℕ) : Prop :=
  ∃ m, ∃ R : Realization T q₀ G (Fin K) (Fin m), R.Autonomous

theorem AutFeasible.feasible {T : S → Q → Q} {q₀ : Q} {G : Grid} {K : ℕ}
    (h : AutFeasible T q₀ G K) : Feasible T q₀ G K := by
  obtain ⟨m, R, _⟩ := h
  exact ⟨m, ⟨R⟩⟩

theorem Realization.feasible [Fintype C] [Fintype ι] {T : S → Q → Q} {q₀ : Q} {G : Grid}
    (R : Realization T q₀ G C ι) : Feasible T q₀ G (Fintype.card C) := by
  obtain ⟨R', _⟩ := R.relabel (Fintype.equivFin C) (Fintype.equivFin ι).symm
  exact ⟨_, ⟨R'⟩⟩

/-- **Attainment.** The nested code uses `|Q / E H|` core values and `|Q|` reachable joint
states. -/
theorem autonomous_attained [Finite Q] {T : S → Q → Q} {q₀ : Q} (G : Grid)
    (hT : Reachable T q₀) :
    ∃ m, ∃ R : Realization T q₀ G (Fin (classes T G.H)) (Fin m),
      R.Autonomous ∧ Nat.card R.reach = Nat.card Q := by
  classical
  obtain ⟨idx, hinv, hsep⟩ := exists_nested_index T
  let enc : Q → Quotient (E T G.H) × Box (Fin G.H × Fin (Nat.card Q)) G.L := fun s =>
    (Quotient.mk _ s, nestedBox G idx s)
  have henc : Function.Injective enc := fun s t h =>
    nestedBox_injective hsep (Quotient.exact (congrArg Prod.fst h)) (congrArg Prod.snd h)
  let R := Realization.ofSystem T q₀ G T q₀ id rfl (fun _ _ _ => rfl) enc henc
    (fun a s _ t _ h => nestedBox_contraction hinv hsep a (Quotient.exact h))
  have hR : R.Autonomous := Realization.ofSystem_autonomous
    (fun a => Quotient.map (T a) fun s t h => E_stable T _ h a) fun a s _ => rfl
  have hcard : Nat.card R.reach = Nat.card Q := by
    have : reachSet T q₀ = Set.univ := Set.eq_univ_of_forall hT
    rw [Realization.ofSystem_reach, this, Nat.card_image_of_injective henc]
    exact Nat.card_congr (Equiv.Set.univ Q)
  obtain ⟨R', h1, h2⟩ := R.relabel (Finite.equivFin _) (Fintype.equivFin _).symm
  exact ⟨_, R', h1 hR, h2.trans hcard⟩

/-- **Autonomous minimum.** The least number of core values is `|Q / E H|`. -/
theorem autonomous_minimum [Finite Q] {T : S → Q → Q} {q₀ : Q} (G : Grid)
    (hT : Reachable T q₀) : IsLeast {K | AutFeasible T q₀ G K} (classes T G.H) := by
  constructor
  · obtain ⟨m, R, hR, _⟩ := autonomous_attained G hT
    exact ⟨m, R, hR⟩
  · rintro K ⟨m, R, hR⟩
    simpa using hR.classes_le hT

/-! ## Controls -/

/-- If every joint state is reachable then one common letter erases the box part. -/
theorem full_box_collapse [Fintype ι] {T : S → Q → Q} {q₀ : Q} {G : Grid}
    (R : Realization T q₀ G C ι) (hR : R.reach = Set.univ) (a : S) (c : C) (w v : Box ι G.L) :
    (R.step a (c, w)).2 = (R.step a (c, v)).2 :=
  full_box_const G.q_lt (R.f a c)
    (fun w v => R.contraction a c w v (by change _ ∈ R.reach; simp [hR])
      (by change _ ∈ R.reach; simp [hR])) w v

/-- With all joint states reachable, an autonomous core is bounded below by `|Q / E 1|`, for every
horizon `H`. -/
theorem full_box_classes_le [Fintype ι] [Finite C] {T : S → Q → Q} {q₀ : Q} {G : Grid}
    (R : Realization T q₀ G C ι) (hR : R.reach = Set.univ) (hA : R.Autonomous)
    (hT : Reachable T q₀) : classes T 1 ≤ Nat.card C := by
  choose rep hrep hπ using R.exists_rep hT
  refine Nat.card_le_card_of_injective
    (fun k : Quotient (E T 1) => (rep k.out).1) fun k l h => ?_
  have : E T 1 k.out l.out := by
    intro a
    have h1 := (hA.core_run [a] (hrep k.out) (hrep l.out) h).2
    have h2 : (R.step a (rep k.out)).2 = (R.step a (rep l.out)).2 := by
      have := full_box_collapse R hR a (rep k.out).1 (rep k.out).2 (rep l.out).2
      rwa [Prod.mk.eta, show ((rep k.out).1, (rep l.out).2) = rep l.out from
        Prod.ext h rfl] at this
    have h3 := congrArg R.π (Prod.ext h1 h2 : R.step a (rep k.out) = R.step a (rep l.out))
    have h4 := R.π_run (hrep k.out) [a]
    have h5 := R.π_run (hrep l.out) [a]
    simp only [run_cons, run_nil, hπ] at h4 h5
    rw [E_zero_iff, ← h4, ← h5, h3]
  simpa using Quotient.sound this

/-- The two-state transducer whose letter exchanges the states and whose output is constant. -/
def swapTransducer : Transducer Unit Bool Unit := ⟨fun _ => not, false, fun _ => ()⟩

/-- **Control.** Minimality is needed in the count. The transducer `swapTransducer` is reachable
and is not minimal, its chain has two classes at every level, and a system with one core value and
a zero-dimensional box has the same behaviour. -/
theorem nonminimal_control (G : Grid) :
    Reachable swapTransducer.step swapTransducer.init ∧ ¬swapTransducer.Minimal ∧
      classes swapTransducer.step G.H = 2 ∧
      ∃ N : Transducer Unit (Fin 1 × Box (Fin 0) G.L) Unit,
        N.behaviour = swapTransducer.behaviour := by
  refine ⟨?_, ?_, ?_, ⟨⟨fun _ => id, (0, Fin.elim0), fun _ => ()⟩, rfl⟩⟩
  · intro s
    cases s
    · exact ⟨[], rfl⟩
    · exact ⟨[()], rfl⟩
  · rintro ⟨_, h⟩
    exact Bool.false_ne_true (h false true fun _ => rfl)
  · rw [classes_of_injective swapTransducer.step (fun _ _ _ h => Bool.not_inj h)]
    simp

end ContractingMemory
