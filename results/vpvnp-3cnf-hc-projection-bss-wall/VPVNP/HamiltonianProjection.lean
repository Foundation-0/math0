import VPVNP.Bounded3CNF

/-!
# Directed cycle polynomials and the CNF → directed Hamiltonian cycle reduction

Directed graphs `DGraph`, edge weights, `cycleWeight`, the Hamiltonian-cycle test
`isHamCycle`, and the cycle-list polynomial `hcPolyOn`, with exact symbolic
values on the complete directed graphs `K3` and `K4` and on singleton cycle
lists.

The second half formalizes a verified, bidirectional reduction from CNF
satisfiability to directed Hamiltonian cycle. For `n ≥ 1` variables and
`m = Φ.length` clauses, `cnfToDGraph n Φ` has `n` spine vertices, one
bidirectional corridor `corr i 0, …, corr i (3m+2)` per variable, and one
vertex `clause j` per clause; corridor `i` may detour `corr i (3j+2) → clause j →
corr i (3j+3)` when `x_i ∈ C_j` and the reverse when `¬x_i ∈ C_j`.

* `cnfToDGraph_complete`: a satisfying assignment yields an explicit
  Hamiltonian cycle `hcCycle`.
* `cnfToDGraph_sound`: from any Hamiltonian cycle, the successor/predecessor API
  (`cycSucc`, `cycPred`, `CycE`), buffer-node forcing (`buffer_pred_succ`), and the
  corridor block argument (`dir_step`, `dir_const`) show each corridor has a single
  direction, and `extractAssign` satisfies every clause (`clause_witness`).
* `cnfToDGraph_sat_iff`: `Φ` is satisfiable iff `cnfToDGraph n Φ` has a directed
  Hamiltonian cycle (for variables `< n`).
* Concrete instances: `cnfToDGraph_sat_example` (explicit cycle for `x₀`) and
  `cnfToDGraph_unsat_example` (no cycle for `x₀ ∧ ¬x₀`).

No complexity bound (polynomial size of the reduction) is formalized here.
-/

namespace VPVNP

def prodList (R : Type) [CRing R] : List R → R
  | [] => 1
  | x :: xs => x * prodList R xs

theorem prodList_one {R : Type} [CRing R] :
    ∀ xs : List R, prodList R (xs.map (fun _ => (1 : R))) = 1 := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      show (1 : R) * prodList R (xs.map (fun _ => (1 : R))) = 1
      rw [ih, CRing.one_mul]

theorem prodList_append {R : Type} [CRing R] (xs ys : List R) :
    prodList R (xs ++ ys) = prodList R xs * prodList R ys := by
  induction xs with
  | nil =>
      rw [List.nil_append]
      exact (CRing.one_mul (prodList R ys)).symm
  | cons x xs ih =>
      rw [List.cons_append]
      show x * prodList R (xs ++ ys) = (x * prodList R xs) * prodList R ys
      rw [ih, CRing.mul_assoc]

theorem prodList_perm {R : Type} [CRing R] {xs ys : List R} (p : xs.Perm ys) :
    prodList R xs = prodList R ys := by
  induction p with
  | nil => rfl
  | cons x _ ih =>
      show x * prodList R _ = x * prodList R _
      rw [ih]
  | swap x y l =>
      show y * (x * prodList R l) = x * (y * prodList R l)
      rw [← CRing.mul_assoc y x, CRing.mul_comm y x, CRing.mul_assoc x y]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

structure DGraph (W : Type) where
  verts : List W
  edge : W → W → Bool

def edgePoly (R : Type) [CRing R] {W : Type} (G : DGraph W)
    (w : W → W → R) (e : W × W) : R :=
  if G.edge e.1 e.2 then w e.1 e.2 else 0

def cycleWeight (R : Type) [CRing R] {W : Type} (G : DGraph W)
    (w : W → W → R) (cyc : List W) : R :=
  prodList R ((cycleEdges cyc).map (edgePoly R G w))

def isHamCycle {W : Type} [DecidableEq W] (G : DGraph W) (cyc : List W) : Bool :=
  decide (2 ≤ cyc.length) &&
  decide (cyc.Nodup) &&
  (cyc.all (fun x => decide (x ∈ G.verts))) &&
  (G.verts.all (fun x => decide (x ∈ cyc))) &&
  ((cycleEdges cyc).all (fun e => G.edge e.1 e.2))

theorem isHamCycle_eq_true_iff {W : Type} [DecidableEq W] (G : DGraph W) (cyc : List W) :
    isHamCycle G cyc = true ↔
      2 ≤ cyc.length ∧ cyc.Nodup ∧
      (∀ x ∈ cyc, x ∈ G.verts) ∧ (∀ x ∈ G.verts, x ∈ cyc) ∧
      (∀ e ∈ cycleEdges cyc, G.edge e.1 e.2 = true) := by
  unfold isHamCycle
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩

theorem isHamCycle_false_of_not {W : Type} [DecidableEq W] (G : DGraph W) (cyc : List W) :
    isHamCycle G cyc = false ↔ ¬ (isHamCycle G cyc = true) := by
  cases h : isHamCycle G cyc <;> simp

def sumRList (R : Type) [CRing R] : List R → R
  | [] => 0
  | x :: xs => x + sumRList R xs

theorem sumRList_append {R : Type} [CRing R] (xs ys : List R) :
    sumRList R (xs ++ ys) = sumRList R xs + sumRList R ys := by
  induction xs with
  | nil => exact (CRing.zero_add (sumRList R ys)).symm
  | cons x xs ih =>
      rw [List.cons_append]
      show x + sumRList R (xs ++ ys) = (x + sumRList R xs) + sumRList R ys
      rw [ih, CRing.add_assoc]

theorem sumRList_congr {R : Type} [CRing R] {l1 l2 : List R} (h : l1 = l2) :
    sumRList R l1 = sumRList R l2 := by
  rw [h]

theorem sumRList_map_filter {R : Type} [CRing R] {W : Type}
    (cycles : List W) (p : W → Bool) (f : W → R) :
    sumRList R (cycles.map (fun x => if p x then f x else 0)) =
      sumRList R ((cycles.filter p).map f) := by
  induction cycles with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : p x = true
      · have hfilt : List.filter p (x :: xs) = x :: List.filter p xs :=
          List.filter_cons_of_pos hx
        have hif : (if p x = true then f x else (0 : R)) = f x := ite_eq_left hx
        rw [hfilt]
        simp only [List.map_cons]
        rw [hif]
        simp only [sumRList]
        rw [ih]
      · have hfilt : List.filter p (x :: xs) = List.filter p xs :=
          List.filter_cons_of_neg hx
        have hif : (if p x = true then f x else (0 : R)) = 0 := ite_eq_right hx
        rw [hfilt]
        simp only [List.map_cons]
        rw [hif]
        simp only [sumRList]
        rw [CRing.zero_add, ih]

theorem sumRList_map_const_zero {R : Type} [CRing R] {W : Type} (cycles : List W) :
    sumRList R (cycles.map (fun _ : W => (0 : R))) = 0 := by
  induction cycles with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, sumRList]
      rw [ih, CRing.add_zero]

def hcPolyOn (R : Type) [CRing R] {W : Type} [DecidableEq W]
    (G : DGraph W) (w : W → W → R) (cycles : List (List W)) : R :=
  sumRList R (cycles.map (fun cyc =>
    if isHamCycle G cyc then cycleWeight R G w cyc else 0))

theorem hcPolyOn_append {R : Type} [CRing R] {W : Type} [DecidableEq W]
    (G : DGraph W) (w : W → W → R) (c1 c2 : List (List W)) :
    hcPolyOn R G w (c1 ++ c2) = hcPolyOn R G w c1 + hcPolyOn R G w c2 := by
  unfold hcPolyOn
  rw [List.map_append, sumRList_append]

def completeGraph (W : Type) (vs : List W) : DGraph W :=
  ⟨vs, fun _ _ => true⟩

theorem isHamCycle_complete {W : Type} [DecidableEq W] {vs cyc : List W}
    (hlen : 2 ≤ cyc.length) (hnod : cyc.Nodup)
    (hsub : ∀ x ∈ cyc, x ∈ vs) (hsup : ∀ x ∈ vs, x ∈ cyc) :
    isHamCycle (completeGraph W vs) cyc = true := by
  rw [isHamCycle_eq_true_iff]
  exact ⟨hlen, hnod, hsub, hsup, fun _ _ => rfl⟩

theorem hcPolyOn_K3 (R : Type) [CRing R] (w : Nat → Nat → R) :
    hcPolyOn R (completeGraph Nat [0, 1, 2]) w [[0, 1, 2], [0, 2, 1]] =
      w 0 1 * (w 1 2 * w 2 0) + w 0 2 * (w 2 1 * w 1 0) := by
  unfold hcPolyOn completeGraph
  have h1 : isHamCycle (⟨[0, 1, 2], fun _ _ => true⟩ : DGraph Nat) [0, 1, 2] = true := by
    decide
  have h2 : isHamCycle (⟨[0, 1, 2], fun _ _ => true⟩ : DGraph Nat) [0, 2, 1] = true := by
    decide
  simp [h1, h2]
  simp [cycleWeight, edgePoly, cycleEdges, cycleTail, prodList, sumRList,
    CRing.mul_one, CRing.add_zero]

theorem hcPolyOn_K4 (R : Type) [CRing R] (w : Nat → Nat → R) :
    hcPolyOn R (completeGraph Nat [0, 1, 2, 3]) w
      [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3],
       [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1]] =
      w 0 1 * (w 1 2 * (w 2 3 * w 3 0)) +
      (w 0 1 * (w 1 3 * (w 3 2 * w 2 0)) +
      (w 0 2 * (w 2 1 * (w 1 3 * w 3 0)) +
      (w 0 2 * (w 2 3 * (w 3 1 * w 1 0)) +
      (w 0 3 * (w 3 1 * (w 1 2 * w 2 0)) +
        w 0 3 * (w 3 2 * (w 2 1 * w 1 0)))))) := by
  unfold hcPolyOn completeGraph
  have h1 : isHamCycle (⟨[0, 1, 2, 3], fun _ _ => true⟩ : DGraph Nat) [0, 1, 2, 3] = true := by
    decide
  have h2 : isHamCycle (⟨[0, 1, 2, 3], fun _ _ => true⟩ : DGraph Nat) [0, 1, 3, 2] = true := by
    decide
  have h3 : isHamCycle (⟨[0, 1, 2, 3], fun _ _ => true⟩ : DGraph Nat) [0, 2, 1, 3] = true := by
    decide
  have h4 : isHamCycle (⟨[0, 1, 2, 3], fun _ _ => true⟩ : DGraph Nat) [0, 2, 3, 1] = true := by
    decide
  have h5 : isHamCycle (⟨[0, 1, 2, 3], fun _ _ => true⟩ : DGraph Nat) [0, 3, 1, 2] = true := by
    decide
  have h6 : isHamCycle (⟨[0, 1, 2, 3], fun _ _ => true⟩ : DGraph Nat) [0, 3, 2, 1] = true := by
    decide
  simp [h1, h2, h3, h4, h5, h6]
  simp [cycleWeight, edgePoly, cycleEdges, cycleTail, prodList, sumRList,
    CRing.mul_one, CRing.add_zero]

theorem hcPolyOn_singleton_cycle {R : Type} [CRing R] {W : Type} [DecidableEq W]
    (G : DGraph W) (w : W → W → R) (cyc : List W) :
    hcPolyOn R G w [cyc] =
      if isHamCycle G cyc then cycleWeight R G w cyc else 0 := by
  unfold hcPolyOn sumRList
  cases hb : isHamCycle G cyc
  · have hnot : ¬ (isHamCycle G cyc = true) := by
      rw [hb]
      intro h
      cases h
    simp only [List.map_cons, List.map_nil]
    rw [ite_eq_right hnot]
    exact CRing.zero_add 0
  · simp only [List.map_cons, List.map_nil]
    rw [ite_eq_left hb]
    exact CRing.add_zero (cycleWeight R G w cyc)

/-! ## CNF → directed Hamiltonian cycle (spine + corridor gadget) -/

/-- Vertices of the reduction graph. -/
inductive HCVert where
  | spine : Nat → HCVert
  | corr : Nat → Nat → HCVert
  | clause : Nat → HCVert
deriving DecidableEq

/-- Clause `j` of `Φ` (empty if out of range). -/
def clauseAt (Φ : CNF Nat) (j : Nat) : Clause Nat := Φ.getD j []

/-- Directed edge relation of the reduction graph; `L = 3 * m + 2`. -/
def hcEdge (n : Nat) (Φ : CNF Nat) : HCVert → HCVert → Bool
  | .spine i, .corr i' k =>
      decide (i' = i ∧ i < n ∧ (k = 0 ∨ k = 3 * Φ.length + 2))
  | .corr i k, .spine i' =>
      decide (i < n ∧ (k = 0 ∨ k = 3 * Φ.length + 2) ∧ i' = (i + 1) % n)
  | .corr i k, .corr i' k' =>
      decide (i' = i ∧ i < n ∧
        ((k' = k + 1 ∧ k < 3 * Φ.length + 2) ∨ (k = k' + 1 ∧ k' < 3 * Φ.length + 2)))
  | .corr i k, .clause j =>
      decide (i < n ∧ j < Φ.length ∧
        ((k = 3 * j + 2 ∧ (∃ l ∈ clauseAt Φ j, l = Lit.pos i)) ∨
         (k = 3 * j + 3 ∧ (∃ l ∈ clauseAt Φ j, l = Lit.neg i))))
  | .clause j, .corr i k =>
      decide (i < n ∧ j < Φ.length ∧
        ((k = 3 * j + 3 ∧ (∃ l ∈ clauseAt Φ j, l = Lit.pos i)) ∨
         (k = 3 * j + 2 ∧ (∃ l ∈ clauseAt Φ j, l = Lit.neg i))))
  | _, _ => false

/-- Explicit vertex list: `n` spine, `n * (3m+3)` corridor, `m` clause vertices. -/
def hcVerts (n m : Nat) : List HCVert :=
  (List.range n).map HCVert.spine ++
  (List.range n).flatMap (fun i => (List.range (3 * m + 3)).map (HCVert.corr i)) ++
  (List.range m).map HCVert.clause

/-- The CNF → directed Hamiltonian cycle reduction graph. -/
def cnfToDGraph (n : Nat) (Φ : CNF Nat) : DGraph HCVert :=
  ⟨hcVerts n Φ.length, hcEdge n Φ⟩

theorem mem_hcVerts {n m : Nat} {v : HCVert} :
    v ∈ hcVerts n m ↔ match v with
      | .spine i => i < n
      | .corr i k => i < n ∧ k ≤ 3 * m + 2
      | .clause j => j < m := by
  cases v <;> simp [hcVerts, List.mem_flatMap] <;> omega

/-! ### Walks along lists -/

/-- Consecutive elements of the list are `R`-related. -/
def Walk {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: r => R x y ∧ Walk R (y :: r)

theorem walk_append {α : Type} {R : α → α → Prop} :
    ∀ (A : List α) (x : α) (B : List α),
      Walk R (A ++ x :: B) ↔ Walk R (A ++ [x]) ∧ Walk R (x :: B)
  | [], x, B => by
      show Walk R (x :: B) ↔ True ∧ Walk R (x :: B)
      simp
  | [a], x, B => by
      show (R a x ∧ Walk R (x :: B)) ↔ (R a x ∧ True) ∧ Walk R (x :: B)
      simp
  | a :: b :: A, x, B => by
      have ih := walk_append (R := R) (b :: A) x B
      show (R a b ∧ Walk R (b :: A ++ x :: B)) ↔
        (R a b ∧ Walk R (b :: A ++ [x])) ∧ Walk R (x :: B)
      rw [ih, and_assoc]

theorem walk_reverse {α : Type} {R : α → α → Prop} :
    ∀ l : List α, Walk R l → Walk (fun a b => R b a) l.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: r, h => by
      have ih := walk_reverse (y :: r) h.2
      rw [List.reverse_cons] at ih
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        walk_append]
      exact ⟨ih, h.1, trivial⟩

theorem walk_pairwise {α : Type} {R : α → α → Prop}
    (htr : ∀ a b c, R a b → R b c → R a c) :
    ∀ l : List α, Walk R l → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | [x], _ => List.pairwise_singleton R x
  | x :: y :: r, h => by
      have ih := walk_pairwise htr (y :: r) h.2
      refine List.Pairwise.cons ?_ ih
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h.1
      · exact htr _ _ _ h.1 (List.rel_of_pairwise_cons ih hz)

theorem walk_join {α : Type} {R : α → α → Prop} {s h l y : α} {S X : List α}
    (hS1 : ∃ t, S = h :: t) (hS2 : ∃ t, S = t ++ [l])
    (h1 : R s h) (h2 : Walk R S) (h3 : R l y) (h4 : Walk R (y :: X)) :
    Walk R (s :: (S ++ y :: X)) := by
  have hsS : Walk R (s :: S) := by
    obtain ⟨t, rfl⟩ := hS1
    exact ⟨h1, h2⟩
  obtain ⟨t, rfl⟩ := hS2
  have e1 : s :: (t ++ [l] ++ y :: X) = (s :: t) ++ l :: (y :: X) := by simp
  rw [e1, walk_append]
  exact ⟨hsS, h3, h4⟩

theorem walk_cycleTail {α : Type} {R : α → α → Prop} (first : α) :
    ∀ (prev : α) (zs : List α), Walk R (prev :: (zs ++ [first])) →
      ∀ e ∈ cycleTail first prev zs, R e.1 e.2
  | prev, [], h, e, he => by
      simp only [cycleTail, List.mem_singleton] at he
      subst he
      exact h.1
  | prev, z :: zs, h, e, he => by
      simp only [cycleTail, List.mem_cons] at he
      rcases he with rfl | he
      · exact h.1
      · exact walk_cycleTail first z zs h.2 e he

theorem walk_cycleEdges {α : Type} {R : α → α → Prop} (x y : α) (r : List α)
    (h : Walk R (x :: y :: (r ++ [x]))) : ∀ e ∈ cycleEdges (x :: y :: r), R e.1 e.2 := by
  intro e he
  simp only [cycleEdges, List.mem_cons] at he
  rcases he with rfl | he
  · exact h.1
  · exact walk_cycleTail x y r h.2 e he

/-! ### The Hamiltonian cycle built from a satisfying assignment -/

/-- Variable of the first literal of clause `j` that is true under `a` (0 if none). -/
def chosenVar (Φ : CNF Nat) (a : Nat → Bool) (j : Nat) : Nat :=
  match (clauseAt Φ j).find? (fun l => l.eval a) with
  | some l => l.var
  | none => 0

/-- Corridor `i` from node `3j+2` to node `3(j+f)+2`, detouring through clause `j'`
whenever `sel j'`. -/
def tailSeg (i : Nat) (sel : Nat → Bool) : Nat → Nat → List HCVert
  | j, 0 => [.corr i (3 * j + 2)]
  | j, f + 1 => .corr i (3 * j + 2) ::
      ((if sel j = true then [HCVert.clause j] else []) ++
        (.corr i (3 * j + 3) :: .corr i (3 * j + 4) :: tailSeg i sel (j + 1) f))

/-- Left-to-right traversal of corridor `i`. -/
def fwdSeg (m : Nat) (sel : Nat → Bool) (i : Nat) : List HCVert :=
  .corr i 0 :: .corr i 1 :: tailSeg i sel 0 m

/-- Corridor `i` traversed according to `a i`, with the clauses assigned by `ch`. -/
def corrSeg (m : Nat) (a : Nat → Bool) (ch : Nat → Nat) (i : Nat) : List HCVert :=
  if a i = true then fwdSeg m (fun j => decide (ch j = i)) i
  else (fwdSeg m (fun j => decide (ch j = i)) i).reverse

def blocksFrom (m : Nat) (a : Nat → Bool) (ch : Nat → Nat) : Nat → Nat → List HCVert
  | _, 0 => []
  | i, k + 1 => .spine i :: (corrSeg m a ch i ++ blocksFrom m a ch (i + 1) k)

/-- The Hamiltonian cycle associated with an assignment. -/
def hcCycle (n : Nat) (Φ : CNF Nat) (a : Nat → Bool) : List HCVert :=
  blocksFrom Φ.length a (chosenVar Φ a) 0 n

theorem tailSeg_head (i : Nat) (sel : Nat → Bool) (j f : Nat) :
    ∃ t, tailSeg i sel j f = .corr i (3 * j + 2) :: t := by
  cases f <;> exact ⟨_, rfl⟩

theorem tailSeg_last (i : Nat) (sel : Nat → Bool) :
    ∀ f j, ∃ t, tailSeg i sel j f = t ++ [.corr i (3 * (j + f) + 2)]
  | 0, j => ⟨[], rfl⟩
  | f + 1, j => by
      obtain ⟨t, ht⟩ := tailSeg_last i sel f (j + 1)
      refine ⟨.corr i (3 * j + 2) :: ((if sel j = true then [HCVert.clause j] else []) ++
        (.corr i (3 * j + 3) :: .corr i (3 * j + 4) :: t)), ?_⟩
      rw [tailSeg, ht, show j + 1 + f = j + (f + 1) by omega]
      simp

theorem walk_tailSeg {R : HCVert → HCVert → Prop} (i : Nat) (sel : Nat → Bool) :
    ∀ (f j : Nat),
    (∀ k, 3 * j + 2 ≤ k → k < 3 * (j + f) + 2 → R (.corr i k) (.corr i (k + 1))) →
    (∀ j', j ≤ j' → j' < j + f → sel j' = true →
      R (.corr i (3 * j' + 2)) (.clause j') ∧ R (.clause j') (.corr i (3 * j' + 3))) →
    Walk R (tailSeg i sel j f)
  | 0, _, _, _ => trivial
  | f + 1, j, hr, hd => by
      obtain ⟨t, ht⟩ := tailSeg_head i sel (j + 1) f
      have ih := walk_tailSeg i sel f (j + 1) (fun k h1 h2 => hr k (by omega) (by omega))
        (fun j' h1 h2 hs => hd j' (by omega) (by omega) hs)
      rw [ht] at ih
      have h2 : R (.corr i (3 * j + 2)) (.corr i (3 * j + 3)) := hr (3 * j + 2) (by omega) (by omega)
      have h3 : R (.corr i (3 * j + 3)) (.corr i (3 * j + 4)) := hr (3 * j + 3) (by omega) (by omega)
      have h4 : R (.corr i (3 * j + 4)) (.corr i (3 * (j + 1) + 2)) := by
        have h := hr (3 * j + 4) (by omega) (by omega)
        rwa [show 3 * (j + 1) + 2 = 3 * j + 4 + 1 by omega]
      rw [tailSeg, ht]
      cases hs : sel j
      · simp only [Bool.false_eq_true, ite_false, List.nil_append]
        exact ⟨h2, h3, h4, ih⟩
      · have hd' := hd j (by omega) (by omega) hs
        simp only [ite_true, List.cons_append, List.nil_append]
        exact ⟨hd'.1, hd'.2, h3, h4, ih⟩

theorem walk_fwdSeg {R : HCVert → HCVert → Prop} (m : Nat) (sel : Nat → Bool) (i : Nat)
    (hr : ∀ k, k < 3 * m + 2 → R (.corr i k) (.corr i (k + 1)))
    (hd : ∀ j, j < m → sel j = true →
      R (.corr i (3 * j + 2)) (.clause j) ∧ R (.clause j) (.corr i (3 * j + 3))) :
    Walk R (fwdSeg m sel i) := by
  obtain ⟨t, ht⟩ := tailSeg_head i sel 0 m
  have hw := walk_tailSeg i sel m 0 (fun k _ h2 => hr k (by omega))
    (fun j' _ h2 hs => hd j' (by omega) hs)
  rw [ht] at hw
  unfold fwdSeg
  rw [ht]
  exact ⟨hr 0 (by omega), hr 1 (by omega), hw⟩

theorem corrSeg_head (m : Nat) (a : Nat → Bool) (ch : Nat → Nat) (i : Nat) :
    ∃ t, corrSeg m a ch i = (if a i = true then .corr i 0 else .corr i (3 * m + 2)) :: t := by
  unfold corrSeg
  cases a i
  · obtain ⟨t, ht⟩ := tailSeg_last i (fun j => decide (ch j = i)) m 0
    refine ⟨(HCVert.corr i 0 :: HCVert.corr i 1 :: t).reverse, ?_⟩
    simp [fwdSeg, ht]
  · exact ⟨_, rfl⟩

theorem corrSeg_last (m : Nat) (a : Nat → Bool) (ch : Nat → Nat) (i : Nat) :
    ∃ t, corrSeg m a ch i = t ++ [if a i = true then .corr i (3 * m + 2) else .corr i 0] := by
  unfold corrSeg
  obtain ⟨t, ht⟩ := tailSeg_last i (fun j => decide (ch j = i)) m 0
  cases a i
  · refine ⟨(HCVert.corr i 1 :: tailSeg i (fun j => decide (ch j = i)) 0 m).reverse, ?_⟩
    simp [fwdSeg]
  · refine ⟨HCVert.corr i 0 :: HCVert.corr i 1 :: t, ?_⟩
    simp [fwdSeg, ht]

theorem walk_corrSeg {R : HCVert → HCVert → Prop} (m : Nat) (a : Nat → Bool)
    (ch : Nat → Nat) (i : Nat)
    (hrf : a i = true → ∀ k, k < 3 * m + 2 → R (.corr i k) (.corr i (k + 1)))
    (hrb : a i = false → ∀ k, k < 3 * m + 2 → R (.corr i (k + 1)) (.corr i k))
    (hdf : a i = true → ∀ j, j < m → ch j = i →
      R (.corr i (3 * j + 2)) (.clause j) ∧ R (.clause j) (.corr i (3 * j + 3)))
    (hdb : a i = false → ∀ j, j < m → ch j = i →
      R (.clause j) (.corr i (3 * j + 2)) ∧ R (.corr i (3 * j + 3)) (.clause j)) :
    Walk R (corrSeg m a ch i) := by
  unfold corrSeg
  cases ha : a i
  · simp only [Bool.false_eq_true, ite_false]
    have hw := walk_fwdSeg (R := fun u v => R v u) m (fun j => decide (ch j = i)) i
      (hrb ha) (fun j hj hs => by
        have h := hdb ha j hj (of_decide_eq_true hs)
        exact ⟨h.1, h.2⟩)
    exact walk_reverse _ hw
  · simp only [ite_true]
    exact walk_fwdSeg m _ i (hrf ha) (fun j hj hs => hdf ha j hj (of_decide_eq_true hs))

theorem walk_blocksFrom {R : HCVert → HCVert → Prop} (m : Nat) (a : Nat → Bool)
    (ch : Nat → Nat) (n : Nat) (e : HCVert)
    (hseg : ∀ i, i < n → Walk R (corrSeg m a ch i))
    (hhead : ∀ i, i < n → R (.spine i) (if a i = true then .corr i 0 else .corr i (3 * m + 2)))
    (hlink : ∀ i, i < n →
      R (if a i = true then .corr i (3 * m + 2) else .corr i 0)
        (if i + 1 < n then .spine (i + 1) else e)) :
    ∀ k i, i + k = n → Walk R (blocksFrom m a ch i k ++ [e])
  | 0, _, _ => trivial
  | k + 1, i, hik => by
      have ih := walk_blocksFrom m a ch n e hseg hhead hlink k (i + 1) (by omega)
      have hX : ∃ X, blocksFrom m a ch (i + 1) k ++ [e] =
          (if i + 1 < n then .spine (i + 1) else e) :: X := by
        cases k with
        | zero =>
            have hc : ¬ (i + 1 < n) := by omega
            refine ⟨[], ?_⟩
            simp [hc, blocksFrom]
        | succ k =>
            have hc : i + 1 < n := by omega
            refine ⟨corrSeg m a ch (i + 1) ++ blocksFrom m a ch (i + 1 + 1) k ++ [e], ?_⟩
            simp only [hc, ite_true]
            rfl
      obtain ⟨X, hX⟩ := hX
      rw [blocksFrom, List.cons_append, List.append_assoc]
      rw [hX] at ih ⊢
      exact walk_join (corrSeg_head m a ch i) (corrSeg_last m a ch i) (hhead i (by omega))
        (hseg i (by omega)) (hlink i (by omega)) ih

/-! ### Membership in the constructed cycle -/

theorem mem_tailSeg_corr (i : Nat) (sel : Nat → Bool) :
    ∀ f j k, 3 * j + 2 ≤ k → k ≤ 3 * (j + f) + 2 → HCVert.corr i k ∈ tailSeg i sel j f
  | 0, j, k, h1, h2 => by
      rw [show k = 3 * j + 2 by omega]
      simp [tailSeg]
  | f + 1, j, k, h1, h2 => by
      have ih := mem_tailSeg_corr i sel f (j + 1) k
      simp only [tailSeg, List.mem_cons, List.mem_append, HCVert.corr.injEq, true_and]
      by_cases hk : k ≤ 3 * j + 4
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (ih (by omega) (by omega)))))

theorem mem_tailSeg_clause (i : Nat) (sel : Nat → Bool) :
    ∀ f j j', j ≤ j' → j' < j + f → sel j' = true → HCVert.clause j' ∈ tailSeg i sel j f
  | 0, j, j', h1, h2, _ => by omega
  | f + 1, j, j', h1, h2, hs => by
      simp only [tailSeg, List.mem_cons, List.mem_append]
      by_cases hj : j' = j
      · subst hj
        simp [hs]
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (mem_tailSeg_clause i sel f (j + 1) j' (by omega) (by omega) hs))))

theorem mem_tailSeg_inv (i : Nat) (sel : Nat → Bool) :
    ∀ f j v, v ∈ tailSeg i sel j f →
      (∃ k, 3 * j + 2 ≤ k ∧ k ≤ 3 * (j + f) + 2 ∧ v = .corr i k) ∨
      (∃ j', j ≤ j' ∧ j' < j + f ∧ v = .clause j')
  | 0, j, v, h => by
      simp only [tailSeg, List.mem_singleton] at h
      exact Or.inl ⟨_, by omega, by omega, h⟩
  | f + 1, j, v, h => by
      simp only [tailSeg, List.mem_cons, List.mem_append] at h
      rcases h with h | h | h | h | h
      · exact Or.inl ⟨_, by omega, by omega, h⟩
      · split at h
        · simp only [List.mem_singleton] at h
          exact Or.inr ⟨j, by omega, by omega, h⟩
        · simp at h
      · exact Or.inl ⟨_, by omega, by omega, h⟩
      · exact Or.inl ⟨_, by omega, by omega, h⟩
      · rcases mem_tailSeg_inv i sel f (j + 1) v h with ⟨k, h1, h2, h3⟩ | ⟨j', h1, h2, h3⟩
        · exact Or.inl ⟨k, by omega, by omega, h3⟩
        · exact Or.inr ⟨j', by omega, by omega, h3⟩

theorem mem_corrSeg {m : Nat} {a : Nat → Bool} {ch : Nat → Nat} {i : Nat} {v : HCVert} :
    v ∈ corrSeg m a ch i ↔ v ∈ fwdSeg m (fun j => decide (ch j = i)) i := by
  unfold corrSeg
  split <;> simp

theorem mem_blocksFrom {m : Nat} {a : Nat → Bool} {ch : Nat → Nat} {v : HCVert} :
    ∀ k i, v ∈ blocksFrom m a ch i k ↔
      ∃ i', i ≤ i' ∧ i' < i + k ∧ (v = .spine i' ∨ v ∈ corrSeg m a ch i')
  | 0, i => by simp [blocksFrom]; omega
  | k + 1, i => by
      rw [blocksFrom, List.mem_cons, List.mem_append, mem_blocksFrom k (i + 1)]
      constructor
      · rintro (h | h | ⟨i', h1, h2, h3⟩)
        · exact ⟨i, by omega, by omega, Or.inl h⟩
        · exact ⟨i, by omega, by omega, Or.inr h⟩
        · exact ⟨i', by omega, by omega, h3⟩
      · rintro ⟨i', h1, h2, h3⟩
        by_cases hi : i' = i
        · subst hi
          rcases h3 with h3 | h3
          · exact Or.inl h3
          · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr ⟨i', by omega, by omega, h3⟩)

/-! ### Completeness -/

theorem clauseAt_eq {Φ : CNF Nat} {j : Nat} (hj : j < Φ.length) : clauseAt Φ j = Φ[j] := by
  simp [clauseAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem chosenVar_spec {Φ : CNF Nat} {a : Nat → Bool} (hsat : cnfEval a Φ = true)
    {j : Nat} (hj : j < Φ.length) :
    ∃ l ∈ clauseAt Φ j, l.eval a = true ∧ l.var = chosenVar Φ a j := by
  have hC : clauseAt Φ j ∈ Φ := by rw [clauseAt_eq hj]; exact List.getElem_mem hj
  have hev : clauseEval a (clauseAt Φ j) = true := by
    unfold cnfEval at hsat
    exact List.all_eq_true.1 hsat _ hC
  unfold chosenVar
  cases hf : (clauseAt Φ j).find? (fun l => l.eval a) with
  | some l => exact ⟨l, List.mem_of_find?_eq_some hf, List.find?_some hf, rfl⟩
  | none =>
      exfalso
      unfold clauseEval at hev
      obtain ⟨l, hl, hle⟩ := List.any_eq_true.1 hev
      have := List.find?_eq_none.1 hf l hl
      exact this hle

theorem chosenVar_pos {Φ : CNF Nat} {a : Nat → Bool} (hsat : cnfEval a Φ = true)
    {j : Nat} (hj : j < Φ.length) (ha : a (chosenVar Φ a j) = true) :
    ∃ l ∈ clauseAt Φ j, l = Lit.pos (chosenVar Φ a j) := by
  obtain ⟨l, hl, he, hv⟩ := chosenVar_spec hsat hj
  refine ⟨l, hl, ?_⟩
  cases l with
  | pos v => simp only [Lit.var] at hv; rw [hv]
  | neg v =>
      simp only [Lit.var] at hv
      simp only [Lit.eval, hv, ha] at he
      cases he

theorem chosenVar_neg {Φ : CNF Nat} {a : Nat → Bool} (hsat : cnfEval a Φ = true)
    {j : Nat} (hj : j < Φ.length) (ha : a (chosenVar Φ a j) = false) :
    ∃ l ∈ clauseAt Φ j, l = Lit.neg (chosenVar Φ a j) := by
  obtain ⟨l, hl, he, hv⟩ := chosenVar_spec hsat hj
  refine ⟨l, hl, ?_⟩
  cases l with
  | pos v =>
      simp only [Lit.var] at hv
      simp only [Lit.eval, hv, ha] at he
      cases he
  | neg v => simp only [Lit.var] at hv; rw [hv]

theorem chosenVar_lt {n : Nat} {Φ : CNF Nat} {a : Nat → Bool} (hsat : cnfEval a Φ = true)
    (hvars : ∀ C ∈ Φ, ∀ l ∈ C, Lit.var l < n) {j : Nat} (hj : j < Φ.length) :
    chosenVar Φ a j < n := by
  obtain ⟨l, hl, _, hv⟩ := chosenVar_spec hsat hj
  rw [← hv]
  rw [clauseAt_eq hj] at hl
  exact hvars _ (List.getElem_mem hj) l hl

/-- Position key used to show the constructed cycle has no repeated vertex. -/
def hcKey (m : Nat) (a : Nat → Bool) (ch : Nat → Nat) : HCVert → Nat
  | .spine i => (6 * m + 8) * i
  | .corr i k => (6 * m + 8) * i + 1 + 2 * (if a i = true then k else 3 * m + 2 - k)
  | .clause j => (6 * m + 8) * ch j + 2 +
      2 * (if a (ch j) = true then 3 * j + 2 else 3 * m + 2 - (3 * j + 3))

theorem cnfToDGraph_complete {n : Nat} {Φ : CNF Nat} (hn : 1 ≤ n)
    (hvars : ∀ C ∈ Φ, ∀ l ∈ C, Lit.var l < n) :
    (∃ a, cnfEval a Φ = true) → ∃ γ, isHamCycle (cnfToDGraph n Φ) γ = true := by
  rintro ⟨a, hsat⟩
  refine ⟨hcCycle n Φ a, ?_⟩
  -- abbreviations
  have hm : ∀ j, j < Φ.length → chosenVar Φ a j < n := fun j hj => chosenVar_lt hsat hvars hj
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t0, ht0⟩ := corrSeg_head Φ.length a (chosenVar Φ a) 0
  have hcyc : hcCycle (n' + 1) Φ a = .spine 0 ::
      ((if a 0 = true then .corr 0 0 else .corr 0 (3 * Φ.length + 2)) ::
        (t0 ++ blocksFrom Φ.length a (chosenVar Φ a) 1 n')) := by
    show HCVert.spine 0 :: (corrSeg Φ.length a (chosenVar Φ a) 0 ++ _) = _
    rw [ht0]
    rfl
  rw [isHamCycle_eq_true_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcyc]; simp
  · -- no repeated vertex
    have hw := walk_blocksFrom (R := fun u v =>
        hcKey Φ.length a (chosenVar Φ a) u < hcKey Φ.length a (chosenVar Φ a) v)
      Φ.length a (chosenVar Φ a) (n' + 1) (.spine (n' + 1))
      (fun i _ => walk_corrSeg _ a _ i
        (fun ha k _ => by simp [hcKey, ha])
        (fun ha k hk => by simp [hcKey, ha]; omega)
        (fun ha j hj hc => by subst hc; simp [hcKey, ha]; omega)
        (fun ha j hj hc => by subst hc; simp [hcKey, ha]; omega))
      (fun i _ => by cases ha : a i <;> simp [hcKey, ha])
      (fun i hi => by
        have hB : (6 * Φ.length + 8) * (i + 1) = (6 * Φ.length + 8) * i + (6 * Φ.length + 8) :=
          Nat.mul_succ _ _
        by_cases hlt : i + 1 < n' + 1
        · simp only [hlt, ite_true]
          cases ha : a i <;> simp [hcKey, ha, hB] <;> omega
        · have hi' : i = n' := by omega
          subst hi'
          simp only [hlt, ite_false]
          cases ha : a i <;> simp [hcKey, ha, hB] <;> omega)
      (n' + 1) 0 (by omega)
    have hp := walk_pairwise (R := fun u v =>
        hcKey Φ.length a (chosenVar Φ a) u < hcKey Φ.length a (chosenVar Φ a) v) (fun _ _ _ h1 h2 => Nat.lt_trans h1 h2) _ hw
    have hnd : (blocksFrom Φ.length a (chosenVar Φ a) 0 (n' + 1) ++
        [HCVert.spine (n' + 1)]).Nodup :=
      hp.imp (fun {u v} (h : hcKey _ a _ u < hcKey _ a _ v) (heq : u = v) => by
        subst heq; exact Nat.lt_irrefl _ h)
    exact hnd.sublist (List.sublist_append_left _ _)
  · -- every cycle vertex is a graph vertex
    intro v hv
    show v ∈ hcVerts (n' + 1) Φ.length
    rw [mem_hcVerts]
    obtain ⟨i, _, hi, hv⟩ := (mem_blocksFrom (n' + 1) 0).1 hv
    rcases hv with rfl | hv
    · simpa using hi
    · rw [mem_corrSeg] at hv
      unfold fwdSeg at hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · simp; omega
      · simp; omega
      · rcases mem_tailSeg_inv i _ Φ.length 0 v hv with ⟨k, _, h2, rfl⟩ | ⟨j, _, h2, rfl⟩
        · simp; omega
        · simpa using h2
  · -- every graph vertex is on the cycle
    intro v hv
    have hv' := mem_hcVerts.1 hv
    show v ∈ blocksFrom Φ.length a (chosenVar Φ a) 0 (n' + 1)
    rw [mem_blocksFrom]
    cases v with
    | spine i => exact ⟨i, by omega, by simpa using hv', Or.inl rfl⟩
    | corr i k =>
        refine ⟨i, by omega, by omega, Or.inr ?_⟩
        rw [mem_corrSeg]
        unfold fwdSeg
        simp only [List.mem_cons, HCVert.corr.injEq, true_and]
        by_cases hk : k ≤ 1
        · omega
        · exact Or.inr (Or.inr (mem_tailSeg_corr i _ Φ.length 0 k (by omega) (by omega)))
    | clause j =>
        refine ⟨chosenVar Φ a j, by omega, by have := hm j hv'; omega, Or.inr ?_⟩
        rw [mem_corrSeg]
        unfold fwdSeg
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (mem_tailSeg_clause _ _ Φ.length 0 j (by omega) (by simpa using hv')
            (by simp)))
  · -- every cycle edge is a graph edge
    have hw := walk_blocksFrom (R := fun u v => hcEdge (n' + 1) Φ u v = true)
      Φ.length a (chosenVar Φ a) (n' + 1) (.spine 0)
      (fun i hi => walk_corrSeg _ a _ i
        (fun _ k hk => by simp [hcEdge]; omega)
        (fun _ k hk => by simp [hcEdge]; omega)
        (fun ha j hj hc => by
          have hl := chosenVar_pos hsat hj (hc ▸ ha)
          rw [hc] at hl
          simp [hcEdge, hj, hl, hi])
        (fun ha j hj hc => by
          have hl := chosenVar_neg hsat hj (hc ▸ ha)
          rw [hc] at hl
          simp [hcEdge, hj, hl, hi]))
      (fun i hi => by cases ha : a i <;> simp [hcEdge, hi])
      (fun i hi => by
        by_cases hlt : i + 1 < n' + 1
        · simp only [hlt, ite_true]
          cases ha : a i <;> simp [hcEdge, hi, Nat.mod_eq_of_lt hlt]
        · have hi' : i = n' := by omega
          subst hi'
          simp only [hlt, ite_false]
          cases ha : a i <;> simp [hcEdge])
      (n' + 1) 0 (by omega)
    have hw' : Walk (fun u v => hcEdge (n' + 1) Φ u v = true) (hcCycle (n' + 1) Φ a ++ [.spine 0]) := hw
    rw [hcyc] at hw' ⊢
    exact walk_cycleEdges _ _ _ hw'

/-! ## Soundness: Hamiltonian cycles yield satisfying assignments -/

/-! ### Successor/predecessor structure of a cyclic list -/

/-- `v` follows `u` in the cyclic list `c` (including the wrap-around edge). -/
def CycE {α : Type} (c : List α) (u v : α) : Prop := (u, v) ∈ cycleEdges c

/-- Next index modulo `n`. -/
def nxtIdx (n i : Nat) : Nat := if i + 1 < n then i + 1 else 0

theorem nxtIdx_lt {n i : Nat} (h : i < n) : nxtIdx n i < n := by
  unfold nxtIdx; split <;> omega

theorem cycleTail_eq_zip {α : Type} (first : α) :
    ∀ (prev : α) (zs : List α), cycleTail first prev zs = (prev :: zs).zip (zs ++ [first])
  | _, [] => rfl
  | prev, z :: zs => by
      rw [cycleTail, cycleTail_eq_zip first z zs]; rfl

theorem getElem_rot {α : Type} (x : α) (t : List α) (i : Nat) (hi : i < (x :: t).length) :
    (t ++ [x])[i]'(by simp at hi ⊢; omega) =
      (x :: t)[nxtIdx (x :: t).length i]'(nxtIdx_lt hi) := by
  simp only [List.length_cons] at hi
  by_cases h : i + 1 < t.length + 1
  · have e : nxtIdx (x :: t).length i = i + 1 := by simp [nxtIdx, h]
    simp only [e, List.getElem_cons_succ]
    rw [List.getElem_append_left (by omega)]
  · have e : nxtIdx (x :: t).length i = 0 := by simp [nxtIdx, h]
    simp only [e, List.getElem_cons_zero]
    rw [List.getElem_append_right (by omega)]
    simp

theorem cycE_iff {α : Type} {c : List α} (h : 2 ≤ c.length) {u v : α} :
    CycE c u v ↔
      ∃ i, ∃ hi : i < c.length, c[i] = u ∧ c[nxtIdx c.length i]'(nxtIdx_lt hi) = v := by
  match c, h with
  | x :: y :: r, _ =>
    unfold CycE
    rw [cycleEdges, cycleTail_eq_zip, ← List.zip_cons_cons, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, he⟩
      have hi' : i < (x :: y :: r).length := by simp at hi ⊢; omega
      rw [List.getElem_zip] at he
      refine ⟨i, hi', (Prod.mk.inj he).1, ?_⟩
      rw [← getElem_rot x (y :: r) i hi']
      exact (Prod.mk.inj he).2
    · rintro ⟨i, hi, hu, hv⟩
      refine ⟨i, by simp at hi ⊢; omega, ?_⟩
      rw [List.getElem_zip, ← hu, ← hv, ← getElem_rot x (y :: r) i hi]
      rfl

theorem nxtIdx_inj {n i j : Nat} (hi : i < n) (hj : j < n) (h : nxtIdx n i = nxtIdx n j) :
    i = j := by
  unfold nxtIdx at h; split at h <;> split at h <;> omega

theorem getElem_idx_congr {α : Type} (c : List α) {i j : Nat} (hi : i < c.length)
    (hj : j < c.length) (h : i = j) : c[i] = c[j] := by
  subst h; rfl

section CycleAPI

variable {α : Type} {c : List α}

theorem cycE_out_unique (h2 : 2 ≤ c.length) (hnd : c.Nodup) {u v v' : α}
    (h : CycE c u v) (h' : CycE c u v') : v = v' := by
  obtain ⟨i, hi, hu, hv⟩ := (cycE_iff h2).1 h
  obtain ⟨j, hj, hu', hv'⟩ := (cycE_iff h2).1 h'
  have e : i = j := (hnd.getElem_inj (hi := hi) (hj := hj)).1 (hu.trans hu'.symm)
  subst e
  exact hv.symm.trans hv'

theorem cycE_in_unique (h2 : 2 ≤ c.length) (hnd : c.Nodup) {u u' v : α}
    (h : CycE c u v) (h' : CycE c u' v) : u = u' := by
  obtain ⟨i, hi, hu, hv⟩ := (cycE_iff h2).1 h
  obtain ⟨j, hj, hu', hv'⟩ := (cycE_iff h2).1 h'
  have e := (hnd.getElem_inj (hi := nxtIdx_lt hi) (hj := nxtIdx_lt hj)).1 (hv.trans hv'.symm)
  have e' : i = j := nxtIdx_inj hi hj e
  subst e'
  exact hu.symm.trans hu'

theorem cycE_out_exists (h2 : 2 ≤ c.length) {v : α} (hv : v ∈ c) : ∃ w, CycE c v w := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  exact ⟨_, (cycE_iff h2).2 ⟨i, hi, rfl, rfl⟩⟩

theorem cycE_in_exists (h2 : 2 ≤ c.length) {v : α} (hv : v ∈ c) : ∃ u, CycE c u v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  have hp : (if i = 0 then c.length - 1 else i - 1) < c.length := by split <;> omega
  refine ⟨_, (cycE_iff h2).2 ⟨_, hp, rfl, getElem_idx_congr c _ hi ?_⟩⟩
  unfold nxtIdx; split <;> split <;> omega

theorem cycE_irrefl (h2 : 2 ≤ c.length) (hnd : c.Nodup) {v : α} (h : CycE c v v) : False := by
  obtain ⟨i, hi, hu, hv⟩ := (cycE_iff h2).1 h
  have e := (hnd.getElem_inj (hi := nxtIdx_lt hi) (hj := hi)).1 (hv.trans hu.symm)
  unfold nxtIdx at e; split at e <;> omega

theorem cycE_no_two_cycle (h3 : 3 ≤ c.length) (hnd : c.Nodup) {u v : α}
    (h : CycE c u v) (h' : CycE c v u) : False := by
  obtain ⟨i, hi, hu, hv⟩ := (cycE_iff (by omega)).1 h
  obtain ⟨j, hj, hu', hv'⟩ := (cycE_iff (by omega)).1 h'
  have e1 := (hnd.getElem_inj (hi := nxtIdx_lt hi) (hj := hj)).1 (hv.trans hu'.symm)
  have e2 := (hnd.getElem_inj (hi := nxtIdx_lt hj) (hj := hi)).1 (hv'.trans hu.symm)
  unfold nxtIdx at e1 e2; split at e1 <;> split at e2 <;> omega

theorem cycE_mem {u v : α} (h : CycE c u v) : u ∈ c ∧ v ∈ c := mem_cycleEdges c h

/-- Cyclic successor of `v` in `c` (`v` itself if `v ∉ c`). -/
def cycSucc [DecidableEq α] (c : List α) (v : α) : α := c.getD (nxtIdx c.length (c.idxOf v)) v

/-- Cyclic predecessor of `v` in `c` (`v` itself if `v ∉ c`). -/
def cycPred [DecidableEq α] (c : List α) (v : α) : α :=
  c.getD (if c.idxOf v = 0 then c.length - 1 else c.idxOf v - 1) v

variable [DecidableEq α]

theorem cycE_succ (h2 : 2 ≤ c.length) {v : α} (hv : v ∈ c) : CycE c v (cycSucc c v) := by
  have hi := List.idxOf_lt_length_of_mem hv
  refine (cycE_iff h2).2 ⟨_, hi, List.getElem_idxOf hi, ?_⟩
  simp [cycSucc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (nxtIdx_lt hi)]

theorem cycE_pred (h2 : 2 ≤ c.length) {v : α} (hv : v ∈ c) : CycE c (cycPred c v) v := by
  have hi := List.idxOf_lt_length_of_mem hv
  have hp : (if c.idxOf v = 0 then c.length - 1 else c.idxOf v - 1) < c.length := by
    split <;> omega
  refine (cycE_iff h2).2 ⟨_, hp, ?_, ?_⟩
  · simp [cycPred, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  · rw [getElem_idx_congr c _ hi (by unfold nxtIdx; split <;> split <;> omega)]
    exact List.getElem_idxOf hi

theorem cycSucc_eq_iff (h2 : 2 ≤ c.length) (hnd : c.Nodup) {v w : α} (hv : v ∈ c) :
    cycSucc c v = w ↔ CycE c v w :=
  ⟨fun h => h ▸ cycE_succ h2 hv, fun h => cycE_out_unique h2 hnd (cycE_succ h2 hv) h⟩

theorem cycPred_eq_iff (h2 : 2 ≤ c.length) (hnd : c.Nodup) {u v : α} (hv : v ∈ c) :
    cycPred c v = u ↔ CycE c u v :=
  ⟨fun h => h ▸ cycE_pred h2 hv, fun h => cycE_in_unique h2 hnd (cycE_pred h2 hv) h⟩

theorem cycSucc_mem (h2 : 2 ≤ c.length) {v : α} (hv : v ∈ c) : cycSucc c v ∈ c :=
  (cycE_mem (cycE_succ h2 hv)).2

theorem cycPred_mem (h2 : 2 ≤ c.length) {v : α} (hv : v ∈ c) : cycPred c v ∈ c :=
  (cycE_mem (cycE_pred h2 hv)).1

theorem cycPred_cycSucc (h2 : 2 ≤ c.length) (hnd : c.Nodup) {v : α} (hv : v ∈ c) :
    cycPred c (cycSucc c v) = v :=
  (cycPred_eq_iff h2 hnd (cycSucc_mem h2 hv)).2 (cycE_succ h2 hv)

theorem cycSucc_cycPred (h2 : 2 ≤ c.length) (hnd : c.Nodup) {v : α} (hv : v ∈ c) :
    cycSucc c (cycPred c v) = v :=
  (cycSucc_eq_iff h2 hnd (cycPred_mem h2 hv)).2 (cycE_pred h2 hv)

theorem cycSucc_ne_self (h2 : 2 ≤ c.length) (hnd : c.Nodup) {v : α} (hv : v ∈ c) :
    cycSucc c v ≠ v := fun h => cycE_irrefl h2 hnd (h ▸ cycE_succ h2 hv)

theorem cycSucc_ne_cycPred (h3 : 3 ≤ c.length) (hnd : c.Nodup) {v : α} (hv : v ∈ c) :
    cycSucc c v ≠ cycPred c v := by
  intro h
  have h1 := cycE_succ (by omega) hv
  have h2 := cycE_pred (by omega) hv
  rw [← h] at h2
  exact cycE_no_two_cycle h3 hnd h1 h2

end CycleAPI

theorem three_le_length_of_mem {W : Type} {a b d : W} {l : List W} (ha : a ∈ l) (hb : b ∈ l)
    (hd : d ∈ l) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : 3 ≤ l.length := by
  match l with
  | [] => simp at ha
  | [p] =>
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
  | [p, q] =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hd
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
        simp_all
  | _ :: _ :: _ :: _ => simp

/-! ### Hamiltonian cycles of a `DGraph`: the successor/predecessor API -/

section HamAPI

variable {W : Type} [DecidableEq W] {G : DGraph W} {γ : List W}

theorem ham_two (h : isHamCycle G γ = true) : 2 ≤ γ.length :=
  ((isHamCycle_eq_true_iff G γ).1 h).1

theorem ham_nodup (h : isHamCycle G γ = true) : γ.Nodup :=
  ((isHamCycle_eq_true_iff G γ).1 h).2.1

theorem ham_mem (h : isHamCycle G γ = true) {v : W} (hv : v ∈ G.verts) : v ∈ γ :=
  ((isHamCycle_eq_true_iff G γ).1 h).2.2.2.1 v hv

theorem ham_edge (h : isHamCycle G γ = true) {u v : W} (e : CycE γ u v) : G.edge u v = true :=
  ((isHamCycle_eq_true_iff G γ).1 h).2.2.2.2 (u, v) e

/-- Every vertex of `G` occurs exactly once in a Hamiltonian cycle. -/
theorem ham_count (h : isHamCycle G γ = true) {v : W} (hv : v ∈ G.verts) : γ.count v = 1 :=
  (ham_nodup h).count_of_mem (ham_mem h hv)

theorem ham_succ_edge (h : isHamCycle G γ = true) {v : W} (hv : v ∈ G.verts) :
    G.edge v (cycSucc γ v) = true :=
  ham_edge h (cycE_succ (ham_two h) (ham_mem h hv))

theorem ham_pred_edge (h : isHamCycle G γ = true) {v : W} (hv : v ∈ G.verts) :
    G.edge (cycPred γ v) v = true :=
  ham_edge h (cycE_pred (ham_two h) (ham_mem h hv))

theorem ham_succ_unique (h : isHamCycle G γ = true) {v w : W} (hv : v ∈ G.verts) :
    cycSucc γ v = w ↔ CycE γ v w :=
  cycSucc_eq_iff (ham_two h) (ham_nodup h) (ham_mem h hv)

theorem ham_pred_unique (h : isHamCycle G γ = true) {u v : W} (hv : v ∈ G.verts) :
    cycPred γ v = u ↔ CycE γ u v :=
  cycPred_eq_iff (ham_two h) (ham_nodup h) (ham_mem h hv)

theorem ham_pred_succ (h : isHamCycle G γ = true) {v : W} (hv : v ∈ G.verts) :
    cycPred γ (cycSucc γ v) = v :=
  cycPred_cycSucc (ham_two h) (ham_nodup h) (ham_mem h hv)

theorem ham_succ_pred (h : isHamCycle G γ = true) {v : W} (hv : v ∈ G.verts) :
    cycSucc γ (cycPred γ v) = v :=
  cycSucc_cycPred (ham_two h) (ham_nodup h) (ham_mem h hv)

end HamAPI

/-! ### Local neighbourhoods in `cnfToDGraph` -/

theorem hcEdge_corr_out {n : Nat} {Φ : CNF Nat} {i k : Nat} {y : HCVert}
    (h : hcEdge n Φ (.corr i k) y = true) (hk0 : 0 < k) (hkL : k < 3 * Φ.length + 2) :
    y = .corr i (k - 1) ∨ y = .corr i (k + 1) ∨
      ∃ j, y = .clause j ∧ (k = 3 * j + 2 ∨ k = 3 * j + 3) := by
  cases y with
  | spine i' =>
      simp only [hcEdge, decide_eq_true_eq] at h
      omega
  | corr i' k' =>
      simp only [hcEdge, decide_eq_true_eq] at h
      simp only [HCVert.corr.injEq, reduceCtorEq, false_and, exists_false, or_false]
      omega
  | clause j =>
      simp only [hcEdge, decide_eq_true_eq] at h
      refine Or.inr (Or.inr ⟨j, rfl, ?_⟩)
      rcases h with ⟨_, _, ⟨hk, _⟩ | ⟨hk, _⟩⟩ <;> omega

theorem hcEdge_corr_in {n : Nat} {Φ : CNF Nat} {i k : Nat} {y : HCVert}
    (h : hcEdge n Φ y (.corr i k) = true) (hk0 : 0 < k) (hkL : k < 3 * Φ.length + 2) :
    y = .corr i (k - 1) ∨ y = .corr i (k + 1) ∨
      ∃ j, y = .clause j ∧ (k = 3 * j + 2 ∨ k = 3 * j + 3) := by
  cases y with
  | spine i' =>
      simp only [hcEdge, decide_eq_true_eq] at h
      omega
  | corr i' k' =>
      simp only [hcEdge, decide_eq_true_eq] at h
      simp only [HCVert.corr.injEq, reduceCtorEq, false_and, exists_false, or_false]
      omega
  | clause j =>
      simp only [hcEdge, decide_eq_true_eq] at h
      refine Or.inr (Or.inr ⟨j, rfl, ?_⟩)
      rcases h with ⟨_, _, ⟨hk, _⟩ | ⟨hk, _⟩⟩ <;> omega

theorem hcEdge_into_clause {n : Nat} {Φ : CNF Nat} {j : Nat} {y : HCVert}
    (h : hcEdge n Φ y (.clause j) = true) :
    ∃ i, i < n ∧ ((y = .corr i (3 * j + 2) ∧ Lit.pos i ∈ clauseAt Φ j) ∨
      (y = .corr i (3 * j + 3) ∧ Lit.neg i ∈ clauseAt Φ j)) := by
  cases y with
  | corr i k =>
      simp only [hcEdge, decide_eq_true_eq] at h
      obtain ⟨hi, _, h⟩ := h
      refine ⟨i, hi, ?_⟩
      rcases h with ⟨rfl, l, hl, rfl⟩ | ⟨rfl, l, hl, rfl⟩
      · exact Or.inl ⟨rfl, hl⟩
      · exact Or.inr ⟨rfl, hl⟩
  | spine _ => simp [hcEdge] at h
  | clause _ => simp [hcEdge] at h

/-- Interior buffer nodes `corr i k` (`k % 3 = 1`) have only their two corridor
neighbours as out-neighbours. -/
theorem hcEdge_buffer_out {n : Nat} {Φ : CNF Nat} {i k : Nat} {y : HCVert}
    (h : hcEdge n Φ (.corr i k) y = true) (hk1 : k % 3 = 1) (hkL : k < 3 * Φ.length + 2) :
    y = .corr i (k - 1) ∨ y = .corr i (k + 1) := by
  rcases hcEdge_corr_out h (by omega) hkL with h | h | ⟨j, _, hj⟩
  · exact Or.inl h
  · exact Or.inr h
  · omega

/-- Interior buffer nodes `corr i k` (`k % 3 = 1`) have only their two corridor
neighbours as in-neighbours. -/
theorem hcEdge_buffer_in {n : Nat} {Φ : CNF Nat} {i k : Nat} {y : HCVert}
    (h : hcEdge n Φ y (.corr i k) = true) (hk1 : k % 3 = 1) (hkL : k < 3 * Φ.length + 2) :
    y = .corr i (k - 1) ∨ y = .corr i (k + 1) := by
  rcases hcEdge_corr_in h (by omega) hkL with h | h | ⟨j, _, hj⟩
  · exact Or.inl h
  · exact Or.inr h
  · omega

/-- Either-direction neighbours of an interior buffer node `corr i k`, `k % 3 = 1`. -/
theorem nbr_buf {n : Nat} {Φ : CNF Nat} {i k a b : Nat} {y : HCVert}
    (he : hcEdge n Φ (.corr i k) y = true ∨ hcEdge n Φ y (.corr i k) = true)
    (hk1 : k % 3 = 1) (hkL : k < 3 * Φ.length + 2) (ha : a + 1 = k) (hb : b = k + 1) :
    y = .corr i a ∨ y = .corr i b := by
  subst ha hb
  rcases he with he | he
  · simpa using hcEdge_buffer_out he hk1 hkL
  · simpa using hcEdge_buffer_in he hk1 hkL

/-- Either-direction neighbours of a literal node `corr i k`, `k ∈ {3j+2, 3j+3}`, `j < m`. -/
theorem nbr_mid {n : Nat} {Φ : CNF Nat} {i j k a b : Nat} {y : HCVert}
    (he : hcEdge n Φ (.corr i k) y = true ∨ hcEdge n Φ y (.corr i k) = true)
    (hj : j < Φ.length) (hk : k = 3 * j + 2 ∨ k = 3 * j + 3) (ha : a + 1 = k)
    (hb : b = k + 1) :
    y = .corr i a ∨ y = .corr i b ∨ y = .clause j := by
  subst ha hb
  have hr : y = .corr i (a + 1 - 1) ∨ y = .corr i (a + 1 + 1) ∨
      ∃ j', y = .clause j' ∧ (a + 1 = 3 * j' + 2 ∨ a + 1 = 3 * j' + 3) := by
    rcases he with he | he
    · exact hcEdge_corr_out he (by omega) (by omega)
    · exact hcEdge_corr_in he (by omega) (by omega)
  rcases hr with rfl | rfl | ⟨j', rfl, hj'⟩
  · left; simp
  · right; left; rfl
  · have e : j' = j := by omega
    subst e
    right; right; rfl

theorem corr_ne {i k k' : Nat} (h : k ≠ k') : HCVert.corr i k ≠ HCVert.corr i k' := by
  intro e; injection e with _ e; exact h e

/-- The local block argument, for an abstract functional cycle relation `E`:
entering the block `bL → u` forces leaving it by `bR → a5`. -/
theorem block_fwd {V : Type} {E : V → V → Prop}
    (hin : ∀ {x x' y}, E x y → E x' y → x = x')
    (h2 : ∀ {x y}, E x y → E y x → False)
    {bL u w bR a5 c : V}
    (hu : ∃ y, E u y) (hw : ∃ y, E w y) (hR : ∃ y, E bR y)
    (nu : ∀ y, E u y → y = bL ∨ y = w ∨ y = c)
    (nw : ∀ y, E w y → y = u ∨ y = bR ∨ y = c)
    (nR : ∀ y, E bR y → y = w ∨ y = a5)
    (d1 : bL ≠ w) (d2 : u ≠ bR) (d3 : u ≠ w) (hL : E bL u) : E bR a5 := by
  obtain ⟨y, hy⟩ := hR
  rcases nR y hy with rfl | rfl
  · exfalso
    obtain ⟨z, hz⟩ := hw
    rcases nw z hz with rfl | rfl | rfl
    · exact d1 (hin hz hL).symm
    · exact h2 hy hz
    · obtain ⟨z', hz'⟩ := hu
      rcases nu z' hz' with rfl | rfl | rfl
      · exact h2 hL hz'
      · exact d2 (hin hz' hy)
      · exact d3 (hin hz' hz)
  · exact hy

/-! ### Hamiltonian cycles of `cnfToDGraph` -/

section Soundness

variable {n : Nat} {Φ : CNF Nat} {γ : List HCVert}

theorem corr_mem_verts {i k : Nat} (hi : i < n) (hk : k ≤ 3 * Φ.length + 2) :
    HCVert.corr i k ∈ (cnfToDGraph n Φ).verts :=
  mem_hcVerts.2 ⟨hi, hk⟩

theorem clause_mem_verts {j : Nat} (hj : j < Φ.length) :
    HCVert.clause j ∈ (cnfToDGraph n Φ).verts :=
  mem_hcVerts.2 hj

theorem ham_three_cnf (hn : 1 ≤ n) (h : isHamCycle (cnfToDGraph n Φ) γ = true) :
    3 ≤ γ.length :=
  three_le_length_of_mem (ham_mem h (corr_mem_verts (k := 0) hn (by omega)))
    (ham_mem h (corr_mem_verts (k := 1) hn (by omega)))
    (ham_mem h (corr_mem_verts (k := 2) hn (by omega)))
    (corr_ne (by omega)) (corr_ne (by omega)) (corr_ne (by omega))

/-- Buffer neighbour forcing: the cycle passes through an interior buffer node
`corr i k` (`k % 3 = 1`) along the corridor, in one of the two directions. -/
theorem buffer_pred_succ (hn : 1 ≤ n) (h : isHamCycle (cnfToDGraph n Φ) γ = true)
    {i k : Nat} (hi : i < n) (hk1 : k % 3 = 1) (hkL : k < 3 * Φ.length + 2) :
    (cycPred γ (.corr i k) = .corr i (k - 1) ∧ cycSucc γ (.corr i k) = .corr i (k + 1)) ∨
    (cycPred γ (.corr i k) = .corr i (k + 1) ∧ cycSucc γ (.corr i k) = .corr i (k - 1)) := by
  have hv := corr_mem_verts (Φ := Φ) hi (k := k) (by omega)
  have hs := hcEdge_buffer_out (ham_succ_edge h hv) hk1 hkL
  have hp := hcEdge_buffer_in (ham_pred_edge h hv) hk1 hkL
  have hne := cycSucc_ne_cycPred (ham_three_cnf hn h) (ham_nodup h) (ham_mem h hv)
  rcases hs with hs | hs <;> rcases hp with hp | hp
  · exact absurd (hs.trans hp.symm) hne
  · exact Or.inr ⟨hp, hs⟩
  · exact Or.inl ⟨hp, hs⟩
  · exact absurd (hs.trans hp.symm) hne

/-- Corridor direction is preserved across clause block `j`. -/
theorem dir_step (hn : 1 ≤ n) (h : isHamCycle (cnfToDGraph n Φ) γ = true)
    {i j : Nat} (hi : i < n) (hj : j < Φ.length) :
    CycE γ (.corr i (3 * j + 1)) (.corr i (3 * j + 2)) ↔
      CycE γ (.corr i (3 * j + 4)) (.corr i (3 * j + 5)) := by
  have h2 := ham_two h
  have hnd := ham_nodup h
  have h3 := ham_three_cnf hn h
  have hE : ∀ {x y}, CycE γ x y → hcEdge n Φ x y = true := fun e => ham_edge h e
  have oex : ∀ k, k ≤ 3 * Φ.length + 2 → ∃ y, CycE γ (.corr i k) y :=
    fun k hk => cycE_out_exists h2 (ham_mem h (corr_mem_verts hi hk))
  have iex : ∀ k, k ≤ 3 * Φ.length + 2 → ∃ y, CycE γ y (.corr i k) :=
    fun k hk => cycE_in_exists h2 (ham_mem h (corr_mem_verts hi hk))
  have no2 : ∀ {x y}, CycE γ x y → CycE γ y x → False := cycE_no_two_cycle h3 hnd
  have d1 : HCVert.corr i (3 * j + 1) ≠ .corr i (3 * j + 3) := corr_ne (by omega)
  have d2 : HCVert.corr i (3 * j + 2) ≠ .corr i (3 * j + 4) := corr_ne (by omega)
  have d3 : HCVert.corr i (3 * j + 2) ≠ .corr i (3 * j + 3) := corr_ne (by omega)
  constructor
  · exact block_fwd (E := CycE γ) (cycE_in_unique h2 hnd) no2
      (oex _ (by omega)) (oex _ (by omega)) (oex _ (by omega))
      (fun y e => nbr_mid (Or.inl (hE e)) hj (Or.inl rfl) (by omega) (by omega))
      (fun y e => nbr_mid (Or.inl (hE e)) hj (Or.inr rfl) (by omega) (by omega))
      (fun y e => nbr_buf (Or.inl (hE e)) (by omega) (by omega) (by omega) (by omega))
      d1 d2 d3
  · intro hR
    obtain ⟨y, hy⟩ := oex (3 * j + 1) (by omega)
    rcases nbr_buf (a := 3 * j) (b := 3 * j + 2) (Or.inl (hE hy)) (by omega) (by omega)
      (by omega) (by omega) with rfl | rfl
    · exfalso
      obtain ⟨x, hx⟩ := iex (3 * j + 1) (by omega)
      rcases nbr_buf (a := 3 * j) (b := 3 * j + 2) (Or.inr (hE hx)) (by omega) (by omega)
        (by omega) (by omega) with rfl | rfl
      · exact no2 hy hx
      · have hR' := block_fwd (E := fun a b => CycE γ b a) (a5 := .corr i (3 * j + 5))
          (c := .clause j) (fun e e' => cycE_out_unique h2 hnd e e') (fun e e' => no2 e' e)
          (iex _ (by omega)) (iex _ (by omega)) (iex _ (by omega))
          (fun y e => nbr_mid (Or.inr (hE e)) hj (Or.inl rfl) (by omega) (by omega))
          (fun y e => nbr_mid (Or.inr (hE e)) hj (Or.inr rfl) (by omega) (by omega))
          (fun y e => nbr_buf (Or.inr (hE e)) (by omega) (by omega) (by omega) (by omega))
          d1 d2 d3 hx
        exact no2 hR hR'
    · exact hy

/-- The direction of corridor `i` is the same in every clause block. -/
theorem dir_const (hn : 1 ≤ n) (h : isHamCycle (cnfToDGraph n Φ) γ = true)
    {i : Nat} (hi : i < n) :
    ∀ j, j ≤ Φ.length →
      (CycE γ (.corr i 1) (.corr i 2) ↔ CycE γ (.corr i (3 * j + 1)) (.corr i (3 * j + 2)))
  | 0, _ => Iff.rfl
  | j + 1, hj => by
      rw [dir_const hn h hi j (by omega), dir_step hn h hi (by omega),
        show 3 * (j + 1) + 1 = 3 * j + 4 by omega, show 3 * (j + 1) + 2 = 3 * j + 5 by omega]

/-- The assignment read off a cycle: variable `i` is true iff corridor `i` is
traversed left to right, i.e. the successor of `corr i 1` is `corr i 2`. -/
def extractAssign (γ : List HCVert) (i : Nat) : Bool :=
  decide (cycSucc γ (.corr i 1) = .corr i 2)

theorem extractAssign_eq_true_iff (h : isHamCycle (cnfToDGraph n Φ) γ = true) {i : Nat}
    (hi : i < n) : extractAssign γ i = true ↔ CycE γ (.corr i 1) (.corr i 2) := by
  unfold extractAssign
  rw [decide_eq_true_iff]
  exact ham_succ_unique h (corr_mem_verts hi (by omega))

/-- Clause soundness: the cycle enters `clause j` from a literal node whose
corridor direction makes that literal true. -/
theorem clause_witness (hn : 1 ≤ n) (h : isHamCycle (cnfToDGraph n Φ) γ = true)
    {j : Nat} (hj : j < Φ.length) :
    ∃ i, i < n ∧
      ((Lit.pos i ∈ clauseAt Φ j ∧ CycE γ (.corr i 1) (.corr i 2)) ∨
       (Lit.neg i ∈ clauseAt Φ j ∧ ¬ CycE γ (.corr i 1) (.corr i 2))) := by
  have h2 := ham_two h
  have hnd := ham_nodup h
  have no2 : ∀ {x y}, CycE γ x y → CycE γ y x → False := cycE_no_two_cycle (ham_three_cnf hn h) hnd
  have hE : ∀ {x y}, CycE γ x y → hcEdge n Φ x y = true := fun e => ham_edge h e
  obtain ⟨x, hx⟩ := cycE_in_exists h2 (ham_mem h (clause_mem_verts (n := n) hj))
  obtain ⟨i, hi, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩ := hcEdge_into_clause (hE hx)
  · refine ⟨i, hi, Or.inl ⟨hl, (dir_const hn h hi j (by omega)).2 ?_⟩⟩
    obtain ⟨y, hy⟩ := cycE_out_exists h2 (ham_mem h (corr_mem_verts (Φ := Φ) (k := 3 * j + 1) hi
      (by omega)))
    rcases nbr_buf (a := 3 * j) (b := 3 * j + 2) (Or.inl (hE hy)) (by omega) (by omega)
      (by omega) (by omega) with rfl | rfl
    · exfalso
      obtain ⟨z, hz⟩ := cycE_in_exists h2 (ham_mem h (corr_mem_verts (Φ := Φ) (k := 3 * j + 1)
        hi (by omega)))
      rcases nbr_buf (a := 3 * j) (b := 3 * j + 2) (Or.inr (hE hz)) (by omega) (by omega)
        (by omega) (by omega) with rfl | rfl
      · exact no2 hy hz
      · exact HCVert.noConfusion (cycE_out_unique h2 hnd hx hz)
    · exact hy
  · refine ⟨i, hi, Or.inr ⟨hl, fun hd => ?_⟩⟩
    have hR := (dir_step hn h hi hj).1 ((dir_const hn h hi j (by omega)).1 hd)
    obtain ⟨z, hz⟩ := cycE_in_exists h2 (ham_mem h (corr_mem_verts (Φ := Φ) (k := 3 * j + 4)
      hi (by omega)))
    rcases nbr_buf (a := 3 * j + 3) (b := 3 * j + 5) (Or.inr (hE hz)) (by omega) (by omega)
      (by omega) (by omega) with rfl | rfl
    · exact HCVert.noConfusion (cycE_out_unique h2 hnd hx hz)
    · exact no2 hR hz

end Soundness

/-- Soundness of the CNF → directed Hamiltonian cycle reduction. The variable-range
hypothesis is not needed in this direction (it is kept for symmetry with completeness). -/
theorem cnfToDGraph_sound {n : Nat} {Φ : CNF Nat} (hn : 1 ≤ n)
    (_hvars : ∀ C ∈ Φ, ∀ l ∈ C, l.var < n) :
    (∃ γ, isHamCycle (cnfToDGraph n Φ) γ = true) → ∃ a, cnfEval a Φ = true := by
  rintro ⟨γ, h⟩
  refine ⟨extractAssign γ, ?_⟩
  unfold cnfEval
  rw [List.all_eq_true]
  intro C hC
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hC
  rw [← clauseAt_eq hj]
  unfold clauseEval
  obtain ⟨i, hi, ⟨hl, hd⟩ | ⟨hl, hd⟩⟩ := clause_witness hn h hj
  · exact List.any_eq_true.2 ⟨_, hl, (extractAssign_eq_true_iff h hi).2 hd⟩
  · refine List.any_eq_true.2 ⟨_, hl, ?_⟩
    have hf : extractAssign γ i = false :=
      Bool.eq_false_iff.2 (fun ht => hd ((extractAssign_eq_true_iff h hi).1 ht))
    simp [Lit.eval, hf]

/-- The reduction is correct: `Φ` is satisfiable iff `cnfToDGraph n Φ` has a
directed Hamiltonian cycle. -/
theorem cnfToDGraph_sat_iff {n : Nat} {Φ : CNF Nat} (hn : 1 ≤ n)
    (hvars : ∀ C ∈ Φ, ∀ l ∈ C, l.var < n) :
    (∃ a, cnfEval a Φ = true) ↔ ∃ γ, isHamCycle (cnfToDGraph n Φ) γ = true :=
  ⟨cnfToDGraph_complete hn hvars, cnfToDGraph_sound hn hvars⟩

/-! ### Concrete witnesses -/

/-- SAT instance `x₀`: an explicit directed Hamiltonian cycle detouring through the clause. -/
theorem cnfToDGraph_sat_example :
    isHamCycle (cnfToDGraph 1 [[Lit.pos 0]])
      [.spine 0, .corr 0 0, .corr 0 1, .corr 0 2, .clause 0, .corr 0 3, .corr 0 4,
        .corr 0 5] = true := by
  decide

theorem cnfToDGraph_sat_example_exists :
    ∃ γ, isHamCycle (cnfToDGraph 1 [[Lit.pos 0]]) γ = true :=
  ⟨_, cnfToDGraph_sat_example⟩

/-- UNSAT instance `x₀ ∧ ¬x₀`: no directed Hamiltonian cycle exists. -/
theorem cnfToDGraph_unsat_example :
    ¬ ∃ γ, isHamCycle (cnfToDGraph 1 [[Lit.pos 0], [Lit.neg 0]]) γ = true := by
  rw [← cnfToDGraph_sat_iff (by omega) (by decide)]
  rintro ⟨a, ha⟩
  cases h0 : a 0 <;> simp [cnfEval, clauseEval, Lit.eval, h0] at ha

end VPVNP
