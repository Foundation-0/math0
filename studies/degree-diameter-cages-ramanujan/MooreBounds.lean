import Init

/-!
# Moore bounds

Lean 4 v4.37.1, kernel-checked. The graph input is a finite enumeration
of vertices with simple outgoing adjacency lists. Symmetry is separate.
The breadth-first expansion retains repeated endpoints. Upper bounds use
coverage by shortest walks and lower bounds prove absence of repetitions.
The final section is arithmetic, conditional on the multiplicity equation.
-/

namespace MooreBounds

/-- The sum of the first n powers, starting with q^0. -/
def geom (q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geom q n + q ^ n

theorem geom_step (q n : Nat) : geom q (n+1) = 1 + q * geom q n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    calc
      geom q (n+2) = geom q (n+1) + q ^ (n+1) := rfl
      _ = 1 + q * geom q n + q * q ^ n := by rw [ih, Nat.pow_succ']
      _ = 1 + q * (geom q n + q ^ n) := by rw [Nat.mul_add, Nat.add_assoc]
      _ = 1 + q * geom q (n+1) := rfl

structure Graph (V : Type) where
  vertices : List V
  distinct : vertices.Nodup
  complete : ∀ x, x ∈ vertices
  adj : V → List V
  simple : ∀ x, (adj x).Nodup
  loopless : ∀ x, x ∉ adj x

variable {V : Type}

def Symmetric (G : Graph V) := ∀ x y, y ∈ G.adj x → x ∈ G.adj y
def Bounded (G : Graph V) (d : Nat) := ∀ x, (G.adj x).length ≤ d
def Regular (G : Graph V) (k : Nat) := ∀ x, (G.adj x).length = k
def Coloring (G : Graph V) (c : V → Bool) :=
  ∀ x y, y ∈ G.adj x → c x = !(c y)

inductive Walk (G : Graph V) : V → V → Nat → Prop where
  | stay (x : V) : Walk G x x 0
  | step {x y z : V} {n : Nat} :
    y ∈ G.adj x → Walk G y z n → Walk G x z (n+1)

def Distance (G : Graph V) (x z : V) (n : Nat) :=
  Walk G x z n ∧ ∀ m, Walk G x z m → n ≤ m

def DiameterLE (G : Graph V) (D : Nat) :=
  ∀ x z, ∃ n, n ≤ D ∧ Distance G x z n

/-- Nonbacktracking walk from x to z with forbidden first step to p.
Taking p = x forbids no step, since loops are excluded. -/
inductive Forward (G : Graph V) : V → V → V → Nat → Prop where
  | stay (p x : V) : Forward G p x x 0
  | step {p x y z : V} {n : Nat} :
    y ∈ G.adj x → y ≠ p → Forward G x y z n → Forward G p x z (n+1)

/-- Girth in the closed-walk formulation. A shortest positive closed
nonbacktracking walk is a simple cycle, since a repeated vertex would
give a shorter closed subwalk and lengths one and two are impossible. -/
def GirthGE (G : Graph V) (g : Nat) :=
  ∀ x n, Forward G x x x (n+1) → g ≤ n+1

variable {G : Graph V} {p x y z : V} {m n d k g D : Nat}

private theorem walkZero (h : Walk G x z 0) : x = z := by
  cases h
  rfl

private theorem walkSucc (h : Walk G x z (n+1)) :
    ∃ y, y ∈ G.adj x ∧ Walk G y z n := by
  cases h with
  | step e w => exact ⟨_, e, w⟩

private theorem forwardZero (h : Forward G p x z 0) : x = z := by
  cases h
  rfl

private theorem forwardSucc (h : Forward G p x z (n+1)) :
    ∃ y, y ∈ G.adj x ∧ y ≠ p ∧ Forward G x y z n := by
  cases h with
  | step e ne w => exact ⟨_, e, ne, w⟩

/-- A shortest walk does not start by going to a vertex no closer to z. -/
theorem geodesic (h : Distance G x z n)
    (prev : ∀ j, Walk G p z j → n ≤ j) : Forward G p x z n := by
  induction n generalizing p x with
  | zero =>
    have e := walkZero h.1
    subst z
    exact .stay p x
  | succ n ih =>
    obtain ⟨y, e, w⟩ := walkSucc h.1
    have ne : y ≠ p := by
      intro eq
      subst y
      exact Nat.not_succ_le_self n (prev n w)
    apply Forward.step e ne
    apply ih (p := x) (x := y)
    · exact ⟨w, fun j t => Nat.le_of_succ_le_succ (h.2 (j+1) (.step e t))⟩
    · exact fun j t => Nat.le_trans (Nat.le_succ n) (h.2 j t)

private theorem sameColor {c : V → Bool} (col : Coloring G c)
    (a : Walk G x z n) (b : Walk G y z n) : c x = c y := by
  induction n generalizing x y with
  | zero => rw [walkZero a, walkZero b]
  | succ n ih =>
    obtain ⟨u, e, h⟩ := walkSucc a
    obtain ⟨v, f, j⟩ := walkSucc b
    rw [col x u e, col y v f, ih (x := u) (y := v) h j]

/-- Move the junction edge along one arm until the arms form a closed
walk. This avoids assuming the two arms are internally disjoint. -/
theorem meeting (hsym : Symmetric G) (hg : GirthGE G g)
    (e : y ∈ G.adj x) (a : Forward G y x z m) (b : Forward G x y z n) :
    g ≤ m + n + 1 := by
  induction m generalizing x y n with
  | zero =>
    have eq := forwardZero a
    subst z
    have ne : y ≠ x := by
      intro h
      subst y
      exact G.loopless x e
    rw [Nat.zero_add]
    exact hg x n (.step e ne b)
  | succ m ih =>
    obtain ⟨u, f, ne, w⟩ := forwardSucc a
    have t : Forward G u x z (n+1) := .step e ne.symm b
    have bound := ih (x := u) (y := x) (n := n+1) (hsym x u f) w t
    omega

private theorem flatBound (xs : List V) (f : V → List V) (t : Nat)
    (each : ∀ a ∈ xs, (f a).length ≤ t) :
    (xs.flatMap f).length ≤ xs.length * t := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (xs.length * t)]
    exact Nat.add_le_add (each a List.mem_cons_self)
      (ih (fun x hx => each x (List.mem_cons_of_mem a hx)))

private theorem flatExact (xs : List V) (f : V → List V) (t : Nat)
    (each : ∀ a ∈ xs, (f a).length = t) :
    (xs.flatMap f).length = xs.length * t := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (xs.length * t), each a List.mem_cons_self,
      ih (fun x hx => each x (List.mem_cons_of_mem a hx))]

private theorem flatDistinct (xs : List V) (f : V → List V) (hx : xs.Nodup)
    (each : ∀ a ∈ xs, (f a).Nodup)
    (sep : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ z ∈ f a, z ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hx
    have incl : ∀ u ∈ xs, u ∈ a :: xs := fun _ h => List.mem_cons_of_mem a h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨each a List.mem_cons_self, ih ht (fun b hb => each b (incl b hb))
      (fun b hb c hc => sep b (incl b hb) c (incl c hc)), ?_⟩
    intro z hz w hw eq
    subst w
    obtain ⟨b, hb, hz'⟩ := List.mem_flatMap.mp hw
    have ne : a ≠ b := by
      intro e
      subst b
      exact ha hb
    exact sep a List.mem_cons_self b (incl b hb) ne z hz hz'

private theorem flatSum (xs : List V) (f a b : V → List V)
    (sum : ∀ y, (f y).length = (a y).length + (b y).length) :
    (xs.flatMap f).length = (xs.flatMap a).length + (xs.flatMap b).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, sum x, ih]
    omega

section Counting

variable [DecidableEq V]

/-- A list of distinct labels covered by a list with possible repetitions. -/
private theorem coveredLength (xs ys : List V) (hx : xs.Nodup)
    (cover : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hx
    have mem := cover a (List.mem_cons_self)
    have sub : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x h
      have ne : x ≠ a := by
        intro e
        subst x
        exact ha h
      exact (List.mem_erase_of_ne ne).mpr (cover x (List.mem_cons_of_mem a h))
    have size := ih (ys.erase a) ht sub
    rw [List.length_erase_of_mem mem] at size
    have pos : 0 < ys.length := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

/-- Endpoint lists in a nonbacktracking expansion, at a single depth
and through all depths respectively. The arguments after r are p and x. -/
def layer (G : Graph V) : Nat → V → V → List V
  | 0, _, x => [x]
  | r+1, p, x => ((G.adj x).erase p).flatMap (layer G r x)

def ball (G : Graph V) : Nat → V → V → List V
  | 0, _, x => [x]
  | r+1, p, x => x :: ((G.adj x).erase p).flatMap (ball G r x)

theorem inLayer (h : Forward G p x z n) : z ∈ layer G n p x := by
  induction n generalizing p x with
  | zero =>
    rw [forwardZero h, layer]
    exact List.mem_cons_self
  | succ n ih =>
    obtain ⟨y, e, ne, w⟩ := forwardSucc h
    rw [layer]
    exact List.mem_flatMap.mpr ⟨y, (List.mem_erase_of_ne ne).mpr e, ih (p := x) (x := y) w⟩

theorem inBall (h : Forward G p x z n) (hn : n ≤ D) : z ∈ ball G D p x := by
  induction D generalizing p x n with
  | zero =>
    have h0 : n = 0 := by omega
    subst n
    rw [forwardZero h, ball]
    exact List.mem_cons_self
  | succ D ih =>
    rw [ball, List.mem_cons]
    cases n with
    | zero => exact Or.inl (forwardZero h).symm
    | succ n =>
      obtain ⟨y, e, ne, w⟩ := forwardSucc h
      exact Or.inr (List.mem_flatMap.mpr
        ⟨y, (List.mem_erase_of_ne ne).mpr e, ih (p := x) (x := y) (n := n) w (Nat.le_of_succ_le_succ hn)⟩)

theorem fromBall (h : z ∈ ball G D p x) : ∃ n, n ≤ D ∧ Forward G p x z n := by
  induction D generalizing p x with
  | zero =>
    rw [ball, List.mem_singleton] at h
    subst z
    exact ⟨0, Nat.le_refl _, .stay _ _⟩
  | succ D ih =>
    rw [ball, List.mem_cons] at h
    cases h with
    | inl eq =>
      subst z
      exact ⟨0, Nat.zero_le _, .stay _ _⟩
    | inr mem =>
      obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp mem
      obtain ⟨ne, e⟩ := (G.simple x).mem_erase_iff.mp hy
      obtain ⟨n, le, w⟩ := ih (p := x) (x := y) hz
      exact ⟨n+1, Nat.succ_le_succ le, .step e ne w⟩

/-- The next breadth-first layer adds exactly its own length, counting
all endpoints with multiplicity. -/
theorem ballStep (G : Graph V) (r : Nat) (p x : V) :
    (ball G (r+1) p x).length = (ball G r p x).length + (layer G (r+1) p x).length := by
  induction r generalizing p x with
  | zero =>
    have h : ball G 0 x = layer G 0 x := by
      funext y
      rfl
    change (((G.adj x).erase p).flatMap (ball G 0 x)).length + 1 =
      1 + (((G.adj x).erase p).flatMap (layer G 0 x)).length
    rw [h, Nat.add_comm]
  | succ r ih =>
    have h := flatSum ((G.adj x).erase p) (ball G (r+1) x) (ball G r x)
      (layer G (r+1) x) (ih x)
    change (((G.adj x).erase p).flatMap (ball G (r+1) x)).length + 1 =
      (((G.adj x).erase p).flatMap (ball G r x)).length + 1 +
      (((G.adj x).erase p).flatMap (layer G (r+1) x)).length
    omega

private theorem directedLayer (deg : Bounded G d) (r : Nat) (p x : V) :
    (layer G r p x).length ≤ d ^ r := by
  induction r generalizing p x with
  | zero => exact Nat.le_refl 1
  | succ r ih =>
    rw [layer, Nat.pow_succ']
    have h := flatBound ((G.adj x).erase p) (layer G r x) (d^r) (fun y _ => ih x y)
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_trans List.length_erase_le (deg x)))

private theorem edgeLayer (hsym : Symmetric G) (deg : Bounded G d)
    (r : Nat) (e : p ∈ G.adj x) :
    (layer G r p x).length ≤ (d-1) ^ r := by
  induction r generalizing p x with
  | zero => exact Nat.le_refl 1
  | succ r ih =>
    rw [layer, Nat.pow_succ']
    have count : ((G.adj x).erase p).length ≤ d - 1 := by
      rw [List.length_erase_of_mem e]
      exact Nat.sub_le_sub_right (deg x) 1
    have h := flatBound ((G.adj x).erase p) (layer G r x) ((d-1)^r)
      (fun y hy => ih (p := x) (x := y) (hsym x y (List.mem_of_mem_erase hy)))
    exact Nat.le_trans h (Nat.mul_le_mul_right _ count)

private theorem rootLayer (hsym : Symmetric G) (deg : Bounded G d)
    (r : Nat) (x : V) : (layer G (r+1) x x).length ≤ d * (d-1) ^ r := by
  rw [layer, List.erase_of_not_mem (G.loopless x)]
  have h := flatBound (G.adj x) (layer G r x) ((d-1)^r)
    (fun y hy => edgeLayer hsym deg r (hsym x y hy))
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (deg x))

/-- The actual distance-(r+1) shell (or any subset of it) has at most
d (d-1)^r vertices. The list need not contain walks or predecessor data. -/
theorem shellBound (hsym : Symmetric G) (deg : Bounded G d)
    (x : V) (r : Nat) (xs : List V) (hx : xs.Nodup)
    (dist : ∀ z ∈ xs, Distance G x z (r+1)) : xs.length ≤ d * (d-1)^r := by
  refine Nat.le_trans ?_ (rootLayer hsym deg r x)
  exact coveredLength xs (layer G (r+1) x x) hx
    (fun z hz => inLayer (geodesic (dist z hz) (dist z hz).2))

private theorem edgeBall (hsym : Symmetric G) (deg : Bounded G d)
    (r : Nat) (e : p ∈ G.adj x) :
    (ball G r p x).length ≤ geom (d-1) (r+1) := by
  induction r with
  | zero => exact Nat.le_refl 1
  | succ r ih =>
    rw [ballStep, geom]
    exact Nat.add_le_add ih (edgeLayer hsym deg (r+1) e)

private theorem diameterCover (diam : DiameterLE G D) (x : V) :
    G.vertices.length ≤ (ball G D x x).length := by
  apply coveredLength G.vertices (ball G D x x) G.distinct
  intro z _
  obtain ⟨n, le, h⟩ := diam x z
  exact inBall (geodesic h h.2) le

/-- Directed Moore upper bound with max outdegree d. -/
theorem directedMoore (deg : Bounded G d) (diam : DiameterLE G D) (x : V) :
    G.vertices.length ≤ geom d (D+1) := by
  apply Nat.le_trans (diameterCover diam x)
  clear diam
  induction D with
  | zero => exact Nat.le_refl 1
  | succ D ih =>
    rw [ballStep, geom]
    exact Nat.add_le_add ih (directedLayer deg (D+1) x x)

/-- Undirected Moore upper bound with max degree d. -/
theorem moore (hsym : Symmetric G) (deg : Bounded G d)
    (diam : DiameterLE G D) (x : V) :
    G.vertices.length ≤ 1 + d * geom (d-1) D := by
  apply Nat.le_trans (diameterCover diam x)
  clear diam
  induction D with
  | zero => simp [ball, geom]
  | succ D ih =>
    rw [ballStep, geom, Nat.mul_add, ← Nat.add_assoc]
    exact Nat.add_le_add ih (rootLayer hsym deg D x)

/-- For an edge xy the two distances to a given target have opposite
parity. Its nearer endpoint gives a path of length at most D-1 that
does not begin by crossing xy. Here the diameter parameter is r+1. -/
theorem bipartiteMoore (hsym : Symmetric G) (deg : Bounded G d)
    {c : V → Bool} (col : Coloring G c) {r : Nat} (diam : DiameterLE G (r+1))
    (edge : y ∈ G.adj x) : G.vertices.length ≤ 2 * geom (d-1) (r+1) := by
  have cover : ∀ z ∈ G.vertices, z ∈ ball G r y x ++ ball G r x y := by
    intro z _
    obtain ⟨a, la, da⟩ := diam x z
    obtain ⟨b, lb, db⟩ := diam y z
    have ne : a ≠ b := by
      intro eq
      subst b
      have h := sameColor col da.1 db.1
      rw [col x y edge] at h
      cases e : c y <;> simp [e] at h
    rw [List.mem_append]
    by_cases ab : a < b
    · exact Or.inl (inBall (geodesic da
        (fun j t => Nat.le_trans (Nat.le_of_lt ab) (db.2 j t))) (by omega))
    · have ba : b ≤ a := by omega
      exact Or.inr (inBall (geodesic db
        (fun j t => Nat.le_trans ba (da.2 j t))) (by omega))
  have size := coveredLength G.vertices (ball G r y x ++ ball G r x y) G.distinct cover
  rw [List.length_append] at size
  rw [Nat.two_mul]
  exact Nat.le_trans size (Nat.add_le_add (edgeBall hsym deg r edge)
    (edgeBall hsym deg r (hsym x y edge)))

/-- Within a radius-r ball a return to the root or an intersection of
two different branches forces a closed walk of length at most 2r. -/
theorem distinctBall (hsym : Symmetric G) (hg : GirthGE G g)
    (r : Nat) : 2*r < g → ∀ p x : V, (ball G r p x).Nodup := by
  induction r with
  | zero =>
    intro _ p x
    simp [ball]
  | succ r ih =>
    intro hr p x
    rw [ball, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp h
      have e := List.mem_of_mem_erase hy
      have ne : y ≠ x := by
        intro eq
        subst y
        exact G.loopless x e
      obtain ⟨n, le, w⟩ := fromBall hx
      have bound := hg x n (.step e ne w)
      omega
    · refine flatDistinct ((G.adj x).erase p) (ball G r x) ((G.simple x).erase p)
        (fun y _ => ih (by omega) x y) ?_
      intro a ha b hb ne z za zb
      obtain ⟨m, lm, wa⟩ := fromBall za
      obtain ⟨n, ln, wb⟩ := fromBall zb
      have t : Forward G a x z (n+1) := .step (List.mem_of_mem_erase hb) ne.symm wb
      have bound := meeting hsym hg (List.mem_of_mem_erase ha) t wa
      omega

private theorem edgeExact (hsym : Symmetric G) (reg : Regular G k)
    (r : Nat) (e : p ∈ G.adj x) :
    (ball G r p x).length = geom (k-1) (r+1) := by
  induction r generalizing p x with
  | zero => rfl
  | succ r ih =>
    have h := flatExact ((G.adj x).erase p) (ball G r x) (geom (k-1) (r+1))
      (fun y hy => ih (p := x) (x := y) (hsym x y (List.mem_of_mem_erase hy)))
    rw [ball, List.length_cons, h, List.length_erase_of_mem e, reg x,
      geom_step (k-1) (r+1), Nat.add_comm]

private theorem rootExact (hsym : Symmetric G) (reg : Regular G k)
    (r : Nat) (x : V) : (ball G r x x).length = 1 + k * geom (k-1) r := by
  cases r with
  | zero => simp [ball, geom]
  | succ r =>
    have h := flatExact (G.adj x) (ball G r x) (geom (k-1) (r+1))
      (fun y hy => edgeExact hsym reg r (hsym x y hy))
    rw [ball, List.length_cons, List.erase_of_not_mem (G.loopless x),
      h, reg x, Nat.add_comm]

/-- Odd girth 2r+1, using a vertex as center. -/
theorem cageOdd (hsym : Symmetric G) (reg : Regular G k) (r : Nat)
    (hg : GirthGE G (2*r+1)) (x : V) :
    1 + k * geom (k-1) r ≤ G.vertices.length := by
  rw [← rootExact hsym reg r x]
  exact coveredLength _ _ (distinctBall hsym hg r (by omega) x x)
    (fun z _ => G.complete z)

/-- Even girth 2r, using an edge as center. -/
theorem cageEven (hsym : Symmetric G) (reg : Regular G k) (r : Nat)
    (pos : 0 < r) (hg : GirthGE G (2*r)) (edge : y ∈ G.adj x) :
    2 * geom (k-1) r ≤ G.vertices.length := by
  cases r with
  | zero => exact False.elim (Nat.lt_irrefl 0 pos)
  | succ r =>
    have nd : (ball G r y x ++ ball G r x y).Nodup := by
      refine List.nodup_append.mpr ⟨distinctBall hsym hg r (by omega) y x,
        distinctBall hsym hg r (by omega) x y, ?_⟩
      intro z hz w hw eq
      subst w
      obtain ⟨m, lm, a⟩ := fromBall hz
      obtain ⟨n, ln, b⟩ := fromBall hw
      have bound := meeting hsym hg edge a b
      omega
    have size := coveredLength _ G.vertices nd (fun z _ => G.complete z)
    rw [List.length_append, edgeExact hsym reg r edge,
      edgeExact hsym reg r (hsym x y edge), ← Nat.two_mul] at size
    exact size

private theorem geomTwo (hk : 1 ≤ k) : geom (k-1) 2 = k := by
  rw [geom_step (k-1) 1]
  change 1 + (k-1)*1 = k
  rw [Nat.mul_one]
  omega

theorem cageFive (hsym : Symmetric G) (reg : Regular G k)
    (hk : 1 ≤ k) (hg : GirthGE G 5) (x : V) : 1 + k*k ≤ G.vertices.length := by
  have h := cageOdd hsym reg 2 hg x
  rw [geomTwo hk] at h
  exact h

theorem cageSix (hsym : Symmetric G) (reg : Regular G k)
    (hk : 1 ≤ k) (hg : GirthGE G 6) (edge : y ∈ G.adj x) :
    2 * (k*k - k + 1) ≤ G.vertices.length := by
  have h := cageEven hsym reg 3 (by decide) hg edge
  have f : geom (k-1) 3 = k*k - k + 1 := by
    rw [geom_step (k-1) 2, geomTwo hk, Nat.sub_mul, Nat.one_mul, Nat.add_comm]
  rw [f] at h
  exact h

/-! ## Equality at diameter two -/

private theorem fullCover (xs ys : List V) (hx : xs.Nodup)
    (cover : ∀ x ∈ xs, x ∈ ys) (size : xs.length = ys.length) :
    ys.Nodup ∧ ∀ y ∈ ys, y ∈ xs := by
  induction ys generalizing xs with
  | nil => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons a ys ih =>
    rw [List.length_cons] at size
    have ha : a ∈ xs := by
      by_cases mem : a ∈ xs
      · exact mem
      · have sub : ∀ x ∈ xs, x ∈ ys := by
          intro x h
          have ne : x ≠ a := by
            intro eq
            subst x
            exact mem h
          exact (List.mem_cons.mp (cover x h)).resolve_left ne
        have le := coveredLength xs ys hx sub
        omega
    have sub : ∀ x ∈ xs.erase a, x ∈ ys := by
      intro x h
      obtain ⟨ne, hm⟩ := hx.mem_erase_iff.mp h
      exact (List.mem_cons.mp (cover x hm)).resolve_left ne
    have sz : (xs.erase a).length = ys.length := by
      rw [List.length_erase_of_mem ha, size, Nat.add_sub_cancel]
    obtain ⟨nd, back⟩ := ih (xs.erase a) (hx.erase a) sub sz
    refine ⟨List.nodup_cons.mpr ⟨?_, nd⟩, ?_⟩
    · intro h
      exact hx.not_mem_erase (back a h)
    · intro y hy
      cases List.mem_cons.mp hy with
      | inl eq =>
        subst y
        exact ha
      | inr mem => exact List.mem_of_mem_erase (back y mem)

omit [DecidableEq V] in
private theorem sameBranch (xs : List V) (f : V → List V)
    (nd : (xs.flatMap f).Nodup) {a b : V} (ha : a ∈ xs) (hb : b ∈ xs)
    (za : z ∈ f a) (zb : z ∈ f b) : a = b := by
  induction xs with
  | nil => cases ha
  | cons u xs ih =>
    rw [List.flatMap_cons, List.nodup_append] at nd
    cases List.mem_cons.mp ha with
    | inl eq =>
      subst a
      cases List.mem_cons.mp hb with
      | inl h => exact h.symm
      | inr h =>
        have mem : z ∈ xs.flatMap f := List.mem_flatMap.mpr ⟨b, h, zb⟩
        exact False.elim (nd.2.2 z za z mem rfl)
    | inr h =>
      cases List.mem_cons.mp hb with
      | inl eq =>
        subst b
        have mem : z ∈ xs.flatMap f := List.mem_flatMap.mpr ⟨a, h, za⟩
        exact False.elim (nd.2.2 z zb z mem rfl)
      | inr t => exact ih nd.2.1 h t

/-- At diameter two every vertex must saturate its degree bound if the
order attains the Moore bound. -/
theorem equalityRegular (hsym : Symmetric G) (deg : Bounded G d)
    (diam : DiameterLE G 2) (hd : 1 ≤ d) (horder : G.vertices.length = 1 + d*d) :
    Regular G d := by
  intro x
  have each : ∀ y ∈ G.adj x, (ball G 1 x y).length ≤ d := by
    intro y hy
    have h := edgeBall hsym deg 1 (hsym x y hy)
    rw [geomTwo hd] at h
    exact h
  have h := flatBound (G.adj x) (ball G 1 x) d each
  have le := diameterCover diam x
  rw [horder, ball, List.length_cons, List.erase_of_not_mem (G.loopless x)] at le
  have lower : d*d ≤ (G.adj x).length * d := by omega
  exact Nat.le_antisymm (deg x) (Nat.le_of_mul_le_mul_right lower hd)

/-- Off the diagonal, adjacent pairs have zero common neighbors and
nonadjacent pairs have exactly one. Together with equalityRegular this
gives the entrywise counts in A² + A = (d-1)I + J. -/
theorem equalityPairs (hsym : Symmetric G) (deg : Bounded G d)
    (diam : DiameterLE G 2) (hd : 1 ≤ d) (horder : G.vertices.length = 1 + d*d)
    (ne : z ≠ x) :
    (z ∈ G.adj x → ∀ y ∈ G.adj x, z ∉ G.adj y) ∧
    (z ∉ G.adj x → ∃ y, y ∈ G.adj x ∧ z ∈ G.adj y ∧
      ∀ w ∈ G.adj x, z ∈ G.adj w → w = y) := by
  have cover : ∀ u ∈ G.vertices, u ∈ ball G 2 x x := by
    intro u _
    obtain ⟨n, le, h⟩ := diam x u
    exact inBall (geodesic h h.2) le
  have size := rootExact hsym (equalityRegular hsym deg diam hd horder) 2 x
  rw [geomTwo hd, ← horder] at size
  have nd := (fullCover G.vertices (ball G 2 x x) G.distinct cover size.symm).1
  rw [ball, List.erase_of_not_mem (G.loopless x), List.nodup_cons] at nd
  have via : ∀ y, z ∈ G.adj y → z ∈ ball G 1 x y := by
    intro y e
    have walk : Forward G x y z 1 := .step e ne (.stay _ _)
    exact inBall walk (Nat.le_refl 1)
  constructor
  · intro hz y hy zy
    have start : z ∈ ball G 1 x z := inBall (.stay x z) (Nat.zero_le 1)
    have eq := sameBranch (G.adj x) (ball G 1 x) nd.2 hy hz (via y zy) start
    subst y
    exact G.loopless z zy
  · intro nonadj
    have h := cover z (G.complete z)
    rw [ball, List.erase_of_not_mem (G.loopless x), List.mem_cons] at h
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp (h.resolve_left ne)
    refine ⟨y, hy, ?_, fun w hw zw =>
      sameBranch (G.adj x) (ball G 1 x) nd.2 hw hy (via w zw) hz⟩
    have diff : z ≠ y := by
      intro e
      subst y
      exact nonadj hy
    rw [ball, List.mem_cons] at hz
    obtain ⟨w, hw, hwz⟩ := List.mem_flatMap.mp (hz.resolve_left diff)
    rw [ball, List.mem_singleton] at hwz
    subst w
    exact List.mem_of_mem_erase hw

end Counting

/-!
## Hoffman–Singleton arithmetic

For order 1+d², after removing the eigenvalue d, the two possible
eigenvalues are (-1 ± √(4d−3))/2. With multiplicities a,b their sum
of multiplicities is d² and trace zero gives
  (a-b) √(4d−3) = d(d-2).
Only the squared trace equation is used below. No spectral theorem or
real-number implementation is assumed inside this arithmetic argument.
-/

private theorem squareResidue {s a b : Nat} (sum : s ∣ a+b) (sq : s ∣ a*a) :
    s ∣ b*b := by
  have h := Nat.dvd_mul_left_of_dvd sum a
  rw [Nat.mul_add] at h
  have ab := (Nat.dvd_add_iff_right sq).mpr h
  have t := Nat.dvd_mul_right_of_dvd sum b
  rw [Nat.add_mul] at t
  exact (Nat.dvd_add_iff_right ab).mpr t

/-- Multiplying d(d-2) by 16 leaves residue -15 modulo 4d-3. -/
private theorem residue (d : Nat) (hd : 2 ≤ d) :
    (4*d-3) ∣ 16 * (d * (d-2)) + 15 := by
  let u := d - 2
  have du : d = u+2 := by
    unfold u
    omega
  have ds : 4*d-3 = 4*u + 5 := by omega
  change (4*d-3) ∣ 16 * (d*u) + 15
  rw [ds, du, Nat.mul_comm (u+2) u]
  refine ⟨4*u+3, ?_⟩
  rw [Nat.mul_add u u 2, Nat.mul_add 16, Nat.add_mul (4*u) 5,
    Nat.mul_add (4*u) (4*u) 3, Nat.mul_add 5,
    Nat.mul_mul_mul_comm 4 u 4 u]
  omega

theorem discriminantDivides {t : Nat} (hd : 2 ≤ d)
    (traceEq : (4*d-3) * (t*t) = (d*(d-2)) * (d*(d-2))) :
    (4*d-3) ∣ 225 := by
  have h : (4*d-3) ∣ (d*(d-2)) * (d*(d-2)) := ⟨t*t, traceEq.symm⟩
  change (4*d-3) ∣ 15*15
  refine squareResidue (residue d hd) ?_
  rw [Nat.mul_mul_mul_comm 16 (d*(d-2)) 16 (d*(d-2))]
  exact Nat.dvd_mul_left_of_dvd h _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem smallDivisors : ∀ i : Fin 58, 2 ≤ i.val → (4*i.val-3) ∣ 225 →
    i.val = 2 ∨ i.val = 3 ∨ i.val = 7 ∨ i.val = 12 ∨ i.val = 57 := by
  decide

/-- The divisibility test also admits degree 12. It would require an
integer whose square lies strictly between 17² and 18². -/
theorem hoffmanSingleton {t : Nat} (hd : 2 ≤ d)
    (traceEq : (4*d-3) * (t*t) = (d*(d-2)) * (d*(d-2))) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  have dvd := discriminantDivides hd traceEq
  have le : 4*d-3 ≤ 225 := Nat.le_of_dvd (by decide) dvd
  have casesD : d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 12 ∨ d = 57 :=
    smallDivisors ⟨d, by omega⟩ hd dvd
  have bad : d ≠ 12 := by
    intro eq
    subst d
    change 45 * (t*t) = 14400 at traceEq
    by_cases h : t ≤ 17
    · have bound : t*t ≤ 17*17 := Nat.mul_le_mul h h
      omega
    · have p : 18 ≤ t := by omega
      have bound : 18*18 ≤ t*t := Nat.mul_le_mul p p
      omega
  omega

/-- Application to integral eigenvalue multiplicities ordered a ≥ b. -/
theorem multiplicityObstruction {a b : Nat} (hd : 2 ≤ d)
    (count : a+b = d*d)
    (sqTrace : (4*d-3) * ((a-b)*(a-b)) =
      (a+b-2*d) * (a+b-2*d)) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  have h : a+b-2*d = d*(d-2) := by
    rw [count, Nat.mul_sub, Nat.mul_comm d 2]
  rw [h] at sqTrace
  exact hoffmanSingleton hd sqTrace

end MooreBounds
