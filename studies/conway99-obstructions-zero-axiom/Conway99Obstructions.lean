/-!
# Conway99Obstructions

Standalone (zero imports) Lean 4 formalization of exact facts about a
hypothetical `srg(99, 14, 1, 2)` (Conway's 99-graph problem, still open).

Part 1. Bose-Mesner algebra `span{I, A, J}` with `A^2 = 12 I - A + 2 J`,
        cleared eigenprojections, Laplacian pseudoinverse, resistances.
Part 2. Subconstituent Bijection Theorem for EVERY graph with lambda = 1,
        mu = 2 (abstract vertex type, no finiteness needed for the logic):
        local matching, label map onto/into non-edges, H1 per-label
        existence and uniqueness, H1 triangle apex, H2 triangles stay in
        Delta(v), automorphism equivariance of the label map.
Part 3. Arithmetic certificates: counts, Delta(v) spectrum traces, fixed
        subgraph law, prime screen (no prime p >= 13), exact survivor
        tables for p = 3, 5, 7, 11 and the involution count.
-/

set_option linter.unusedSectionVars false

namespace Conway99

/-! ## Part 1: Bose-Mesner algebra -/

/-- `(x, y, z)` represents `x I + y A + z J`. -/
structure BM where
  i : Int
  a : Int
  j : Int
deriving DecidableEq, Repr

/-- Product using `A^2 = 12 I - A + 2 J`, `AJ = JA = 14 J`, `J^2 = 99 J`. -/
def BM.mul (p q : BM) : BM :=
  { i := p.i * q.i + 12 * p.a * q.a
    a := p.i * q.a + p.a * q.i - p.a * q.a
    j := p.i * q.j + p.j * q.i + 2 * p.a * q.a + 14 * p.a * q.j
         + 14 * p.j * q.a + 99 * p.j * q.j }

def BM.add (p q : BM) : BM := ⟨p.i + q.i, p.a + q.a, p.j + q.j⟩
def BM.smul (c : Int) (p : BM) : BM := ⟨c * p.i, c * p.a, c * p.j⟩
/-- trace: `tr I = 99`, `tr A = 0`, `tr J = 99`. -/
def BM.tr (p : BM) : Int := 99 * p.i + 99 * p.j

def I : BM := ⟨1, 0, 0⟩
def A : BM := ⟨0, 1, 0⟩
def J : BM := ⟨0, 0, 1⟩
def Z : BM := ⟨0, 0, 0⟩
/-- `77 E_3 = 44 I + 11 A - 2 J`. -/
def P3 : BM := ⟨44, 11, -2⟩
/-- `63 E_{-4} = 27 I - 9 A + J` (the guess `77 E_{-4} = 33 I - 11 A - 2 J`
is false; the true J-coefficient of `77 E_{-4}` is `11/9`). -/
def Q4 : BM := ⟨27, -9, 1⟩

theorem srg_identity : (A.mul A).add (A.add (I.smul (-12))) = J.smul 2 := by decide
theorem P3_idem : P3.mul P3 = P3.smul 77 := by decide
theorem Q4_idem : Q4.mul Q4 = Q4.smul 63 := by decide
theorem P3_Q4_orth : P3.mul Q4 = Z := by decide
theorem P3_J_orth : P3.mul J = Z := by decide
theorem Q4_J_orth : Q4.mul J = Z := by decide
theorem A_P3 : A.mul P3 = P3.smul 3 := by decide
theorem A_Q4 : A.mul Q4 = Q4.smul (-4) := by decide
theorem resolution : (P3.smul 63).add ((Q4.smul 77).add (J.smul 49)) = I.smul 4851 := by decide
theorem mult_54 : P3.tr = 77 * 54 := by decide
theorem mult_44 : Q4.tr = 63 * 44 := by decide
/-- Eigenprojection integrality (character values): for an automorphism with
`f0` fixed points and `f1` vertices `x` adjacent to their image,
`tr(P E_3) = (f1 + 4 f0 - 18)/7` and `tr(P E_{-4}) = (3 f0 - f1 + 11)/7`.
These are the coefficient readouts of `693 E_3 = 99 A + 396 I - 18 J` and
`693 E_{-4} = 297 I - 99 A + 11 J`, divided by 99. -/
theorem char_coeffs : P3.smul 9 = ⟨396, 99, -18⟩ ∧ Q4.smul 11 = ⟨297, -99, 11⟩ := by decide

/-- Laplacian `L = 14 I - A`, pseudoinverse `19602 L^+ = 1485 I + 99 A - 29 J`. -/
def L : BM := ⟨14, -1, 0⟩
def Lplus19602 : BM := ⟨1485, 99, -29⟩
theorem laplacian_pinv : L.mul Lplus19602 = ⟨19602, 0, -198⟩ := by decide
theorem laplacian_pinv_J : Lplus19602.mul J = Z := by decide
/-- `19602 R_adj = 2(1485-29) - 2(99-29) = 2772`, i.e. `R_adj = 14/99`;
`19602 R_nonadj = 2970`, i.e. `R_nonadj = 5/33`. -/
theorem resistances :
    2 * (1485 + (-29)) - 2 * (99 + (-29)) = (2772 : Int) ∧ 2772 * 99 = 14 * (19602 : Int) ∧
    2 * (1485 + (-29)) - 2 * (-29) = (2970 : Int) ∧ 2970 * 33 = 5 * (19602 : Int) := by decide
/-- Foster: `693 * (14/99) = 98`; Kirchhoff index
`693 * 14/99 + 4158 * 5/33 = 728 = 99 (54/11 + 44/18)`. -/
theorem foster_kirchhoff :
    693 * 14 = 98 * 99 ∧ 693 * 14 * 33 + 4158 * 5 * 99 = 728 * 99 * 33 ∧
    99 * (54 * 18 + 44 * 11) = 728 * 11 * 18 := by decide

/-- Spectral moments `tr A^m = 14^m + 54 * 3^m + 44 (-4)^m` and the
closed-form subgraph counts. -/
def trA (m : Nat) : Int := 14 ^ m + 54 * 3 ^ m + 44 * (-4) ^ m
theorem moments :
    trA 2 = 1386 ∧ trA 3 = 1386 ∧ trA 4 = 54054 ∧ trA 5 = 505890 ∧
    trA 3 = 6 * 231 ∧
    trA 4 = 8 * 2079 + 2 * 693 + 4 * 99 * 91 ∧
    trA 5 = 10 * 41580 + 30 * 231 + 10 * 99 * 7 * 12 := by decide

/-! ## Part 2: Subconstituent Bijection Theorem (all lambda=1, mu=2 graphs) -/

/-- A graph in which every edge has exactly one common neighbour and every
non-adjacent pair of distinct vertices has exactly two. -/
structure LM12 (V : Type) where
  adj : V → V → Bool
  symm : ∀ x y, adj x y = adj y x
  irrefl : ∀ x, adj x x = false
  lam_ex : ∀ x y, adj x y = true → ∃ z, adj x z = true ∧ adj y z = true
  lam_uniq : ∀ x y z w, adj x y = true → adj x z = true → adj y z = true →
    adj x w = true → adj y w = true → z = w
  mu_ex : ∀ x y, x ≠ y → adj x y = false →
    ∃ z w, z ≠ w ∧ adj x z = true ∧ adj y z = true ∧ adj x w = true ∧ adj y w = true
  mu_le : ∀ x y z1 z2 z3, x ≠ y → adj x y = false →
    adj x z1 = true → adj y z1 = true → adj x z2 = true → adj y z2 = true →
    adj x z3 = true → adj y z3 = true → z1 = z2 ∨ z1 = z3 ∨ z2 = z3

variable {V : Type} [DecidableEq V] (G : LM12 V)

theorem bfalse {b : Bool} (h1 : b = false) (h2 : b = true) : False := by
  cases h1; cases h2

theorem ne_of_adj {x y : V} (h : G.adj x y = true) : x ≠ y := by
  intro e; cases e; exact bfalse (G.irrefl x) h

/-- Gamma(v) is a perfect matching: each neighbour `a` of `v` has a mate. -/
theorem local_mate_exists (v a : V) (h : G.adj v a = true) :
    ∃ b, G.adj v b = true ∧ G.adj a b = true := G.lam_ex v a h

/-- ... and the mate is unique (Gamma(v) is 1-regular, i.e. 7 K2). -/
theorem local_mate_unique (v a b c : V) (ha : G.adj v a = true)
    (hb : G.adj v b = true) (hab : G.adj a b = true)
    (hc : G.adj v c = true) (hac : G.adj a c = true) : b = c :=
  G.lam_uniq v a b c ha hb hab hc hac

/-- Delta(v) membership. -/
def inDelta (v u : V) : Prop := u ≠ v ∧ G.adj u v = false

/-- The two labels of a Delta-vertex are non-adjacent in Gamma(v). -/
theorem labels_nonadjacent (v u a b : V) (hu : inDelta G v u)
    (ha : G.adj v a = true) (hb : G.adj v b = true)
    (hua : G.adj u a = true) (hub : G.adj u b = true) : G.adj a b = false := by
  cases h : G.adj a b with
  | false => rfl
  | true =>
    have e : v = u := G.lam_uniq a b v u h
      (by rw [G.symm]; exact ha) (by rw [G.symm]; exact hb)
      (by rw [G.symm]; exact hua) (by rw [G.symm]; exact hub)
    exact absurd e.symm hu.1

/-- Every Delta-vertex has two distinct labels in Gamma(v). -/
theorem two_labels (v u : V) (hu : inDelta G v u) :
    ∃ a b, a ≠ b ∧ G.adj v a = true ∧ G.adj u a = true ∧
      G.adj v b = true ∧ G.adj u b = true := by
  have hvu : v ≠ u := fun e => hu.1 e.symm
  have hn : G.adj v u = false := by rw [G.symm]; exact hu.2
  obtain ⟨z, w, hzw, h1, h2, h3, h4⟩ := G.mu_ex v u hvu hn
  exact ⟨z, w, hzw, h1, h2, h3, h4⟩

/-- ... and at most two (any three labels contain a repetition). -/
theorem at_most_two_labels (v u a b c : V) (hu : inDelta G v u)
    (ha : G.adj v a = true) (hua : G.adj u a = true)
    (hb : G.adj v b = true) (hub : G.adj u b = true)
    (hc : G.adj v c = true) (huc : G.adj u c = true) : a = b ∨ a = c ∨ b = c := by
  have hvu : v ≠ u := fun e => hu.1 e.symm
  have hn : G.adj v u = false := by rw [G.symm]; exact hu.2
  exact G.mu_le v u a b c hvu hn ha hua hb hub hc huc

/-- Injectivity of the label map `Delta(v) -> non-edges of Gamma(v)`. -/
theorem label_map_injective (v a b u w : V) (hab : a ≠ b) (habn : G.adj a b = false)
    (hu : inDelta G v u) (hw : inDelta G v w)
    (ha : G.adj a v = true) (hb : G.adj b v = true)
    (hua : G.adj a u = true) (hub : G.adj b u = true)
    (hwa : G.adj a w = true) (hwb : G.adj b w = true) : u = w := by
  rcases G.mu_le a b v u w hab habn ha hb hua hub hwa hwb with e | e | e
  · exact absurd e.symm hu.1
  · exact absurd e.symm hw.1
  · exact e

/-- Surjectivity of the label map: each non-edge `{a, b}` of Gamma(v) is the
label pair of some Delta-vertex. Hence `|Delta(v)| = C(14,2) - 7 = 84`. -/
theorem label_map_surjective (v a b : V) (hab : a ≠ b) (habn : G.adj a b = false)
    (ha : G.adj v a = true) (hb : G.adj v b = true) :
    ∃ u, inDelta G v u ∧ G.adj u a = true ∧ G.adj u b = true := by
  obtain ⟨z, w, hzw, h1, h2, h3, h4⟩ := G.mu_ex a b hab habn
  have pick : ∀ u, u ≠ v → G.adj a u = true → G.adj b u = true →
      ∃ u, inDelta G v u ∧ G.adj u a = true ∧ G.adj u b = true := by
    intro u huv hau hbu
    refine ⟨u, ⟨huv, ?_⟩, by rw [G.symm]; exact hau, by rw [G.symm]; exact hbu⟩
    cases h : G.adj u v with
    | false => rfl
    | true =>
      have e : a = b := G.lam_uniq v u a b (by rw [G.symm]; exact h) ha
        (by rw [G.symm]; exact hau) hb (by rw [G.symm]; exact hbu)
      exact absurd e hab
  match decEq z v with
  | isTrue e =>
    have hwv : w ≠ v := fun e2 => hzw (e.trans e2.symm)
    exact pick w hwv h3 h4
  | isFalse hzv => exact pick z hzv h1 h2

/-- H1 law (existence): for each label `a` of `u in Delta(v)` (other label
`b`) there is a Delta-neighbour `w` of `u` carrying label `a` but not `b`. -/
theorem h1_exists (v u a b : V) (hu : inDelta G v u) (hab : a ≠ b)
    (ha : G.adj v a = true) (hb : G.adj v b = true)
    (hua : G.adj u a = true) (hub : G.adj u b = true) :
    ∃ w, G.adj u w = true ∧ G.adj a w = true ∧ inDelta G v w ∧ G.adj w b = false := by
  obtain ⟨w, haw, huw⟩ := G.lam_ex a u (by rw [G.symm]; exact hua)
  have habn := labels_nonadjacent G v u a b hu ha hb hua hub
  have hwv : w ≠ v := by
    intro e; cases e; exact bfalse hu.2 huw
  have hwD : G.adj w v = false := by
    cases h : G.adj w v with
    | false => rfl
    | true =>
      rcases at_most_two_labels G v u a b w hu ha hua hb hub
        (by rw [G.symm]; exact h) huw with e | e | e
      · exact absurd e hab
      · cases e; exact (bfalse (G.irrefl a) haw).elim
      · cases e; exact (bfalse habn haw).elim
  refine ⟨w, huw, haw, ⟨hwv, hwD⟩, ?_⟩
  cases h : G.adj w b with
  | false => rfl
  | true =>
    have e : u = w := label_map_injective G v a b u w hab habn hu ⟨hwv, hwD⟩
      (by rw [G.symm]; exact ha) (by rw [G.symm]; exact hb)
      (by rw [G.symm]; exact hua) (by rw [G.symm]; exact hub)
      haw (by rw [G.symm]; exact h)
    cases e; exact (bfalse (G.irrefl u) huw).elim

/-- H1 law (uniqueness): at most one Delta-neighbour of `u` per label.
With `h1_exists` this gives exactly 2 H1-neighbours and `12 - 2 = 10`
H2-neighbours (disjoint labels). -/
theorem h1_unique (u a w w' : V) (hua : G.adj u a = true)
    (huw : G.adj u w = true) (haw : G.adj a w = true)
    (huw' : G.adj u w' = true) (haw' : G.adj a w' = true) : w = w' :=
  G.lam_uniq a u w w' (by rw [G.symm]; exact hua) haw huw haw' huw'

/-- H1 triangle apex: the unique triangle on an H1-edge `uw` sharing label
`a` is `{u, w, a}`; consequently H1 is triangle-free and H1-edges lie in
no triangle inside Delta(v). -/
theorem h1_apex (u w a z : V) (huw : G.adj u w = true)
    (hua : G.adj u a = true) (hwa : G.adj w a = true)
    (huz : G.adj u z = true) (hwz : G.adj w z = true) : a = z :=
  G.lam_uniq u w a z huw hua hwa huz hwz

theorem h1_triangle_free (v u w x a : V) (hx : inDelta G v x) (ha : G.adj v a = true)
    (huw : G.adj u w = true) (hua : G.adj u a = true) (hwa : G.adj w a = true)
    (hux : G.adj u x = true) (hwx : G.adj w x = true) : False := by
  have e := h1_apex G u w a x huw hua hwa hux hwx
  cases e
  exact bfalse hx.2 (by rw [G.symm]; exact ha)

/-- H2 law: if `u, w in Delta(v)` are adjacent with no common label, the
apex of their unique triangle also lies in Delta(v). So the 420 H2-edges
split into 140 edge-disjoint triangles inside Delta(v). -/
theorem h2_apex_in_delta (v u w z : V) (hu : inDelta G v u)
    (nolab : ∀ c, G.adj v c = true → G.adj u c = true → G.adj w c = false)
    (huz : G.adj u z = true) (hwz : G.adj w z = true) : inDelta G v z := by
  have hzv : z ≠ v := by intro e; cases e; exact bfalse hu.2 huz
  refine ⟨hzv, ?_⟩
  cases h : G.adj z v with
  | false => rfl
  | true => exact (bfalse (nolab z (by rw [G.symm]; exact h) huz) hwz).elim

/-- Equivariance of the label bijection: an automorphism fixing `v` and both
labels of `u in Delta(v)` fixes `u`. This is the engine of the fixed
subgraph law `f0 = 1 + 2 e^2` for automorphisms of odd order. -/
theorem fix_of_labels_fixed (σ : V → V)
    (hσ : ∀ x y, G.adj (σ x) (σ y) = G.adj x y) (v u a b : V)
    (hv : σ v = v) (ha' : σ a = a) (hb' : σ b = b) (hu : inDelta G v u) (hab : a ≠ b)
    (ha : G.adj v a = true) (hb : G.adj v b = true)
    (hua : G.adj u a = true) (hub : G.adj u b = true)
    (hinj : ∀ x y, σ x = σ y → x = y) : σ u = u := by
  have habn := labels_nonadjacent G v u a b hu ha hb hua hub
  have hσu : inDelta G v (σ u) := by
    refine ⟨fun e => hu.1 (hinj u v (e.trans hv.symm)), ?_⟩
    have := hσ u v; rw [hv] at this; rw [this]; exact hu.2
  have k1 : G.adj a (σ u) = true := by
    have := hσ a u; rw [ha'] at this; rw [this, G.symm]; exact hua
  have k2 : G.adj b (σ u) = true := by
    have := hσ b u; rw [hb'] at this; rw [this, G.symm]; exact hub
  exact label_map_injective G v a b (σ u) u hab habn hσu hu
    (by rw [G.symm]; exact ha) (by rw [G.symm]; exact hb) k1 k2
    (by rw [G.symm]; exact hua) (by rw [G.symm]; exact hub)

/-! ## Part 3: Arithmetic certificates -/

/-- `|Delta(v)| = 99 - 1 - 14 = 84 = C(14,2) - 7`; Delta edge split
`504 = 84 (H1) + 420 (H2)`, `420 = 3 * 140`; triangle split
`231 = 7 + 0 + 84 + 140`; 2-path identity `12 * 11 = 10 + 20 + 2 * 51`;
label law `2*1 + 2*1 + 10*2 = 24 = 2 * 12`. -/
theorem counts :
    99 - 1 - 14 = 84 ∧ 14 * 13 / 2 - 7 = 84 ∧ 84 * 12 / 2 = 504 ∧
    84 * 2 / 2 + 84 * 10 / 2 = 504 ∧ 84 * 10 / 2 = 3 * 140 ∧
    7 + 0 + 14 * 6 + 140 = 231 ∧ 12 * 11 = 10 * 1 + 20 * 1 + 51 * 2 ∧
    2 * 1 + 2 * 1 + 10 * 2 = 2 * 12 ∧ 14 * 6 = 84 := by decide

/-- Exact spectrum of Delta(v): `12^1 3^40 0^7 (-2)^6 (-4)^30` matches the
trace identities `tr C^0..3 = 84, 0, 1008, 6*140`, and is forced by
`N N^T = J - B + 11 I` and `N C = 2J - N - BN` (multiplicities solved from
`a + b = 70`, `3a = 4b`). -/
def specD : List (Int × Nat) := [(12, 1), (3, 40), (0, 7), (-2, 6), (-4, 30)]
def trD (m : Nat) : Int := (specD.map fun (e, c) => (c : Int) * e ^ m).foldl (· + ·) 0
theorem delta_spectrum :
    trD 0 = 84 ∧ trD 1 = 0 ∧ trD 2 = 84 * 12 ∧ trD 3 = 6 * 140 ∧
    (40 + 30 = 70 ∧ 3 * 40 = 4 * 30) ∧ (40 = 54 - 14 ∧ 30 = 44 - 14) := by decide

/-- Fixed-subgraph law for an odd-order automorphism fixing `x` and fixing
`e` of the 7 edges of Gamma(x): `1 + 2e + (C(2e,2) - e) = 1 + 2 e^2`. -/
theorem fix_count : ∀ e, e < 8 → 1 + 2 * e + ((2 * e) * (2 * e - 1) / 2 - e) = 1 + 2 * e * e := by
  decide

def isSq (n : Nat) : Bool := (List.range (n + 1)).any fun r => r * r == n
/-- `srg(1+2e^2, 2e, 1, 2)` is infeasible for `e = 3..6`: discriminant
`8e - 7` is not a square for `e = 3, 5, 6`, and for `e = 4` (srg(33,8,1,2))
the multiplicity `(32 + 16/5)/2` is not integral. So Fix(g) is K1, K3,
srg(9,4,1,2), or everything. -/
theorem fix_srg_infeasible :
    isSq 17 = false ∧ isSq 33 = false ∧ isSq 41 = false ∧ isSq 25 = true ∧
    16 % 5 ≠ 0 := by decide

def isPrime (p : Nat) : Bool := p ≥ 2 && (List.range p).all fun d => d < 2 || p % d != 0

/-- No prime `p >= 13` divides `|Aut(G)|`: `99 mod p != 0` so `g` fixes some
`x`; then `7 - e = 0 mod p` forces `e = 7` (all of Gamma(x) fixed), and by
`fix_of_labels_fixed` all of Delta(x) is fixed, so `g = 1`. Primes
`p > 99` cannot have orbits at all. -/
theorem no_large_prime :
    ∀ p, p < 100 → isPrime p = true → 13 ≤ p →
      99 % p ≠ 0 ∧ ∀ e, e < 7 → (7 - e) % p ≠ 0 := by decide

/-- Axiom-free integer helpers (core `Int` division pulls in `propext`). -/
def nnDvd (x : Int) (p : Nat) : Bool :=
  match x with
  | .ofNat n => n % p == 0
  | .negSucc _ => false

def dvd7 (x : Int) : Bool :=
  match x with
  | .ofNat n => n % 7 == 0
  | .negSucc n => (n + 1) % 7 == 0

def div7 (x : Int) : Int :=
  match x with
  | .ofNat n => .ofNat (n / 7)
  | .negSucc n => -(.ofNat ((n + 1) / 7))

/-- Prime-order character screen: both multiplicities of the restriction of
a rational character with values `dim` (at 1) and `chi` (at g) to `<g>`
are non-negative integers. -/
def mulOk (p : Nat) (dim chi : Int) : Bool :=
  nnDvd (dim + ((p : Int) - 1) * chi) p && nnDvd (dim - chi) p

def charOk (p : Nat) (f0 f1 : Nat) : Bool :=
  let n3 : Int := (f1 : Int) + 4 * f0 - 18
  let n4 : Int := 3 * (f0 : Int) - f1 + 11
  dvd7 n3 && dvd7 n4 && mulOk p 54 (div7 n3) && mulOk p 44 (div7 n4) &&
  mulOk p 99 f0

def oddLaw (p : Nat) (f0 : Nat) : Bool :=
  f0 == 0 || (List.range 3).any fun e => (7 - e) % p == 0 && f0 == 1 + 2 * e * e

def screenOdd (p : Nat) : List (Nat × Nat) :=
  (List.range 99).flatMap fun f0 => (List.range 100).filterMap fun f1 =>
    if oddLaw p f0 && decide (f0 + f1 ≤ 99) && f1 % p == 0 && charOk p f0 f1
    then some (f0, f1) else none

theorem screen_p11 : screenOdd 11 = [(0, 11)] := by decide +kernel
theorem screen_p7 : screenOdd 7 = [(1, 0), (1, 49)] := by decide +kernel
theorem screen_p5 : screenOdd 5 = [(9, 10), (9, 45), (9, 80)] := by decide +kernel
theorem screen_p3 : screenOdd 3 =
    [(0, 18), (0, 39), (0, 60), (0, 81), (3, 6), (3, 27), (3, 48), (3, 69), (3, 90)] := by
  decide +kernel

/-- Involution law: `e1` fixed edges, `e2` flipped edges, `e3` swapped edge
pairs of Gamma(x), `e1 + e2 + 2 e3 = 7`; `f0 = 1 + 2 e1^2 + 2 e3`, `f1 >= 2 e2`. -/
def invLaw (f0 f1 : Nat) : Bool :=
  (List.range 8).any fun e1 => (List.range 4).any fun e3 =>
    decide (e1 + 2 * e3 ≤ 7) && f0 == 1 + 2 * e1 * e1 + 2 * e3 &&
    decide (2 * (7 - e1 - 2 * e3) ≤ f1)

def screenInv : List (Nat × Nat) :=
  (List.range 99).flatMap fun f0 => (List.range 100).filterMap fun f1 =>
    if invLaw f0 f1 && decide (f0 + f1 ≤ 99) && f1 % 2 == 0 && charOk 2 f0 f1
    then some (f0, f1) else none

theorem screen_inv_count : screenInv.length = 78 := by decide +kernel

end Conway99

/-! ## Axiom audit -/

/-- info: 'Conway99.srg_identity' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.srg_identity
/-- info: 'Conway99.P3_idem' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.P3_idem
/-- info: 'Conway99.Q4_idem' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.Q4_idem
/-- info: 'Conway99.P3_Q4_orth' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.P3_Q4_orth
/-- info: 'Conway99.resolution' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.resolution
/-- info: 'Conway99.A_P3' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.A_P3
/-- info: 'Conway99.A_Q4' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.A_Q4
/-- info: 'Conway99.mult_54' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.mult_54
/-- info: 'Conway99.mult_44' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.mult_44
/-- info: 'Conway99.char_coeffs' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.char_coeffs
/-- info: 'Conway99.laplacian_pinv' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.laplacian_pinv
/-- info: 'Conway99.resistances' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.resistances
/-- info: 'Conway99.foster_kirchhoff' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.foster_kirchhoff
/-- info: 'Conway99.moments' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.moments
/-- info: 'Conway99.local_mate_unique' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.local_mate_unique
/-- info: 'Conway99.labels_nonadjacent' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.labels_nonadjacent
/-- info: 'Conway99.two_labels' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.two_labels
/-- info: 'Conway99.at_most_two_labels' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.at_most_two_labels
/-- info: 'Conway99.label_map_injective' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.label_map_injective
/-- info: 'Conway99.label_map_surjective' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.label_map_surjective
/-- info: 'Conway99.h1_exists' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.h1_exists
/-- info: 'Conway99.h1_unique' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.h1_unique
/-- info: 'Conway99.h1_triangle_free' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.h1_triangle_free
/-- info: 'Conway99.h2_apex_in_delta' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.h2_apex_in_delta
/-- info: 'Conway99.fix_of_labels_fixed' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.fix_of_labels_fixed
/-- info: 'Conway99.counts' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.counts
/-- info: 'Conway99.delta_spectrum' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.delta_spectrum
/-- info: 'Conway99.fix_count' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.fix_count
/-- info: 'Conway99.fix_srg_infeasible' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.fix_srg_infeasible
/-- info: 'Conway99.no_large_prime' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.no_large_prime
/-- info: 'Conway99.screen_p11' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.screen_p11
/-- info: 'Conway99.screen_p7' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.screen_p7
/-- info: 'Conway99.screen_p5' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.screen_p5
/-- info: 'Conway99.screen_p3' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.screen_p3
/-- info: 'Conway99.screen_inv_count' does not depend on any axioms -/
#guard_msgs in #print axioms Conway99.screen_inv_count

/-- info: 'Conway99.P3_J_orth' does not depend on any axioms -/
#guard_msgs in
#print axioms Conway99.P3_J_orth

/-- info: 'Conway99.Q4_J_orth' does not depend on any axioms -/
#guard_msgs in
#print axioms Conway99.Q4_J_orth

/-- info: 'Conway99.laplacian_pinv_J' does not depend on any axioms -/
#guard_msgs in
#print axioms Conway99.laplacian_pinv_J

/-- info: 'Conway99.bfalse' does not depend on any axioms -/
#guard_msgs in
#print axioms Conway99.bfalse

/-- info: 'Conway99.ne_of_adj' does not depend on any axioms -/
#guard_msgs in
#print axioms Conway99.ne_of_adj

/-- info: 'Conway99.local_mate_exists' does not depend on any axioms -/
#guard_msgs in
#print axioms Conway99.local_mate_exists

/-- info: 'Conway99.h1_apex' does not depend on any axioms -/
#guard_msgs in
#print axioms Conway99.h1_apex
