import Mathlib

namespace OAI

noncomputable section

namespace Problem348

abbrev BinaryMatrix (n : ℕ) := Fin n → Fin n → Bool

abbrev IncreasingMap (k n : ℕ) := {f : Fin k → Fin n // StrictMono f}

def orderedCopies {k n : ℕ} (H : BinaryMatrix k) (A : BinaryMatrix n) :
    Finset (IncreasingMap k n × IncreasingMap k n) := by
  classical
  exact Finset.univ.filter (fun rc =>
    ∀ i j, A ((rc.1).val i) ((rc.2).val j) = H i j)

def copyCount {k n : ℕ} (H : BinaryMatrix k) (A : BinaryMatrix n) : ℕ :=
  (orderedCopies H A).card

def HFree {k n : ℕ} (H : BinaryMatrix k) (A : BinaryMatrix n) : Prop :=
  copyCount H A = 0

def hammingDistance {n : ℕ} (A B : BinaryMatrix n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun rc : Fin n × Fin n =>
    A rc.1 rc.2 ≠ B rc.1 rc.2)).card

def etaBit (a b : ℕ) : Bool :=
  decide (((a / (2 ^ (5 - b))) % 2) = 1)

def anchor64 (u v : Fin 64) : Bool :=
  if 32 ≤ u.val ∧ 59 ≤ v.val then
    etaBit (u.val - 32) (v.val - 58)
  else
    decide (u.val ≠ v.val)

def fixedH : BinaryMatrix 66 := fun u v =>
  if hu : u.val < 64 then
    if hv : v.val < 64 then
      anchor64 ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else
      decide ((v.val = 64 ∧ u.val = 0) ∨
        (v.val = 65 ∧ u.val = 1))
  else
    if v.val < 64 then
      decide ((u.val = 64 ∧ v.val = 0) ∨
        (u.val = 65 ∧ v.val = 1))
    else
      decide (u.val = 65 ∨ v.val = 64)

def fixedMinEdits {n : ℕ} (A : BinaryMatrix n) : ℕ := by
  classical
  exact
    (Finset.univ.image (fun B : BinaryMatrix n =>
      if HFree fixedH B then hammingDistance A B else n * n + 1)).min'
      (by simp)

def fixedDistance {n : ℕ} (A : BinaryMatrix n) : ℝ :=
  (fixedMinEdits A : ℝ) / ((n : ℝ) ^ 2)

/-!
uncompiled_source. Independent replacement for upstream MatrixRemoval.
The two signed trees are laid out as one chain, from the positive root
through a shared leaf layer to the negative root. We give each transition
its own dummy block. We only count copies up to a missing row index.
-/

namespace Chain

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def width (h : ℕ) : ℕ := (516 * h + 2) * 2 ^ h
abbrev Offset (h : ℕ) := Fin (2 ^ h)
abbrev Pos (h : ℕ) := Fin (516 * h + 2) × Offset h

variable {h : ℕ}

def tag (x : Pos h) := x.1.val
def anc (x : Pos h) : Prop := tag x < 512 * h
def mode (x : Pos h) := tag x / 64
def slot (x : Pos h) := tag x % 64
def layer (x : Pos h) := (tag x - 512 * h) / 2
def dummy (x : Pos h) : Prop := (tag x - 512 * h) % 2 = 1

lemma layer_le (x : Pos h) : layer x ≤ 2*h := by
  unfold layer tag
  omega

def unit (h i : ℕ) : ℕ := 2 ^ (h - i + (i - h))
def node (h i x : ℕ) := x / unit h i
def idx (x : Pos h) := node h (layer x) x.2.val
def high (h i : ℕ) := if i < h then i+1 else i
def low (h i : ℕ) := if i < h then i else i+1

lemma unit_pos (h i : ℕ) : 0 < unit h i := by unfold unit; positivity

lemma unit_step (h i : ℕ) :
    unit h (low h i) = unit h (high h i) * 2 := by
  unfold unit
  rw [← pow_succ]
  congr 1
  unfold low high
  split_ifs <;> omega

lemma node_step (h i z : ℕ) :
    node h (low h i) z = node h (high h i) z / 2 := by
  unfold node
  rw [unit_step, Nat.div_div_eq_div_mul]

def rightEdge (h i x : ℕ) := (node h i x + 1) * unit h i
def leftEdge (h i x : ℕ) := node h i x * unit h i + 1

lemma crossRight (h i x y : ℕ) :
    rightEdge h (high h i) x ≤ rightEdge h (low h i) y ↔
    node h (high h i) x / 2 ≤ node h (low h i) y := by
  unfold rightEdge
  rw [unit_step, Nat.mul_comm (unit h (high h i)) 2, ← Nat.mul_assoc]
  constructor
  · intro e
    have := Nat.le_of_mul_le_mul_right e (unit_pos h (high h i))
    omega
  · intro e
    exact Nat.mul_le_mul_right _ (by omega)

lemma crossLeft (h i x y : ℕ) :
    leftEdge h (low h i) y ≤ leftEdge h (high h i) x ↔
    node h (low h i) y ≤ node h (high h i) x / 2 := by
  unfold leftEdge
  rw [unit_step, Nat.mul_comm (unit h (high h i)) 2, ← Nat.mul_assoc,
    Nat.add_le_add_iff_right]
  constructor
  · intro e
    have := Nat.le_of_mul_le_mul_right e (unit_pos h (high h i))
    omega
  · intro e
    exact Nat.mul_le_mul_right _ (by omega)

/-- On rows the left child precedes its parent in the first half.
On columns the parent precedes both children. The orders reverse at the leaf. -/
def edge (r : Bool) (h i x : ℕ) :=
  if i < h then
    if r then rightEdge h i x else leftEdge h i x
  else
    if r then leftEdge h i x else rightEdge h i x

lemma edge_succ (r : Bool) (h i x : ℕ) (hi : i < h) :
    edge r h (i+1) x =
      if r then rightEdge h (i+1) x else leftEdge h (i+1) x := by
  by_cases e : i+1 = h
  · rw [e]
    simp [edge, rightEdge, leftEdge, unit]
  · simp [edge, show i+1 < h by omega]

open Classical in
def band (r : Bool) (x : Pos h) : ℕ :=
  if anc x then 0 else if dummy x then (if r then 3 else 1) else 2

open Classical in
def major (r : Bool) (x : Pos h) :=
  if anc x then tag x else edge r h (layer x) x.2.val

def minor (r : Bool) (x : Pos h) := if r then 2*h-layer x else layer x

def key (r : Bool) (x : Pos h) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ Fin (Fintype.card (Pos h)) :=
  toLex (band r x, toLex (major r x, toLex (minor r x, Fintype.equivFin _ x)))

lemma key_inj (r : Bool) : Function.Injective (key (h := h) r) := by
  intro x y e
  apply (Fintype.equivFin (Pos h)).injective
  exact congrArg (fun t : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ Fin (Fintype.card (Pos h)) =>
    (ofLex (ofLex (ofLex t).2).2).2) e

lemma layout (r : Bool) : ∃ p : Pos h ≃ Fin (width h),
    ∀ x y, p x < p y ↔ key r x < key r y := by
  have hc : Fintype.card (Pos h) = width h := by
    simp [Pos, Offset, width]
  letI : LinearOrder (Pos h) := LinearOrder.lift' (key r) (key_inj r)
  let e := (Fintype.orderIsoFinOfCardEq (Pos h) hc).symm
  exact ⟨e.toEquiv, fun x y => e.lt_iff_lt⟩

def atPos (r : Bool) : Pos h ≃ Fin (width h) := (layout r).choose

lemma before (r : Bool) (x y : Pos h) :
    atPos r x < atPos r y ↔
      band r x < band r y ∨ band r x = band r y ∧
      (major r x < major r y ∨ major r x = major r y ∧
      (minor r x < minor r y ∨ minor r x = minor r y ∧
       Fintype.equivFin _ x < Fintype.equivFin _ y)) := by
  unfold atPos
  rw [(layout r).choose_spec x y]
  simp only [key, Prod.Lex.toLex_lt_toLex]

lemma anc_before (r : Bool) (x y : Pos h) (hx : anc x) (hy : ¬ anc y) :
    atPos r x < atPos r y := by
  apply (before r x y).2
  left
  cases r <;> by_cases e : dummy y <;> simp [band, hx, hy, e]

lemma earlier (r : Bool) (x y : Pos h) (e : atPos r x < atPos r y) (hy : anc y) :
    anc x := by
  by_contra hx
  exact (anc_before r y x hy hx).not_ge e.le

lemma tag_le (r : Bool) (x y : Pos h) (hx : anc x) (hy : anc y)
    (e : atPos r x < atPos r y) : tag x ≤ tag y := by
  have q := (before r x y).1 e
  simp [band, hx, hy, major] at q
  omega

lemma row_order (x y : Pos h)
    (hx : ¬ anc x) (hy : ¬ anc y) (dx : ¬ dummy x) (dy : ¬ dummy y)
    (i : ℕ) (ex : layer x = i+1) (ey : layer y = i) :
    atPos true x < atPos true y ↔
    if i < h then idx x / 2 ≤ idx y else idx x ≤ idx y / 2 := by
  have li := layer_le x
  have et : minor true x < minor true y := by simp [minor]; omega
  rw [before]
  simp [band, hx, hy, dx, dy, major, et, ← le_iff_lt_or_eq]
  unfold idx
  rw [ex, ey]
  by_cases hi : i < h
  · rw [edge_succ _ _ _ _ hi]
    simpa [edge, hi, high, low] using crossRight h i x.2.val y.2.val
  · simpa [edge, hi, high, low, show ¬ i+1 < h by omega] using
      crossLeft h i y.2.val x.2.val

lemma col_order (x y : Pos h)
    (hx : ¬ anc x) (hy : ¬ anc y) (dx : ¬ dummy x) (dy : ¬ dummy y)
    (i : ℕ) (ex : layer x = i) (ey : layer y = i+1) :
    atPos false x < atPos false y ↔
    if i < h then idx x ≤ idx y / 2 else idx x / 2 ≤ idx y := by
  have et : minor false x < minor false y := by simp [minor]; omega
  rw [before]
  simp [band, hx, hy, dx, dy, major, et, ← le_iff_lt_or_eq]
  unfold idx
  rw [ex, ey]
  by_cases hi : i < h
  · rw [edge_succ _ _ _ _ hi]
    simpa [edge, hi, high, low] using crossLeft h i y.2.val x.2.val
  · simpa [edge, hi, high, low, show ¬ i+1 < h by omega] using
      crossRight h i x.2.val y.2.val

/- Each group of four modes has two vertical modes (identical rules)
and two horizontal modes distinguished by parity. -/
def role (r : Bool) (u j : ℕ) (x : Pos h) : Prop :=
  let i := u / 4
  if u % 4 < 2 then
    if r then ¬ dummy x ∧ layer x = (if j = 0 then i+1 else i)
    else if j = 0 then dummy x ∧ layer x = i
    else ¬ dummy x ∧ layer x = low h i
  else
    if r then
      if j = 0 then ¬ dummy x ∧ layer x = high h i ∧ idx x % 2 = u % 2
      else dummy x ∧ layer x = i
    else
      ¬ dummy x ∧ layer x = (if j = 0 then i else i+1) ∧
        (layer x = high h i → idx x % 2 = u % 2)

open Classical in
def link (r : Bool) (a x : Pos h) : Bool :=
  decide (slot a < 2 ∧ role r (mode a) (slot a) x)

def diag (h i u v : ℕ) : Prop := if i ≤ h then u ≤ v else u < v

def branch (h i j u v : ℕ) : Prop :=
  if i = j then diag h i u v
  else if i = j+1 then j < h ∧ u / 2 ≤ v
  else if j = i+1 then h ≤ i ∧ u / 2 < v
  else False

open Classical in
def entry (x y : Pos h) : Bool :=
  if anc x then
    if anc y then
      if mode x = mode y then anchor64 ⟨slot x, by unfold slot; omega⟩
        ⟨slot y, by unfold slot; omega⟩
      else false
    else link false x y
  else if anc y then link true y x
  else decide (dummy x ∨ dummy y ∨ branch h (layer x) (layer y) (idx x) (idx y))

def host (h : ℕ) : BinaryMatrix (width h) :=
  fun i j => entry ((atPos true).symm i) ((atPos false).symm j)

lemma host_entry (x y : Pos h) :
    host h (atPos true x) (atPos false y) = entry x y := by
  simp [host]

/- Rigidity of the leading frame. Only the first forty diagonal zeros
are needed. In particular the bit code in the bottom right is untouched. -/

def view (r : Bool) (x y : Pos h) := if r then entry x y else entry y x
def req (r : Bool) (i j : Fin 66) := if r then fixedH i j else fixedH j i

structure Axis (r : Bool) (x y : Fin 66 → Pos h) : Prop where
  inc : StrictMono (fun i => atPos r (x i))
  hits : ∀ i j, view r (x i) (y j) = req r i j

def Head (x : Fin 66 → Pos h) (n : ℕ) : Prop :=
  ∀ i : Fin 66, i.val < n → anc (x i)

lemma small_req (r : Bool) (i j : Fin 66) (hi : i.val < 40) (hj : j.val < 40) :
    req r i j = decide (i.val ≠ j.val) := by
  have ei : i.val < 64 := by omega
  have ej : j.val < 64 := by omega
  have si : ¬ 59 ≤ i.val := by omega
  have sj : ¬ 59 ≤ j.val := by omega
  rw [Bool.eq_iff_iff]
  cases r <;> simp [req, fixedH, ei, ej, anchor64, si, sj, ne_comm]

lemma aux_req (r : Bool) (i j : Fin 66) (hi : i.val < 64) (hj : 64 ≤ j.val) :
    req r i j = decide (i.val = j.val - 64) := by
  have ei : i.val < 64 := by omega
  have ej : ¬ j.val < 64 := by omega
  have e : (j.val = 64 ∧ i.val = 0 ∨ j.val = 65 ∧ i.val = 1) ↔
      i.val = j.val - 64 := by omega
  rw [Bool.eq_iff_iff]
  cases r <;> simp [req, fixedH, ei, ej, e]

variable {r : Bool} {x y : Fin 66 → Pos h}

lemma Axis.off (H : Axis r x y) (i j : Fin 66)
    (hi : i.val < 40) (hj : j.val < 40) (he : i.val ≠ j.val) :
    view r (x i) (y j) = true := by
  rw [H.hits, small_req r i j hi hj]
  simp [he]

lemma Axis.zero (H : Axis r x y) (i : Fin 66) (hi : i.val < 40) :
    view r (x i) (y i) = false := by
  rw [H.hits, small_req r i i hi hi]
  simp

lemma Axis.late (H : Axis r x y) (h32 : ¬ anc (x 32))
    (i : Fin 66) (hi : 32 ≤ i.val) : ¬ anc (x i) := by
  rcases hi.eq_or_lt with e | e
  · rwa [show i = 32 by omega]
  · intro ai
    exact h32 (earlier r _ _ (H.inc (show (32 : Fin 66) < i by omega)) ai)

lemma outside (H : Axis true x y) (G : Axis false y x)
    (hx : ¬ anc (x 32)) (hy : ¬ anc (y 32)) : False := by
  have nd (i : Fin 66) (l : 32 ≤ i.val) (u : i.val < 40) :
      ¬ dummy (x i) ∧ ¬ dummy (y i) := by
    have z := H.zero i u
    simp [view, entry, H.late hx i l, G.late hy i l] at z
    exact ⟨z.1, z.2.1⟩
  have bit (i j : Fin 66) (li : 32 ≤ i.val) (ui : i.val < 40)
      (lj : 32 ≤ j.val) (uj : j.val < 40) (ne : i.val ≠ j.val) :
      branch h (layer (x i)) (layer (y j)) (idx (x i)) (idx (y j)) := by
    have z := H.off i j ui uj ne
    simpa [view, entry, H.late hx i li, G.late hy j lj, (nd i li ui).1, (nd j lj uj).2] using z
  have narrow (j : Fin 66) (lj : 33 ≤ j.val) (uj : j.val < 40) :
      layer (x 32) ≤ layer (y j) + 1 ∧ layer (y j) ≤ layer (x 32) + 1 := by
    have z := bit 32 j (by decide) (by decide) (by omega) uj (by omega)
    unfold branch at z
    split_ifs at z <;> omega
  have anti (i j : Fin 66) (li : 32 ≤ i.val) (ui : i.val < 40)
      (lj : 32 ≤ j.val) (uj : j.val < 40) (ne : i.val ≠ j.val)
      (e : layer (y i) = layer (y j)) : idx (y i) < idx (y j) := by
    have z := H.zero i ui
    have w := bit i j li ui lj uj ne
    simp [view, entry, H.late hx i li, G.late hy i li, (nd i li ui).1,
      (nd i li ui).2, e] at z
    unfold branch diag at w z
    split_ifs at w z <;> omega
  have sep (i j : Fin 66) (li : 32 ≤ i.val) (ui : i.val < 40)
      (lj : 32 ≤ j.val) (uj : j.val < 40) (ne : i.val ≠ j.val) :
      layer (y i) ≠ layer (y j) := by
    intro e
    exact (anti i j li ui lj uj ne e).not_ge (anti j i lj uj li ui (Ne.symm ne) e.symm).le
  have w1 := narrow 33 (by decide) (by decide)
  have w2 := narrow 34 (by decide) (by decide)
  have w3 := narrow 35 (by decide) (by decide)
  have w4 := narrow 36 (by decide) (by decide)
  have s3334 := sep 33 34 (by decide) (by decide) (by decide) (by decide) (by decide)
  have s3335 := sep 33 35 (by decide) (by decide) (by decide) (by decide) (by decide)
  have s3336 := sep 33 36 (by decide) (by decide) (by decide) (by decide) (by decide)
  have s3435 := sep 34 35 (by decide) (by decide) (by decide) (by decide) (by decide)
  have s3436 := sep 34 36 (by decide) (by decide) (by decide) (by decide) (by decide)
  have s3536 := sep 35 36 (by decide) (by decide) (by decide) (by decide) (by decide)
  omega

lemma view_eq_tag (r : Bool) (a b c : Pos h) (ha : anc a) (hb : anc b)
    (e : tag a = tag b) : view r a c = view r b c := by
  rw [Bool.eq_iff_iff]
  cases r <;> by_cases hc : anc c <;>
    simp [view, entry, ha, hb, hc, link, mode, slot, e]

lemma Axis.tags (H : Axis r x y) (i j : Fin 66) (u : j.val < 40)
    (lt : i.val < j.val) (ai : anc (x i)) (aj : anc (x j)) :
    tag (x i) < tag (x j) := by
  have ui : i.val < 40 := by omega
  refine lt_of_le_of_ne (tag_le r _ _ ai aj (H.inc (show i < j from lt))) ?_
  intro e
  have z := view_eq_tag r (x i) (x j) (y j) ai aj e
  rw [H.off i j ui u lt.ne, H.zero j u] at z
  contradiction

lemma gap (f : Fin 66 → ℕ) (i j : Fin 66) (le : i.val ≤ j.val)
    (mono : ∀ a b : Fin 66, i.val ≤ a.val → a.val < b.val → b.val ≤ j.val → f a < f b) :
    f i + j.val ≤ f j + i.val := by
  have step (n : ℕ) (hn : n < 66) (l : i.val ≤ n) (u : n ≤ j.val) :
      f i + n ≤ f ⟨n, hn⟩ + i.val := by
    induction n with
    | zero =>
      rw [show (⟨0, hn⟩ : Fin 66) = i by omega]
      omega
    | succ n ih =>
      by_cases en : n+1 = i.val
      · rw [show (⟨n+1, hn⟩ : Fin 66) = i by omega]
        omega
      · have hn' : n < 66 := by omega
        have prior := ih hn' (by omega) (by omega)
        have lt := mono ⟨n, hn'⟩ ⟨n+1, hn⟩ (by simp; omega) (by simp) u
        omega
  exact step j.val j.isLt le le_rfl

lemma support (r : Bool) (a z : Pos h) (ha : anc a) (hz : ¬ anc z)
    (bit : view r a z = true) :
    slot a < 2 ∧ mode a / 4 ≤ layer z ∧ layer z ≤ mode a / 4 + 1 := by
  have b : slot a < 2 ∧ role (!r) (mode a) (slot a) z := by
    cases r <;> simpa [view, entry, ha, hz, link] using bit
  refine ⟨b.1, ?_⟩
  have e := b.2
  simp only [role, high, low] at e
  split_ifs at e <;> omega

def tile (a : Pos h) := 2 * mode a + slot a

lemma Axis.force (H : Axis r x y) (ha : anc (x 32)) : Head y 5 := by
  intro j hj
  by_contra hbad
  have mem (i : Fin 66) (lo : 8 ≤ i.val) (up : i.val ≤ 31) :
      anc (x i) ∧ slot (x i) < 2 ∧ mode (x i) / 4 ≤ layer (y j) ∧
        layer (y j) ≤ mode (x i) / 4 + 1 := by
    have ai := earlier r _ _ (H.inc (show i < 32 by omega)) ha
    exact ⟨ai, support r _ _ ai hbad (H.off i j (by omega) (by omega) (by omega))⟩
  have lower := mem 8 (by decide) (by decide)
  have upper := mem 31 (by decide) (by decide)
  have g := gap (fun i => tile (x i)) 8 31 (by decide) (by
    intro i k l u m
    have mi := mem i l (by omega)
    have mk := mem k (by omega) m
    have e := H.tags i k (by omega) u mi.1 mk.1
    simp only [tile, slot, mode] at mi mk ⊢
    omega)
  simp only [tile] at g
  omega

lemma same_mode (r : Bool) (a b : Pos h) (ha : anc a) (hb : anc b)
    (eq : view r a b = true) : mode a = mode b := by
  by_contra e
  cases r <;> simp [view, entry, ha, hb, e, Ne.symm e] at eq

lemma Axis.lock (H : Axis r x y) (G : Axis (!r) y x)
    (hx : Head x 5) (hy : Head y 5) (i : Fin 66) (hi : i.val < 40) :
    anc (x i) ∧ mode (x i) = mode (y 4) := by
  have same (j : Fin 66) (u : j.val < 4) : mode (y j) = mode (x 4) :=
    same_mode _ _ _ (hy j (by omega)) (hx 4 (by decide))
      (G.off j 4 (by omega) (by decide) (by omega))
  have far (j : Fin 66) (l : 2 ≤ j.val) (u : j.val < 4) : 2 ≤ slot (y j) := by
    have t1 := G.tags 0 1 (by decide) (by decide) (hy 0 (by decide)) (hy 1 (by decide))
    have t2 := G.tags 1 j (by omega) (by omega) (hy 1 (by decide)) (hy j (by omega))
    have e1 := same 0 (by decide)
    have e2 := same 1 (by decide)
    have e3 := same j u
    unfold mode at e1 e2 e3
    unfold slot
    omega
  have tie : mode (x 4) = mode (y 4) := by
    have p := same_mode _ _ _ (hx 4 (by decide)) (hy 0 (by decide))
      (H.off 4 0 (by decide) (by decide) (by decide))
    have q := same_mode _ _ _ (hx 1 (by decide)) (hy 0 (by decide))
      (H.off 1 0 (by decide) (by decide) (by decide))
    have t := same_mode _ _ _ (hx 1 (by decide)) (hy 4 (by decide))
      (H.off 1 4 (by decide) (by decide) (by decide))
    exact p.trans (q.symm.trans t)
  obtain ⟨j, l, u, ne⟩ : ∃ j : Fin 66, 2 ≤ j.val ∧ j.val < 4 ∧ i.val ≠ j.val := by
    by_cases e : i.val = 2
    · exact ⟨3, by decide, by decide, by omega⟩
    · exact ⟨2, by decide, by decide, e⟩
  have ay := hy j (by omega)
  have ax : anc (x i) := by
    by_contra na
    have s := support _ _ _ ay na (G.off j i (by omega) hi (Ne.symm ne))
    exact s.1.not_ge (far j l u)
  exact ⟨ax, (same_mode _ _ _ ax ay (H.off i j hi (by omega) ne)).trans ((same j u).trans tie)⟩

lemma Axis.signal (H : Axis r x y) (G : Axis (!r) y x)
    (hx : Head x 5) (hy : Head y 5) (j : Fin 66) (hj : 64 ≤ j.val) :
    ¬ anc (y j) ∧ role (!r) (mode (y 4)) (j.val - 64) (y j) := by
  have L := H.lock G hx hy
  have lt (a b : Fin 66) (u : b.val < 40) (ab : a.val < b.val) :
      slot (x a) < slot (x b) := by
    have ma := L a (by omega)
    have mb := L b u
    have t := H.tags a b u ab ma.1 mb.1
    unfold mode at ma mb
    unfold slot
    omega
  have small (a : Fin 66) (ha : a.val ≤ 3) : slot (x a) < 32 := by
    have g := gap (fun i => slot (x i)) a 39 (by omega) (by
      intro i k _ e u
      exact lt i k (by omega) e)
    unfold slot at g ⊢
    omega
  have connect (t v : Fin 66) (ht : t.val < 2) (hv : 64 ≤ v.val) (ev : t.val = v.val - 64) :
      ¬ anc (y v) ∧ slot (x t) < 2 ∧ role (!r) (mode (y 4)) (slot (x t)) (y v) := by
    have at' := L t (by omega)
    have e : view r (x t) (y v) = true := by
      rw [H.hits, aux_req r t v (by omega) hv]
      simp [ev]
    have na : ¬ anc (y v) := by
      intro av
      have my := (same_mode _ _ _ at'.1 av e).symm.trans at'.2
      have hit (i : Fin 66) (il : 2 ≤ i.val) (iu : i.val ≤ 3) :
          slot (x i) = slot (y v) := by
        have q := H.hits i v
        rw [aux_req r i v (by omega) hv] at q
        have neq : i.val ≠ v.val - 64 := by omega
        have mi := L i (by omega)
        have si : ¬ 32 ≤ slot (x i) := by have := small i iu; omega
        have ti : ¬ 59 ≤ slot (x i) := by omega
        cases r <;> simp [view, entry, mi.1, av, mi.2, my, anchor64, si, ti, neq] at q
        · exact q.symm
        · exact q
      exact (lt 2 3 (by decide) (by decide)).ne
        ((hit 2 (by decide) (by decide)).trans (hit 3 (by decide) (by decide)).symm)
    refine ⟨na, ?_⟩
    cases r <;> simpa [view, entry, at'.1, na, link, at'.2] using e
  have a := connect 0 64 (by decide) (by decide) (by decide)
  have b := connect 1 65 (by decide) (by decide) (by decide)
  have ord := lt 0 1 (by decide) (by decide)
  have s0 : slot (x 0) = 0 := by omega
  have s1 : slot (x 1) = 1 := by omega
  rcases (show j = 64 ∨ j = 65 by omega) with rfl | rfl
  · rw [s0] at a
    exact ⟨a.1, a.2.2⟩
  · rw [s1] at b
    exact ⟨b.1, b.2.2⟩

lemma heads (H : Axis true x y) (G : Axis false y x) : Head x 5 ∧ Head y 5 := by
  by_cases a : anc (x 32)
  · exact ⟨fun i hi => earlier _ _ _ (H.inc (show i < 32 by omega)) a, H.force a⟩
  · have b : anc (y 32) := by by_contra n; exact outside H G a n
    exact ⟨G.force b, fun i hi => earlier _ _ _ (G.inc (show i < 32 by omega)) b⟩

lemma vertical_exclusion (h i p a b : ℕ)
    (ord : if i < h then p / 2 ≤ a else p ≤ a / 2)
    (yes : branch h i (low h i) a b)
    (no : ¬ branch h (i+1) (low h i) p b) : False := by
  unfold low branch diag at yes no
  split_ifs at ord yes no <;> omega

lemma horizontal_equality (h i p a b : ℕ)
    (ord : if i < h then a ≤ b / 2 else a / 2 ≤ b)
    (yes : branch h (high h i) i p a)
    (no : ¬ branch h (high h i) (i+1) p b)
    (left : i = high h i → p % 2 = a % 2)
    (right : i+1 = high h i → p % 2 = b % 2) :
    high h i = h ∧ i = h ∧ p = a := by
  unfold high branch diag at *
  split_ifs at * <;> omega

lemma coincide (H : Axis true x y) (G : Axis false y x) : x 64 = y 64 := by
  obtain ⟨hx,hy⟩ := heads H G
  have eq := (H.lock G hx hy 4 (by decide)).2
  have xr : ¬ anc (x 64) ∧ role true (mode (x 4)) 0 (x 64) :=
    G.signal H hy hx 64 (by decide)
  have xs : ¬ anc (x 65) ∧ role true (mode (x 4)) 1 (x 65) :=
    G.signal H hy hx 65 (by decide)
  have yr : ¬ anc (y 64) ∧ role false (mode (y 4)) 0 (y 64) :=
    H.signal G hx hy 64 (by decide)
  have ys : ¬ anc (y 65) ∧ role false (mode (y 4)) 1 (y 65) :=
    H.signal G hx hy 65 (by decide)
  rw [eq] at xr xs
  have bit01 : entry (x 64) (y 65) = false := H.hits 64 65
  have bit00 : entry (x 64) (y 64) = true := H.hits 64 64
  have bit11 : entry (x 65) (y 65) = true := H.hits 65 65
  let i := mode (y 4) / 4
  by_cases v : mode (y 4) % 4 < 2
  · simp [role, v] at xr xs ys
    have ord := (row_order (x 64) (x 65) xr.1 xs.1 xr.2.1 xs.2.1 i xr.2.2 xs.2.2).mp
      (H.inc (show (64 : Fin 66) < 65 by decide))
    simp [entry, xr.1, xs.1, ys.1, xr.2.1, xs.2.1, ys.2.1, xr.2.2, xs.2.2, ys.2.2] at bit01 bit11
    exact (vertical_exclusion h i _ _ _ ord bit11 bit01).elim
  · simp only [role, v, if_false, if_true, Bool.false_eq_true, zero_ne_one,
      one_ne_zero, eq_self_iff_true] at xr yr ys
    have lxr : layer (x 64) = high h i := xr.2.2.1
    have lyr : layer (y 64) = i := yr.2.2.1
    have lys : layer (y 65) = i+1 := ys.2.2.1
    have ord := (col_order (y 64) (y 65) yr.1 ys.1 yr.2.1 ys.2.1 i lyr lys).mp
      (G.inc (show (64 : Fin 66) < 65 by decide))
    simp [entry, xr.1, yr.1, ys.1, xr.2.1, yr.2.1, ys.2.1, lxr, lyr, lys] at bit00 bit01
    obtain ⟨u,t,e⟩ := horizontal_equality h i _ _ _ ord bit00 bit01
      (fun k => xr.2.2.2.trans (yr.2.2.2 (lyr.trans k)).symm)
      (fun k => xr.2.2.2.trans (ys.2.2.2 (lys.trans k)).symm)
    apply Prod.ext
    · apply Fin.ext
      have px := xr.1
      have py := yr.1
      have dx := xr.2.1
      have dy := yr.2.1
      unfold anc tag at px py
      unfold dummy tag at dx dy
      unfold layer tag at lxr lyr
      omega
    · apply Fin.ext
      simpa [idx, lxr.trans u, lyr.trans t, node, unit] using e

/- A forced equality saves one entire free index, which suffices here. -/
abbrev Maps (h : ℕ) := IncreasingMap 66 (width h) × IncreasingMap 66 (width h)

lemma copy_eq (p : Maps h) (hp : p ∈ orderedCopies fixedH (host h)) :
    (atPos true).symm (p.1.val 64) = (atPos false).symm (p.2.val 64) := by
  classical
  let f (i : Fin 66) := (atPos (h := h) true).symm (p.1.val i)
  let g (i : Fin 66) := (atPos (h := h) false).symm (p.2.val i)
  unfold orderedCopies at hp
  have q : ∀ i j, host h (p.1.val i) (p.2.val j) = fixedH i j :=
    (Finset.mem_filter.mp hp).2
  apply coincide (x := f) (y := g)
  · refine ⟨?_, fun i j => q i j⟩
    simpa [f] using (show StrictMono p.1.val from p.1.property)
  · refine ⟨?_, fun i j => q j i⟩
    simpa [g] using (show StrictMono p.2.val from p.2.property)

lemma count_bound (h : ℕ) : copyCount fixedH (host h) ≤ width h ^ 131 := by
  classical
  let S := orderedCopies fixedH (host h)
  let code (p : ↥S) : (Fin 65 → Fin (width h)) × (Fin 66 → Fin (width h)) :=
    (fun j => p.val.1.val ((64 : Fin 66).succAbove j), p.val.2.val)
  have inj : Function.Injective code := by
    intro p q eq
    have col : p.val.2.val = q.val.2.val := congrArg Prod.snd eq
    have row : p.val.1.val = q.val.1.val := by
      funext j
      by_cases e : j = 64
      · rw [e]
        apply (atPos (h := h) true).symm.injective
        rw [copy_eq p.val p.property, copy_eq q.val q.property, col]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq e
        exact congrFun (congrArg Prod.fst eq) k
    exact Subtype.ext (Prod.ext (Subtype.ext row) (Subtype.ext col))
  have b := Fintype.card_le_of_injective code inj
  simpa [copyCount, S, Fintype.card_fun, ← pow_add] using b

/- Deterministic path tests. The root and dummy offsets are independent.
The shared offset in every other layer is their sum modulo the tree size. -/

abbrev Seed (h : ℕ) := Offset h × Offset h
def own (r : Bool) (s : Seed h) := if r then s.1 else s.2

def outer (a : Pos h) : Prop :=
  anc a ∨ dummy a ∨ layer a = 0 ∨ layer a = 2*h

open Classical in
def picked (r : Bool) (s : Seed h) (a : Pos h) : Prop :=
  a.2 = if outer a then own r s else s.1 + s.2

def protect (s : Seed h) (a b : Pos h) : Prop :=
  picked true s a ∧ picked false s b ∧ (outer a ∨ outer b)

def test (B : BinaryMatrix (width h)) (a b : Pos h) :=
  B (atPos true a) (atPos false b)

def Safe (B : BinaryMatrix (width h)) (s : Seed h) : Prop :=
  ∀ a b, protect s a b → test B a b = entry a b

lemma unique_seed (s t : Seed h) (a b : Pos h) (hs : protect s a b) (ht : protect t a b) :
    s = t := by
  classical
  rcases hs with ⟨as',bs',o⟩
  rcases ht with ⟨at',bt',_⟩
  unfold picked at as' bs' at' bt'
  have p := as'.symm.trans at'
  have q := bs'.symm.trans bt'
  by_cases ha : outer a
  · simp only [ha, if_true, own] at p
    have u : s.1 = t.1 := p
    by_cases hb : outer b
    · simp [hb, own] at q
      exact Prod.ext u q
    · simp only [if_neg hb, u] at q
      exact Prod.ext u (add_left_cancel q)
  · have hb := o.resolve_left ha
    simp [hb, own] at q
    simp only [if_neg ha, q] at p
    exact Prod.ext (add_right_cancel p) q

lemma role_unique (r : Bool) (u : ℕ) (a : Pos h) :
    role r u 0 a → role r u 1 a → False := by
  intro x y
  cases r <;> by_cases t : u % 4 < 2 <;> simp [role, dummy, t] at x y <;> omega

def peg (u : ℕ) (hu : u < 8*h) (z : Offset h) (i : Fin 64) : Pos h :=
  (⟨64*u+i.val, by omega⟩, z)

lemma peg_tag (u : ℕ) (hu : u < 8*h) (z : Offset h) (i : Fin 64) :
    tag (peg u hu z i) = 64*u+i.val := rfl

lemma peg_anc (u : ℕ) (hu : u < 8*h) (z : Offset h) (i : Fin 64) :
    anc (peg u hu z i) := by
  unfold anc
  rw [peg_tag]
  omega

lemma peg_slot (u : ℕ) (hu : u < 8*h) (z : Offset h) (i : Fin 64) :
    slot (peg u hu z i) = i.val := by
  unfold slot
  rw [peg_tag]
  omega

lemma peg_mode (u : ℕ) (hu : u < 8*h) (z : Offset h) (i : Fin 64) :
    mode (peg u hu z i) = u := by
  unfold mode
  rw [peg_tag]
  omega

lemma peg_pick (r : Bool) (s : Seed h) (u : ℕ) (hu : u < 8*h) (i : Fin 64) :
    picked r s (peg u hu (own r s) i) := by
  classical
  have e : outer (peg u hu (own r s) i) := Or.inl (peg_anc _ _ _ _)
  unfold picked
  rw [if_pos e] <;> rfl

def extend (u : ℕ) (hu : u < 8*h) (z : Offset h) (a b : Pos h) (i : Fin 66) : Pos h :=
  if l : i.val < 64 then peg u hu z ⟨i.val,l⟩ else if i.val = 64 then a else b

structure Frame (r : Bool) (s : Seed h) (u : ℕ) (a b : Pos h) : Prop where
  na : ¬ anc a
  nb : ¬ anc b
  pa : picked r s a
  pb : picked r s b
  lt : atPos r a < atPos r b
  first : role r u 0 a
  second : role r u 1 b

variable {s : Seed h} {u : ℕ} {a b c d : Pos h} {B : BinaryMatrix (width h)}

lemma Frame.inc (F : Frame r s u a b) (hu : u < 8*h) :
    StrictMono (fun i => atPos r (extend u hu (own r s) a b i)) := by
  intro i j ij
  change i.val < j.val at ij
  dsimp only [extend]
  by_cases hj : j.val < 64
  · have hi : i.val < 64 := by omega
    rw [dif_pos hi, dif_pos hj, before]
    simp [band, major, peg_anc, peg_tag, ij]
  · rw [dif_neg hj]
    by_cases hi : i.val < 64
    · rw [dif_pos hi]
      split
      · exact anc_before _ _ _ (peg_anc _ _ _ _) F.na
      · exact anc_before _ _ _ (peg_anc _ _ _ _) F.nb
    · rw [dif_neg hi, if_pos (show i.val = 64 by omega), if_neg (show j.val ≠ 64 by omega)]
      exact F.lt

lemma role_single (r : Bool) (u j k : ℕ) (a : Pos h) (hj : j < 2) (e : role r u j a) :
    (k < 2 ∧ role r u k a) ↔ k = j := by
  constructor
  · rintro ⟨hk,ek⟩
    by_contra ne
    rcases (show (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) by omega) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact role_unique r u a e ek
    · exact role_unique r u a ek e
  · rintro rfl
    exact ⟨hj,e⟩

lemma peg_link (r : Bool) (u : ℕ) (hu : u < 8*h) (z : Offset h)
    (i : Fin 64) (a : Pos h) (j : ℕ) (hj : j < 2) (e : role r u j a) :
    link r (peg u hu z i) a = decide (i.val = j) := by
  rw [Bool.eq_iff_iff]
  simp [link, peg_slot, peg_mode, role_single r u j i.val a hj e]

lemma Safe.corner (S : Safe B s) (hu : u < 8*h) (F : Frame true s u a b)
    (G : Frame false s u c d)
    (ac : test B a c = true) (ad : test B a d = false)
    (bc : test B b c = true) (bd : test B b d = true) : ¬ HFree fixedH B := by
  classical
  let p : IncreasingMap 66 (width h) :=
    ⟨fun i => atPos true (extend u hu (own true s) a b i), F.inc hu⟩
  let q : IncreasingMap 66 (width h) :=
    ⟨fun j => atPos false (extend u hu (own false s) c d j), G.inc hu⟩
  have matchAll : (p,q) ∈ orderedCopies fixedH B := by
    unfold orderedCopies
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro i j
    change test B (extend u hu (own true s) a b i) (extend u hu (own false s) c d j)
      = fixedH i j
    by_cases hi : i.val < 64
    · have pi := peg_pick true s u hu ⟨i.val,hi⟩
      have ai := peg_anc u hu (own true s) ⟨i.val,hi⟩
      by_cases hj : j.val < 64
      · simp only [extend, fixedH, dif_pos hi, dif_pos hj]
        rw [S _ _ ⟨pi, peg_pick false s u hu ⟨j.val,hj⟩, Or.inl (Or.inl ai)⟩]
        simp [entry, peg_anc, peg_mode, peg_slot]
      · rcases (show j = 64 ∨ j = 65 by omega) with rfl | rfl
        · simp only [extend, dif_pos hi, dif_neg (show ¬ (64 : Fin 66).val < 64 by decide),
            if_pos (show (64 : Fin 66).val = 64 by decide)]
          rw [S _ _ ⟨pi, G.pa, Or.inl (Or.inl ai)⟩, entry, if_pos ai, if_neg G.na]
          exact (peg_link false u hu (own true s) ⟨i.val,hi⟩ c 0 (by decide) G.first).trans
            (aux_req true i 64 hi (by decide)).symm
        · simp only [extend, dif_pos hi, dif_neg (show ¬ (65 : Fin 66).val < 64 by decide),
            if_neg (show (65 : Fin 66).val ≠ 64 by decide)]
          rw [S _ _ ⟨pi, G.pb, Or.inl (Or.inl ai)⟩, entry, if_pos ai, if_neg G.nb]
          exact (peg_link false u hu (own true s) ⟨i.val,hi⟩ d 1 (by decide) G.second).trans
            (aux_req true i 65 hi (by decide)).symm
    · by_cases hj : j.val < 64
      · have pj := peg_pick false s u hu ⟨j.val,hj⟩
        have aj := peg_anc u hu (own false s) ⟨j.val,hj⟩
        rcases (show i = 64 ∨ i = 65 by omega) with rfl | rfl
        · simp only [extend, dif_pos hj, dif_neg (show ¬ (64 : Fin 66).val < 64 by decide),
            if_pos (show (64 : Fin 66).val = 64 by decide)]
          rw [S _ _ ⟨F.pa, pj, Or.inr (Or.inl aj)⟩, entry, if_neg F.na, if_pos aj]
          exact (peg_link true u hu (own false s) ⟨j.val,hj⟩ a 0 (by decide) F.first).trans
            (aux_req false j 64 hj (by decide)).symm
        · simp only [extend, dif_pos hj, dif_neg (show ¬ (65 : Fin 66).val < 64 by decide),
            if_neg (show (65 : Fin 66).val ≠ 64 by decide)]
          rw [S _ _ ⟨F.pb, pj, Or.inr (Or.inl aj)⟩, entry, if_neg F.nb, if_pos aj]
          exact (peg_link true u hu (own false s) ⟨j.val,hj⟩ b 1 (by decide) F.second).trans
            (aux_req false j 65 hj (by decide)).symm
      · rcases (show i = 64 ∨ i = 65 by omega) with rfl | rfl <;>
          rcases (show j = 64 ∨ j = 65 by omega) with rfl | rfl
        · exact ac
        · exact ad
        · exact bc
        · exact bd
  intro free
  exact (Finset.card_pos.mpr ⟨(p,q), matchAll⟩).ne' free

structure Tree (r : Bool) (s : Seed h) (i : ℕ) (a : Pos h) : Prop where
  na : ¬ anc a
  nd : ¬ dummy a
  lev : layer a = i
  sel : picked r s a
  num : idx a = node h i (s.1 + s.2).val

structure Pad (r : Bool) (s : Seed h) (i : ℕ) (a : Pos h) : Prop where
  na : ¬ anc a
  dm : dummy a
  lev : layer a = i
  sel : picked r s a

lemma root_zero (i : ℕ) (e : i = 0 ∨ i = 2*h) (z : Offset h) :
    node h i z.val = 0 := by
  have d : h - i + (i - h) = h := by omega
  unfold node unit
  rw [d]
  exact Nat.div_eq_of_lt z.isLt

lemma tree_exists (r : Bool) (s : Seed h) (i : ℕ) (hi : i ≤ 2*h) :
    ∃ a, Tree r s i a := by
  classical
  let z := if i = 0 ∨ i = 2*h then own r s else s.1 + s.2
  let p : Pos h := (⟨512*h+2*i, by omega⟩, z)
  have na : ¬ anc p := by unfold anc tag; dsimp [p]; omega
  have nd : ¬ dummy p := by unfold dummy tag; dsimp [p]; omega
  have lev : layer p = i := by unfold layer tag; dsimp [p]; omega
  refine ⟨p, na, nd, lev, ?_, ?_⟩
  · have testOuter : outer p ↔ i = 0 ∨ i = 2*h := by simp [outer, na, nd, lev]
    unfold picked
    by_cases e : i = 0 ∨ i = 2*h
    · rw [if_pos (testOuter.mpr e)]
      exact if_pos e
    · rw [if_neg (mt testOuter.mp e)]
      exact if_neg e
  · unfold idx
    rw [lev]
    change node h i z.val = _
    by_cases e : i = 0 ∨ i = 2*h
    · rw [root_zero i e z, root_zero i e (s.1 + s.2)]
    · simp [z, e]

lemma pad_exists (r : Bool) (s : Seed h) (i : ℕ) (hi : i ≤ 2*h) :
    ∃ a, Pad r s i a := by
  classical
  let p : Pos h := (⟨512*h+2*i+1, by omega⟩, own r s)
  have na : ¬ anc p := by unfold anc tag; dsimp [p]; omega
  have dm : dummy p := by unfold dummy tag; dsimp [p]; omega
  have lev : layer p = i := by unfold layer tag; dsimp [p]; omega
  refine ⟨p, na, dm, lev, ?_⟩
  unfold picked
  rw [if_pos (show outer p from Or.inr (Or.inl dm))] <;> rfl

lemma Safe.right (S : Safe B s) {i j : ℕ} (T : Tree true s i a) (P : Pad false s j b) :
    test B a b = true := by
  rw [S _ _ ⟨T.sel,P.sel,Or.inr (Or.inr (Or.inl P.dm))⟩]
  simp [entry, T.na, P.na, P.dm]

lemma Safe.left (S : Safe B s) {i j : ℕ} (P : Pad true s i a) (T : Tree false s j b) :
    test B a b = true := by
  rw [S _ _ ⟨P.sel,T.sel,Or.inl (Or.inr (Or.inl P.dm))⟩]
  simp [entry, T.na, P.na, P.dm]

lemma Safe.vertical (S : Safe B s) (free : HFree fixedH B) (i : ℕ) (hi : i < 2*h)
    (X : Tree true s (i+1) a) (Y : Tree true s i b) (Z : Tree false s (low h i) d)
    (old : test B b d = true) : test B a d = true := by
  obtain ⟨p,P⟩ := pad_exists false s i hi.le
  have order : atPos true a < atPos true b := by
    apply (row_order a b X.na Y.na X.nd Y.nd i X.lev Y.lev).2
    have e := node_step h i (s.1+s.2).val
    rw [X.num, Y.num]
    by_cases t : i < h
    · simp [low, high, t] at e ⊢
      exact e.ge
    · simp [low, high, t] at e ⊢
      exact e.le
  have dorder : atPos false p < atPos false d := by
    apply (before false p d).2
    left
    simp [band, P.na, P.dm, Z.na, Z.nd]
  have F : Frame true s (4*i) a b := by
    refine ⟨X.na, Y.na, X.sel, Y.sel, order, ?_, ?_⟩ <;>
      simp [role, X.nd, Y.nd, X.lev, Y.lev, show 4*i%4 < 2 by omega, show 4*i/4 = i by omega]
  have G : Frame false s (4*i) p d := by
    refine ⟨P.na, Z.na, P.sel, Z.sel, dorder, ?_, ?_⟩ <;>
      simp [role, P.dm, Z.nd, P.lev, Z.lev, show 4*i%4 < 2 by omega, show 4*i/4 = i by omega]
  cases e : test B a d with
  | true => rfl
  | false => exact (S.corner (show 4*i < 8*h by omega) F G (S.right X P) e (S.right Y P) old free).elim

lemma Safe.horizontal (S : Safe B s) (free : HFree fixedH B) (i : ℕ) (hi : i < 2*h)
    (X : Tree true s (high h i) a) (Y : Tree false s i c) (Z : Tree false s (i+1) d)
    (old : test B a c = true) : test B a d = true := by
  obtain ⟨p,P⟩ := pad_exists true s i hi.le
  have order : atPos false c < atPos false d := by
    apply (col_order c d Y.na Z.na Y.nd Z.nd i Y.lev Z.lev).2
    have e := node_step h i (s.1+s.2).val
    rw [Y.num, Z.num]
    by_cases t : i < h
    · simp [low, high, t] at e ⊢
      exact e.le
    · simp [low, high, t] at e ⊢
      exact e.ge
  have dorder : atPos true a < atPos true p := by
    apply (before true a p).2
    left
    simp [band, P.na, P.dm, X.na, X.nd]
  let m := 4*i + 2 + idx a % 2
  have hm : m < 8*h := by unfold m; omega
  have hm1 : ¬ m%4 < 2 := by unfold m; omega
  have hm2 : m/4 = i := by unfold m; omega
  have hm3 : m%2 = idx a % 2 := by unfold m; omega
  have F : Frame true s m a p := by
    refine ⟨X.na, P.na, X.sel, P.sel, dorder, ?_, ?_⟩ <;>
      simp [role, X.nd, P.dm, X.lev, P.lev, hm1, hm2, hm3]
  have G : Frame false s m c d := by
    refine ⟨Y.na, Z.na, Y.sel, Z.sel, order, ?_, ?_⟩
    · simp only [role, hm1, hm2, hm3, if_false, if_true, Bool.false_eq_true,
        eq_self_iff_true]
      refine ⟨Y.nd, Y.lev, ?_⟩
      intro e
      rw [Y.num, X.num, ← Y.lev.symm.trans e]
    · simp only [role, hm1, hm2, hm3, if_false, Bool.false_eq_true, one_ne_zero]
      refine ⟨Z.nd, Z.lev, ?_⟩
      intro e
      rw [Z.num, X.num, ← Z.lev.symm.trans e]
  cases e : test B a d with
  | true => rfl
  | false => exact (S.corner hm F G old e (S.left P Y) (S.left P Z) free).elim

lemma Safe.root (S : Safe B s) (i : ℕ) (e : i = 0 ∨ i = 2*h)
    (X : Tree true s i a) (Y : Tree false s i b) :
    test B a b = decide (i ≤ h) := by
  have outerA : outer a := by unfold outer; rw [X.lev]; exact Or.inr (Or.inr e)
  rw [S _ _ ⟨X.sel,Y.sel,Or.inl outerA⟩]
  by_cases t : i ≤ h <;>
    simp [entry, X.na, Y.na, X.nd, Y.nd, X.lev, Y.lev, branch, diag, X.num, Y.num, t,
      root_zero i e (s.1+s.2)]

lemma Safe.propagate (S : Safe B s) (free : HFree fixedH B)
    (i : ℕ) (hi : i ≤ 2*h) (a b : Pos h)
    (X : Tree true s i a) (Y : Tree false s i b) : test B a b = true := by
  induction i generalizing a b with
  | zero =>
    rw [S.root 0 (Or.inl rfl) X Y] <;> simp
  | succ i ih =>
    have li : i < 2*h := by omega
    obtain ⟨p,P⟩ := tree_exists true s i li.le
    obtain ⟨q,Q⟩ := tree_exists false s i li.le
    have old := ih li.le p q P Q
    by_cases t : i < h
    · have ql : Tree false s (low h i) q := by simpa [low, t] using Q
      have ah : Tree true s (high h i) a := by simpa [high, t] using X
      exact S.horizontal free i li ah Q Y (S.vertical free i li X P ql old)
    · have bl : Tree false s (low h i) b := by simpa [low, t] using Y
      have ph : Tree true s (high h i) p := by simpa [high, t] using P
      exact S.vertical free i li X P bl (S.horizontal free i li ph Q Y old)

lemma Safe.impossible (S : Safe B s) (hh : 0 < h) (free : HFree fixedH B) : False := by
  obtain ⟨a,X⟩ := tree_exists true s (2*h) le_rfl
  obtain ⟨b,Y⟩ := tree_exists false s (2*h) le_rfl
  have old := S.propagate free (2*h) le_rfl a b X Y
  rw [S.root (2*h) (Or.inr rfl) X Y, decide_eq_true_eq] at old
  omega

lemma many_edits (hh : 0 < h) (free : HFree fixedH B) :
    (2^h)^2 ≤ hammingDistance (host h) B := by
  classical
  let E := Finset.univ.filter (fun p : Fin (width h) × Fin (width h) =>
    host h p.1 p.2 ≠ B p.1 p.2)
  have bad (s : Seed h) : ∃ p : ↥E,
      protect s ((atPos (h := h) true).symm p.val.1) ((atPos (h := h) false).symm p.val.2) := by
    by_contra none
    refine Safe.impossible (B := B) (s := s) ?_ hh free
    intro a b hab
    by_contra ne
    have mem : (atPos true a, atPos false b) ∈ E := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change host h (atPos true a) (atPos false b) ≠ test B a b
      rwa [host_entry, ne_comm]
    apply none
    refine ⟨⟨_,mem⟩, ?_⟩
    simpa using hab
  choose f hf using bad
  have inj : Function.Injective f := by
    intro s t e
    have p := hf s
    rw [e] at p
    exact unique_seed s t _ _ p (hf t)
  have z := Fintype.card_le_of_injective f inj
  change _ ≤ E.card
  simpa [Seed, Offset, pow_two] using z

lemma min_edits (h : ℕ) (hh : 0 < h) : (2^h)^2 ≤ fixedMinEdits (host h) := by
  classical
  unfold fixedMinEdits
  apply Finset.le_min'
  intro m hm
  obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hm
  split
  · exact many_edits hh (by assumption)
  · have l : 2^h ≤ width h := by
      unfold width
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (by simpa [sq] using Nat.mul_le_mul l l) (Nat.le_succ _)

lemma distance_bound (h : ℕ) (hh : 0 < h) :
    ((516*(h : ℝ)+2)^2)⁻¹ ≤ fixedDistance (host h) := by
  have t : ((2 : ℝ)^h)^2 ≤ (fixedMinEdits (host h) : ℝ) := by
    exact_mod_cast min_edits h hh
  unfold fixedDistance
  have wp : 0 < (width h : ℝ)^2 := by unfold width; positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right t wp.le)
  unfold width
  push_cast
  have u : 0 < (2 : ℝ)^h := by positivity
  have v : 0 < 516*(h : ℝ)+2 := by positivity
  apply le_of_eq
  field_simp <;> ring

open Filter Topology

lemma depth (c : ℝ) (hc : 0 < c) (k : ℕ) :
    ∃ h : ℕ, 0 < h ∧ (516*(h : ℝ)+2)^k < c * 2^h := by
  have L := tendsto_pow_const_div_const_pow_of_one_lt k (show (1 : ℝ) < 2 by norm_num)
  have lc : Tendsto (fun _ : ℕ => (518 : ℝ)^k) atTop (𝓝 ((518 : ℝ)^k)) :=
    tendsto_const_nhds
  have lim : Tendsto (fun n : ℕ => (518 : ℝ)^k * ((n : ℝ)^k / (2 : ℝ)^n)) atTop (𝓝 0) := by
    simpa using lc.mul L
  obtain ⟨h, hh, e⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (lim.eventually (gt_mem_nhds hc))).exists
  have hs : (1 : ℝ) ≤ h := by exact_mod_cast Nat.succ_le_of_lt hh
  have l : 516*(h : ℝ)+2 ≤ 518*(h : ℝ) := by linarith
  refine ⟨h, hh, lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) l k) ?_⟩
  change (518 : ℝ)^k * ((h : ℝ)^k / 2^h) < c at e
  rw [mul_pow]
  rw [← mul_div_assoc] at e
  exact (div_lt_iff₀ (by positivity)).mp e

lemma strict_bound (c C : ℝ) (hc : 0 < c) (h : ℕ)
    (e : (516*(h : ℝ)+2)^(2*⌈C⌉₊) < c * 2^h) :
    (copyCount fixedH (host h) : ℝ) <
      c * Real.rpow (((516*(h : ℝ)+2)^2)⁻¹) C * (width h : ℝ)^132 := by
  let d : ℝ := 516*(h : ℝ)+2
  let n : ℝ := width h
  have wn : n = d*2^h := by simp [n, d, width]
  have dp : 1 < d := by
    unfold d
    have hn : 0 ≤ (h : ℝ) := by positivity
    linarith
  have np : 0 < n := by rw [wn]; positivity
  have le : (2 : ℝ)^h ≤ n := by
    rw [wn]
    exact le_mul_of_one_le_left (by positivity) dp.le
  have dd : 1 < d^2 := one_lt_pow₀ dp (by decide)
  have pos : 0 < d^2 := zero_lt_one.trans dd
  have small : (d^2)^⌈C⌉₊ < c*n := by
    rw [← pow_mul]
    exact lt_of_lt_of_le e (mul_le_mul_of_nonneg_left le hc.le)
  have p : 1 < c * ((d^2)⁻¹)^⌈C⌉₊ * n := by
    rw [inv_pow, mul_right_comm, ← div_eq_mul_inv, one_lt_div (by positivity)]
    exact small
  have powle : ((d^2)⁻¹)^⌈C⌉₊ ≤ Real.rpow ((d^2)⁻¹) C := by
    rw [← Real.rpow_natCast ((d^2)⁻¹) ⌈C⌉₊]
    exact Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr pos) (inv_le_one_of_one_le₀ dd.le)
      (Nat.le_ceil C)
  have p' : 1 < c * Real.rpow ((d^2)⁻¹) C * n :=
    p.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left powle hc.le) np.le)
  have cnt : (copyCount fixedH (host h) : ℝ) ≤ n^131 := by
    unfold n
    exact_mod_cast count_bound h
  have gain := mul_lt_mul_of_pos_right p' (show 0 < n^131 by positivity)
  rw [one_mul, mul_assoc (c * Real.rpow ((d^2)⁻¹) C), ← pow_succ'] at gain
  exact cnt.trans_lt gain

end Chain

theorem no_polynomial_removal_bound :
    ∀ c C : ℝ, 0 < c → 0 < C →
  ∃ n : ℕ, 1 ≤ n ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∃ A : BinaryMatrix n,
        fixedDistance A ≥ ε ∧
        (copyCount fixedH A : ℝ) <
          c * Real.rpow ε C * ((n : ℝ) ^ 132) := by
  intro c C hc _hC
  obtain ⟨h, hh, e⟩ := Chain.depth c hc (2*⌈C⌉₊)
  have hd : (1 : ℝ) < 516*(h : ℝ)+2 := by
    have hn : 0 ≤ (h : ℝ) := by positivity
    linarith
  refine ⟨Chain.width h, ?_, ((516*(h : ℝ)+2)^2)⁻¹, by positivity,
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ hd (by decide)), Chain.host h,
    Chain.distance_bound h hh, Chain.strict_bound c C hc h e⟩
  change 0 < Chain.width h
  unfold Chain.width
  positivity

end Problem348

end

end OAI
