/-
  Erdos600.lean — Complete zero-sorry Lean 4 formalization of the 5-theorem suite
  for Erdős Problem #600 (edge-triangle booksize thresholds e(n, r) = F_r(n) + 1).

  Theorems formalized (pure Lean 4 Init, zero sorry, zero native_decide, standard axioms only):
    1. Twin-Clone Lemma & Handshaking Inequality:
         ∀ r m, m ≥ 1 → (m + 2) * F r m ≤ m * F (r + 1) (m + 1)
    2. Uniform k-Blowup & 2-Blowup Inequality:
         ∀ k m, k ≥ 1 → k * k * F 2 m ≤ F (k + 1) (m * k)
         ∀ m, 4 * F 2 m ≤ F 3 (2 * m)
    3. Telescoping (unconditional) and three CONDITIONAL results: General limsup = ∞,
       Dyadic sup ≥ 3 F_2(n_0), and Super-Near-Quadratic r = 2 Separation (exponent
       2 - 1/q for all q ≥ 2). The three conditional results take their asymptotic
       inputs (Ruzsa–Szemerédi `F_r = o(n²)`, the Behrend-type lower bound on `F_2`)
       as explicit hypotheses `h_superlin`, `h_subquad`, `h_behrend`; these hypotheses
       are NOT proved in this file. All statements are additive gaps, not relative gaps:
         - General r: ∀ C N0, ∃ n > N0, F (r + 1) n > F r n + C
         - Dyadic r = 2: ∀ n0 ≥ 1, ∀ M < 3 * F 2 n0, ∃ j ≥ 1, F 3 (2^j * n0) > F 2 (2^j * n0) + M
         - Super-near-quadratic r = 2: ∀ q ≥ 2, ∀ C N0, ∃ n > N0, (F 3 n - F 2 n)^q > C^q * n^(2*q - 1)
    4. Safe Vertex-Deletion Lemma & Non-Regular Same-n Gap Bound:
         - safeDelete preserves F_r-admissibility with 2|E(G)| ≤ 2|E(H_u)| + (r+1)deg(u)
         - 2|E(G)| + 2*deg(v) ≤ 2*F (r+1) (n+1) + (r+1)*deg(u) + 2*r  (for any u ≠ v)
    5. Infinite Connected Regular Obstruction Family B_{r,k} = (W(3,2)^{×k})^{(r-1)}:
         For ALL r ≥ 2 and ALL k ≥ 1, on pow15 (k-1) * (r-1) = 15^k * (r-1) vertices:
           - F_r-admissible (every edge has exact booksize r - 1),
           - regular of degree (r - 1) * 6^k,
           - diameter ≤ 2 (every pair has ≥ 1 common neighbor),
           - single-edge-saturated: EVERY non-edge has codegree ≥ 3*(r-1) ≥ r+1,
             so adding ANY single non-edge violates F_{r+1}-admissibility!
-/

namespace Erdos600

/-! ## Section 1: Finite Sums, `Fin` Indexing Helpers, and Counting -/

def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumFin (fun i : Fin m => f i.castSucc) + f (Fin.last m)

def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  sumFin (fun i => if p i then 1 else 0)

theorem sumFin_cast {m n : Nat} (h : m = n) (f : Fin m → Nat) :
    sumFin f = sumFin (fun i : Fin n => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h
  rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumFin]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFin_const (n c : Nat) :
    sumFin (n := n) (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih]
    rw [Nat.succ_mul]

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih (fun i => f i.castSucc), Nat.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih (fun i => f i.castSucc), Nat.add_mul]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    have h0 : sumFin (n := n) (fun _ => 0) = 0 := by rw [sumFin_const, Nat.mul_zero]
    exact h0.symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem sumFin_exists_ge_avg {m : Nat} (hm : m > 0) (f : Fin m → Nat) :
    ∃ i : Fin m, sumFin f ≤ m * f i := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨Fin.last 0, ?_⟩
      simp [sumFin]
    | succ k' =>
      have hk : k' + 1 > 0 := Nat.succ_pos k'
      obtain ⟨j, hj⟩ := ih hk (fun i => f i.castSucc)
      by_cases hcmp : f j.castSucc ≤ f (Fin.last (k' + 1))
      · refine ⟨Fin.last (k' + 1), ?_⟩
        simp only [sumFin]
        have h1 : (k' + 1) * f j.castSucc ≤ (k' + 1) * f (Fin.last (k' + 1)) :=
          Nat.mul_le_mul_left (k' + 1) hcmp
        have h2 : sumFin (fun i : Fin (k' + 1) => f i.castSucc) ≤
            (k' + 1) * f (Fin.last (k' + 1)) := Nat.le_trans hj h1
        rw [Nat.succ_mul]
        exact Nat.add_le_add_right h2 (f (Fin.last (k' + 1)))
      · refine ⟨j.castSucc, ?_⟩
        simp only [sumFin]
        have h1 : f (Fin.last (k' + 1)) ≤ f j.castSucc := by omega
        rw [Nat.succ_mul]
        exact Nat.add_le_add hj h1

def divFin {m n : Nat} (x : Fin (m * n)) : Fin m :=
  ⟨x.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ x.isLt)⟩

def modFin {m n : Nat} (hn : n > 0) (x : Fin (m * n)) : Fin n :=
  ⟨x.val % n, Nat.mod_lt x.val hn⟩

def pairFin {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (i.val * n)) h1⟩

theorem divFin_pairFin {m n : Nat} (hn : n > 0) (i : Fin m) (j : Fin n) :
    divFin (pairFin i j) = i := by
  apply Fin.ext
  change (i.val * n + j.val) / n = i.val
  rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem modFin_pairFin {m n : Nat} (hn : n > 0) (i : Fin m) (j : Fin n) :
    modFin hn (pairFin i j) = j := by
  apply Fin.ext
  change (i.val * n + j.val) % n = j.val
  rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

theorem sumFin_add_split {a b : Nat} (f : Fin (a + b) → Nat) :
    sumFin f =
      sumFin (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      sumFin (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp only [sumFin, Nat.add_zero]
    exact sumFin_congr (fun i => rfl)
  | succ b' ih =>
    have hstep : sumFin (n := a + b' + 1) f =
        sumFin (fun i : Fin (a + b') => f i.castSucc) + f (Fin.last (a + b')) := rfl
    rw [hstep, ih (fun i => f i.castSucc)]
    have h1 : sumFin (fun i : Fin a => f (Fin.castSucc ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b')⟩)) =
        sumFin (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (b' + 1))⟩) :=
      sumFin_congr (fun i => congrArg f (Fin.ext rfl))
    have h2 : sumFin (fun j : Fin b' => f (Fin.castSucc ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) =
        sumFin (fun j : Fin b' => f ⟨a + j.castSucc.val, Nat.add_lt_add_left j.castSucc.isLt a⟩) :=
      sumFin_congr (fun j => congrArg f (Fin.ext rfl))
    have h3 : f (Fin.last (a + b')) =
        f ⟨a + (Fin.last b').val, Nat.add_lt_add_left (Fin.last b').isLt a⟩ :=
      congrArg f (Fin.ext rfl)
    rw [h1, h2, h3]
    simp only [sumFin]
    omega

theorem sumFin_mul_split {m n : Nat} (f : Fin (m * n) → Nat) :
    sumFin f = sumFin (fun i : Fin m => sumFin (fun j : Fin n => f (pairFin i j))) := by
  induction m with
  | zero =>
    rw [sumFin_cast (Nat.zero_mul n)]
    rfl
  | succ m' ih =>
    rw [sumFin_cast (Nat.succ_mul m' n), sumFin_add_split]
    rw [ih (fun x => f ⟨x.val, by
      have hx := x.isLt
      have hle : m' * n ≤ (m' + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ m')
      exact Nat.lt_of_lt_of_le hx hle⟩)]
    simp only [sumFin]
    have h1 : sumFin (fun i : Fin m' => sumFin (fun j : Fin n =>
        f ⟨(pairFin i j).val, by
          have hx := (pairFin i j).isLt
          have hle : m' * n ≤ (m' + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ m')
          exact Nat.lt_of_lt_of_le hx hle⟩)) =
        sumFin (fun i : Fin m' => sumFin (fun j : Fin n => f (pairFin i.castSucc j))) :=
      sumFin_congr (fun i => sumFin_congr (fun j => congrArg f (Fin.ext rfl)))
    have h2 : sumFin (fun j : Fin n =>
        f ⟨m' * n + j.val, (Nat.succ_mul m' n) ▸ (Nat.add_lt_add_left j.isLt (m' * n))⟩) =
        sumFin (fun j : Fin n => f (pairFin (Fin.last m') j)) :=
      sumFin_congr (fun j => congrArg f (Fin.ext rfl))
    rw [h1, h2]

def skipIdx {n : Nat} (u : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < u.val then
    ⟨i.val, Nat.lt_trans h u.isLt⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipIdx_ne {n : Nat} (u : Fin (n + 1)) (i : Fin n) : skipIdx u i ≠ u := by
  unfold skipIdx
  by_cases hlt : i.val < u.val
  · simp only [hlt, ↓reduceDIte]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  · simp only [hlt, ↓reduceDIte]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega

theorem exists_skipIdx_of_ne {n : Nat} (u v : Fin (n + 1)) (h : v ≠ u) :
    ∃ i : Fin n, skipIdx u i = v := by
  have hv : v.val ≠ u.val := fun heq => h (Fin.ext heq)
  by_cases hlt : v.val < u.val
  · refine ⟨⟨v.val, by omega⟩, ?_⟩
    unfold skipIdx
    simp [hlt]
  · refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
    unfold skipIdx
    have hnot : ¬ (v.val - 1 < u.val) := by omega
    simp only [hnot, ↓reduceDIte]
    apply Fin.ext
    dsimp
    omega

theorem sumFin_skip {n : Nat} (u : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    sumFin f = f u + sumFin (fun i : Fin n => f (skipIdx u i)) := by
  induction n with
  | zero =>
    have hu : u = Fin.last 0 := Fin.ext (by omega)
    subst hu
    simp [sumFin]
  | succ k ih =>
    by_cases hlast : u.val = k + 1
    · have hu : u = Fin.last (k + 1) := Fin.ext hlast
      subst hu
      have hstep : sumFin f = sumFin (fun i : Fin (k + 1) => f i.castSucc) + f (Fin.last (k + 1)) := rfl
      rw [hstep]
      have hcongr : sumFin (fun i : Fin (k + 1) => f (skipIdx (Fin.last (k + 1)) i)) =
          sumFin (fun i : Fin (k + 1) => f i.castSucc) := by
        apply sumFin_congr
        intro i
        unfold skipIdx
        have hi : i.val < (Fin.last (k + 1)).val := i.isLt
        simp only [hi, ↓reduceDIte]
        exact congrArg f (Fin.ext rfl)
      rw [hcongr, Nat.add_comm]
    · have hu_lt : u.val < k + 1 := by omega
      let u' : Fin (k + 1) := ⟨u.val, hu_lt⟩
      have hstep : sumFin f = sumFin (fun i : Fin (k + 1) => f i.castSucc) + f (Fin.last (k + 1)) := rfl
      rw [hstep, ih u' (fun i => f i.castSucc)]
      have hlast_eq : skipIdx u (Fin.last k) = Fin.last (k + 1) := by
        unfold skipIdx
        have hnot : ¬ (k < u.val) := by omega
        simp only [Fin.last, hnot, ↓reduceDIte]
      have hcast_eq : ∀ i : Fin k, skipIdx u i.castSucc = (skipIdx u' i).castSucc := by
        intro i
        apply Fin.ext
        unfold skipIdx
        by_cases hlt : i.val < u.val
        · simp [Fin.castSucc, u', hlt]
        · simp [Fin.castSucc, u', hlt]
      have hfu : f u'.castSucc = f u := congrArg f (Fin.ext rfl)
      rw [hfu]
      have hrhs : sumFin (fun i : Fin (k + 1) => f (skipIdx u i)) =
          sumFin (fun i : Fin k => f (skipIdx u' i).castSucc) + f (Fin.last (k + 1)) := by
        have hsplit : sumFin (fun i : Fin (k + 1) => f (skipIdx u i)) =
            sumFin (fun i : Fin k => f (skipIdx u i.castSucc)) + f (skipIdx u (Fin.last k)) := rfl
        rw [hsplit, hlast_eq]
        rw [sumFin_congr (fun i => by rw [hcast_eq i])]
      rw [hrhs]
      omega

theorem countFin_skip {n : Nat} (u : Fin (n + 1)) (p : Fin (n + 1) → Bool) :
    countFin p = (if p u then 1 else 0) + countFin (fun i : Fin n => p (skipIdx u i)) :=
  sumFin_skip u (fun i => if p i then 1 else 0)

theorem countFin_le_of_imp {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i, p i = true → q i = true) :
    countFin p ≤ countFin q := by
  apply sumFin_le
  intro i
  cases hp : p i
  · simp
  · simp [h i hp]

theorem countFin_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    countFin p = countFin q :=
  sumFin_congr (fun i => by rw [h i])

theorem countFin_pos_of_witness {n : Nat} {p : Fin n → Bool} (w : Fin n) (hw : p w = true) :
    1 ≤ countFin p := by
  cases n with
  | zero => exact Fin.elim0 w
  | succ m =>
    rw [countFin_skip w]
    simp [hw]

theorem countFin_eq_zero_iff {n : Nat} (p : Fin n → Bool) :
    countFin p = 0 ↔ ∀ i, p i = false := by
  constructor
  · intro h i
    cases hp : p i
    · rfl
    · have hpos := countFin_pos_of_witness i hp
      omega
  · intro h
    unfold countFin
    have h0 : sumFin (fun i : Fin n => if p i then 1 else 0) = sumFin (fun _ : Fin n => 0) :=
      sumFin_congr (fun i => by simp [h i])
    rw [h0, sumFin_const, Nat.mul_zero]

/-! ## Section 2: Simple Graphs, Booksize, Admissibility, and Extremal Function `F r n` -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

def emptyGraph (n : Nat) : SimpleGraph n where
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

def deg {n : Nat} (G : SimpleGraph n) (u : Fin n) : Nat :=
  countFin (fun w => G.adj u w)

def codeg {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Nat :=
  countFin (fun w => G.adj u w && G.adj v w)

theorem codeg_self {n : Nat} (G : SimpleGraph n) (u : Fin n) :
    codeg G u u = deg G u := by
  apply countFin_congr
  intro w
  simp

theorem codeg_symm {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    codeg G u v = codeg G v u := by
  apply countFin_congr
  intro w
  exact Bool.and_comm (G.adj u w) (G.adj v w)

def twiceEdges {n : Nat} (G : SimpleGraph n) : Nat :=
  sumFin (fun u => deg G u)

def upperEdges {n : Nat} (G : SimpleGraph n) : Nat :=
  sumFin (fun u => sumFin (fun v => if u.val < v.val && G.adj u v then 1 else 0))

theorem twiceEdges_eq_two_mul_upper {n : Nat} (G : SimpleGraph n) :
    twiceEdges G = 2 * upperEdges G := by
  unfold twiceEdges deg countFin upperEdges
  have hsplit : ∀ u : Fin n,
      sumFin (fun v => if G.adj u v then 1 else 0) =
      sumFin (fun v => if u.val < v.val && G.adj u v then 1 else 0) +
      sumFin (fun v => if v.val < u.val && G.adj u v then 1 else 0) := by
    intro u
    rw [← sumFin_add]
    apply sumFin_congr
    intro v
    by_cases hlt : u.val < v.val
    · have hgt : ¬ (v.val < u.val) := by omega
      simp [hlt, hgt]
    · by_cases hgt : v.val < u.val
      · simp [hlt, hgt]
      · have heq : u = v := Fin.ext (by omega)
        subst heq
        simp [G.loopless]
  rw [sumFin_congr hsplit, sumFin_add]
  have hlower :
      sumFin (fun u => sumFin (fun v => if v.val < u.val && G.adj u v then 1 else 0)) =
      sumFin (fun u => sumFin (fun v => if u.val < v.val && G.adj u v then 1 else 0)) := by
    rw [sumFin_comm]
    apply sumFin_congr
    intro v
    apply sumFin_congr
    intro u
    rw [G.symm u v]
  rw [hlower]
  omega

def edgeCount {n : Nat} (G : SimpleGraph n) : Nat :=
  upperEdges G

theorem two_mul_edgeCount {n : Nat} (G : SimpleGraph n) :
    2 * edgeCount G = twiceEdges G :=
  (twiceEdges_eq_two_mul_upper G).symm

theorem edgeCount_le_sq {n : Nat} (G : SimpleGraph n) :
    edgeCount G ≤ n * n := by
  have h2 : 2 * edgeCount G ≤ n * n := by
    rw [two_mul_edgeCount]
    unfold twiceEdges deg countFin
    have hrow : ∀ u : Fin n, sumFin (fun w => if G.adj u w then 1 else 0) ≤ n := by
      intro u
      have := sumFin_le (f := fun w => if G.adj u w then 1 else 0) (g := fun _ => 1)
        (fun w => by split <;> omega)
      rw [sumFin_const, Nat.mul_one] at this
      exact this
    have := sumFin_le hrow
    rw [sumFin_const] at this
    exact this
  omega

/-- A graph is `F_r`-admissible iff every edge lies in at least 1 and at most `r - 1` triangles
    (written `1 ≤ codeg G u v ∧ codeg G u v + 1 ≤ r` to avoid `Nat` subtraction). -/
def IsAdmissible (r : Nat) {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → 1 ≤ codeg G u v ∧ codeg G u v + 1 ≤ r

theorem emptyGraph_admissible (r n : Nat) : IsAdmissible r (emptyGraph n) := by
  intro u v h
  simp [emptyGraph] at h

theorem edgeCount_empty (n : Nat) : edgeCount (emptyGraph n) = 0 := by
  have h2 : 2 * edgeCount (emptyGraph n) = 0 := by
    rw [two_mul_edgeCount]
    unfold twiceEdges deg countFin emptyGraph
    have h0 : ∀ _u : Fin n, sumFin (fun _i : Fin n => if false = true then 1 else 0) = 0 := by
      intro _u
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sumFin_const, Nat.mul_zero]
    rw [sumFin_congr h0, sumFin_const, Nat.mul_zero]
  omega

theorem exists_max_of_bounded (P : Nat → Prop) (B : Nat)
    (hne : ∃ m, P m) (hbd : ∀ m, P m → m ≤ B) :
    ∃ M, P M ∧ ∀ m, P m → m ≤ M := by
  induction B with
  | zero =>
    obtain ⟨m, hm⟩ := hne
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero (hbd m hm)
    subst hm0
    exact ⟨0, hm, fun k hk => hbd k hk⟩
  | succ B' ih =>
    by_cases htop : P (B' + 1)
    · exact ⟨B' + 1, htop, hbd⟩
    · apply ih
      intro m hm
      have hle := hbd m hm
      by_cases heq : m = B' + 1
      · subst heq; exact absurd hm htop
      · omega

theorem F_exists (r n : Nat) :
    ∃ M, (∃ G : SimpleGraph n, IsAdmissible r G ∧ edgeCount G = M) ∧
         (∀ G : SimpleGraph n, IsAdmissible r G → edgeCount G ≤ M) := by
  let P : Nat → Prop := fun m => ∃ G : SimpleGraph n, IsAdmissible r G ∧ edgeCount G = m
  have hne : ∃ m, P m := ⟨0, emptyGraph n, emptyGraph_admissible r n, edgeCount_empty n⟩
  have hbd : ∀ m, P m → m ≤ n * n := by
    rintro m ⟨G, _, rfl⟩
    exact edgeCount_le_sq G
  obtain ⟨M, hPM, hmax⟩ := exists_max_of_bounded P (n * n) hne hbd
  refine ⟨M, hPM, ?_⟩
  intro G hG
  exact hmax (edgeCount G) ⟨G, hG, rfl⟩

/-- `F r n` is the exact maximum number of edges in an `F_r`-admissible `n`-vertex graph. -/
noncomputable def F (r n : Nat) : Nat :=
  Classical.choose (F_exists r n)

theorem F_achieved (r n : Nat) :
    ∃ G : SimpleGraph n, IsAdmissible r G ∧ edgeCount G = F r n :=
  (Classical.choose_spec (F_exists r n)).1

theorem F_ge (r n : Nat) (G : SimpleGraph n) (h : IsAdmissible r G) :
    edgeCount G ≤ F r n :=
  (Classical.choose_spec (F_exists r n)).2 G h

theorem F_mono_r {r n : Nat} : F r n ≤ F (r + 1) n := by
  obtain ⟨G, hG, hE⟩ := F_achieved r n
  rw [← hE]
  apply F_ge (r + 1) n G
  intro u v huv
  obtain ⟨h1, h2⟩ := hG u v huv
  exact ⟨h1, by omega⟩

/-- Exact equivalence with Erdős #600 threshold `e(n, r) = F r n + 1`:
    Every locally-triangle-covered `n`-vertex graph with ≥ `F r n + 1` edges has an edge in ≥ `r`
    triangles, and `F r n + 1` is minimal with this property. -/
theorem threshold_equiv (r n : Nat) :
    (∀ G : SimpleGraph n,
      (∀ u v, G.adj u v = true → 1 ≤ codeg G u v) →
      F r n + 1 ≤ edgeCount G →
      ∃ u v, G.adj u v = true ∧ r ≤ codeg G u v) ∧
    (∀ m < F r n + 1,
      ∃ G : SimpleGraph n,
        (∀ u v, G.adj u v = true → 1 ≤ codeg G u v) ∧
        m ≤ edgeCount G ∧
        ∀ u v, G.adj u v = true → codeg G u v < r) := by
  constructor
  · intro G htri hedge
    by_cases hex : ∃ u v, G.adj u v = true ∧ r ≤ codeg G u v
    · exact hex
    · exfalso
      have hadm : IsAdmissible r G := by
        intro u v huv
        have h1 := htri u v huv
        have hlt : ¬ (r ≤ codeg G u v) := fun hge => hex ⟨u, v, huv, hge⟩
        exact ⟨h1, by omega⟩
      have hle := F_ge r n G hadm
      omega
  · intro m hm
    obtain ⟨G, hG, hE⟩ := F_achieved r n
    refine ⟨G, ?_, by omega, ?_⟩
    · intro u v huv; exact (hG u v huv).1
    · intro u v huv; have := (hG u v huv).2; omega

/-! ## Section 3: Theorem 1 — Non-Adjacent Twin-Clone Lemma & Handshaking Bound -/

def twinClone {m : Nat} (G : SimpleGraph m) (v : Fin m) : SimpleGraph (m + 1) where
  adj x y :=
    if hx : x.val < m then
      if hy : y.val < m then
        G.adj ⟨x.val, hx⟩ ⟨y.val, hy⟩
      else
        G.adj ⟨x.val, hx⟩ v
    else
      if hy : y.val < m then
        G.adj v ⟨y.val, hy⟩
      else
        false
  symm x y := by
    by_cases hx : x.val < m <;> by_cases hy : y.val < m <;> simp [hx, hy, G.symm]
  loopless x := by
    by_cases hx : x.val < m <;> simp [hx, G.loopless]

theorem twinClone_adj_cast_cast {m : Nat} (G : SimpleGraph m) (v x y : Fin m) :
    (twinClone G v).adj x.castSucc y.castSucc = G.adj x y := by
  simp [twinClone, Fin.castSucc]

theorem twinClone_adj_cast_last {m : Nat} (G : SimpleGraph m) (v x : Fin m) :
    (twinClone G v).adj x.castSucc (Fin.last m) = G.adj x v := by
  simp [twinClone, Fin.castSucc, Fin.last]

theorem twinClone_adj_last_cast {m : Nat} (G : SimpleGraph m) (v y : Fin m) :
    (twinClone G v).adj (Fin.last m) y.castSucc = G.adj v y := by
  simp [twinClone, Fin.castSucc, Fin.last]

theorem twinClone_adj_last_last {m : Nat} (G : SimpleGraph m) (v : Fin m) :
    (twinClone G v).adj (Fin.last m) (Fin.last m) = false := by
  simp [twinClone, Fin.last]

theorem twinClone_codeg_old {m : Nat} (G : SimpleGraph m) (v x y : Fin m) :
    codeg (twinClone G v) x.castSucc y.castSucc =
      codeg G x y + (if G.adj x v && G.adj y v then 1 else 0) := by
  unfold codeg countFin
  change sumFin (fun i : Fin m =>
      if (twinClone G v).adj x.castSucc i.castSucc && (twinClone G v).adj y.castSucc i.castSucc
      then 1 else 0) +
    (if (twinClone G v).adj x.castSucc (Fin.last m) && (twinClone G v).adj y.castSucc (Fin.last m)
     then 1 else 0) = _
  rw [sumFin_congr (fun i => by rw [twinClone_adj_cast_cast, twinClone_adj_cast_cast]),
      twinClone_adj_cast_last, twinClone_adj_cast_last]

theorem twinClone_codeg_new {m : Nat} (G : SimpleGraph m) (v x : Fin m) :
    codeg (twinClone G v) x.castSucc (Fin.last m) = codeg G x v := by
  unfold codeg countFin
  change sumFin (fun i : Fin m =>
      if (twinClone G v).adj x.castSucc i.castSucc && (twinClone G v).adj (Fin.last m) i.castSucc
      then 1 else 0) +
    (if (twinClone G v).adj x.castSucc (Fin.last m) && (twinClone G v).adj (Fin.last m) (Fin.last m)
     then 1 else 0) = _
  rw [sumFin_congr (fun i => by rw [twinClone_adj_cast_cast, twinClone_adj_last_cast]),
      twinClone_adj_last_last]
  simp

theorem twinClone_admissible {m r : Nat} (G : SimpleGraph m) (v : Fin m)
    (hG : IsAdmissible r G) : IsAdmissible (r + 1) (twinClone G v) := by
  intro x y hxy
  by_cases hx : x.val < m
  · let x' : Fin m := ⟨x.val, hx⟩
    have hx_eq : x = x'.castSucc := Fin.ext rfl
    by_cases hy : y.val < m
    · let y' : Fin m := ⟨y.val, hy⟩
      have hy_eq : y = y'.castSucc := Fin.ext rfl
      rw [hx_eq, hy_eq] at hxy ⊢
      rw [twinClone_adj_cast_cast] at hxy
      obtain ⟨h1, h2⟩ := hG x' y' hxy
      rw [twinClone_codeg_old]
      split <;> omega
    · have hy_eq : y = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [hx_eq, hy_eq] at hxy ⊢
      rw [twinClone_adj_cast_last] at hxy
      obtain ⟨h1, h2⟩ := hG x' v hxy
      rw [twinClone_codeg_new]
      omega
  · have hx_eq : x = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    by_cases hy : y.val < m
    · let y' : Fin m := ⟨y.val, hy⟩
      have hy_eq : y = y'.castSucc := Fin.ext rfl
      rw [hx_eq, hy_eq] at hxy ⊢
      rw [twinClone_adj_last_cast, G.symm] at hxy
      obtain ⟨h1, h2⟩ := hG y' v hxy
      rw [codeg_symm, twinClone_codeg_new]
      omega
    · have hy_eq : y = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [hx_eq, hy_eq, twinClone_adj_last_last] at hxy
      cases hxy

theorem twinClone_edgeCount {m : Nat} (G : SimpleGraph m) (v : Fin m) :
    edgeCount (twinClone G v) = edgeCount G + deg G v := by
  have h2 : 2 * edgeCount (twinClone G v) = 2 * (edgeCount G + deg G v) := by
    rw [two_mul_edgeCount, Nat.mul_add, two_mul_edgeCount]
    unfold twiceEdges
    change sumFin (fun u : Fin m => deg (twinClone G v) u.castSucc) +
      deg (twinClone G v) (Fin.last m) = _
    have hlast : deg (twinClone G v) (Fin.last m) = deg G v := by
      unfold deg countFin
      change sumFin (fun i : Fin m => if (twinClone G v).adj (Fin.last m) i.castSucc then 1 else 0) +
        (if (twinClone G v).adj (Fin.last m) (Fin.last m) then 1 else 0) = _
      rw [sumFin_congr (fun i => by rw [twinClone_adj_last_cast]), twinClone_adj_last_last]
      simp
    have hdeg : ∀ u : Fin m, deg (twinClone G v) u.castSucc =
        deg G u + (if G.adj u v then 1 else 0) := by
      intro u
      unfold deg countFin
      change sumFin (fun i : Fin m => if (twinClone G v).adj u.castSucc i.castSucc then 1 else 0) +
        (if (twinClone G v).adj u.castSucc (Fin.last m) then 1 else 0) = _
      rw [sumFin_congr (fun i => by rw [twinClone_adj_cast_cast]), twinClone_adj_cast_last]
    rw [sumFin_congr hdeg, sumFin_add, hlast]
    have hsym : sumFin (fun u : Fin m => if G.adj u v then 1 else 0) = deg G v := by
      unfold deg countFin
      exact sumFin_congr (fun u => by rw [G.symm])
    rw [hsym]
    have htw : sumFin (fun u : Fin m => deg G u) = sumFin (deg G) := rfl
    rw [htw]
    omega
  omega

/-- **Theorem 1 (Exact Twin-Clone Extremal Inequality):**
    For all `r` and `m ≥ 1`, `(m + 2) * F r m ≤ m * F (r + 1) (m + 1)`. -/
theorem twinClone_F_bound (r m : Nat) (hm : m ≥ 1) :
    (m + 2) * F r m ≤ m * F (r + 1) (m + 1) := by
  obtain ⟨G, hG, hE⟩ := F_achieved r m
  obtain ⟨v, hv⟩ := sumFin_exists_ge_avg (by omega : m > 0) (fun u => deg G u)
  have hv' : 2 * edgeCount G ≤ m * deg G v := by
    rw [two_mul_edgeCount]; exact hv
  have hclone := F_ge (r + 1) (m + 1) (twinClone G v) (twinClone_admissible G v hG)
  rw [twinClone_edgeCount] at hclone
  have hmul : m * (edgeCount G + deg G v) ≤ m * F (r + 1) (m + 1) :=
    Nat.mul_le_mul_left m hclone
  rw [← hE, Nat.add_mul m 2]
  have hle : m * edgeCount G + 2 * edgeCount G ≤ m * (edgeCount G + deg G v) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add_left hv' _
  exact Nat.le_trans hle hmul

/-! ## Section 4: Theorem 2 — Uniform `k`-Blowup and `r = 2` Dyadic Bound -/

def kBlowup {m : Nat} (G : SimpleGraph m) (k : Nat) (_hk : k > 0) : SimpleGraph (m * k) where
  adj x y := G.adj (divFin x) (divFin y)
  symm _ _ := G.symm _ _
  loopless _ := G.loopless _

theorem kBlowup_codeg {m : Nat} (G : SimpleGraph m) (k : Nat) (hk : k > 0)
    (x y : Fin (m * k)) :
    codeg (kBlowup G k hk) x y = k * codeg G (divFin x) (divFin y) := by
  unfold codeg countFin
  rw [sumFin_mul_split]
  have hinner : ∀ i : Fin m,
      sumFin (fun j : Fin k =>
        if (kBlowup G k hk).adj x (pairFin i j) && (kBlowup G k hk).adj y (pairFin i j)
        then 1 else 0) =
      k * (if G.adj (divFin x) i && G.adj (divFin y) i then 1 else 0) := by
    intro i
    have hconst : ∀ j : Fin k,
        (if (kBlowup G k hk).adj x (pairFin i j) && (kBlowup G k hk).adj y (pairFin i j)
         then 1 else 0) =
        (if G.adj (divFin x) i && G.adj (divFin y) i then 1 else 0) := by
      intro j
      change (if G.adj (divFin x) (divFin (pairFin i j)) && G.adj (divFin y) (divFin (pairFin i j))
              then 1 else 0) = _
      rw [divFin_pairFin hk i j]
    rw [sumFin_congr hconst, sumFin_const]
  rw [sumFin_congr hinner, sumFin_mul_left]

theorem kBlowup_deg {m : Nat} (G : SimpleGraph m) (k : Nat) (hk : k > 0) (x : Fin (m * k)) :
    deg (kBlowup G k hk) x = k * deg G (divFin x) := by
  rw [← codeg_self, kBlowup_codeg, codeg_self]

theorem kBlowup_edgeCount {m : Nat} (G : SimpleGraph m) (k : Nat) (hk : k > 0) :
    edgeCount (kBlowup G k hk) = k * k * edgeCount G := by
  have h2 : 2 * edgeCount (kBlowup G k hk) = 2 * (k * k * edgeCount G) := by
    rw [two_mul_edgeCount]
    have hmul : 2 * (k * k * edgeCount G) = k * k * twiceEdges G := by
      rw [← two_mul_edgeCount, Nat.mul_left_comm]
    rw [hmul]
    unfold twiceEdges
    rw [sumFin_mul_split]
    have hinner : ∀ i : Fin m,
        sumFin (fun j : Fin k => deg (kBlowup G k hk) (pairFin i j)) = k * k * deg G i := by
      intro i
      have hconst : ∀ j : Fin k, deg (kBlowup G k hk) (pairFin i j) = k * deg G i := by
        intro j
        rw [kBlowup_deg, divFin_pairFin hk i j]
      rw [sumFin_congr hconst, sumFin_const, Nat.mul_assoc]
    rw [sumFin_congr hinner, sumFin_mul_left]
  omega

theorem kBlowup_admissible_of_F2 {m : Nat} (G : SimpleGraph m) (k : Nat) (hk : k > 0)
    (hG : IsAdmissible 2 G) : IsAdmissible (k + 1) (kBlowup G k hk) := by
  intro x y hxy
  rw [kBlowup_codeg]
  obtain ⟨h1, h2⟩ := hG (divFin x) (divFin y) hxy
  have hceq : codeg G (divFin x) (divFin y) = 1 := by omega
  rw [hceq, Nat.mul_one]
  omega

/-- **Theorem 2a (General `k`-Blowup Bound):**
    For every `k ≥ 1` and `m`, `k^2 * F 2 m ≤ F (k + 1) (m * k)`. -/
theorem k_blowup_F_bound (k m : Nat) (hk : k ≥ 1) :
    k * k * F 2 m ≤ F (k + 1) (m * k) := by
  obtain ⟨G, hG, hE⟩ := F_achieved 2 m
  have h := F_ge (k + 1) (m * k) (kBlowup G k (by omega)) (kBlowup_admissible_of_F2 G k (by omega) hG)
  rw [kBlowup_edgeCount, hE] at h
  exact h

/-- **Theorem 2b (Exact `r = 2` Dyadic 2-Blowup Bound):**
    For every `m`, `4 * F 2 m ≤ F 3 (2 * m)`. -/
theorem two_blowup_F_bound (m : Nat) :
    4 * F 2 m ≤ F 3 (2 * m) := by
  have h := k_blowup_F_bound 2 m (by omega)
  have heq : m * 2 = 2 * m := Nat.mul_comm m 2
  rw [heq] at h
  exact h

/-! ## Section 5: Theorem 3 — Telescoping (unconditional), then conditional `limsup = ∞` and Super-Near-Quadratic Gap -/

/-- Pure-`Nat` exact telescoping invariant for Theorem 1 (`r ≥ 2`). -/
theorem telescoping_general (r N0 M C : Nat) (hN0 : N0 ≥ 1) (hNM : N0 ≤ M)
    (hgap : ∀ n, N0 < n → n ≤ M → F (r + 1) n ≤ F r n + C) :
    M * (M + 1) * F r N0 + C * N0 * (N0 + 1) * M ≤
      N0 * (N0 + 1) * F r M + C * N0 * M * (M + 1) := by
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hbase : N0 = k + 1
    · subst hbase
      rw [Nat.mul_right_comm (C * (k + 1)) (k + 1 + 1) (k + 1)]
      exact Nat.le_refl _
    · have hk_ge : N0 ≤ k := by omega
      have hk_pos : k > 0 := by omega
      have hih := ih hk_ge (fun n h1 h2 => hgap n h1 (Nat.le_succ_of_le h2))
      have hclone := twinClone_F_bound r k (by omega)
      have hstep := hgap (k + 1) (by omega) (Nat.le_refl (k + 1))
      have hcomb : (k + 2) * F r k ≤ k * (F r (k + 1) + C) :=
        Nat.le_trans hclone (Nat.mul_le_mul_left k hstep)
      have hmul := Nat.mul_le_mul_right (k + 2) hih
      have hsub : N0 * (N0 + 1) * F r k * (k + 2) ≤
          N0 * (N0 + 1) * (k * (F r (k + 1) + C)) := by
        have hassoc : N0 * (N0 + 1) * F r k * (k + 2) = N0 * (N0 + 1) * ((k + 2) * F r k) := by
          rw [Nat.mul_assoc, Nat.mul_comm (F r k) (k + 2)]
        rw [hassoc]
        exact Nat.mul_le_mul_left (N0 * (N0 + 1)) hcomb
      have hmid : (k * (k + 1) * F r N0 + C * N0 * (N0 + 1) * k) * (k + 2) ≤
          N0 * (N0 + 1) * (k * (F r (k + 1) + C)) + C * N0 * k * (k + 1) * (k + 2) := by
        rw [Nat.add_mul (N0 * (N0 + 1) * F r k) (C * N0 * k * (k + 1)) (k + 2)] at hmul
        exact Nat.le_trans hmul (Nat.add_le_add_right hsub _)
      have hlhs : k * ((k + 1) * (k + 2) * F r N0 + C * N0 * (N0 + 1) * (k + 1) + C * N0 * (N0 + 1)) =
          (k * (k + 1) * F r N0 + C * N0 * (N0 + 1) * k) * (k + 2) := by
        have e1 : k * ((k + 1) * (k + 2) * F r N0) = k * (k + 1) * F r N0 * (k + 2) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have e2 : C * N0 * (N0 + 1) * (k + 1) + C * N0 * (N0 + 1) = C * N0 * (N0 + 1) * (k + 2) := by
          rw [Nat.mul_succ (C * N0 * (N0 + 1)) (k + 1)]
        have e3 : k * (C * N0 * (N0 + 1) * (k + 2)) = C * N0 * (N0 + 1) * k * (k + 2) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [Nat.add_assoc, e2, Nat.mul_add, e1, e3, Nat.add_mul]
      have hrhs : k * (N0 * (N0 + 1) * F r (k + 1) + C * N0 * (k + 1) * (k + 2) + C * N0 * (N0 + 1)) =
          N0 * (N0 + 1) * (k * (F r (k + 1) + C)) + C * N0 * k * (k + 1) * (k + 2) := by
        have a1 : k * (N0 * (N0 + 1) * F r (k + 1)) = N0 * (N0 + 1) * (k * F r (k + 1)) := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
        have a2 : k * (C * N0 * (N0 + 1)) = N0 * (N0 + 1) * (k * C) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have a3 : k * (C * N0 * (k + 1) * (k + 2)) = C * N0 * k * (k + 1) * (k + 2) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have a4 : N0 * (N0 + 1) * (k * (F r (k + 1) + C)) =
            N0 * (N0 + 1) * (k * F r (k + 1)) + N0 * (N0 + 1) * (k * C) := by
          rw [Nat.mul_add k, Nat.mul_add (N0 * (N0 + 1))]
        rw [Nat.mul_add, Nat.mul_add, a1, a2, a3, a4]
        simp only [Nat.add_assoc, Nat.add_comm]
      have hfull : k * ((k + 1) * (k + 2) * F r N0 + C * N0 * (N0 + 1) * (k + 1) + C * N0 * (N0 + 1)) ≤
          k * (N0 * (N0 + 1) * F r (k + 1) + C * N0 * (k + 1) * (k + 2) + C * N0 * (N0 + 1)) := by
        rw [hlhs, hrhs]
        exact hmid
      have hcancel := Nat.le_of_mul_le_mul_left hfull hk_pos
      exact Nat.le_of_add_le_add_right hcancel

/-- **Theorem 3a (General `r ≥ 2` `limsup = ∞`, CONDITIONAL on the hypotheses `h_superlin`
    and `h_subquad`, which are not proved in this file):**
    Given the Ruzsa–Szemerédi-type hypotheses `F_r(n)/n → ∞` and `F_r(n)/n² → 0` (along
    subsequences, as stated precisely by the two hypotheses),
    for every `r`, `C`, and `N0`, there exists `n > N0` with `F (r + 1) n > F r n + C`. -/
theorem limsup_unbounded_general (r : Nat)
    (h_superlin : ∀ B N, ∃ n, n ≥ N ∧ n ≥ 1 ∧ F r n > B * n)
    (h_subquad : ∀ p q N, p > 0 → q > 0 → ∃ M, M ≥ N ∧ p * F r M < q * (M * (M + 1))) :
    ∀ C N0, ∃ n, n > N0 ∧ F (r + 1) n > F r n + C := by
  intro C N0
  by_cases hex : ∃ n, n > N0 ∧ F (r + 1) n > F r n + C
  · exact hex
  · exfalso
    have hbound : ∀ n, n > N0 → F (r + 1) n ≤ F r n + C := by
      intro n hn
      have hnot : ¬ (F (r + 1) n > F r n + C) := fun h => hex ⟨n, hn, h⟩
      omega
    obtain ⟨N1, hN1_ge, hN1_pos, hN1_big⟩ := h_superlin C (N0 + 1)
    let gap := F r N1 - C * N1
    have hgap_pos : gap > 0 := by omega
    obtain ⟨M, hM_ge, hM_small⟩ := h_subquad (N1 * (N1 + 1)) gap N1
      (Nat.mul_pos (by omega) (by omega)) hgap_pos
    have htele := telescoping_general r N1 M C hN1_pos hM_ge
      (fun n h1 _ => hbound n (by omega))
    have h1 : M * (M + 1) * F r N1 ≤ N1 * (N1 + 1) * F r M + C * N1 * M * (M + 1) := by omega
    have h2 : gap * (M * (M + 1)) + C * N1 * M * (M + 1) = M * (M + 1) * F r N1 := by
      have hdecomp : gap + C * N1 = F r N1 := by omega
      have h3 : C * N1 * M * (M + 1) = C * N1 * (M * (M + 1)) := Nat.mul_assoc _ _ _
      rw [h3, ← Nat.add_mul, hdecomp, Nat.mul_comm]
    omega

/-- Pure-`Nat` dyadic telescoping invariant for `r = 2` (from `4 * F 2 m ≤ F 3 (2 * m)`). -/
theorem dyadic_telescoping (n0 K M : Nat)
    (hgap : ∀ j, 1 ≤ j → j ≤ K → F 3 (2 ^ j * n0) ≤ F 2 (2 ^ j * n0) + M) :
    3 * 4 ^ K * F 2 n0 + M ≤ 3 * F 2 (2 ^ K * n0) + 4 ^ K * M := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hih := ih (fun j h1 h2 => hgap j h1 (Nat.le_succ_of_le h2))
    have hstep := hgap (k + 1) (by omega) (Nat.le_refl (k + 1))
    have hblow := two_blowup_F_bound (2 ^ k * n0)
    have hpow : 2 * (2 ^ k * n0) = 2 ^ (k + 1) * n0 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
    rw [hpow] at hblow
    have hcomb : 4 * F 2 (2 ^ k * n0) ≤ F 2 (2 ^ (k + 1) * n0) + M :=
      Nat.le_trans hblow hstep
    have hmul := Nat.mul_le_mul_left 4 hih
    have h4pow : 4 * 4 ^ k = 4 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlhs : 4 * (3 * 4 ^ k * F 2 n0 + M) = 3 * 4 ^ (k + 1) * F 2 n0 + 4 * M := by
      rw [Nat.mul_add]
      have : 4 * (3 * 4 ^ k * F 2 n0) = 3 * (4 * 4 ^ k) * F 2 n0 := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [this, h4pow]
    have hrhs : 4 * (3 * F 2 (2 ^ k * n0) + 4 ^ k * M) =
        3 * (4 * F 2 (2 ^ k * n0)) + 4 ^ (k + 1) * M := by
      rw [Nat.mul_add]
      have a1 : 4 * (3 * F 2 (2 ^ k * n0)) = 3 * (4 * F 2 (2 ^ k * n0)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have a2 : 4 * (4 ^ k * M) = 4 ^ (k + 1) * M := by rw [← Nat.mul_assoc, h4pow]
      rw [a1, a2]
    rw [hlhs, hrhs] at hmul
    have h3comb : 3 * (4 * F 2 (2 ^ k * n0)) ≤ 3 * F 2 (2 ^ (k + 1) * n0) + 3 * M := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left 3 hcomb
    omega

/-- **Theorem 3b (Dyadic Ray Lower Bound for `r = 2`, CONDITIONAL on `h_subquad`,
    which is not proved in this file):**
    Under `F_2(n) = o(n²)`, along EVERY dyadic ray `{2^j * n0}`,
    `sup_{j ≥ 1} (F 3 (2^j * n0) - F 2 (2^j * n0)) ≥ 3 * F 2 n0`.
    This is an ADDITIVE bound only; it does not give a lower bound on the relative gap. -/
theorem dyadic_sup_ge_3F2 (n0 M : Nat) (hM : M < 3 * F 2 n0)
    (h_subquad : ∀ p q, p > 0 → q > 0 → ∃ K, p * F 2 (2 ^ K * n0) < q * 4 ^ K) :
    ∃ j ≥ 1, F 3 (2 ^ j * n0) > F 2 (2 ^ j * n0) + M := by
  by_cases hex : ∃ j ≥ 1, F 3 (2 ^ j * n0) > F 2 (2 ^ j * n0) + M
  · exact hex
  · exfalso
    have hbound : ∀ j ≥ 1, F 3 (2 ^ j * n0) ≤ F 2 (2 ^ j * n0) + M := by
      intro j hj
      have hnot : ¬ (F 3 (2 ^ j * n0) > F 2 (2 ^ j * n0) + M) := fun h => hex ⟨j, hj, h⟩
      omega
    let gap := 3 * F 2 n0 - M
    have hgap_pos : gap > 0 := by omega
    obtain ⟨K, hK⟩ := h_subquad 3 gap (by omega) hgap_pos
    have htele := dyadic_telescoping n0 K M (fun j h1 _ => hbound j h1)
    have hdecomp : gap * 4 ^ K + 4 ^ K * M = 3 * 4 ^ K * F 2 n0 := by
      have h1 : gap + M = 3 * F 2 n0 := by omega
      have h2 : 4 ^ K * M = M * 4 ^ K := Nat.mul_comm _ _
      rw [h2, ← Nat.add_mul, h1]
      simp only [Nat.mul_assoc, Nat.mul_comm]
    omega

theorem nat_pow_lt_pow {a b q : Nat} (hq : q ≥ 1) (hlt : b < a) : b ^ q < a ^ q := by
  induction q with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hlt
    | succ k' =>
      have h1 := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      cases b with
      | zero =>
        rw [Nat.mul_zero]
        exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      | succ b' =>
        have h2 : (b' + 1) ^ (k' + 1) * (b' + 1) < a ^ (k' + 1) * (b' + 1) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos b')
        have h3 : a ^ (k' + 1) * (b' + 1) < a ^ (k' + 1) * a :=
          Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by omega))
        exact Nat.lt_trans h2 h3

theorem nat_le_of_pow_le {a b q : Nat} (hq : q ≥ 1) (h : a ^ q ≤ b ^ q) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hpow := nat_pow_lt_pow hq (by omega : b < a)
    omega

/-- Single `q`-step block inequality for `super_near_quadratic_r2`. -/
theorem block_step_r2 (n0 q b M0 : Nat)
    (hstep : ∀ t, 1 ≤ t → t ≤ q →
      2 ^ b * (F 3 (2 ^ (q * b + t) * n0) - F 2 (2 ^ (q * b + t) * n0)) ≤
        M0 * 4 ^ (q * b + t)) :
    2 ^ b * 4 ^ q * F 2 (2 ^ (q * b) * n0) ≤
      2 ^ b * F 2 (2 ^ (q * b + q) * n0) + q * M0 * 4 ^ (q * b + q) := by
  suffices hgen : ∀ s ≤ q,
      2 ^ b * 4 ^ s * F 2 (2 ^ (q * b) * n0) ≤
        2 ^ b * F 2 (2 ^ (q * b + s) * n0) + s * M0 * 4 ^ (q * b + s) by
    exact hgen q (Nat.le_refl q)
  intro s hs
  induction s with
  | zero => simp
  | succ s' ih =>
    have hih := ih (Nat.le_of_succ_le hs)
    have hblow := two_blowup_F_bound (2 ^ (q * b + s') * n0)
    have hpow2 : 2 * (2 ^ (q * b + s') * n0) = 2 ^ (q * b + (s' + 1)) * n0 := by
      have : q * b + (s' + 1) = (q * b + s') + 1 := by omega
      rw [this, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ (q * b + s'))]
    rw [hpow2] at hblow
    have hmono : F 2 (2 ^ (q * b + (s' + 1)) * n0) ≤ F 3 (2 ^ (q * b + (s' + 1)) * n0) := F_mono_r
    have hgap_t := hstep (s' + 1) (by omega) hs
    have hcomb : 2 ^ b * (4 * F 2 (2 ^ (q * b + s') * n0)) ≤
        2 ^ b * F 2 (2 ^ (q * b + (s' + 1)) * n0) + M0 * 4 ^ (q * b + (s' + 1)) := by
      have h1 : 4 * F 2 (2 ^ (q * b + s') * n0) ≤
          F 2 (2 ^ (q * b + (s' + 1)) * n0) +
          (F 3 (2 ^ (q * b + (s' + 1)) * n0) - F 2 (2 ^ (q * b + (s' + 1)) * n0)) := by omega
      have h2 := Nat.mul_le_mul_left (2 ^ b) h1
      rw [Nat.mul_add] at h2
      exact Nat.le_trans h2 (Nat.add_le_add_left hgap_t _)
    have hmul4 := Nat.mul_le_mul_left 4 hih
    have h4s : 4 * 4 ^ s' = 4 ^ (s' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4qbs : 4 * 4 ^ (q * b + s') = 4 ^ (q * b + (s' + 1)) := by
      have : q * b + (s' + 1) = (q * b + s') + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hlhs : 4 * (2 ^ b * 4 ^ s' * F 2 (2 ^ (q * b) * n0)) =
        2 ^ b * 4 ^ (s' + 1) * F 2 (2 ^ (q * b) * n0) := by
      have : 4 * (2 ^ b * 4 ^ s' * F 2 (2 ^ (q * b) * n0)) =
          2 ^ b * (4 * 4 ^ s') * F 2 (2 ^ (q * b) * n0) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [this, h4s]
    have hrhs1 : 4 * (2 ^ b * F 2 (2 ^ (q * b + s') * n0)) =
        2 ^ b * (4 * F 2 (2 ^ (q * b + s') * n0)) := by
      simp only [Nat.mul_assoc, Nat.mul_comm]
    have hrhs2 : 4 * (s' * M0 * 4 ^ (q * b + s')) = s' * M0 * 4 ^ (q * b + (s' + 1)) := by
      have : 4 * (s' * M0 * 4 ^ (q * b + s')) = s' * M0 * (4 * 4 ^ (q * b + s')) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [this, h4qbs]
    rw [hlhs, Nat.mul_add, hrhs1, hrhs2] at hmul4
    have hfin : 2 ^ b * F 2 (2 ^ (q * b + (s' + 1)) * n0) +
        M0 * 4 ^ (q * b + (s' + 1)) + s' * M0 * 4 ^ (q * b + (s' + 1)) =
        2 ^ b * F 2 (2 ^ (q * b + (s' + 1)) * n0) + (s' + 1) * M0 * 4 ^ (q * b + (s' + 1)) := by
      have : M0 * 4 ^ (q * b + (s' + 1)) + s' * M0 * 4 ^ (q * b + (s' + 1)) =
          (s' + 1) * M0 * 4 ^ (q * b + (s' + 1)) := by
        rw [Nat.add_mul s' 1, Nat.one_mul, Nat.add_mul, Nat.add_comm]
      omega
    exact Nat.le_trans hmul4 (by rw [← hfin]; exact Nat.add_le_add_right hcomb _)

/-- Multi-block telescoping for `super_near_quadratic_r2`. -/
theorem multi_block_telescoping (n0 q B M0 : Nat)
    (hblocks : ∀ b < B, ∀ t, 1 ≤ t → t ≤ q →
      2 ^ b * (F 3 (2 ^ (q * b + t) * n0) - F 2 (2 ^ (q * b + t) * n0)) ≤
        M0 * 4 ^ (q * b + t)) :
    2 ^ B * 4 ^ (q * B) * F 2 n0 + 2 * q * M0 * 4 ^ (q * B) ≤
      2 ^ B * F 2 (2 ^ (q * B) * n0) + 2 * 2 ^ B * q * M0 * 4 ^ (q * B) := by
  induction B with
  | zero => simp
  | succ b ih =>
    have hih := ih (fun b' hb' => hblocks b' (Nat.lt_succ_of_lt hb'))
    have hblk := block_step_r2 n0 q b M0 (hblocks b (Nat.lt_succ_self b))
    have hqsucc : q * (b + 1) = q * b + q := Nat.mul_succ q b
    have h2succ : 2 * 2 ^ b = 2 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4succ : 4 ^ q * 4 ^ (q * b) = 4 ^ (q * (b + 1)) := by
      rw [hqsucc, Nat.pow_add, Nat.mul_comm]
    have hmul := Nat.mul_le_mul_left (2 * 4 ^ q) hih
    have hblk2 := Nat.mul_le_mul_left 2 hblk
    have hL1 : 2 * 4 ^ q * (2 ^ b * 4 ^ (q * b) * F 2 n0) =
        2 ^ (b + 1) * 4 ^ (q * (b + 1)) * F 2 n0 := by
      have : 2 * 4 ^ q * (2 ^ b * 4 ^ (q * b) * F 2 n0) =
          (2 * 2 ^ b) * (4 ^ q * 4 ^ (q * b)) * F 2 n0 := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [this, h2succ, h4succ]
    have hL2 : 2 * 4 ^ q * (2 * q * M0 * 4 ^ (q * b)) =
        2 * (2 * q * M0 * 4 ^ (q * (b + 1))) := by
      have : 2 * 4 ^ q * (2 * q * M0 * 4 ^ (q * b)) =
          2 * (2 * q * M0 * (4 ^ q * 4 ^ (q * b))) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [this, h4succ]
    have hR1 : 2 * 4 ^ q * (2 ^ b * F 2 (2 ^ (q * b) * n0)) =
        2 * (2 ^ b * 4 ^ q * F 2 (2 ^ (q * b) * n0)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hR2 : 2 * 4 ^ q * (2 * 2 ^ b * q * M0 * 4 ^ (q * b)) =
        2 * 2 ^ (b + 1) * q * M0 * 4 ^ (q * (b + 1)) := by
      have : 2 * 4 ^ q * (2 * 2 ^ b * q * M0 * 4 ^ (q * b)) =
          2 * (2 * 2 ^ b) * q * M0 * (4 ^ q * 4 ^ (q * b)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [this, h2succ, h4succ]
    rw [Nat.mul_add, Nat.mul_add, hL1, hL2, hR1, hR2] at hmul
    have hB1 : 2 * (2 ^ b * F 2 (2 ^ (q * b + q) * n0)) =
        2 ^ (b + 1) * F 2 (2 ^ (q * (b + 1)) * n0) := by
      rw [← hqsucc, ← Nat.mul_assoc, h2succ]
    have hB2 : 2 * (q * M0 * 4 ^ (q * b + q)) = 2 * q * M0 * 4 ^ (q * (b + 1)) := by
      rw [← hqsucc]; simp only [Nat.mul_assoc]
    rw [Nat.mul_add, hB1, hB2] at hblk2
    omega

/-- **Theorem 3c (Super-Near-Quadratic `r = 2` Separation — Pure `Nat` Exponent `2 - 1/q`):**
    CONDITIONAL on Ruzsa–Szemerédi (`F_2(n) = o(n²)`, hypothesis `h_subquad`) and Behrend (hypothesis `h_behrend`; neither is proved in this file) (`∀ q ≥ 2, ∀ A, ∃ m0, F_2(m0^q) > A * m0^(2q-1)`),
    for EVERY integer `q ≥ 2`, EVERY `C`, and EVERY `N0`, there exists `n > N0` such that
    `(F 3 n - F 2 n) ^ q > C ^ q * n ^ (2 * q - 1)` (i.e. `e(n,3) - e(n,2) > C * n^(2 - 1/q)`). -/
theorem super_near_quadratic_r2 (q : Nat) (hq : q ≥ 2)
    (h_behrend : ∀ A M, ∃ m0, m0 ≥ M ∧ m0 ≥ 1 ∧ F 2 (m0 ^ q) > A * m0 ^ (2 * q - 1))
    (h_subquad : ∀ n0 p r, n0 ≥ 1 → p > 0 → r > 0 → ∃ B, p * F 2 (2 ^ (q * B) * n0) < r * 4 ^ (q * B)) :
    ∀ C N0, ∃ n, n > N0 ∧ (F 3 n - F 2 n) ^ q > C ^ q * n ^ (2 * q - 1) := by
  intro C N0
  by_cases hex : ∃ n, n > N0 ∧ (F 3 n - F 2 n) ^ q > C ^ q * n ^ (2 * q - 1)
  · exact hex
  · exfalso
    have hbound : ∀ n, n > N0 → (F 3 n - F 2 n) ^ q ≤ C ^ q * n ^ (2 * q - 1) := by
      intro n hn
      have hnot : ¬ ((F 3 n - F 2 n) ^ q > C ^ q * n ^ (2 * q - 1)) := fun h => hex ⟨n, hn, h⟩
      omega
    obtain ⟨m0, hm0_ge, hm0_pos, hm0_big⟩ := h_behrend (2 * q * C) (N0 + 1)
    let n0 := m0 ^ q
    have hn0_gt : n0 > N0 := by
      have h1 : m0 ≤ m0 ^ q := by
        have : m0 ^ 1 ≤ m0 ^ q := Nat.pow_le_pow_right hm0_pos (by omega)
        simpa using this
      omega
    have hn0_pos : n0 ≥ 1 := Nat.pow_pos hm0_pos
    let M0 := C * m0 ^ (2 * q - 1)
    have hblocks : ∀ b t, 1 ≤ t → t ≤ q →
        2 ^ b * (F 3 (2 ^ (q * b + t) * n0) - F 2 (2 ^ (q * b + t) * n0)) ≤
          M0 * 4 ^ (q * b + t) := by
      intro b t ht1 _ht2
      let j := q * b + t
      have hnj_gt : 2 ^ j * n0 > N0 := by
        have h2p : 2 ^ j ≥ 1 := Nat.pow_pos (by omega)
        have hmul : 1 * n0 ≤ 2 ^ j * n0 := Nat.mul_le_mul_right n0 h2p
        omega
      have hbd := hbound (2 ^ j * n0) hnj_gt
      apply nat_le_of_pow_le (q := q) (by omega)
      rw [Nat.mul_pow, Nat.mul_pow]
      have h2bq : (2 ^ b) ^ q ≤ 2 ^ j := by
        rw [← Nat.pow_mul, Nat.mul_comm b q]
        exact Nat.pow_le_pow_right (by omega) (by omega : q * b ≤ q * b + t)
      have hL : (2 ^ b) ^ q * (F 3 (2 ^ j * n0) - F 2 (2 ^ j * n0)) ^ q ≤
          2 ^ j * (C ^ q * (2 ^ j * n0) ^ (2 * q - 1)) :=
        Nat.mul_le_mul h2bq hbd
      have hR : 2 ^ j * (C ^ q * (2 ^ j * n0) ^ (2 * q - 1)) = M0 ^ q * (4 ^ j) ^ q := by
        have hsplit : (2 ^ j * n0) ^ (2 * q - 1) = (2 ^ j) ^ (2 * q - 1) * n0 ^ (2 * q - 1) :=
          Nat.mul_pow _ _ _
        have hn0pow : n0 ^ (2 * q - 1) = (m0 ^ (2 * q - 1)) ^ q := by
          dsimp [n0]
          rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        have h2pow : 2 ^ j * (2 ^ j) ^ (2 * q - 1) = (4 ^ j) ^ q := by
          have h1 : 2 ^ j * (2 ^ j) ^ (2 * q - 1) = (2 ^ j) ^ (2 * q) := by
            have : 1 + (2 * q - 1) = 2 * q := by omega
            calc 2 ^ j * (2 ^ j) ^ (2 * q - 1)
                = (2 ^ j) ^ 1 * (2 ^ j) ^ (2 * q - 1) := by simp
              _ = (2 ^ j) ^ (1 + (2 * q - 1)) := (Nat.pow_add _ _ _).symm
              _ = (2 ^ j) ^ (2 * q) := by rw [this]
          rw [h1]
          have h4 : 4 ^ j = (2 ^ j) ^ 2 := by
            calc 4 ^ j = (2 ^ 2) ^ j := rfl
              _ = 2 ^ (2 * j) := (Nat.pow_mul 2 2 j).symm
              _ = 2 ^ (j * 2) := by rw [Nat.mul_comm]
              _ = (2 ^ j) ^ 2 := Nat.pow_mul 2 j 2
          rw [h4, Nat.pow_mul (2 ^ j) 2 q]
        rw [hsplit, hn0pow]
        dsimp [M0]
        rw [Nat.mul_pow]
        calc 2 ^ j * (C ^ q * ((2 ^ j) ^ (2 * q - 1) * (m0 ^ (2 * q - 1)) ^ q))
            = (C ^ q * (m0 ^ (2 * q - 1)) ^ q) * (2 ^ j * (2 ^ j) ^ (2 * q - 1)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = C ^ q * (m0 ^ (2 * q - 1)) ^ q * (4 ^ j) ^ q := by rw [h2pow]
      exact hR ▸ hL
    have h2qM : 2 * q * M0 = 2 * q * C * m0 ^ (2 * q - 1) :=
      (Nat.mul_assoc (2 * q) C (m0 ^ (2 * q - 1))).symm
    have hFn0_gt : F 2 n0 > 2 * q * M0 := by
      dsimp [n0]
      rw [h2qM]
      exact hm0_big
    let gap := F 2 n0 - 2 * q * M0
    have hgap_pos : gap > 0 := by omega
    obtain ⟨B, hB⟩ := h_subquad n0 1 gap hn0_pos (by omega) hgap_pos
    simp only [Nat.one_mul] at hB
    have htele := multi_block_telescoping n0 q B M0 (fun b _ t h1 h2 => hblocks b t h1 h2)
    have h2B_pos : 2 ^ B > 0 := Nat.pow_pos (by omega)
    have h1 : 2 ^ B * (4 ^ (q * B) * F 2 n0) ≤
        2 ^ B * (F 2 (2 ^ (q * B) * n0) + 2 * q * M0 * 4 ^ (q * B)) := by
      have e1 : 2 ^ B * (4 ^ (q * B) * F 2 n0) = 2 ^ B * 4 ^ (q * B) * F 2 n0 := by
        rw [Nat.mul_assoc]
      have e2 : 2 ^ B * (F 2 (2 ^ (q * B) * n0) + 2 * q * M0 * 4 ^ (q * B)) =
          2 ^ B * F 2 (2 ^ (q * B) * n0) + 2 * 2 ^ B * q * M0 * 4 ^ (q * B) := by
        rw [Nat.mul_add]
        have : 2 ^ B * (2 * q * M0 * 4 ^ (q * B)) = 2 * 2 ^ B * q * M0 * 4 ^ (q * B) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [this]
      rw [e1, e2]
      omega
    have hcancel := Nat.le_of_mul_le_mul_left h1 h2B_pos
    have hdecomp : gap * 4 ^ (q * B) + 2 * q * M0 * 4 ^ (q * B) = 4 ^ (q * B) * F 2 n0 := by
      have hsum : gap + 2 * q * M0 = F 2 n0 := by omega
      rw [← Nat.add_mul, hsum, Nat.mul_comm]
    omega

/-! ## Section 6: Theorem 4 — Safe Vertex-Deletion & Non-Regular Same-`n` Gap Bound -/

/-- Delete vertex `u` and all edges `xy` inside `N_G(u)` that lie in only 1 triangle (`E_1(u)`). -/
def safeDelete {n : Nat} (G : SimpleGraph (n + 1)) (u : Fin (n + 1)) : SimpleGraph n where
  adj i j :=
    let x := skipIdx u i
    let y := skipIdx u j
    G.adj x y && !(G.adj u x && G.adj u y && (codeg G x y == 1))
  symm i j := by
    dsimp only
    rw [G.symm (skipIdx u i) (skipIdx u j), codeg_symm G (skipIdx u i) (skipIdx u j),
        Bool.and_comm (G.adj u (skipIdx u i)) (G.adj u (skipIdx u j))]
  loopless i := by
    simp [G.loopless]

theorem ite_and_le_left (a b : Bool) : (if a && b then 1 else 0) ≤ (if a then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem ite_safe_split4 (a b c d : Bool) :
    (if a then 1 else 0) ≤ (if a && !(b && c && d) then 1 else 0) + (if a && c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem safeDelete_admissible {n r : Nat} (G : SimpleGraph (n + 1)) (u : Fin (n + 1))
    (hG : IsAdmissible r G) : IsAdmissible r (safeDelete G u) := by
  intro i j hij
  dsimp only [safeDelete] at hij
  have hxy : G.adj (skipIdx u i) (skipIdx u j) = true := by
    cases h : G.adj (skipIdx u i) (skipIdx u j) <;> simp [h] at hij; rfl
  have hnot_e1 : !(G.adj u (skipIdx u i) && G.adj u (skipIdx u j) &&
      (codeg G (skipIdx u i) (skipIdx u j) == 1)) = true := by
    simpa [hxy] using hij
  obtain ⟨hc1, hcr⟩ := hG (skipIdx u i) (skipIdx u j) hxy
  constructor
  · have hpos : 1 ≤ countFin (fun w : Fin n =>
        G.adj (skipIdx u i) (skipIdx u w) && G.adj (skipIdx u j) (skipIdx u w)) := by
      have hskip := countFin_skip u (fun z => G.adj (skipIdx u i) z && G.adj (skipIdx u j) z)
      change codeg G (skipIdx u i) (skipIdx u j) = _ at hskip
      by_cases hu_both : G.adj u (skipIdx u i) = true ∧ G.adj u (skipIdx u j) = true
      · have hc_ne1 : codeg G (skipIdx u i) (skipIdx u j) ≠ 1 := by
          intro h1
          simp [hu_both.1, hu_both.2, h1] at hnot_e1
        have hux : G.adj (skipIdx u i) u = true := by rw [G.symm]; exact hu_both.1
        have huy : G.adj (skipIdx u j) u = true := by rw [G.symm]; exact hu_both.2
        simp only [hux, huy, Bool.and_self, ↓reduceIte] at hskip
        omega
      · have hnotboth : (G.adj (skipIdx u i) u && G.adj (skipIdx u j) u) = false := by
          rw [G.symm (skipIdx u i) u, G.symm (skipIdx u j) u]
          cases h1 : G.adj u (skipIdx u i) <;> cases h2 : G.adj u (skipIdx u j)
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨h1, h2⟩ hu_both
        simp only [hnotboth, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hskip
        omega
    have hex_w : ∃ w : Fin n,
        G.adj (skipIdx u i) (skipIdx u w) = true ∧ G.adj (skipIdx u j) (skipIdx u w) = true := by
      by_cases hex : ∃ w : Fin n,
          G.adj (skipIdx u i) (skipIdx u w) = true ∧ G.adj (skipIdx u j) (skipIdx u w) = true
      · exact hex
      · exfalso
        have hzero : countFin (fun w : Fin n =>
            G.adj (skipIdx u i) (skipIdx u w) && G.adj (skipIdx u j) (skipIdx u w)) = 0 := by
          rw [countFin_eq_zero_iff]
          intro w
          cases h1 : G.adj (skipIdx u i) (skipIdx u w)
          · rfl
          · cases h2 : G.adj (skipIdx u j) (skipIdx u w)
            · rfl
            · exact absurd ⟨w, h1, h2⟩ hex
        omega
    obtain ⟨w, hxw, hyw⟩ := hex_w
    have hsurv : ∀ (a b c : Fin n),
        G.adj (skipIdx u a) (skipIdx u b) = true →
        G.adj (skipIdx u a) (skipIdx u c) = true →
        G.adj (skipIdx u b) (skipIdx u c) = true →
        (safeDelete G u).adj a b = true := by
      intro a b c hab hac hbc
      dsimp only [safeDelete]
      rw [hab]
      by_cases hu : G.adj u (skipIdx u a) = true ∧ G.adj u (skipIdx u b) = true
      · have hge2 : codeg G (skipIdx u a) (skipIdx u b) ≥ 2 := by
          unfold codeg
          rw [countFin_skip u]
          have hua : G.adj (skipIdx u a) u = true := by rw [G.symm]; exact hu.1
          have hub : G.adj (skipIdx u b) u = true := by rw [G.symm]; exact hu.2
          simp only [hua, hub, Bool.and_self, ↓reduceIte]
          have hpos_c : 1 ≤ countFin (fun z : Fin n =>
              G.adj (skipIdx u a) (skipIdx u z) && G.adj (skipIdx u b) (skipIdx u z)) :=
            countFin_pos_of_witness c (by simp [hac, hbc])
          omega
        have hne1 : (codeg G (skipIdx u a) (skipIdx u b) == 1) = false := by
          cases heq : (codeg G (skipIdx u a) (skipIdx u b) == 1)
          · rfl
          · have : codeg G (skipIdx u a) (skipIdx u b) = 1 := beq_iff_eq.mp heq
            omega
        simp [hu.1, hu.2, hne1]
      · have hfalse : (G.adj u (skipIdx u a) && G.adj u (skipIdx u b)) = false := by
          cases h1 : G.adj u (skipIdx u a) <;> cases h2 : G.adj u (skipIdx u b)
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨h1, h2⟩ hu
        simp [hfalse]
    have hiw : (safeDelete G u).adj i w = true := hsurv i w j hxw hxy (by rw [G.symm]; exact hyw)
    have hjw : (safeDelete G u).adj j w = true := hsurv j w i hyw (by rw [G.symm]; exact hxy) (by rw [G.symm]; exact hxw)
    exact countFin_pos_of_witness w (by simp [hiw, hjw])
  · have hle : codeg (safeDelete G u) i j ≤ codeg G (skipIdx u i) (skipIdx u j) := by
      have hskip := countFin_skip u (fun z => G.adj (skipIdx u i) z && G.adj (skipIdx u j) z)
      change codeg G (skipIdx u i) (skipIdx u j) = _ at hskip
      have hsub : codeg (safeDelete G u) i j ≤
          countFin (fun w : Fin n => G.adj (skipIdx u i) (skipIdx u w) && G.adj (skipIdx u j) (skipIdx u w)) := by
        apply countFin_le_of_imp
        intro w hw
        dsimp only [safeDelete] at hw
        cases h1 : G.adj (skipIdx u i) (skipIdx u w) <;>
        cases h2 : G.adj (skipIdx u j) (skipIdx u w) <;> simp [h1, h2] at hw ⊢
      omega
    omega

/-- Per-vertex degree drop bound under `safeDelete G u`:
    `deg G (skipIdx u i) ≤ deg (safeDelete G u) i + (if G.adj u (skipIdx u i) then r else 0)`. -/
theorem safeDelete_deg_bound {n r : Nat} (G : SimpleGraph (n + 1)) (u : Fin (n + 1))
    (i : Fin n) (hG : IsAdmissible r G) :
    deg G (skipIdx u i) ≤ deg (safeDelete G u) i + (if G.adj u (skipIdx u i) then r else 0) := by
  have hskip : deg G (skipIdx u i) = (if G.adj (skipIdx u i) u then 1 else 0) +
      countFin (fun j : Fin n => G.adj (skipIdx u i) (skipIdx u j)) :=
    countFin_skip u (fun z => G.adj (skipIdx u i) z)
  rw [hskip]
  by_cases hux : G.adj u (skipIdx u i) = true
  · have hxu : G.adj (skipIdx u i) u = true := by rw [G.symm]; exact hux
    simp only [hux, hxu, ↓reduceIte]
    have hloss : countFin (fun j : Fin n => G.adj (skipIdx u i) (skipIdx u j)) ≤
        deg (safeDelete G u) i +
        countFin (fun j : Fin n => G.adj (skipIdx u i) (skipIdx u j) && G.adj u (skipIdx u j)) := by
      unfold deg countFin
      rw [← sumFin_add]
      apply sumFin_le
      intro j
      exact ite_safe_split4 (G.adj (skipIdx u i) (skipIdx u j))
        (G.adj u (skipIdx u i)) (G.adj u (skipIdx u j))
        (codeg G (skipIdx u i) (skipIdx u j) == 1)
    have hcodeg_le : countFin (fun j : Fin n => G.adj (skipIdx u i) (skipIdx u j) && G.adj u (skipIdx u j)) ≤
        codeg G u (skipIdx u i) := by
      have hsc : codeg G u (skipIdx u i) =
          (if G.adj u u && G.adj (skipIdx u i) u then 1 else 0) +
          countFin (fun j : Fin n => G.adj u (skipIdx u j) && G.adj (skipIdx u i) (skipIdx u j)) :=
        countFin_skip u (fun z => G.adj u z && G.adj (skipIdx u i) z)
      have hswap : countFin (fun j : Fin n => G.adj (skipIdx u i) (skipIdx u j) && G.adj u (skipIdx u j)) =
          countFin (fun j : Fin n => G.adj u (skipIdx u j) && G.adj (skipIdx u i) (skipIdx u j)) :=
        countFin_congr (fun j => Bool.and_comm _ _)
      rw [hswap]
      omega
    have hcr := (hG u (skipIdx u i) hux).2
    omega
  · have huxf : G.adj u (skipIdx u i) = false := by cases h : G.adj u (skipIdx u i) <;> simp_all
    have hxuf : G.adj (skipIdx u i) u = false := by rw [G.symm]; exact huxf
    simp only [huxf, hxuf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
    unfold deg
    apply countFin_le_of_imp
    intro j hj
    dsimp only [safeDelete]
    simp [huxf, hj]

/-- Exact lower bound on surviving edges after `safeDelete G u`:
    `2 * edgeCount G ≤ 2 * edgeCount (safeDelete G u) + (r + 1) * deg G u`. -/
theorem safeDelete_edgeCount_bound {n r : Nat} (G : SimpleGraph (n + 1)) (u : Fin (n + 1))
    (hG : IsAdmissible r G) :
    2 * edgeCount G ≤ 2 * edgeCount (safeDelete G u) + (r + 1) * deg G u := by
  rw [two_mul_edgeCount, two_mul_edgeCount]
  unfold twiceEdges
  rw [sumFin_skip u]
  have hsum_deg := sumFin_le (fun i : Fin n => safeDelete_deg_bound G u i hG)
  rw [sumFin_add] at hsum_deg
  have hr_sum : sumFin (fun i : Fin n => if G.adj u (skipIdx u i) then r else 0) =
      r * deg G u := by
    have h1 : sumFin (fun i : Fin n => if G.adj u (skipIdx u i) then r else 0) =
        sumFin (fun i : Fin n => r * (if G.adj u (skipIdx u i) then 1 else 0)) :=
      sumFin_congr (fun i => by split <;> simp)
    rw [h1, sumFin_mul_left]
    have h2 : deg G u = countFin (fun i : Fin n => G.adj u (skipIdx u i)) := by
      unfold deg
      rw [countFin_skip u]
      simp [G.loopless]
    rw [h2]; rfl
  rw [hr_sum] at hsum_deg
  have hmul : (r + 1) * deg G u = r * deg G u + deg G u := by
    rw [Nat.add_mul, Nat.one_mul]
  have htw : sumFin (fun i : Fin n => deg (safeDelete G u) i) = sumFin (deg (safeDelete G u)) := rfl
  rw [htw] at hsum_deg
  omega

/-- **Theorem 4 (Non-Regular Same-`n` Gap Lower Bound):**
    For any `F_r`-admissible graph `G` on `n + 1` vertices and any two distinct vertices `u ≠ v`:
    `2 * edgeCount G + 2 * deg G v ≤ 2 * F (r + 1) (n + 1) + (r + 1) * deg G u + 2 * r`. -/
theorem nonregular_gap_bound {n r : Nat} (G : SimpleGraph (n + 1)) (u v : Fin (n + 1))
    (huv : v ≠ u) (hG : IsAdmissible r G) :
    2 * edgeCount G + 2 * deg G v ≤ 2 * F (r + 1) (n + 1) + (r + 1) * deg G u + 2 * r := by
  obtain ⟨iv, hiv⟩ := exists_skipIdx_of_ne u v huv
  have hH_adm : IsAdmissible r (safeDelete G u) := safeDelete_admissible G u hG
  have hH_edges := safeDelete_edgeCount_bound G u hG
  have hdeg_v := safeDelete_deg_bound G u iv hG
  rw [hiv] at hdeg_v
  have hdeg_v' : deg G v ≤ deg (safeDelete G u) iv + r := by
    cases h : G.adj u v <;> simp [h] at hdeg_v <;> omega
  have hG'_adm : IsAdmissible (r + 1) (twinClone (safeDelete G u) iv) :=
    twinClone_admissible (safeDelete G u) iv hH_adm
  have hG'_le : edgeCount (twinClone (safeDelete G u) iv) ≤ F (r + 1) (n + 1) :=
    F_ge (r + 1) (n + 1) (twinClone (safeDelete G u) iv) hG'_adm
  have hG'_e : edgeCount (twinClone (safeDelete G u) iv) =
      edgeCount (safeDelete G u) + deg (safeDelete G u) iv :=
    twinClone_edgeCount (safeDelete G u) iv
  omega

/-! ## Section 7: Theorem 5 — Infinite Connected Regular Obstruction Family `B_{r,k}` -/

/-- Symplectic polar space `W(3, 2) ≅ GQ(2, 2) = srg(15, 6, 1, 3)` on `Fin 15` (`F_2^4 \ {0}`). -/
def sympAdj (a b : Nat) : Bool :=
  let x := a + 1
  let y := b + 1
  let x0 := (x / 8) % 2
  let x1 := (x / 4) % 2
  let x2 := (x / 2) % 2
  let x3 := x % 2
  let y0 := (y / 8) % 2
  let y1 := (y / 4) % 2
  let y2 := (y / 2) % 2
  let y3 := y % 2
  (a != b) && ((x0 * y1 + x1 * y0 + x2 * y3 + x3 * y2) % 2 == 0)

def GQ22 : SimpleGraph 15 where
  adj u v := sympAdj u.val v.val
  symm := by decide
  loopless := by decide

theorem GQ22_deg : ∀ u : Fin 15, deg GQ22 u = 6 := by decide

theorem GQ22_edge_codeg : ∀ u v : Fin 15, GQ22.adj u v = true → codeg GQ22 u v = 1 := by decide

theorem GQ22_nonedge_codeg :
    ∀ u v : Fin 15, u ≠ v → GQ22.adj u v = false → codeg GQ22 u v = 3 := by decide

theorem GQ22_admissible : IsAdmissible 2 GQ22 := by
  intro u v huv
  have h := GQ22_edge_codeg u v huv
  omega

/-- Categorical (tensor) product `G × H` on `Fin (m * n)`. -/
def tensorProd {m n : Nat} (G : SimpleGraph m) (H : SimpleGraph n) (hn : n > 0) :
    SimpleGraph (m * n) where
  adj x y := G.adj (divFin x) (divFin y) && H.adj (modFin hn x) (modFin hn y)
  symm _ _ := by
    rw [G.symm, H.symm]
  loopless _ := by
    simp [G.loopless]

theorem tensorProd_codeg {m n : Nat} (G : SimpleGraph m) (H : SimpleGraph n) (hn : n > 0)
    (x y : Fin (m * n)) :
    codeg (tensorProd G H hn) x y =
      codeg G (divFin x) (divFin y) * codeg H (modFin hn x) (modFin hn y) := by
  unfold codeg countFin
  rw [sumFin_mul_split]
  have hinner : ∀ i : Fin m,
      sumFin (fun j : Fin n =>
        if (tensorProd G H hn).adj x (pairFin i j) && (tensorProd G H hn).adj y (pairFin i j)
        then 1 else 0) =
      (if G.adj (divFin x) i && G.adj (divFin y) i then 1 else 0) *
      sumFin (fun j : Fin n => if H.adj (modFin hn x) j && H.adj (modFin hn y) j then 1 else 0) := by
    intro i
    have hterm : ∀ j : Fin n,
        (if (tensorProd G H hn).adj x (pairFin i j) && (tensorProd G H hn).adj y (pairFin i j)
         then 1 else 0) =
        (if G.adj (divFin x) i && G.adj (divFin y) i then 1 else 0) *
        (if H.adj (modFin hn x) j && H.adj (modFin hn y) j then 1 else 0) := by
      intro j
      change (if (G.adj (divFin x) (divFin (pairFin i j)) && H.adj (modFin hn x) (modFin hn (pairFin i j))) &&
                 (G.adj (divFin y) (divFin (pairFin i j)) && H.adj (modFin hn y) (modFin hn (pairFin i j)))
              then 1 else 0) = _
      rw [divFin_pairFin hn i j, modFin_pairFin hn i j]
      cases G.adj (divFin x) i <;> cases G.adj (divFin y) i <;>
      cases H.adj (modFin hn x) j <;> cases H.adj (modFin hn y) j <;> rfl
    rw [sumFin_congr hterm, sumFin_mul_left]
  rw [sumFin_congr hinner, sumFin_mul_right]

/-- Definitionally aligned `15^(k + 1)` so `pow15 0 = 15` and `pow15 (k + 1) = pow15 k * 15`. -/
abbrev pow15 : Nat → Nat
  | 0 => 15
  | k + 1 => pow15 k * 15

theorem pow15_eq (k : Nat) : pow15 k = 15 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change pow15 k * 15 = 15 ^ (k + 2)
    rw [ih]
    rfl

/-- `(k + 1)`-fold tensor power `GQ22^{× (k+1)}` on `pow15 k = 15^(k + 1)` vertices. -/
def gqPow : (k : Nat) → SimpleGraph (pow15 k)
  | 0 => GQ22
  | k + 1 => tensorProd (gqPow k) GQ22 (by omega)

theorem gqPow_props (k : Nat) :
    (∀ u : Fin (pow15 k), deg (gqPow k) u = 6 ^ (k + 1)) ∧
    (∀ u v : Fin (pow15 k), (gqPow k).adj u v = true → codeg (gqPow k) u v = 1) ∧
    (∀ u v : Fin (pow15 k), u ≠ v → (gqPow k).adj u v = false → 3 ≤ codeg (gqPow k) u v) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro u
      change deg GQ22 u = 6
      exact GQ22_deg u
    · exact GQ22_edge_codeg
    · intro u v hne hna
      change 3 ≤ codeg GQ22 u v
      have h := GQ22_nonedge_codeg u v hne hna
      omega
  | succ k ih =>
    obtain ⟨ih_deg, ih_edge, ih_ne⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [← codeg_self]
      change codeg (tensorProd (gqPow k) GQ22 (by omega)) x x = 6 ^ (k + 2)
      rw [tensorProd_codeg, codeg_self, codeg_self, ih_deg, GQ22_deg]
      rfl
    · intro x y hxy
      change codeg (tensorProd (gqPow k) GQ22 (by omega)) x y = 1
      change (tensorProd (gqPow k) GQ22 (by omega)).adj x y = true at hxy
      rw [tensorProd_codeg]
      have h1 : (gqPow k).adj (divFin x) (divFin y) = true := by
        cases h : (gqPow k).adj (divFin x) (divFin y) <;> simp [tensorProd, h] at hxy; rfl
      have h2 : GQ22.adj (modFin (by omega) x) (modFin (by omega) y) = true := by
        cases h : GQ22.adj (modFin (by omega) x) (modFin (by omega) y) <;> simp [tensorProd, h] at hxy; rfl
      rw [ih_edge _ _ h1, GQ22_edge_codeg _ _ h2, Nat.mul_one]
    · intro x y hne hna
      change 3 ≤ codeg (tensorProd (gqPow k) GQ22 (by omega)) x y
      change (tensorProd (gqPow k) GQ22 (by omega)).adj x y = false at hna
      rw [tensorProd_codeg]
      let ux := divFin x
      let uy := divFin y
      let vx := modFin (by omega : 15 > 0) x
      let vy := modFin (by omega : 15 > 0) y
      have h_ge1_left : 1 ≤ codeg (gqPow k) ux uy := by
        by_cases heq : ux = uy
        · rw [heq, codeg_self, ih_deg]
          exact Nat.pow_pos (by omega)
        · cases hadj : (gqPow k).adj ux uy
          · have := ih_ne ux uy heq hadj; omega
          · have := ih_edge ux uy hadj; omega
      have h_ge1_right : 1 ≤ codeg GQ22 vx vy := by
        by_cases heq : vx = vy
        · rw [heq, codeg_self, GQ22_deg]; omega
        · cases hadj : GQ22.adj vx vy
          · have := GQ22_nonedge_codeg vx vy heq hadj; omega
          · have := GQ22_edge_codeg vx vy hadj; omega
      have hor : (gqPow k).adj ux uy = false ∨ GQ22.adj vx vy = false := by
        cases h1 : (gqPow k).adj ux uy
        · exact Or.inl rfl
        · cases h2 : GQ22.adj vx vy
          · exact Or.inr rfl
          · exfalso
            change ((gqPow k).adj ux uy && GQ22.adj vx vy) = false at hna
            simp [h1, h2] at hna
      cases hor with
      | inl hleft =>
        have h3 : 3 ≤ codeg (gqPow k) ux uy := by
          by_cases heq : ux = uy
          · rw [heq, codeg_self, ih_deg]
            have : 6 ^ 1 ≤ 6 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          · exact ih_ne ux uy heq hleft
        exact Nat.le_trans (by omega : 3 ≤ 3 * 1) (Nat.mul_le_mul h3 h_ge1_right)
      | inr hright =>
        have h3 : 3 ≤ codeg GQ22 vx vy := by
          by_cases heq : vx = vy
          · rw [heq, codeg_self, GQ22_deg]; omega
          · have := GQ22_nonedge_codeg vx vy heq hright; omega
        exact Nat.le_trans (by omega : 3 ≤ 1 * 3) (Nat.mul_le_mul h_ge1_left h3)

/-- The infinite connected regular obstruction family `B_{r, k+1} = (GQ22^{× (k+1)})^{(r - 1)}`
    on `pow15 k * (r - 1) = 15^(k+1) * (r - 1)` vertices (for `r ≥ 2`, `k : Nat`). -/
def B_rk (r k : Nat) (hr : r ≥ 2) : SimpleGraph (pow15 k * (r - 1)) :=
  kBlowup (gqPow k) (r - 1) (by omega)

/-- Adding a single edge `{a, b}` (`a ≠ b`) to a graph `G`. -/
def addEdge {n : Nat} (G : SimpleGraph n) (a b : Fin n) (hab : a ≠ b) : SimpleGraph n where
  adj x y := G.adj x y || (x == a && y == b) || (x == b && y == a)
  symm x y := by
    rw [G.symm x y]
    cases G.adj y x <;> cases (x == a) <;> cases (y == b) <;> cases (x == b) <;> cases (y == a) <;> rfl
  loopless x := by
    rw [G.loopless x]
    by_cases hxa : x = a
    · subst hxa
      have hne : (x == b) = false := beq_false_of_ne hab
      simp [hne]
    · have hne : (x == a) = false := beq_false_of_ne hxa
      simp [hne]

theorem addEdge_codeg_ge {n : Nat} (G : SimpleGraph n) (a b : Fin n) (hab : a ≠ b) :
    codeg G a b ≤ codeg (addEdge G a b hab) a b := by
  apply countFin_le_of_imp
  intro w hw
  have h1 : G.adj a w = true := by cases h : G.adj a w <;> simp [h] at hw; rfl
  have h2 : G.adj b w = true := by cases h : G.adj b w <;> simp [h] at hw; rfl
  simp [addEdge, h1, h2]

/-- **Theorem 5 (Infinite Connected Regular Obstruction to Single-Edge Addition):**
    For EVERY `r ≥ 2` and EVERY `k : Nat` (power `k + 1 ≥ 1`), `B_rk r k` on `15^(k+1) * (r - 1)` vertices is:
      1. `F_r`-admissible (every edge has exact booksize `r - 1`),
      2. regular of degree `(r - 1) * 6^(k + 1)`,
      3. diameter ≤ 2 (every pair of vertices shares ≥ 1 common neighbor),
      4. single-edge-saturated: EVERY non-edge has codegree ≥ `3 * (r - 1) ≥ r + 1`,
         and adding ANY single non-edge `{a, b}` breaks `F_{r+1}`-admissibility! -/
theorem B_rk_obstruction (r k : Nat) (hr : r ≥ 2) :
    let G := B_rk r k hr
    IsAdmissible r G ∧
    (∀ u, deg G u = (r - 1) * 6 ^ (k + 1)) ∧
    (∀ u v, 1 ≤ codeg G u v) ∧
    (∀ a b (hab : a ≠ b), G.adj a b = false →
      3 * (r - 1) ≤ codeg G a b ∧
      r + 1 ≤ codeg G a b ∧
      ¬ IsAdmissible (r + 1) (addEdge G a b hab)) := by
  dsimp only [B_rk]
  obtain ⟨hdeg, hedge, hne⟩ := gqPow_props k
  have ht : r - 1 > 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [kBlowup_codeg]
    have h1 := hedge (divFin x) (divFin y) hxy
    rw [h1, Nat.mul_one]
    omega
  · intro x
    rw [kBlowup_deg, hdeg]
  · intro x y
    rw [kBlowup_codeg]
    let ux := divFin x
    let uy := divFin y
    have hc : 1 ≤ codeg (gqPow k) ux uy := by
      by_cases heq : ux = uy
      · rw [heq, codeg_self, hdeg]; exact Nat.pow_pos (by omega)
      · cases hadj : (gqPow k).adj ux uy
        · have := hne ux uy heq hadj; omega
        · have := hedge ux uy hadj; omega
    exact Nat.le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) hc)
  · intro a b hab hna
    have h3 : 3 * (r - 1) ≤ codeg (kBlowup (gqPow k) (r - 1) ht) a b := by
      rw [kBlowup_codeg]
      let ua := divFin a
      let ub := divFin b
      have hc3 : 3 ≤ codeg (gqPow k) ua ub := by
        by_cases heq : ua = ub
        · rw [heq, codeg_self, hdeg]
          have : 6 ^ 1 ≤ 6 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · exact hne ua ub heq hna
      rw [Nat.mul_comm 3 (r - 1)]
      exact Nat.mul_le_mul_left (r - 1) hc3
    have hr1 : r + 1 ≤ codeg (kBlowup (gqPow k) (r - 1) ht) a b := by omega
    refine ⟨h3, hr1, ?_⟩
    intro hadm
    have hadj_ab : (addEdge (kBlowup (gqPow k) (r - 1) ht) a b hab).adj a b = true := by
      simp [addEdge]
    have hupper := (hadm a b hadj_ab).2
    have hge := addEdge_codeg_ge (kBlowup (gqPow k) (r - 1) ht) a b hab
    omega

end Erdos600

#print axioms Erdos600.threshold_equiv
#print axioms Erdos600.twinClone_F_bound
#print axioms Erdos600.k_blowup_F_bound
#print axioms Erdos600.two_blowup_F_bound
#print axioms Erdos600.limsup_unbounded_general
#print axioms Erdos600.dyadic_sup_ge_3F2
#print axioms Erdos600.super_near_quadratic_r2
#print axioms Erdos600.safeDelete_admissible
#print axioms Erdos600.nonregular_gap_bound
#print axioms Erdos600.B_rk_obstruction
