import AbelianWalsh.Transfer

/-
A checker for classifications of the subsets of `F_2^k` up to affine maps, for small `k`.

A subset is the mask with bit `toNat x` set for each of its points `x`.  Every subset grows from the empty
one by adding points.  The data give, for each representative and each point outside it, a word of
elementary affine maps that carries the enlarged set to the next representative.
-/

namespace AbelianWalsh

/-! ## Vectors as numbers -/

/-- The subset with a given mask. -/
def setOf (k m : Nat) : Subset k := fun x => m.testBit (toNat x)

/-! ## Elementary affine maps -/

/-- Add `v` when the affine functional `dot u + c` is one. -/
def shear {k : Nat} (u v : V k) (h : dot u v = false) : LinIso k where
  to x := x + smul (dot u x) v
  inv x := x + smul (dot u x) v
  map_add x y := by rw [dot_add_right, smul_xor]; simp only [ac]
  inv_to x := by
    have : dot u (x + smul (dot u x) v) = dot u x := by
      rw [dot_add_right]; unfold smul; cases dot u x
      · show (false ^^ dot u 0) = false
        rw [dot_comm, dot_zero_left]; rfl
      · rw [show dot u (if true = true then v else 0) = false from h, Bool.xor_false]
    rw [this, add_right_cancel']
  to_inv x := by
    have : dot u (x + smul (dot u x) v) = dot u x := by
      rw [dot_add_right]; unfold smul; cases dot u x
      · show (false ^^ dot u 0) = false
        rw [dot_comm, dot_zero_left]; rfl
      · rw [show dot u (if true = true then v else 0) = false from h, Bool.xor_false]
    rw [this, add_right_cancel']

/-- Coordinate changed by the elementary map with a given code. -/
def codeI (k o : Nat) : Nat := o / 2 ^ k
/-- Its linear functional, which does not involve that coordinate. The constant is the last bit. -/
def codeU (k o : Nat) : Nat :=
  let i := codeI k o
  let u := o % 2 ^ k / 2
  u % 2 ^ i + u / 2 ^ i * 2 ^ (i + 1)

/-- The elementary map. -/
def elem (k o : Nat) (x : V k) : V k :=
  x + smul (dot (vec k (codeU k o)) x ^^ o.testBit 0) (vec k (2 ^ codeI k o))

/-- Action of a code on masks: `K` is fixed, `U` moves up and `D` moves down by `s`. -/
def act (K U D s m : Nat) : Nat := (m &&& K) ||| ((m &&& U) <<< s) ||| ((m &&& D) >>> s)

/-- The action of one code from the packed table `T`. -/
def actCode (T o m : Nat) : Nat :=
  let t := T >>> (128 * o)
  act (t % 2 ^ 32) (t >>> 32 % 2 ^ 32) (t >>> 64 % 2 ^ 32) (t >>> 96 % 2 ^ 32) m

/-- One source for each target. -/
def okAt (K U D s X Y : Nat) : Bool :=
  (K.testBit X && !(Nat.ble s X && U.testBit (X - s)) && !D.testBit (s + X) && Nat.beq Y X) ||
  (!K.testBit X && (Nat.ble s X && U.testBit (X - s)) && !D.testBit (s + X) && Nat.beq Y (X - s)) ||
  (!K.testBit X && !(Nat.ble s X && U.testBit (X - s)) && D.testBit (s + X) && Nat.beq Y (s + X))

theorem act_testBit {K U D s X Y : Nat} (h : okAt K U D s X Y = true) (m : Nat) :
    (act K U D s m).testBit X = m.testBit Y := by
  unfold act
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_and]
  have e : decide (X ≥ s) = Nat.ble s X := by
    cases h1 : Nat.ble s X
    · exact decide_eq_false (fun h2 => by rw [Nat.ble_eq_true_of_le h2] at h1; exact Bool.noConfusion h1)
    · exact decide_eq_true (Nat.le_of_ble_eq_true h1)
  rw [e]
  unfold okAt at h
  cases h1 : K.testBit X <;> cases h2 : Nat.ble s X <;> cases h3 : U.testBit (X - s) <;>
    cases h4 : D.testBit (s + X) <;> rw [h1, h2, h3, h4] at h <;>
    simp only [Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or,
      Bool.not_true, Bool.not_false, Bool.false_eq_true] at h ⊢ <;>
    rw [Nat.eq_of_beq_eq_true h]

/-- Membership in a list of numbers. -/
def memb (r : Nat) : List Nat → Bool
  | [] => false
  | a :: l => Nat.beq r a || memb r l

theorem mem_of_memb {r : Nat} {l : List Nat} (h : memb r l = true) : r ∈ l := by
  induction l with
  | nil => exact Bool.noConfusion h
  | cons a l ih =>
    rw [memb, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.eq_of_beq_eq_true h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- All numbers below a bound satisfy a test. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_iff {p : Nat → Bool} {n : Nat} : allBelow p n = true → ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro h i hi
    rw [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
    · exact ih h.2 i h1
    · rw [h1]; exact h.1

/-- The table is correct for all codes. -/
def okTable (k T : Nat) : Bool :=
  allBelow (fun o => !dot (vec k (codeU k o)) (vec k (2 ^ codeI k o)) &&
    allV k (fun x => let t := T >>> (128 * o)
      okAt (t % 2 ^ 32) (t >>> 32 % 2 ^ 32) (t >>> 64 % 2 ^ 32) (t >>> 96 % 2 ^ 32) (toNat x) (toNat (elem k o x))))
    (k * 2 ^ k)

/-- `m'` is the mask of an affine pull-back of `m`. -/
def Moves (k m m' : Nat) : Prop := ∃ (f : LinIso k) (b : V k), setOf k m' = pull (setOf k m) f b

theorem pull_pull {k : Nat} (S : Subset k) (f g : LinIso k) (b c : V k) :
    pull (pull S f b) g c = pull S (f.trans g) (f.to c + b) := by
  funext x
  show S (f.to (g.to x + c) + b) = S (f.to (g.to x) + (f.to c + b))
  rw [f.map_add, AbelianWalsh.add_assoc]

theorem Moves.refl (k m : Nat) : Moves k m m :=
  ⟨LinIso.refl k, 0, funext fun x => by show _ = setOf k m (x + 0); rw [AbelianWalsh.add_zero]⟩

theorem Moves.trans {k a b c : Nat} (h : Moves k a b) (h' : Moves k b c) : Moves k a c := by
  obtain ⟨f, s, h⟩ := h
  obtain ⟨g, t, h'⟩ := h'
  exact ⟨f.trans g, f.to t + s, by rw [h', h, pull_pull]⟩

theorem moves_act {k T : Nat} (hT : okTable k T = true) {o : Nat} (ho : o < k * 2 ^ k) (m : Nat) :
    Moves k m (actCode T o m) := by
  have h := allBelow_iff hT o ho
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨shear _ _ h.1, smul (o.testBit 0) (vec k (2 ^ codeI k o)), funext fun x => ?_⟩
  have h2 := act_testBit ((allV_iff _).1 h.2 x) m
  show (actCode T o m).testBit (toNat x) = m.testBit (toNat (x + smul _ _ + smul _ _))
  rw [AbelianWalsh.add_assoc, ← smul_xor]
  exact h2

/-- Apply a word of codes, written in base 256, first code least significant. -/
def run (N T : Nat) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | n + 1, w, m => cond (Nat.beq w 0) m (run N T n (w / 256) (actCode T (w % 256 % N) m))

theorem moves_run {k T : Nat} (hk : 0 < k) (hT : okTable k T = true) :
    ∀ n w m, Moves k m (run (k * 2 ^ k) T n w m) := by
  intro n
  induction n with
  | zero => intro w m; exact .refl k m
  | succ n ih =>
    intro w m
    show Moves k m (cond _ _ _)
    cases Nat.beq w 0
    · exact (moves_act hT (Nat.mod_lt _ (Nat.mul_pos hk (Nat.two_pow_pos k))) m).trans (ih _ _)
    · exact .refl k m

/-! ## Growing by one point -/

/-- Representatives of one size: their number and the packed list of masks. -/
structure Level where
  count : Nat
  reps : Nat
  rows : List Nat

/-- The representative with a given index. -/
def Level.rep (P : Level) (i : Nat) : Nat := P.reps >>> (32 * i) % 2 ^ 32

/-- One row: each point outside `R` is absorbed.  An entry has 8 bits of index and
64 bits of word. -/
def rowOk (N T R : Nat) (P : Level) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, y, s =>
    cond (R.testBit y) (rowOk N T R P n (y + 1) s)
      (cond (Nat.blt (s % 256) P.count && Nat.beq (run N T 8 (s >>> 8 % 2 ^ 64) (R ||| 1 <<< y)) (P.rep (s % 256)))
        (rowOk N T R P n (y + 1) (s >>> 72)) false)

theorem rowOk_iff {N T R : Nat} {P : Level} : ∀ n y s, rowOk N T R P n y s = true → ∀ z, y ≤ z → z < y + n →
    R.testBit z = false → ∃ w i, i < P.count ∧ run N T 8 w (R ||| 1 <<< z) = P.rep i := by
  intro n
  induction n with
  | zero => intro y s _ z h1 h2; exact absurd h2 (by omega)
  | succ n ih =>
    intro y s h z h1 h2 hz
    rw [rowOk] at h
    by_cases hyz : y = z
    · subst hyz
      rw [hz, Bool.cond_false] at h
      cases h3 : (Nat.blt (s % 256) P.count && Nat.beq (run N T 8 (s >>> 8 % 2 ^ 64) (R ||| 1 <<< y)) (P.rep (s % 256)))
      · rw [h3] at h; exact Bool.noConfusion h
      · rw [Bool.and_eq_true] at h3
        exact ⟨_, _, Nat.le_of_ble_eq_true h3.1, Nat.eq_of_beq_eq_true h3.2⟩
    · cases h3 : R.testBit y
      · rw [h3, Bool.cond_false] at h
        cases h4 : (Nat.blt (s % 256) P.count && Nat.beq (run N T 8 (s >>> 8 % 2 ^ 64) (R ||| 1 <<< y)) (P.rep (s % 256)))
        · rw [h4] at h; exact Bool.noConfusion h
        · rw [h4, Bool.cond_true] at h
          exact ih _ _ h z (by omega) (by omega) hz
      · rw [h3, Bool.cond_true] at h
        exact ih _ _ h z (by omega) (by omega) hz

/-- All rows of a level. -/
def rowsOk (N T n : Nat) (Q P : Level) : Nat → List Nat → Bool
  | i, [] => Nat.beq i Q.count
  | i, r :: rs => rowOk N T (Q.rep i) P n 0 r && rowsOk N T n Q P (i + 1) rs

theorem rowsOk_iff {N T n : Nat} {Q P : Level} : ∀ rs i, rowsOk N T n Q P i rs = true → ∀ j, i ≤ j → j < Q.count →
    ∃ r, rowOk N T (Q.rep j) P n 0 r = true := by
  intro rs
  induction rs with
  | nil => intro i h j h1 h2; have := Nat.eq_of_beq_eq_true h; exact absurd h2 (by omega)
  | cons r rs ih =>
    intro i h j h1 h2
    rw [rowsOk, Bool.and_eq_true] at h
    by_cases hij : i = j
    · exact ⟨r, hij ▸ h.1⟩
    · exact ih _ h.2 j (by omega) h2

/-- Consecutive levels fit together. -/
def levelsOk (N T n : Nat) : Level → List Level → Bool
  | _, [] => true
  | Q, P :: Ps => rowsOk N T n Q P 0 Q.rows && levelsOk N T n P Ps

/-- Every set of size `n` is an affine pull-back of a representative in `Q`. -/
def Covers (k n : Nat) (Q : Level) : Prop :=
  ∀ S : Subset k, card S = n → ∃ i, i < Q.count ∧ ∃ (f : LinIso k) (b : V k), S = pull (setOf k (Q.rep i)) f b

theorem covers_succ {k T n : Nat} {Q P : Level} (hk : 0 < k) (hT : okTable k T = true)
    (h : rowsOk (k * 2 ^ k) T (2 ^ k) Q P 0 Q.rows = true) (hQ : Covers k n Q) : Covers k (n + 1) P := by
  intro S hS
  obtain ⟨p, hp, _⟩ := exists_mem_not (S := S) (T := fun _ => false) (by rw [card_empty]; omega)
  have h1 := card_split S (fun x => decide (x + p = 0))
  have h2 : card (fun x => S x && decide (x + p = 0)) = 1 := by
    rw [← card_zero k, ← card_translate (fun x => decide (x = 0)) p]
    refine card_congr (fun x => ?_)
    by_cases h3 : x + p = 0
    · rw [add_eq_zero.1 h3, hp, Bool.true_and]
    · rw [decide_eq_false h3, Bool.and_false]
  obtain ⟨i, hi, f, b, e⟩ := hQ (fun x => S x && !decide (x + p = 0)) (by omega)
  have e' : ∀ x, (S x && !decide (x + p = 0)) = (Q.rep i).testBit (toNat (f.to x + b)) := fun x => congrFun e x
  obtain ⟨r, hr⟩ := rowsOk_iff _ _ h i (Nat.zero_le _) hi
  have hz : (Q.rep i).testBit (toNat (f.to p + b)) = false := by
    rw [← e', AbelianWalsh.add_self, decide_eq_true rfl, Bool.not_true, Bool.and_false]
  obtain ⟨w, j, hj, hw⟩ := rowOk_iff _ _ _ hr _ (Nat.zero_le _) (by rw [Nat.zero_add]; exact toNat_lt _) hz
  obtain ⟨g, c, hg⟩ := moves_run hk hT 8 w (Q.rep i ||| 1 <<< toNat (f.to p + b))
  rw [hw] at hg
  have e2 : S = pull (setOf k (Q.rep i ||| 1 <<< toNat (f.to p + b))) f b := by
    funext x
    show S x = (Q.rep i ||| 1 <<< toNat (f.to p + b)).testBit (toNat (f.to x + b))
    rw [Nat.testBit_or, ← e', Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h3 : x + p = 0
    · rw [add_eq_zero.1 h3, hp, decide_eq_true (rfl : toNat (f.to p + b) = toNat (f.to p + b)), Bool.or_true]
    · rw [decide_eq_false h3, Bool.not_false, Bool.and_true, decide_eq_false, Bool.or_false]
      intro h4
      have h5 := congrArg (· + b) (toNat_inj h4)
      simp only [add_right_cancel'] at h5
      exact h3 (add_eq_zero.2 (by rw [← f.inv_to x, ← h5, f.inv_to]))
  refine ⟨j, hj, g.symm.trans f, g.inv b + g.inv c, ?_⟩
  rw [hg, e2]
  funext x
  show setOf k _ (f.to x + b) = setOf k _ (g.to (g.inv (f.to x) + (g.inv b + g.inv c)) + c)
  rw [g.map_add, g.map_add, g.to_inv, g.to_inv, g.to_inv,
    show f.to x + (b + c) + c = f.to x + b by simp only [ac]]

/-- The representatives of all levels. -/
def onLevels (p : Nat → Bool) : List Level → Bool
  | [] => true
  | P :: Ps => allBelow (fun i => p (P.rep i)) P.count && onLevels p Ps

theorem covers_all {k T : Nat} (hk : 0 < k) (hT : okTable k T = true) {p : Nat → Bool}
    (hp : ∀ m, p m = true → Fine k (setOf k m)) : ∀ (Ps : List Level) (Q : Level) (n : Nat), Covers k n Q →
    levelsOk (k * 2 ^ k) T (2 ^ k) Q Ps = true → onLevels p (Q :: Ps) = true →
    ∀ S : Subset k, n ≤ card S → card S ≤ n + Ps.length → Fine k S := by
  intro Ps
  induction Ps with
  | nil =>
    intro Q n hQ _ h2 S h3 h4
    obtain ⟨i, hi, f, b, e⟩ := hQ S (Nat.le_antisymm h4 h3)
    rw [onLevels, Bool.and_eq_true] at h2
    rw [e]; exact (hp _ (allBelow_iff h2.1 i hi)).pull f b
  | cons P Ps ih =>
    intro Q n hQ h1 h2 S h3 h4
    rw [levelsOk, Bool.and_eq_true] at h1
    rw [onLevels, Bool.and_eq_true] at h2
    by_cases h5 : card S = n
    · obtain ⟨i, hi, f, b, e⟩ := hQ S h5
      rw [e]; exact (hp _ (allBelow_iff h2.1 i hi)).pull f b
    · exact ih P (n + 1) (covers_succ hk hT h1.1 hQ) h1.2 h2.2 S (by omega) (by
        rw [List.length_cons] at h4; omega)

theorem setOf_zero (k : Nat) : setOf k 0 = fun _ => false := funext fun _ => Nat.zero_testBit _

theorem covers_zero (k : Nat) {Q : Level} (h1 : 0 < Q.count) (h2 : Q.rep 0 = 0) : Covers k 0 Q := by
  intro S hS
  refine ⟨0, h1, LinIso.refl k, 0, funext fun x => ?_⟩
  rw [h2, setOf_zero]
  show S x = false
  cases h : S x
  · rfl
  · have := card_pos h; omega

/-- **Classification from the data.** -/
theorem fine_of_data {k T : Nat} (hk : 0 < k) (hT : okTable k T = true) {p : Nat → Bool}
    (hp : ∀ m, p m = true → Fine k (setOf k m)) {Q : Level} {Ps : List Level} (h1 : 0 < Q.count)
    (h2 : Q.rep 0 = 0) (h3 : levelsOk (k * 2 ^ k) T (2 ^ k) Q Ps = true) (h4 : onLevels p (Q :: Ps) = true)
    (h5 : 2 ^ k ≤ 2 * Ps.length) (S : Subset k) : Fine k S := by
  have key := covers_all hk hT hp Ps Q 0 (covers_zero k h1 h2) h3 h4
  have hs := card_compl S
  by_cases h6 : card S ≤ Ps.length
  · exact key S (Nat.zero_le _) (by omega)
  · exact Fine.compl (key (comp S) (Nat.zero_le _) (by show card (fun x => !S x) ≤ _; omega))

/-! ## Certificates for the representatives -/

/-- Build a set from one in dimension one less: complement inside, ghost or cone, complement outside. -/
def build {k : Nat} (c g d : Bool) (S : Subset k) : Subset (k + 1) :=
  let T := if c then comp S else S
  let R := if g then ghost T else cone T
  if d then comp R else R

theorem build_U {k : Nat} {S : Subset k} (h : U k S) (c g d : Bool) : U (k + 1) (build c g d S) := by
  have h1 : U k (if c then comp S else S) := by cases c <;> first | exact h | exact h.compl
  have h2 : U (k + 1) (if g then ghost (if c then comp S else S) else cone (if c then comp S else S)) := by
    cases g
    · exact h1.cone
    · exact h1.ghost
  unfold build
  cases d
  · exact h2
  · exact h2.compl

/-- Two coordinate subspaces; `l` says which one takes each coordinate. -/
def coordA : (k : Nat) → List Bool → Subset k
  | 0, _ => fun _ => true
  | k + 1, l => fun x => (l.headD false || !head x) && coordA k l.tail (tail x)
def coordB : (k : Nat) → List Bool → Subset k
  | 0, _ => fun _ => true
  | k + 1, l => fun x => (!l.headD false || !head x) && coordB k l.tail (tail x)

theorem coord_compl : ∀ (k : Nat) (l : List Bool), Complementary (coordA k l) (coordB k l) := by
  intro k
  induction k with
  | zero =>
    intro l
    exact ⟨⟨rfl, fun _ _ _ _ => rfl⟩, ⟨rfl, fun _ _ _ _ => rfl⟩, fun _ => ⟨0, 0, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro l
    have h := ih l.tail
    have sub : ∀ (c : Bool) {A : Subset k}, IsSub A → IsSub (fun x : V (k + 1) => (c || !head x) && A (tail x)) := by
      intro c A hA
      refine ⟨and_mk (by cases c <;> rfl) hA.zero, fun x y hx hy => ?_⟩
      rw [Bool.and_eq_true] at hx hy
      refine and_mk ?_ (hA.add _ _ hx.2 hy.2)
      show (c || !(head x ^^ head y)) = true
      have h1 := hx.1
      have h2 := hy.1
      revert h1 h2
      cases c <;> cases head x <;> cases head y <;> intro h1 h2 <;> first | rfl | exact h1 | exact h2
    refine ⟨sub _ h.left, sub _ h.right, fun x => ?_, fun x hx hy => ?_⟩
    · obtain ⟨a, b, ha, hb, e⟩ := h.span (tail x)
      cases hc : l.headD false
      · refine ⟨cons false a, cons (head x) b, and_mk (by rw [hc]; rfl) ha, and_mk (by rw [hc]; rfl) hb, ?_⟩
        rw [add_mk, Bool.false_xor, ← e]; rfl
      · refine ⟨cons (head x) a, cons false b, and_mk (by rw [hc]; rfl) ha, and_mk (by rw [hc]; rfl) hb, ?_⟩
        rw [add_mk, Bool.xor_false, ← e]; rfl
    · have hx := (Bool.and_eq_true _ _ ▸ hx : _ ∧ _)
      have hy := (Bool.and_eq_true _ _ ▸ hy : _ ∧ _)
      have h1 := h.disj _ hx.2 hy.2
      have h2 : head x = false := by
        have h3 : (l.headD false || !head x) = true := hx.1
        have h4 : (!l.headD false || !head x) = true := hy.1
        revert h3 h4
        cases l.headD false <;> cases head x <;> intro h3 h4 <;>
          first | rfl | exact Bool.noConfusion h3 | exact Bool.noConfusion h4
      rw [← cons_head_tail x, h1, h2]; rfl

/-- A certificate of membership: a word, then a construction. -/
inductive InU
  | lift (w : Nat) (c g d : Bool) (r : Nat)
  | wedge (w : Nat) (l : List Bool) (d : Bool)

/-- Check a certificate for the mask `m`, given the masks already known in dimension one less. -/
def InU.ok (k T : Nat) (known : List Nat) (m : Nat) : InU → Bool
  | .lift w c g d r => memb r known &&
      allV (k + 1) (fun x => setOf (k + 1) (run ((k + 1) * 2 ^ (k + 1)) T 8 w m) x == build c g d (setOf k r) x)
  | .wedge w l d => allV (k + 1) (fun x => setOf (k + 1) (run ((k + 1) * 2 ^ (k + 1)) T 8 w m) x ==
      (union (coordA (k + 1) l) (coordB (k + 1) l) x ^^ d))

theorem U.unmove {k m m' : Nat} (h : Moves k m m') (h' : U k (setOf k m')) : U k (setOf k m) := by
  obtain ⟨f, b, e⟩ := h
  have := h'.affine f.symm (f.inv b)
  rw [e] at this
  exact (pull_inv (setOf k m) f b) ▸ this

theorem InU.sound {k T : Nat} (hT : okTable (k + 1) T = true) {known : List Nat}
    (hk : ∀ r, r ∈ known → U k (setOf k r)) {m : Nat} {c : InU} (h : c.ok k T known m = true) :
    U (k + 1) (setOf (k + 1) m) := by
  cases c with
  | lift w c g d r =>
    rw [InU.ok, Bool.and_eq_true] at h
    refine U.unmove (moves_run (Nat.succ_pos k) hT 8 w m) ?_
    rw [show setOf (k + 1) _ = _ from funext fun x => eq_of_beq ((allV_iff _).1 h.2 x)]
    exact build_U (hk r (mem_of_memb h.1)) c g d
  | wedge w l d =>
    refine U.unmove (moves_run (Nat.succ_pos k) hT 8 w m) ?_
    rw [show setOf (k + 1) _ = _ from funext fun x => eq_of_beq ((allV_iff _).1 h x)]
    have h1 := U.wedge (coord_compl (k + 1) l)
    cases d
    · rw [show (fun x => union (coordA (k + 1) l) (coordB (k + 1) l) x ^^ false) = _ from
        funext fun x => Bool.xor_false _]; exact h1
    · rw [show (fun x => union (coordA (k + 1) l) (coordB (k + 1) l) x ^^ true) = comp _ from
        funext fun x => Bool.xor_true _]; exact h1.compl

/-- A certificate that an excluded set is reached: a word to one, or a complement and a projection. -/
inductive InBad
  | here (w j : Nat)
  | proj (c d : Bool) (a t w r : Nat)

/-- Check such a certificate. `here` compares with the listed masks of excluded sets. -/
def InBad.ok (k T T' : Nat) (known forb : List Nat) (m : Nat) : InBad → Bool
  | .here w j => memb j forb && Nat.beq (run ((k + 1) * 2 ^ (k + 1)) T 8 w m) j
  | .proj c d a t w r => memb r known && Nat.beq (run (k * 2 ^ k) T' 8 w t) r && !decide (vec (k + 1) a = 0) &&
      allV k (fun x => setOf k t x == (AbelianWalsh.proj (vec (k + 1) a) (fun y => setOf (k + 1) m y ^^ c) x ^^ d))

theorem Bad.unmove {k m m' : Nat} (h : Moves k m m') (h' : Bad k (setOf k m')) : Bad k (setOf k m) := by
  obtain ⟨f, b, e⟩ := h
  have := h'.pull f.symm (f.inv b)
  rw [e, pull_inv] at this
  exact this

theorem InBad.sound {k T T' : Nat} (h0 : 0 < k) (hT : okTable (k + 1) T = true) (hT' : okTable k T' = true)
    {known forb : List Nat} (hk : ∀ r, r ∈ known → Bad k (setOf k r))
    (hf : ∀ r, r ∈ forb → Bad (k + 1) (setOf (k + 1) r)) {m : Nat} {c : InBad}
    (h : c.ok k T T' known forb m = true) : Bad (k + 1) (setOf (k + 1) m) := by
  cases c with
  | here w j =>
    rw [InBad.ok, Bool.and_eq_true] at h
    refine Bad.unmove (moves_run (Nat.succ_pos k) hT 8 w m) ?_
    rw [Nat.eq_of_beq_eq_true h.2]; exact hf j (mem_of_memb h.1)
  | proj c d a t w r =>
    rw [InBad.ok, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    have h1 := Bad.unmove (moves_run h0 hT' 8 w t) (by
      rw [Nat.eq_of_beq_eq_true h.1.1.2]; exact hk r (mem_of_memb h.1.1.1))
    have ha : vec (k + 1) a ≠ 0 := of_decide_eq_false h.1.2
    rw [show setOf k t = _ from funext fun x => eq_of_beq ((allV_iff _).1 h.2 x)] at h1
    have h2 : Bad k (AbelianWalsh.proj (vec (k + 1) a) (fun y => setOf (k + 1) m y ^^ c)) := by
      cases d
      · rw [show (fun x => _ ^^ false) = _ from funext fun x => Bool.xor_false _] at h1; exact h1
      · rw [show (fun x => _ ^^ true) = _ from funext fun x => Bool.xor_true _] at h1
        exact h1.of_minor (.comp .refl)
    cases c
    · rw [show (fun y => setOf (k + 1) m y ^^ false) = setOf (k + 1) m from funext fun y => Bool.xor_false _] at h2
      exact h2.of_minor (.proj _ ha .refl)
    · rw [show (fun y => setOf (k + 1) m y ^^ true) = comp (setOf (k + 1) m) from
        funext fun y => Bool.xor_true _] at h2
      exact h2.of_minor (.proj _ ha (.comp .refl))

/-- Check a list of masks with certificates. -/
def allOk {C : Type} (p : Nat → C → Bool) : List Nat → List C → Bool
  | [], [] => true
  | m :: ms, c :: cs => p m c && allOk p ms cs
  | _, _ => false

theorem allOk_iff {C : Type} {p : Nat → C → Bool} : ∀ ms cs, allOk p ms cs = true → ∀ m, m ∈ ms → ∃ c, p m c = true := by
  intro ms
  induction ms with
  | nil => intro _ _ m hm; exact absurd hm List.not_mem_nil
  | cons m ms ih =>
    intro cs h x hx
    cases cs with
    | nil => exact Bool.noConfusion h
    | cons c cs =>
      rw [allOk, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hx with h1 | h1
      · exact ⟨c, h1 ▸ h.1⟩
      · exact ih cs h.2 x h1

/-- Membership in either list of known masks. -/
def either (good bad : List Nat) (m : Nat) : Bool := memb m good || memb m bad

theorem either_fine {k : Nat} {good bad : List Nat} (hg : ∀ r, r ∈ good → U k (setOf k r))
    (hb : ∀ r, r ∈ bad → Bad k (setOf k r)) (m : Nat) (h : either good bad m = true) : Fine k (setOf k m) := by
  unfold either at h
  rw [Bool.or_eq_true] at h
  exact h.imp (fun h => hg m (mem_of_memb h)) (fun h => hb m (mem_of_memb h))

end AbelianWalsh
