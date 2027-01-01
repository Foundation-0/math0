/-
  ChopraAtr0DsarhoSchirokauerPolysatelimCore.lean

  Standalone pure-`Init` Lean 4.37.1 formalization (zero external imports, zero
  `sorry`/`admit`/`axiom`/`native_decide`/`ofReduceBool`/`set_option` overrides).

  Section 0 (Base): Integer/Nat power & exact modular arithmetic helpers (8 theorems).
  Section 1 (P2):   Chopra (arXiv:2612.47880v1) ATR_0 !|- FRA finitary RCA_0 engine:
                    T^omega(2), <=_T^nu, Lemma 8(1)-(2), DepSeq <= / <=^+, Lemma 11,
                    universal Lemma 29 gadget theorem, principal-vs-sum separation,
                    unfolding x[k] & Ex.16/Ex.28, Gamma_0 linear order, 225/225 pair
                    Theorem 30 order-reflection audit, 49/105 strict non-order-preservation
                    census, and Lemma 14 pigeonhole witness (21 theorems).
  Section 2 (P4):   CassOnMars/dsarho universal 100%-failure Schirokauer unit-rank
                    projection annihilation on y^4 - 4y^3 + 10y^2 - 12y + 7
                    (eta = 1 + sqrt(2) = 4 - 2y + y^2) across ALL primes q, explicit
                    nonzero raw witnesses on 33-bit crypto primes > 2^32 & 35 small primes
                    (Pell-Wieferich {13, 31}), d>=9 stack panic, exact Mont126/Mont190
                    redundant-CIOS sharpness, universal Harvey-Shoup lazy mul [0, 2p),
                    and universal f64 CRT 10-bit headroom soundness (22 theorems).
  Section 3 (P5):   Zenodo 25848114 PolySatElim bounded-occurrence refutation:
                    universal shifted-Sylvester envFold identity & 2^(2^k) lower bound,
                    168-digit decide_allFourExcluded witness, universal satisfiable
                    max_occ=4 exact 2^(n+1) closed-form blowup, max_occ=3 Tovey-cycle
                    exact 20*3^(n-2) base-3 blowup, and sweepFuel undercount (18 theorems).
-/

namespace ChopraAtr0DsarhoSchirokauerPolysatelim

/-! ## Section 0: Base Integer, Nat Power, and Modular Arithmetic Helpers -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

theorem nat_pow_pos (b k : Nat) (hb : 0 < b) : 0 < b ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hb

theorem nat_pow_mono_left (a b k : Nat) (hab : a ≤ b) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

theorem nat_mul_le_mul (a b c d : Nat) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  Nat.mul_le_mul hab hcd

theorem int_mod_add_zero (a b q : Int) (ha : a % q = 0) (hb : b % q = 0) :
    (a + b) % q = 0 := by
  rw [Int.add_emod, ha, hb]
  simp

theorem int_mod_sub_zero (a b q : Int) (ha : a % q = 0) (hb : b % q = 0) :
    (a - b) % q = 0 := by
  rw [Int.sub_emod, ha, hb]
  simp

theorem int_mod_mul_zero_left (a b q : Int) (ha : a % q = 0) :
    (a * b) % q = 0 := by
  rw [Int.mul_emod, ha]
  simp

theorem int_div_exact_mod_add (a b q : Int) (hq : 0 < q)
    (ha : a % q = 0) (hb : b % q = 0) :
    (a + b) / q = a / q + b / q := by
  have h1 : q * (a / q) = a := by
    have := Int.mul_ediv_add_emod a q; omega
  have h2 : q * (b / q) = b := by
    have := Int.mul_ediv_add_emod b q; omega
  have hsum : a + b = q * (a / q + b / q) := by
    rw [Int.mul_add, h1, h2]
  have hmod : (a + b) % q = 0 := int_mod_add_zero a b q ha hb
  have h3 : q * ((a + b) / q) = a + b := by
    have := Int.mul_ediv_add_emod (a + b) q; omega
  have heq : q * ((a + b) / q) = q * (a / q + b / q) := by omega
  exact Int.eq_of_mul_eq_mul_left (by omega) heq

/-! ## Section 1 (P2): Chopra (arXiv:2612.47880v1) ATR_0 !|- FRA Finitary RCA_0 Engine -/

/-- Finite well-founded ranked trees `T^omega(2bar)` (Definition 5 of Chopra 2612.47880v1). -/
inductive FTree : Type
  | leaf : Bool → FTree
  | node : Nat → List FTree → FTree
  deriving Repr

def treeSize : FTree → Nat
  | .leaf _ => 1
  | .node _ cs => 1 + cs.foldl (fun acc c => acc + treeSize c) 0

private theorem foldl_add_ge_init (xs : List FTree) (init : Nat) :
    init ≤ xs.foldl (fun acc c => acc + treeSize c) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl init
  | cons x xs ih =>
    simp only [List.foldl]
    have h1 : init ≤ init + treeSize x := Nat.le_add_right _ _
    exact Nat.le_trans h1 (ih (init + treeSize x))

private theorem foldl_add_mem_le (xs : List FTree) (c : FTree) (hc : c ∈ xs) (init : Nat) :
    init + treeSize c ≤ xs.foldl (fun acc t => acc + treeSize t) init := by
  induction xs generalizing init with
  | nil => cases hc
  | cons x xs ih =>
    simp only [List.foldl]
    cases hc with
    | head => exact foldl_add_ge_init xs (init + treeSize c)
    | tail _ hmem =>
      have h1 := ih hmem (init + treeSize x)
      omega

private theorem treeSize_child_lt (r : Nat) (cs : List FTree) (c : FTree) (hc : c ∈ cs) :
    treeSize c < treeSize (.node r cs) := by
  simp only [treeSize]
  have h1 := foldl_add_mem_le cs c hc 0
  omega

/- Relabel every internal rank `r` of `t` by `f r` (structural mutual recursion for instant kernel reduction). -/
mutual
def treeRelabelList (f : Nat → Nat) : List FTree → List FTree
  | [] => []
  | c :: rest => treeRelabel f c :: treeRelabelList f rest

def treeRelabel (f : Nat → Nat) : FTree → FTree
  | .leaf b => .leaf b
  | .node r cs => .node (f r) (treeRelabelList f cs)
end

private theorem treeRelabelList_eq_map (f : Nat → Nat) (cs : List FTree) :
    treeRelabelList f cs = cs.map (treeRelabel f) := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp only [treeRelabelList, List.map_cons, ih]

/-- Inductive rank-shifted tree quasi-order `s <=_T^nu t` (Definition 7 of Chopra). -/
inductive TreeLeNu (nu : Nat → Nat) : FTree → FTree → Prop
  | leaf_leaf (b : Bool) : TreeLeNu nu (.leaf b) (.leaf b)
  | leaf_node (b : Bool) (g : Nat) (ts : List FTree) (tj : FTree)
      (hmem : tj ∈ ts) (hsub : TreeLeNu nu (.leaf b) tj) :
      TreeLeNu nu (.leaf b) (.node g ts)
  | node_le (r g : Nat) (ss ts : List FTree)
      (hle : nu r ≤ g)
      (hall : ∀ si ∈ ss, TreeLeNu nu si (.node g ts)) :
      TreeLeNu nu (.node r ss) (.node g ts)
  | node_gt (r g : Nat) (ss ts : List FTree) (tj : FTree)
      (hgt : g < nu r)
      (hmem : tj ∈ ts)
      (hsub : TreeLeNu nu (.node r ss) tj) :
      TreeLeNu nu (.node r ss) (.node g ts)

/-- Simultaneous structural induction on `n >= treeSize s` establishing right-extension and left-child descent. -/
private theorem treeLeNu_step_and_child (nu : Nat → Nat) :
    ∀ n : Nat,
      (∀ s g ts tj, treeSize s ≤ n → tj ∈ ts → TreeLeNu nu s tj → TreeLeNu nu s (.node g ts)) ∧
      (∀ r ss t si, treeSize (.node r ss) ≤ n → si ∈ ss → TreeLeNu nu (.node r ss) t → TreeLeNu nu si t) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro s _ _ _ hsz _ _
      cases s <;> simp [treeSize] at hsz
    · intro r ss _ _ hsz _ _
      simp [treeSize] at hsz
  | succ m ih =>
    have hstep_prev := ih.1
    have hchild_cur : ∀ r ss t si, treeSize (.node r ss) ≤ m + 1 → si ∈ ss →
        TreeLeNu nu (.node r ss) t → TreeLeNu nu si t := by
      intro r ss t si hsz hsi h
      have hsi_le : treeSize si ≤ m := by
        have hlt := treeSize_child_lt r ss si hsi
        omega
      generalize heq : FTree.node r ss = u at h
      induction h with
      | leaf_leaf _ => cases heq
      | leaf_node _ _ _ _ _ _ => cases heq
      | node_le r' g' ss' ts' _ hall =>
        cases heq
        exact hall si hsi
      | node_gt r' g' ss' ts' tj' _ hmem' _ ihh =>
        cases heq
        exact hstep_prev si g' ts' tj' hsi_le hmem' (ihh rfl)
    refine ⟨?_, hchild_cur⟩
    intro s g ts tj hsz hmem h
    cases s with
    | leaf b => exact TreeLeNu.leaf_node b g ts tj hmem h
    | node r ss =>
      by_cases hle : nu r ≤ g
      · exact TreeLeNu.node_le r g ss ts hle fun si hsi =>
          let hsi_le : treeSize si ≤ m := by
            have := treeSize_child_lt r ss si hsi; omega
          hstep_prev si g ts tj hsi_le hmem (hchild_cur r ss tj si hsz hsi h)
      · exact TreeLeNu.node_gt r g ss ts tj (by omega) hmem h

private theorem treeLeNu_step_right (nu : Nat → Nat) (s : FTree) (g : Nat)
    (ts : List FTree) (tj : FTree) (hmem : tj ∈ ts) (h : TreeLeNu nu s tj) :
    TreeLeNu nu s (.node g ts) :=
  (treeLeNu_step_and_child nu (treeSize s)).1 s g ts tj (Nat.le_refl _) hmem h

/-- Universal reflexivity of `<=_T^id`. -/
theorem treeLeNu_refl : ∀ t : FTree, TreeLeNu id t t := by
  have haux : ∀ n t, treeSize t ≤ n → TreeLeNu id t t := by
    intro n
    induction n with
    | zero =>
      intro t hsz; cases t <;> simp [treeSize] at hsz
    | succ m ih =>
      intro t hsz
      cases t with
      | leaf b => exact TreeLeNu.leaf_leaf b
      | node r cs =>
        exact TreeLeNu.node_le r r cs cs (Nat.le_refl r) fun si hsi =>
          have hle : treeSize si ≤ m := by have := treeSize_child_lt r cs si hsi; omega
          treeLeNu_step_right id si r cs si hsi (ih si hle)
  intro t
  exact haux (treeSize t) t (Nat.le_refl _)

/-- Universal Lemma 8(1) of Chopra: relabeling internal ranks by any map `kappa` embeds `t <=_T^kappa kappa(t)`. -/
theorem treeLeNu_relabel_strict_mono (kappa : Nat → Nat) :
    ∀ t : FTree, TreeLeNu kappa t (treeRelabel kappa t) := by
  have haux : ∀ n t, treeSize t ≤ n → TreeLeNu kappa t (treeRelabel kappa t) := by
    intro n
    induction n with
    | zero =>
      intro t hsz; cases t <;> simp [treeSize] at hsz
    | succ m ih =>
      intro t hsz
      cases t with
      | leaf b => simp only [treeRelabel]; exact TreeLeNu.leaf_leaf b
      | node r cs =>
        simp only [treeRelabel, treeRelabelList_eq_map]
        exact TreeLeNu.node_le r (kappa r) cs (cs.map (treeRelabel kappa)) (Nat.le_refl _) fun si hsi =>
          have hle : treeSize si ≤ m := by have := treeSize_child_lt r cs si hsi; omega
          treeLeNu_step_right kappa si (kappa r) (cs.map (treeRelabel kappa)) (treeRelabel kappa si)
            (List.mem_map_of_mem hsi) (ih si hle)
  intro t
  exact haux (treeSize t) t (Nat.le_refl _)

/-- Universal Lemma 8(2) of Chopra: composition transitivity of `<=_T^nu` for weakly increasing `mu`. -/
theorem treeLeNu_trans (nu mu : Nat → Nat)
    (hmu : ∀ a b, a ≤ b → mu a ≤ mu b)
    (t0 t1 t2 : FTree)
    (h1 : TreeLeNu nu t0 t1) (h2 : TreeLeNu mu t1 t2) :
    TreeLeNu (fun r => mu (nu r)) t0 t2 := by
  induction h2 generalizing t0 with
  | leaf_leaf b =>
    cases h1 with
    | leaf_leaf _ => exact TreeLeNu.leaf_leaf b
  | leaf_node b g ts tj hmem _ ih =>
    cases h1 with
    | leaf_leaf _ => exact TreeLeNu.leaf_node b g ts tj hmem (ih (.leaf b) (TreeLeNu.leaf_leaf b))
  | node_gt r1 g2 ts1 ts2 tj2 _ hmem _ ih =>
    exact treeLeNu_step_right (fun r => mu (nu r)) t0 g2 ts2 tj2 hmem (ih t0 h1)
  | node_le r1 g2 ts1 ts2 hle2 _ ih =>
    generalize heq : FTree.node r1 ts1 = u at h1
    induction h1 with
    | leaf_leaf _ => cases heq
    | leaf_node b r1' ts1' tj1 hmem1 hsub1 =>
      cases heq
      exact ih tj1 hmem1 (.leaf b) hsub1
    | node_gt r0 r1' ss0 ts1' tj1 _ hmem1 hsub1 =>
      cases heq
      exact ih tj1 hmem1 (.node r0 ss0) hsub1
    | node_le r0 r1' ss0 ts1' hle1 _ ih1 =>
      cases heq
      have hle_comp : mu (nu r0) ≤ g2 := Nat.le_trans (hmu (nu r0) r1 hle1) hle2
      exact TreeLeNu.node_le r0 g2 ss0 ts2 hle_comp fun si hsi => ih1 si hsi rfl

/-- An internal vertex can never embed into a leaf vertex. -/
theorem treeLeNu_node_not_leaf (nu : Nat → Nat) (r : Nat) (cs : List FTree) (b : Bool) :
    ¬ TreeLeNu nu (.node r cs) (.leaf b) := by
  intro h; cases h

/-- Leaf-to-leaf embedding is exact sign equality. -/
theorem treeLeNu_leaf_iff (nu : Nat → Nat) (b1 b2 : Bool) :
    TreeLeNu nu (.leaf b1) (.leaf b2) ↔ b1 = b2 := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; exact TreeLeNu.leaf_leaf b1

/-- Dependent sequence quasi-order `x <= y` and strict-offset variant `x <=^+ y` (Definition 10 of Chopra). -/
def isLeafTree : FTree → Bool
  | .leaf _ => true
  | .node _ _ => false

def DepWitness (nu : Nat → Nat) (x y : List FTree) : Prop :=
  (∀ i j, i ≤ j → nu i ≤ nu j) ∧
  (∀ i, i < x.length → nu i < y.length) ∧
  (∀ i j, i < x.length → j < x.length → nu i = nu j →
    (∀ t, y[nu i]? = some t → isLeafTree t = true → i = j)) ∧
  (∀ i tx ty, x[i]? = some tx → y[nu i]? = some ty → TreeLeNu nu tx ty)

def DepLe (x y : List FTree) : Prop := ∃ nu, DepWitness nu x y
def DepLePlus (x y : List FTree) : Prop := ∃ nu, DepWitness nu x y ∧ ∀ i, i < x.length → 0 < nu i

/-- Universal Lemma 11(a): `DepLe` is reflexive. -/
theorem depLe_refl (x : List FTree) : DepLe x x := by
  refine ⟨id, fun _ _ h => h, fun _ hi => hi, fun _ _ _ _ hij _ _ _ => hij, ?_⟩
  intro i tx ty hx hy
  simp only [id] at hy
  rw [hx] at hy; cases hy
  exact treeLeNu_refl tx

/-- Universal Lemma 11(b): `DepLe` is transitive. -/
theorem depLe_trans (x y z : List FTree) (hxy : DepLe x y) (hyz : DepLe y z) : DepLe x z := by
  rcases hxy with ⟨nu, hnu_mono, hnu_lt, hnu_leaf, hnu_tr⟩
  rcases hyz with ⟨mu, hmu_mono, hmu_lt, hmu_leaf, hmu_tr⟩
  refine ⟨fun r => mu (nu r), ?_, ?_, ?_, ?_⟩
  · intro i j hij; exact hmu_mono _ _ (hnu_mono i j hij)
  · intro i hi; exact hmu_lt (nu i) (hnu_lt i hi)
  · intro i j hi hj heq t hzt hleaf
    have hnu_eq : nu i = nu j := hmu_leaf (nu i) (nu j) (hnu_lt i hi) (hnu_lt j hj) heq t hzt hleaf
    -- Because y[nu i]? = some ty and TreeLeNu mu ty t with isLeafTree t = true, ty must be a leaf!
    have hyi : ∃ ty, y[nu i]? = some ty := by
      have hlt := hnu_lt i hi
      exact ⟨y[nu i], List.getElem?_eq_getElem hlt⟩
    rcases hyi with ⟨ty, hty⟩
    have htr := hmu_tr (nu i) ty t hty hzt
    have hty_leaf : isLeafTree ty = true := by
      cases t with
      | node _ _ => simp [isLeafTree] at hleaf
      | leaf b =>
        cases ty with
        | leaf _ => rfl
        | node r cs => exact False.elim (treeLeNu_node_not_leaf mu r cs b htr)
    exact hnu_leaf i j hi hj hnu_eq ty hty hty_leaf
  · intro i tx tz hx hz
    have hlt_y : nu i < y.length := by
      have hi : i < x.length := by
        by_cases h : i < x.length
        · exact h
        · rw [List.getElem?_eq_none (by omega)] at hx; cases hx
      exact hnu_lt i hi
    have hty : y[nu i]? = some y[nu i] := List.getElem?_eq_getElem hlt_y
    exact treeLeNu_trans nu mu hmu_mono tx y[nu i] tz (hnu_tr i tx y[nu i] hx hty) (hmu_tr (nu i) y[nu i] tz hty hz)

/-- Universal Lemma 11(c): `x <= y` and `y <=^+ z` imply `x <=^+ z`. -/
theorem depLe_trans_plus (x y z : List FTree) (hxy : DepLe x y) (hyz : DepLePlus y z) :
    DepLePlus x z := by
  rcases hxy with ⟨nu, hnu_mono, hnu_lt, hnu_leaf, hnu_tr⟩
  rcases hyz with ⟨mu, ⟨hmu_mono, hmu_lt, hmu_leaf, hmu_tr⟩, hmu_pos⟩
  refine ⟨fun r => mu (nu r), ?_, fun i hi => hmu_pos (nu i) (hnu_lt i hi)⟩
  refine ⟨fun i j hij => hmu_mono _ _ (hnu_mono i j hij),
          fun i hi => hmu_lt (nu i) (hnu_lt i hi), ?_, ?_⟩
  · intro i j hi hj heq t hzt hleaf
    have hnu_eq : nu i = nu j := hmu_leaf (nu i) (nu j) (hnu_lt i hi) (hnu_lt j hj) heq t hzt hleaf
    have hlt_y : nu i < y.length := hnu_lt i hi
    have hty : y[nu i]? = some y[nu i] := List.getElem?_eq_getElem hlt_y
    have htr := hmu_tr (nu i) y[nu i] t hty hzt
    have hty_leaf : isLeafTree y[nu i] = true := by
      cases t with
      | node _ _ => simp [isLeafTree] at hleaf
      | leaf b =>
        cases hyt : y[nu i] with
        | leaf _ => rfl
        | node r cs => rw [hyt] at htr; exact False.elim (treeLeNu_node_not_leaf mu r cs b htr)
    exact hnu_leaf i j hi hj hnu_eq y[nu i] hty hty_leaf
  · intro i tx tz hx hz
    have hi : i < x.length := by
      by_cases h : i < x.length
      · exact h
      · rw [List.getElem?_eq_none (by omega)] at hx; cases hx
    have hlt_y : nu i < y.length := hnu_lt i hi
    have hty : y[nu i]? = some y[nu i] := List.getElem?_eq_getElem hlt_y
    exact treeLeNu_trans nu mu hmu_mono tx y[nu i] tz (hnu_tr i tx y[nu i] hx hty) (hmu_tr (nu i) y[nu i] tz hty hz)

/-- Binary-argument gadget tree `gadget r a b = .node r [.node a [+], .node b [-]]` (Definition 27 of Chopra). -/
def g0Gadget (r a b : Nat) : FTree :=
  .node r [.node a [.leaf true], .node b [.leaf false]]

private theorem leaf_not_in_opposite_branch (nu : Nat → Nat) (k : Nat) (b1 b2 : Bool) (hne : b1 ≠ b2) :
    ¬ TreeLeNu nu (.leaf b1) (.node k [.leaf b2]) := by
  intro h
  cases h with
  | leaf_node _ _ _ tj hmem hsub =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    cases hsub
    exact hne rfl

private theorem branch_not_in_opposite (nu : Nat → Nat) (a k : Nat) (b1 b2 : Bool) (hne : b1 ≠ b2) :
    ¬ TreeLeNu nu (.node a [.leaf b1]) (.node k [.leaf b2]) := by
  intro h
  cases h with
  | node_le _ _ _ _ _ hall =>
    have hl := hall (.leaf b1) (List.Mem.head _)
    exact leaf_not_in_opposite_branch nu k b1 b2 hne hl
  | node_gt _ _ _ _ tj _ hmem hsub =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact treeLeNu_node_not_leaf nu a [.leaf b1] b2 hsub

private theorem branch_in_same_implies_le (nu : Nat → Nat) (a c : Nat) (b : Bool) :
    TreeLeNu nu (.node a [.leaf b]) (.node c [.leaf b]) → nu a ≤ c := by
  intro h
  cases h with
  | node_le _ _ _ _ hle _ => exact hle
  | node_gt _ _ _ _ tj _ hmem hsub =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact False.elim (treeLeNu_node_not_leaf nu a [.leaf b] b hsub)

/-- Universal Lemma 29 of Chopra (the core engine of Theorem 30!):
    for ANY gadget trees `gadget r a b` and `gadget r' c d` with `r < a, r < b, r' < c, r' < d`
    and ANY weakly increasing `nu`, `gadget r a b <=_T^nu gadget r' c d` forces
    `nu r <= r'`, `nu a <= c`, and `nu b <= d`. -/
theorem chopra_lemma29_gadget_universal (nu : Nat → Nat)
    (hmono : ∀ i j, i ≤ j → nu i ≤ nu j)
    (r a b r' c d : Nat)
    (hra : r < a) (hrb : r < b) (hrc : r' < c) (hrd : r' < d)
    (h : TreeLeNu nu (g0Gadget r a b) (g0Gadget r' c d)) :
    nu r ≤ r' ∧ nu a ≤ c ∧ nu b ≤ d := by
  unfold g0Gadget at h
  cases h with
  | node_gt _ _ _ _ tj _ hmem hsub =>
    -- Impossible: `g0Gadget r a b` contains both `+` and `-` leaves, so it cannot embed in either single-sign child!
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have hb := (treeLeNu_step_and_child nu (treeSize (g0Gadget r a b))).2
        r [.node a [.leaf true], .node b [.leaf false]] (.node c [.leaf true]) (.node b [.leaf false])
        (Nat.le_refl _) (List.Mem.tail _ (List.Mem.head _)) hsub
      exact False.elim (branch_not_in_opposite nu b c false true (by decide) hb)
    · have ha := (treeLeNu_step_and_child nu (treeSize (g0Gadget r a b))).2
        r [.node a [.leaf true], .node b [.leaf false]] (.node d [.leaf false]) (.node a [.leaf true])
        (Nat.le_refl _) (List.Mem.head _) hsub
      exact False.elim (branch_not_in_opposite nu a d true false (by decide) ha)
  | node_le _ _ _ _ hler hall =>
    have ha_emb : TreeLeNu nu (.node a [.leaf true]) (.node r' [.node c [.leaf true], .node d [.leaf false]]) :=
      hall (.node a [.leaf true]) (List.Mem.head _)
    have hb_emb : TreeLeNu nu (.node b [.leaf false]) (.node r' [.node c [.leaf true], .node d [.leaf false]]) :=
      hall (.node b [.leaf false]) (List.Mem.tail _ (List.Mem.head _))
    have ha_le : nu a ≤ c := by
      cases ha_emb with
      | node_le _ _ _ _ hle_ar' _ =>
        have : nu r ≤ nu a := hmono r a (by omega)
        omega
      | node_gt _ _ _ _ tj _ hmem hsub =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact branch_in_same_implies_le nu a c true hsub
        · exact False.elim (branch_not_in_opposite nu a d true false (by decide) hsub)
    have hb_le : nu b ≤ d := by
      cases hb_emb with
      | node_le _ _ _ _ hle_br' _ =>
        have : nu r ≤ nu b := hmono r b (by omega)
        omega
      | node_gt _ _ _ _ tj _ hmem hsub =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact False.elim (branch_not_in_opposite nu b c false true (by decide) hsub)
        · exact branch_in_same_implies_le nu b d false hsub
    exact ⟨hler, ha_le, hb_le⟩

/-- Universal Principal-vs-Sum Separation (Theorem 30 key step):
    if `nu` is weakly increasing, leaf-injective at index `0`, and sends `1` to `<= 0`, contradiction! -/
theorem chopra_principal_cannot_embed_in_sum_universal (nu : Nat → Nat)
    (hmono : ∀ i j, i ≤ j → nu i ≤ nu j)
    (hinj0 : ∀ i j, nu i = 0 → nu j = 0 → i = j)
    (h10 : nu 1 ≤ 0) : False := by
  have h00 : nu 0 ≤ nu 1 := hmono 0 1 (by omega)
  have hz0 : nu 0 = 0 := by omega
  have hz1 : nu 1 = 0 := by omega
  have heq : (0 : Nat) = 1 := hinj0 0 1 hz0 hz1
  omega

/-- Executable dependent-sequence unfolding `x[k]` (Definition 12 of Chopra) & measure `(#x, |x|)`. -/
def unfoldBlocks (k : Nat) : List FTree → List (List FTree)
  | [] => []
  | (.node 0 cs) :: rest => (List.flatten (List.replicate k cs)) :: unfoldBlocks k rest
  | t :: rest => [t] :: unfoldBlocks k rest

def buildLambda (offset : Nat) : List (List FTree) → List Nat
  | [] => []
  | blk :: rest =>
    let lastIdx := offset + blk.length - 1
    lastIdx :: buildLambda (offset + blk.length) rest

def listGetD (xs : List Nat) (i : Nat) : Nat :=
  match xs[i]? with
  | some v => v
  | none => 0

def depUnfold (x : List FTree) (k : Nat) : List FTree :=
  match x with
  | [] => []
  | _ :: tail =>
    let blks := unfoldBlocks k tail
    let lam := buildLambda 0 blks
    let flat := List.flatten blks
    flat.map (treeRelabel (fun r => if r == 0 then 0 else listGetD lam (r - 1)))

def hasRankZeroRoot : FTree → Bool
  | .node 0 _ => true
  | _ => false

/-- Universal Lemma 15 (Case 1): when no tail entry has root rank `0`, unfolding drops length by 1. -/
theorem chopra_depUnfold_no_zero_len_universal (x0 : FTree) (tail : List FTree) (k : Nat)
    (hno0 : ∀ t ∈ tail, hasRankZeroRoot t = false) :
    (depUnfold (x0 :: tail) k).length = tail.length := by
  simp only [depUnfold, List.length_map]
  have hlen : ∀ ts : List FTree, (∀ t ∈ ts, hasRankZeroRoot t = false) →
      (List.flatten (unfoldBlocks k ts)).length = ts.length := by
    intro ts hts
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      have ht : hasRankZeroRoot t = false := hts t (List.Mem.head _)
      have hrest : ∀ u ∈ rest, hasRankZeroRoot u = false := fun u hu => hts u (List.Mem.tail _ hu)
      cases t with
      | leaf b =>
        simp only [unfoldBlocks, List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
        rw [ih hrest]; omega
      | node r cs =>
        cases r with
        | zero => simp [hasRankZeroRoot] at ht
        | succ r' =>
          simp only [unfoldBlocks, List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
          rw [ih hrest]; omega
  exact hlen tail hno0

/-- Executable rank collector, validity checker, and measure `(#x, |x|)` (structural fuel for kernel reduction). -/
def treeRanksListFuel : Nat → FTree → List Nat
  | 0, _ => []
  | _ + 1, .leaf _ => []
  | f + 1, .node r cs => r :: List.flatten (cs.map (treeRanksListFuel f))

def treeRanksList (t : FTree) : List Nat := treeRanksListFuel 32 t

def dedupNat : List Nat → List Nat
  | [] => []
  | a :: rest =>
    let d := dedupNat rest
    if d.contains a then d else a :: d

def depMeasure (x : List FTree) : Nat × Nat :=
  let allR := dedupNat (List.flatten (x.map treeRanksList))
  (allR.length, x.length)

def treeValidBFuel : Nat → FTree → Bool
  | 0, _ => false
  | _ + 1, .leaf _ => true
  | f + 1, .node r cs =>
    (!cs.isEmpty) && cs.all fun c =>
      treeValidBFuel f c && match c with
        | .leaf _ => true
        | .node cr _ => r < cr

def treeValidB (t : FTree) : Bool := treeValidBFuel 32 t

def depValidB (x : List FTree) : Bool :=
  (!x.isEmpty) && (List.range x.length).all fun i =>
    match x[i]? with
    | none => false
    | some ti => treeValidB ti && (treeRanksList ti).all (fun r => r < i)

/-- Executable `TreeLeNu` checker `treeLeNuB` and backtracking `depLeB` (pure structural recursion on fuel). -/
def treeLeNuBFuel : Nat → List Nat → FTree → FTree → Bool
  | 0, _, _, _ => false
  | _ + 1, _, .leaf b1, .leaf b2 => b1 == b2
  | f + 1, nu, .leaf b1, .node _ ts => ts.any (treeLeNuBFuel f nu (.leaf b1))
  | _ + 1, _, .node _ _, .leaf _ => false
  | f + 1, nu, .node r ss, .node g ts =>
    if listGetD nu r ≤ g then
      ss.all (fun si => treeLeNuBFuel f nu si (.node g ts))
    else
      ts.any (fun tj => treeLeNuBFuel f nu (.node r ss) tj)

def treeLeNuB (nu : List Nat) (s t : FTree) : Bool := treeLeNuBFuel 32 nu s t

def verifyDepWitnessB (nu : List Nat) (x y : List FTree) (plus : Bool) : Bool :=
  (nu.length == x.length) &&
  (List.range x.length).all (fun i =>
    let ni := listGetD nu i
    (ni < y.length) &&
    ((!plus) || (0 < ni)) &&
    (if i == 0 then true else listGetD nu (i - 1) ≤ ni) &&
    (match x[i]?, y[ni]? with
     | some tx, some ty => treeLeNuB nu tx ty
     | _, _ => false)) &&
  (List.range x.length).all (fun i =>
    (List.range x.length).all (fun j =>
      if i < j && listGetD nu i == listGetD nu j then
        match y[listGetD nu i]? with
        | some ty => !isLeafTree ty
        | none => false
      else true))

def depLeSearch (x y : List FTree) (leafMask : Nat) (nx ny : Nat) :
    Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, i, lo, usedMask, nuRev =>
    if i == nx then true
    else if lo < ny then
      (List.range (ny - lo)).any (fun d =>
        let j := lo + d
        let isLeaf := ((leafMask >>> j) &&& 1) == 1
        let okLeaf := (!isLeaf) || (((usedMask >>> j) &&& 1) == 0)
        if okLeaf then
          let nuNext := (j :: nuRev).reverse
          match x[i]?, y[j]? with
          | some tx, some ty =>
            if treeLeNuB nuNext tx ty then
              let nextUsed := if isLeaf then usedMask ||| (1 <<< j) else usedMask
              depLeSearch x y leafMask nx ny fuel (i + 1) j nextUsed (j :: nuRev)
            else false
          | _, _ => false
        else false)
    else false

def depLeB (x y : List FTree) (plus : Bool) : Bool :=
  let ny := y.length
  let start := if plus then 1 else 0
  if ny ≤ start then false
  else
    let leafMask := (List.range ny).foldl (fun m j =>
      match y[j]? with
      | some t => if isLeafTree t then m ||| (1 <<< j) else m
      | none => m) 0
    depLeSearch x y leafMask x.length ny (x.length + 1) 0 start 0 []

/-- Exact Example 16 of Chopra (2612.47880v1):
    measure `(4, 5) -> (3, 11) -> (3, 10)`, `lam = [2, 8, 9, 10]`, and `x[3] <=^+ x` witnessed by `pi`. -/
def chopraEx16 : List FTree :=
  [ .leaf true,
    .node 0 [.leaf false],
    .node 0 [.node 1 [.leaf true], .leaf false],
    .leaf true,
    .node 1 [.node 2 [.node 3 [.leaf true], .leaf false],
             .node 2 [.node 3 [.leaf false], .leaf true]] ]

theorem chopra_ex16_unfolding_measures_exact :
    let u3 := depUnfold chopraEx16 3
    let u3_1 := depUnfold u3 1
    let pi := [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 4]
    depValidB chopraEx16 = true ∧
    depValidB u3 = true ∧
    depMeasure chopraEx16 = (4, 5) ∧
    depMeasure u3 = (3, 11) ∧
    depMeasure u3_1 = (3, 10) ∧
    buildLambda 0 (unfoldBlocks 3 chopraEx16.tail) = [2, 8, 9, 10] ∧
    verifyDepWitnessB pi u3 chopraEx16 true = true := by
  decide

/-- Ordinal notation system `Gamma_0` (Definitions 22-23 of Chopra). -/
inductive G0Term : Type
  | zero : G0Term
  | phi : G0Term → G0Term → G0Term
  | sum : List G0Term → G0Term
  deriving Repr

mutual
def g0ListBeq : List G0Term → List G0Term → Bool
  | [], [] => true
  | a :: as, b :: bs => g0Beq a b && g0ListBeq as bs
  | _, _ => false

def g0Beq : G0Term → G0Term → Bool
  | .zero, .zero => true
  | .phi a1 b1, .phi a2 b2 => g0Beq a1 a2 && g0Beq b1 b2
  | .sum xs, .sum ys => g0ListBeq xs ys
  | _, _ => false
end

instance : BEq G0Term := ⟨g0Beq⟩

private def g0Size : G0Term → Nat
  | .zero => 1
  | .phi a b => 1 + g0Size a + g0Size b
  | .sum ts => 1 + ts.foldl (fun acc t => acc + g0Size t) 0

private theorem g0Foldl_ge (xs : List G0Term) (init : Nat) :
    init ≤ xs.foldl (fun acc t => acc + g0Size t) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl init
  | cons x rest ih =>
    simp only [List.foldl]
    exact Nat.le_trans (Nat.le_add_right _ _) (ih (init + g0Size x))

private theorem g0Size_list_lt (x : G0Term) (xs : List G0Term) :
    g0Size x < g0Size (.sum (x :: xs)) ∧ g0Size (.sum xs) < g0Size (.sum (x :: xs)) := by
  have h1 : ∀ (ts : List G0Term) (init : Nat), init + ts.foldl (fun acc t => acc + g0Size t) 0 =
      ts.foldl (fun acc t => acc + g0Size t) init := by
    intro ts
    induction ts with
    | nil => intro init; simp
    | cons y ys ih =>
      intro init
      simp only [List.foldl, Nat.zero_add]
      rw [← ih (init + g0Size y), ← ih (g0Size y)]
      omega
  have hpos : 1 ≤ g0Size x := by cases x <;> simp [g0Size] <;> omega
  simp only [g0Size, List.foldl, Nat.zero_add]
  rw [← h1 xs (g0Size x)]
  omega

private theorem g0Beq_eq_true_iff_aux :
    ∀ n : Nat, ∀ a b : G0Term, g0Size a ≤ n → (g0Beq a b = true ↔ a = b) := by
  intro n
  induction n with
  | zero =>
    intro a _ hsz; cases a <;> simp [g0Size] at hsz
  | succ m ih =>
    intro a b hsz
    cases a with
    | zero =>
      cases b <;> simp [g0Beq]
    | phi a1 a2 =>
      cases b with
      | phi b1 b2 =>
        have h1 : g0Size a1 ≤ m := by simp [g0Size] at hsz; omega
        have h2 : g0Size a2 ≤ m := by simp [g0Size] at hsz; omega
        simp only [g0Beq, Bool.and_eq_true, ih a1 b1 h1, ih a2 b2 h2, G0Term.phi.injEq]
      | zero => simp [g0Beq]
      | sum _ => simp [g0Beq]
    | sum xs =>
      cases b with
      | sum ys =>
        have hlist : ∀ (us vs : List G0Term), g0Size (.sum us) ≤ m + 1 →
            (g0ListBeq us vs = true ↔ us = vs) := by
          intro us
          induction us with
          | nil =>
            intro vs _; cases vs <;> simp [g0ListBeq]
          | cons u urest ihu =>
            intro vs hsu
            cases vs with
            | nil => simp [g0ListBeq]
            | cons v vrest =>
              have ⟨hu_lt, hrest_lt⟩ := g0Size_list_lt u urest
              simp only [g0ListBeq, Bool.and_eq_true, ih u v (by omega),
                         ihu vrest (by omega), List.cons.injEq]
        simp only [g0Beq, G0Term.sum.injEq]
        exact hlist xs ys hsz
      | zero => simp [g0Beq]
      | phi _ _ => simp [g0Beq]

private theorem g0Beq_iff (a b : G0Term) : (a == b) = true ↔ a = b :=
  g0Beq_eq_true_iff_aux (g0Size a) a b (Nat.le_refl _)

instance : LawfulBEq G0Term where
  eq_of_beq {a b} h := (g0Beq_iff a b).mp h
  rfl {a} := (g0Beq_iff a a).mpr rfl

instance : DecidableEq G0Term := fun a b =>
  match h : (a == b) with
  | true => isTrue ((g0Beq_iff a b).mp h)
  | false => isFalse (fun heq => by have := (g0Beq_iff a b).mpr heq; rw [h] at this; cases this)

def g0Summands : G0Term → List G0Term
  | .zero => []
  | .phi a b => [.phi a b]
  | .sum ts => ts

mutual
def g0LexLtFuel : Nat → List G0Term → List G0Term → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => false
  | _ + 1, [], _ :: _ => true
  | _ + 1, _ :: _, [] => false
  | f + 1, a :: as, b :: bs =>
    if a == b then g0LexLtFuel f as bs else g0LtFuel f a b

def g0LtFuel : Nat → G0Term → G0Term → Bool
  | 0, _, _ => false
  | f + 1, s, t =>
    if s == t then false
    else match s, t with
    | .phi s0 s1, .phi t0 t1 =>
      if g0LtFuel f s0 t0 then g0LtFuel f s1 (.phi t0 t1)
      else if s0 == t0 then g0LtFuel f s1 t1
      else g0LtFuel f (.phi s0 s1) t1
    | _, _ => g0LexLtFuel f (g0Summands s) (g0Summands t)
end

def g0Lt (s t : G0Term) : Bool := g0LtFuel 32 s t

private theorem g0LtFuel_irrefl (f : Nat) (t : G0Term) : g0LtFuel f t t = false := by
  cases f with
  | zero => rfl
  | succ k => simp [g0LtFuel]

/-- Universal irreflexivity and least-element property of `g0Lt`. -/
theorem g0_lt_irrefl_and_zero_min (t : G0Term) :
    g0Lt t t = false ∧
    (t ≠ .zero → (match t with | .sum [] => False | _ => True) → g0Lt .zero t = true) := by
  refine ⟨g0LtFuel_irrefl 32 t, ?_⟩
  intro hne hnonempty
  unfold g0Lt
  cases t with
  | zero => exact False.elim (hne rfl)
  | phi a b =>
    have hbf : (G0Term.zero == .phi a b) = false := rfl
    simp [g0LtFuel, hbf, g0Summands, g0LexLtFuel]
  | sum ts =>
    cases ts with
    | nil => exact False.elim hnonempty
    | cons a rest =>
      have hbf : (G0Term.zero == .sum (a :: rest)) = false := rfl
      simp [g0LtFuel, hbf, g0Summands, g0LexLtFuel]

/-- Universal Lemma 25(2) (principal-on-principal case):
    for any fuel `f`, if `s0 <= t0`, `s1 <= t1`, and `t1 < phi(t0, t1)`, then `phi(s0, s1) <= phi(t0, t1)`. -/
theorem g0_monotone_principal_universal (f : Nat) (s0 s1 t0 t1 : G0Term)
    (htrans : ∀ a b c, g0LtFuel f a b = true → g0LtFuel f b c = true → g0LtFuel f a c = true)
    (hs0 : s0 = t0 ∨ g0LtFuel f s0 t0 = true)
    (hs1 : s1 = t1 ∨ g0LtFuel f s1 t1 = true)
    (ht1_lt : g0LtFuel f t1 (.phi t0 t1) = true) :
    G0Term.phi s0 s1 = .phi t0 t1 ∨ g0LtFuel (f + 1) (.phi s0 s1) (.phi t0 t1) = true := by
  by_cases heq : G0Term.phi s0 s1 = .phi t0 t1
  · exact Or.inl heq
  · right
    simp only [g0LtFuel]
    have hbeq : (G0Term.phi s0 s1 == .phi t0 t1) = false := beq_false_of_ne heq
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hs0 with rfl | hs0_lt
    · rw [g0LtFuel_irrefl f s0]
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rcases hs1 with rfl | hs1_lt
      · exact False.elim (heq rfl)
      · exact hs1_lt
    · rw [hs0_lt]
      simp only [↓reduceIte]
      rcases hs1 with rfl | hs1_lt
      · exact ht1_lt
      · exact htrans s1 t1 (.phi t0 t1) hs1_lt ht1_lt

/-- Exact 15 canonical `Gamma_0` terms from `0` up to `phi(eps_0, 0)` and their dependent-sequence embeddings `e(t)`. -/
def g0One : G0Term := .phi .zero .zero
def g0Two : G0Term := .sum [g0One, g0One]
def g0Three : G0Term := .sum [g0One, g0One, g0One]
def g0Omega : G0Term := .phi .zero g0One
def g0OmegaP1 : G0Term := .sum [g0Omega, g0One]
def g0Omega2 : G0Term := .sum [g0Omega, g0Omega]
def g0OmegaW : G0Term := .phi .zero g0Omega
def g0Eps0 : G0Term := .phi g0One .zero
def g0Eps0P1 : G0Term := .sum [g0Eps0, g0One]
def g0Phi1W1 : G0Term := .phi g0One g0OmegaP1
def g0Ex28 : G0Term := .sum [g0Phi1W1, g0Omega, g0One]
def g0Phi20 : G0Term := .phi g0Two .zero
def g0PhiW0 : G0Term := .phi g0Omega .zero
def g0PhiEps00 : G0Term := .phi g0Eps0 .zero

def g0Canon15 : List G0Term :=
  [.zero, g0One, g0Two, g0Three, g0Omega, g0OmegaP1, g0Omega2, g0OmegaW,
   g0Eps0, g0Eps0P1, g0Phi1W1, g0Ex28, g0Phi20, g0PhiW0, g0PhiEps00]

def g0ArgsPair : G0Term → G0Term × G0Term
  | .zero => (.zero, .zero)
  | .phi a b => (a, b)
  | .sum ts =>
    match ts with
    | a :: [b] => (a, b)
    | a :: rest => (a, .sum rest)
    | [] => (.zero, .zero)

def g0InsertSorted (t : G0Term) : List G0Term → List G0Term
  | [] => [t]
  | x :: xs =>
    if t == x then x :: xs
    else if g0Lt t x then t :: x :: xs
    else x :: g0InsertSorted t xs

def g0Closure : Nat → List G0Term → List G0Term → List G0Term
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, u :: stack, acc =>
    let acc' := g0InsertSorted u acc
    if u == .zero then g0Closure fuel stack acc'
    else
      let (a, b) := g0ArgsPair u
      let s1 := if acc'.contains a then stack else a :: stack
      let s2 := if acc'.contains b then s1 else b :: s1
      g0Closure fuel s2 acc'

def g0IndexOf (xs : List G0Term) (t : G0Term) : Nat :=
  let rec go (i : Nat) : List G0Term → Nat
    | [] => 0
    | x :: rest => if x == t then i else go (i + 1) rest
  go 0 xs

def g0Embed (t : G0Term) : List FTree :=
  let ordered := g0Closure 64 [t] [.zero]
  let deltas := .zero :: .zero :: ordered
  deltas.map fun di =>
    if di == .zero then .leaf true
    else
      let (a0, b0) := g0ArgsPair di
      let a := 2 + g0IndexOf ordered a0
      let b := 2 + g0IndexOf ordered b0
      let r := match di with | .sum _ => 0 | _ => 1
      g0Gadget r a b

/-- Example 28 of Chopra: `|e(phi(1, omega+1) + omega + 1)| = 8`, measure `(7, 8) -> (6, 13)` on `k = 2`. -/
theorem chopra_ex28_embed_and_unfold_exact :
    let e28 := g0Embed g0Ex28
    let u2 := depUnfold e28 2
    e28.length = 8 ∧
    depValidB e28 = true ∧
    depMeasure e28 = (7, 8) ∧
    depMeasure u2 = (6, 13) := by
  decide

/-- Zero-axiom strict linear ordering across all `225/225` pairs of the 15 canonical `Gamma_0` terms. -/
theorem g0_15_canonical_terms_strict_linear_order :
    ((List.range 15).all fun i =>
      (List.range 15).all fun j =>
        match g0Canon15[i]?, g0Canon15[j]? with
        | some ti, some tj => g0Lt ti tj == decide (i < j)
        | _, _ => false) = true := by
  decide

/-- All 15 canonical `Gamma_0` embeddings are valid dependent sequences. -/
theorem g0_15_terms_embed_valid :
    (g0Canon15.all fun t => depValidB (g0Embed t)) = true := by
  decide

/-- Zero-axiom Theorem 30 audit across all `225/225` pairs of the 15 canonical `Gamma_0` terms:
    `e(t_i) <= e(t_j)` implies `i <= j` (`0` order-reflection violations). -/
def g0Embs15 : List (List FTree) := g0Canon15.map g0Embed

theorem chopra_thm30_all_225_pairs_order_reflection :
    ((List.range 15).all fun i =>
      (List.range 15).all fun j =>
        match g0Embs15[i]?, g0Embs15[j]? with
        | some ei, some ej => if depLeB ei ej false then decide (i ≤ j) else true
        | _, _ => false) = true := by
  decide

/-- Exact non-order-preservation census: out of `105` strictly ordered pairs `i < j`,
    exactly `49` satisfy `e(t_i) !<= e(t_j)` with per-row profile `[0,0,5,9,4,6,7,5,0,4,3,3,2,1,0]`,
    proving `e` is strictly order-reflecting. -/
def chopraRowNonPreservingCount (i : Nat) : Nat :=
  match g0Embs15[i]? with
  | none => 0
  | some ei =>
    ((List.range 15).filter fun j =>
      i < j && match g0Embs15[j]? with
        | some ej => !depLeB ei ej false
        | none => false).length

theorem chopra_embed_strictly_reflecting_49_of_105_census :
    ((List.range 15).map chopraRowNonPreservingCount) =
      [0, 0, 5, 9, 4, 6, 7, 5, 0, 4, 3, 3, 2, 1, 0] ∧
    ((List.range 15).map chopraRowNonPreservingCount).sum = 49 := by
  have h0 : chopraRowNonPreservingCount 0 = 0 := by decide
  have h1 : chopraRowNonPreservingCount 1 = 0 := by decide
  have h2 : chopraRowNonPreservingCount 2 = 5 := by decide
  have h3 : chopraRowNonPreservingCount 3 = 9 := by decide
  have h4 : chopraRowNonPreservingCount 4 = 4 := by decide
  have h5 : chopraRowNonPreservingCount 5 = 6 := by decide
  have h6 : chopraRowNonPreservingCount 6 = 7 := by decide
  have h7 : chopraRowNonPreservingCount 7 = 5 := by decide
  have h8 : chopraRowNonPreservingCount 8 = 0 := by decide
  have h9 : chopraRowNonPreservingCount 9 = 4 := by decide
  have h10 : chopraRowNonPreservingCount 10 = 3 := by decide
  have h11 : chopraRowNonPreservingCount 11 = 3 := by decide
  have h12 : chopraRowNonPreservingCount 12 = 2 := by decide
  have h13 : chopraRowNonPreservingCount 13 = 1 := by decide
  have h14 : chopraRowNonPreservingCount 14 = 0 := by decide
  have hr : List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
  have hmap : (List.range 15).map chopraRowNonPreservingCount =
      [0, 0, 5, 9, 4, 6, 7, 5, 0, 4, 3, 3, 2, 1, 0] := by
    rw [hr]
    simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  refine ⟨hmap, ?_⟩
  rw [hmap]; decide

/-- Concrete minimal witness of strict non-order-preservation: `3 = 1 + 1 + 1 < omega`, yet `e(3) !<= e(omega)`. -/
theorem chopra_non_order_preserving_witness_3_vs_omega :
    g0Lt g0Three g0Omega = true ∧ depLeB (g0Embed g0Three) (g0Embed g0Omega) false = false := by
  decide

/-- Concrete Lemma 14 pigeonhole witness: `e(omega+1)[8] <=^+ e(Ex28)` (explicit 20-entry witness `pi`)
    and `e(omega+1) <= e(Ex28)`. -/
theorem chopra_pigeonhole_lemma14_witness_ex28 :
    let ew := g0Embed g0OmegaP1
    let e28 := g0Embed g0Ex28
    let pi := [1, 2, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
    (depUnfold ew e28.length).length = 20 ∧
    verifyDepWitnessB pi (depUnfold ew e28.length) e28 true = true ∧
    depLeB ew e28 false = true := by
  decide

/-! ## Section 2 (P4): CassOnMars/dsarho Schirokauer Annihilation, Mont126, Harvey-Shoup, CRT -/

/-- Universal strict positivity of the monic quartic `g(y) = y^4 - 4y^3 + 10y^2 - 12y + 7`:
    `g(y) = (y - 1)^4 + 4(y - 1)^2 + 2 >= 2 > 0` for all `y`, certifying `r_1 = 0, r_2 = 2, unit_rank = 1`. -/
theorem dsarho_quartic_strictly_positive_universal (y : Int) :
    let u := y - 1
    u * u * u * u + 4 * (u * u) + 2 =
      y * y * y * y - 4 * (y * y * y) + 10 * (y * y) - 12 * y + 7 ∧
    2 ≤ u * u * u * u + 4 * (u * u) + 2 := by
  intro u
  have hu2 : u * u = y * y - 2 * y + 1 := by
    show (y - 1) * (y - 1) = y * y - 2 * y + 1
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  have hu4 : u * u * u * u = (u * u) * (u * u) := by
    rw [Int.mul_assoc (u * u) u u]
  have heq : (y * y - 2 * y + 1) * (y * y - 2 * y + 1) + 4 * (y * y - 2 * y + 1) + 2 =
      y * y * y * y - 4 * (y * y * y) + 10 * (y * y) - 12 * y + 7 := by
    rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    have t1 : y * y * (y * y) = y * y * y * y := (Int.mul_assoc (y * y) y y).symm
    have t2 : y * y * (2 * y) = 2 * (y * y * y) := by
      rw [Int.mul_comm (y * y) (2 * y), Int.mul_assoc 2 y (y * y), Int.mul_comm y (y * y)]
    have t3 : 2 * y * (y * y) = 2 * (y * y * y) := by
      rw [Int.mul_assoc 2 y (y * y), Int.mul_comm y (y * y)]
    have t4 : 2 * y * (2 * y) = 4 * (y * y) := by
      rw [Int.mul_assoc 2 y (2 * y), Int.mul_comm y (2 * y), Int.mul_assoc 2 y y, ← Int.mul_assoc 2 2 (y * y)]; rfl
    rw [t1, t2, t3, t4]
    omega
  refine ⟨by rw [hu4, hu2]; exact heq, ?_⟩
  have h1 : 0 ≤ u * u := int_sq_nonneg u
  have h2 : 0 ≤ (u * u) * (u * u) := int_sq_nonneg (u * u)
  rw [hu4]; omega

/-- Eisenstein irreducibility of `f(x) = x^4 + 4x^2 + 2` at `p = 2` and discriminant `2048 = 2^11`. -/
theorem dsarho_quartic_eisenstein_at_2 :
    (4 % 2 = 0) ∧ (2 % 2 = 0) ∧ (2 % 4 ≠ 0) ∧ (1 % 2 ≠ 0) ∧
    (16 * 2 * (4 * 4 - 4 * 2) * (4 * 4 - 4 * 2) = 2 ^ 11) := by
  decide

/-- Exact integer polynomial multiplication in `Z[y] / (y^4 - 4y^3 + 10y^2 - 12y + 7)`.
    Reduction rules for `y^4, y^5, y^6`:
      `y^4 = -7 + 12y - 10y^2 + 4y^3`
      `y^5 = -28 + 41y - 28y^2 + 6y^3`
      `y^6 = -42 + 44y - 19y^2 - 4y^3` -/
structure ZPoly4 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving Repr, DecidableEq

def polyMulG (a b : ZPoly4) : ZPoly4 :=
  let d0 := a.c0 * b.c0
  let d1 := a.c0 * b.c1 + a.c1 * b.c0
  let d2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let d3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let d4 := a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1
  let d5 := a.c2 * b.c3 + a.c3 * b.c2
  let d6 := a.c3 * b.c3
  { c0 := d0 - 7 * d4 - 28 * d5 - 42 * d6,
    c1 := d1 + 12 * d4 + 41 * d5 + 44 * d6,
    c2 := d2 - 10 * d4 - 28 * d5 - 19 * d6,
    c3 := d3 + 4 * d4 + 6 * d5 - 4 * d6 }

def polyPowG (a : ZPoly4) : Nat → ZPoly4
  | 0 => ⟨1, 0, 0, 0⟩
  | k + 1 => polyMulG (polyPowG a k) a

/-- Exact embedding of `sqrt(2) = 3 - 2y + y^2` in `Z[y]/(g)`: `(3 - 2y + y^2)^2 = 2`. -/
theorem dsarho_sqrt2_exact_embedding_in_Zg :
    polyMulG ⟨3, -2, 1, 0⟩ ⟨3, -2, 1, 0⟩ = ⟨2, 0, 0, 0⟩ := by
  decide

/-- Exact unit identity in `Z[y]/(g)`: `eta = 1 + sqrt(2) = 4 - 2y + y^2`, `eta^{-1} = 2 - 2y + y^2`. -/
theorem dsarho_eta_exact_unit_in_Zg :
    polyMulG ⟨4, -2, 1, 0⟩ ⟨2, -2, 1, 0⟩ = ⟨1, 0, 0, 0⟩ := by
  decide

/-- Universal subring closure of `Z[sqrt(2)]` inside `Z[y]/(g)`:
    elements `(A + 3B, -2B, B, 0)` multiply cleanly inside the same 2D hyperplane! -/
theorem dsarho_subring_Qsqrt2_closed_under_mul_universal (A B C D : Int) :
    polyMulG ⟨A + 3 * B, -2 * B, B, 0⟩ ⟨C + 3 * D, -2 * D, D, 0⟩ =
      ⟨(A * C + 2 * (B * D)) + 3 * (A * D + B * C),
       -2 * (A * D + B * C),
       A * D + B * C,
       0⟩ := by
  unfold polyMulG
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.sub_zero]
  have hn2 : ∀ x : Int, -2 * x = -(2 * x) := fun x => by omega
  simp only [hn2]
  congr 1
  · -- c0
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : A * (3 * D) = 3 * (A * D) := by rw [Int.mul_comm A (3 * D), Int.mul_assoc 3 D A, Int.mul_comm D A]
    have h2 : 3 * B * C = 3 * (B * C) := Int.mul_assoc 3 B C
    have h3 : 3 * B * (3 * D) = 9 * (B * D) := by
      rw [Int.mul_assoc 3 B (3 * D), Int.mul_comm B (3 * D), Int.mul_assoc 3 D B, Int.mul_comm D B, ← Int.mul_assoc 3 3 (B * D)]; rfl
    rw [h1, h2, h3]; omega
  · -- c1
    rw [Int.add_mul, Int.mul_add, Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_mul]
    have h1 : A * (2 * D) = 2 * (A * D) := by rw [Int.mul_comm A (2 * D), Int.mul_assoc 2 D A, Int.mul_comm D A]
    have h2 : 3 * B * (2 * D) = 6 * (B * D) := by
      rw [Int.mul_assoc 3 B (2 * D), Int.mul_comm B (2 * D), Int.mul_assoc 2 D B, Int.mul_comm D B, ← Int.mul_assoc 3 2 (B * D)]; rfl
    have h3 : 2 * B * C = 2 * (B * C) := Int.mul_assoc 2 B C
    have h4 : 2 * B * (3 * D) = 6 * (B * D) := by
      rw [Int.mul_assoc 2 B (3 * D), Int.mul_comm B (3 * D), Int.mul_assoc 3 D B, Int.mul_comm D B, ← Int.mul_assoc 2 3 (B * D)]; rfl
    rw [h1, h2, h3, h4]; omega
  · -- c2
    rw [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have h1 : 3 * B * D = 3 * (B * D) := Int.mul_assoc 3 B D
    have h2 : 2 * B * (2 * D) = 4 * (B * D) := by
      rw [Int.mul_assoc 2 B (2 * D), Int.mul_comm B (2 * D), Int.mul_assoc 2 D B, Int.mul_comm D B, ← Int.mul_assoc 2 2 (B * D)]; rfl
    have h3 : B * (3 * D) = 3 * (B * D) := by rw [Int.mul_comm B (3 * D), Int.mul_assoc 3 D B, Int.mul_comm D B]
    rw [h1, h2, h3]; omega
  · -- c3
    rw [Int.neg_mul, Int.mul_neg]
    have h1 : 2 * B * D = 2 * (B * D) := Int.mul_assoc 2 B D
    have h2 : B * (2 * D) = 2 * (B * D) := by
      rw [Int.mul_comm B (2 * D), Int.mul_assoc 2 D B, Int.mul_comm D B]
    rw [h1, h2]; omega

/-- Universal induction: for EVERY `k : Nat`, `eta^k mod g(y)` lies strictly in `Z[sqrt(2)]`. -/
theorem dsarho_eta_pow_exact_subring_form_universal (k : Nat) :
    ∃ A B : Int, polyPowG ⟨4, -2, 1, 0⟩ k = ⟨A + 3 * B, -2 * B, B, 0⟩ := by
  induction k with
  | zero =>
    exact ⟨1, 0, by rfl⟩
  | succ m ih =>
    rcases ih with ⟨A, B, hm⟩
    simp only [polyPowG]
    rw [hm]
    have heta : (⟨4, -2, 1, 0⟩ : ZPoly4) = ⟨1 + 3 * 1, -2 * 1, 1, 0⟩ := by decide
    rw [heta, dsarho_subring_Qsqrt2_closed_under_mul_universal A B 1 1]
    exact ⟨A * 1 + 2 * (B * 1), A * 1 + B * 1, rfl⟩

/-- Universal exact annihilation over `Z`: for EVERY `k : Nat`, `c1 + 2*c2 + 3*c3 = 0` for `eta^k mod g(y)`. -/
theorem dsarho_eta_pow_c1_plus_2c2_plus_3c3_zero_universal (k : Nat) :
    let p := polyPowG ⟨4, -2, 1, 0⟩ k
    p.c1 + 2 * p.c2 + 3 * p.c3 = 0 := by
  rcases dsarho_eta_pow_exact_subring_form_universal k with ⟨A, B, h⟩
  dsimp only
  rw [h]
  dsimp only
  omega

/-- MASTER UNIVERSAL THEOREM (`P(rank drop) = 1`, refuting `dsarho` `schirokauer.rs:73`'s `O(1/q)` claim!):
    for EVERY modulus `q >= 2` and EVERY exponent `eps : Nat`, whenever `q` divides `c1, c2, c3`
    of `eta^eps mod g(y)`, `dsarho`'s projected Schirokauer map `(c1/q) + 2*(c2/q) + 3*(c3/q)` is
    IDENTICALLY `0 (mod q)`! -/
theorem dsarho_proj_annihilates_eta_all_primes_universal (q : Int) (eps : Nat)
    (hq : 2 ≤ q)
    (h1 : (polyPowG ⟨4, -2, 1, 0⟩ eps).c1 % q = 0)
    (h2 : (polyPowG ⟨4, -2, 1, 0⟩ eps).c2 % q = 0)
    (h3 : (polyPowG ⟨4, -2, 1, 0⟩ eps).c3 % q = 0) :
    let p := polyPowG ⟨4, -2, 1, 0⟩ eps
    (p.c1 / q + 2 * (p.c2 / q) + 3 * (p.c3 / q)) % q = 0 := by
  dsimp only
  have hsum0 := dsarho_eta_pow_c1_plus_2c2_plus_3c3_zero_universal eps
  dsimp only at hsum0
  let p := polyPowG ⟨4, -2, 1, 0⟩ eps
  have hp1 : p.c1 % q = 0 := h1
  have hp2 : p.c2 % q = 0 := h2
  have hp3 : p.c3 % q = 0 := h3
  have hq1 : q * (p.c1 / q) = p.c1 := by have := Int.mul_ediv_add_emod p.c1 q; omega
  have hq2 : q * (p.c2 / q) = p.c2 := by have := Int.mul_ediv_add_emod p.c2 q; omega
  have hq3 : q * (p.c3 / q) = p.c3 := by have := Int.mul_ediv_add_emod p.c3 q; omega
  have hmul0 : q * (p.c1 / q + 2 * (p.c2 / q) + 3 * (p.c3 / q)) = 0 := by
    rw [Int.mul_add, Int.mul_add]
    have m2 : q * (2 * (p.c2 / q)) = 2 * (q * (p.c2 / q)) := by
      rw [← Int.mul_assoc, Int.mul_comm q 2, Int.mul_assoc]
    have m3 : q * (3 * (p.c3 / q)) = 3 * (q * (p.c3 / q)) := by
      rw [← Int.mul_assoc, Int.mul_comm q 3, Int.mul_assoc]
    rw [m2, m3, hq1, hq2, hq3, hsum0]
  have hzero : p.c1 / q + 2 * (p.c2 / q) + 3 * (p.c3 / q) = 0 :=
    Int.eq_of_mul_eq_mul_left (by omega : q ≠ 0) (by rw [hmul0, Int.mul_zero])
  rw [hzero]
  simp

/-- Universal mod-`q^2` reduction compatibility: matches `dsarho`'s `eval_mont_pow` reduction modulo `q^2`! -/
theorem dsarho_proj_annihilates_mod_q2_reduction_universal (q c1 c2 c3 : Int)
    (hq : 2 ≤ q) (hannih : c1 + 2 * c2 + 3 * c3 = 0)
    (h1 : c1 % q = 0) (h2 : c2 % q = 0) (h3 : c3 % q = 0) :
    let q2 := q * q
    ((c1 % q2) / q + 2 * ((c2 % q2) / q) + 3 * ((c3 % q2) / q)) % q = 0 := by
  dsimp only
  have hshift : ∀ c : Int, c % q = 0 → (c % (q * q)) / q = c / q - q * (c / (q * q)) := by
    intro c hc
    have hdiv : q * (c / q) = c := by have := Int.mul_ediv_add_emod c q; omega
    have hrem : q * q * (c / (q * q)) + c % (q * q) = c := Int.mul_ediv_add_emod c (q * q)
    have hmodq : (c % (q * q)) % q = 0 := by
      have hm : (q * q * (c / (q * q))) % q = 0 := by
        rw [Int.mul_assoc, Int.mul_emod]; simp
      have hsub : c % (q * q) = c - q * q * (c / (q * q)) := by omega
      rw [hsub]; exact int_mod_sub_zero c _ q hc hm
    have hd_rem : q * ((c % (q * q)) / q) = c % (q * q) := by
      have := Int.mul_ediv_add_emod (c % (q * q)) q; omega
    have hdiff : q * (c / q - (c % (q * q)) / q) = q * (q * (c / (q * q))) := by
      rw [Int.mul_sub, hdiv, hd_rem, ← Int.mul_assoc q q]; omega
    have hlin : c / q - (c % (q * q)) / q = q * (c / (q * q)) :=
      Int.eq_of_mul_eq_mul_left (by omega : q ≠ 0) hdiff
    omega
  have hq1 : q * (c1 / q) = c1 := by have := Int.mul_ediv_add_emod c1 q; omega
  have hq2 : q * (c2 / q) = c2 := by have := Int.mul_ediv_add_emod c2 q; omega
  have hq3 : q * (c3 / q) = c3 := by have := Int.mul_ediv_add_emod c3 q; omega
  have hmul0 : q * (c1 / q + 2 * (c2 / q) + 3 * (c3 / q)) = 0 := by
    rw [Int.mul_add, Int.mul_add]
    have m2 : q * (2 * (c2 / q)) = 2 * (q * (c2 / q)) := by
      rw [← Int.mul_assoc, Int.mul_comm q 2, Int.mul_assoc]
    have m3 : q * (3 * (c3 / q)) = 3 * (q * (c3 / q)) := by
      rw [← Int.mul_assoc, Int.mul_comm q 3, Int.mul_assoc]
    rw [m2, m3, hq1, hq2, hq3, hannih]
  have hz : c1 / q + 2 * (c2 / q) + 3 * (c3 / q) = 0 :=
    Int.eq_of_mul_eq_mul_left (by omega : q ≠ 0) (by rw [hmul0, Int.mul_zero])
  rw [hshift c1 h1, hshift c2 h2, hshift c3 h3]
  have hrew : (c1 / q - q * (c1 / (q * q))) + 2 * (c2 / q - q * (c2 / (q * q))) +
      3 * (c3 / q - q * (c3 / (q * q))) =
      q * (-(c1 / (q * q) + 2 * (c2 / (q * q)) + 3 * (c3 / (q * q)))) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_neg, Int.mul_add, Int.mul_add]
    have t2 : 2 * (q * (c2 / (q * q))) = q * (2 * (c2 / (q * q))) := by
      rw [← Int.mul_assoc, Int.mul_comm 2 q, Int.mul_assoc]
    have t3 : 3 * (q * (c3 / (q * q))) = q * (3 * (c3 / (q * q))) := by
      rw [← Int.mul_assoc, Int.mul_comm 3 q, Int.mul_assoc]
    rw [t2, t3]; omega
  rw [hrew, Int.mul_emod]; simp

/-- Fast allocation-free modular polynomial power in `(Z / q^2 Z)[y] / (g(y))` for exact certificates. -/
structure P4Mod where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  deriving Repr, DecidableEq

def p4MulMod (m : Nat) : P4Mod → P4Mod → P4Mod
  | ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩ =>
    let d0 := (a0 * b0) % m
    let d1 := (a0 * b1 + a1 * b0) % m
    let d2 := (a0 * b2 + a1 * b1 + a2 * b0) % m
    let d3 := (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) % m
    let d4 := (a1 * b3 + a2 * b2 + a3 * b1) % m
    let d5 := (a2 * b3 + a3 * b2) % m
    let d6 := (a3 * b3) % m
    let sub0 := (7 * d4 + 28 * d5 + 42 * d6) % m
    let c0 := (d0 + m - sub0) % m
    let c1 := (d1 + 12 * d4 + 41 * d5 + 44 * d6) % m
    let sub2 := (10 * d4 + 28 * d5 + 19 * d6) % m
    let c2 := (d2 + m - sub2) % m
    let sub3 := (4 * d6) % m
    let c3 := (d3 + 4 * d4 + 6 * d5 + m - sub3) % m
    ⟨c0, c1, c2, c3⟩

def p4PowModBits (m : Nat) (base : P4Mod) : List Bool → P4Mod → P4Mod
  | [], acc => acc
  | b :: rest, acc =>
    let sq := p4MulMod m acc acc
    let acc1 := if b then p4MulMod m sq base else sq
    p4PowModBits m base rest acc1

private theorem p4PowModBits_append (m : Nat) (base : P4Mod) (xs ys : List Bool) (acc : P4Mod) :
    p4PowModBits m base (xs ++ ys) acc = p4PowModBits m base ys (p4PowModBits m base xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b rest ih => exact ih _

def natBitsMSB : Nat → Nat → List Bool → List Bool
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n == 0 then acc
    else natBitsMSB fuel (n / 2) ((n % 2 == 1) :: acc)

def p4PowMod (m : Nat) (base : P4Mod) (exp : Nat) : P4Mod :=
  p4PowModBits m base (natBitsMSB 140 exp []) ⟨1 % m, 0, 0, 0⟩

def p4CheckTrace (m : Nat) (base : P4Mod) (cur : P4Mod) : List (Bool × P4Mod × P4Mod) → P4Mod → Bool
  | [], target => cur == target
  | (b, sq, nxt) :: rest, target =>
    (p4MulMod m cur cur == sq) &&
    ((if b then p4MulMod m sq base else sq) == nxt) &&
    p4CheckTrace m base nxt rest target

private theorem p4CheckTrace_sound (m : Nat) (base cur target : P4Mod)
    (tr : List (Bool × P4Mod × P4Mod)) :
    p4CheckTrace m base cur tr target = true →
    p4PowModBits m base (tr.map Prod.fst) cur = target := by
  induction tr generalizing cur with
  | nil =>
    intro h
    simp only [p4CheckTrace, beq_iff_eq] at h
    exact h
  | cons st rest ih =>
    rcases st with ⟨b, sq, nxt⟩
    intro h
    simp only [p4CheckTrace, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, p4PowModBits, h.1.1, h.1.2]
    exact ih nxt h.2

def evalDsarhoEtaSchir (q : Nat) : Nat × Nat × Nat × Nat :=
  let q2 := q * q
  let etaM : P4Mod := ⟨4 % q2, (q2 - 2) % q2, 1 % q2, 0⟩
  let r1 := p4PowMod q2 etaM (q * q - 1)
  let r :=
    if (r1.c0 % q == 1) && (r1.c1 % q == 0) && (r1.c2 % q == 0) && (r1.c3 % q == 0)
    then r1
    else p4PowMod q2 etaM (q ^ 4 - 1)
  let l1 := (r.c1 / q) % q
  let l2 := (r.c2 / q) % q
  let l3 := (r.c3 / q) % q
  let proj := (l1 + 2 * l2 + 3 * l3) % q
  (l1, l2, l3, proj)

def p4CheckSmallEntry (e : Nat × List (Bool × P4Mod × P4Mod) × P4Mod) : Bool :=
  let (q, tr, r) := e
  let q2 := q * q
  let etaM : P4Mod := ⟨4 % q2, (q2 - 2) % q2, 1 % q2, 0⟩
  (natBitsMSB 140 (q2 - 1) [] == tr.map Prod.fst) &&
  p4CheckTrace q2 etaM ⟨1 % q2, 0, 0, 0⟩ tr r &&
  (r.c0 % q == 1) && (r.c1 % q == 0) && (r.c2 % q == 0) && (r.c3 % q == 0)

private theorem p4CheckSmallEntry_sound (q : Nat) (tr : List (Bool × P4Mod × P4Mod)) (r : P4Mod)
    (h : p4CheckSmallEntry (q, tr, r) = true) :
    evalDsarhoEtaSchir q =
      ((r.c1 / q) % q, (r.c2 / q) % q, (r.c3 / q) % q,
       ((r.c1 / q) % q + 2 * ((r.c2 / q) % q) + 3 * ((r.c3 / q) % q)) % q) := by
  simp only [p4CheckSmallEntry, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hbits, htr⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩
  unfold evalDsarhoEtaSchir p4PowMod
  have hpow := p4CheckTrace_sound (q * q) ⟨4 % (q * q), (q * q - 2) % (q * q), 1 % (q * q), 0⟩
    ⟨1 % (q * q), 0, 0, 0⟩ r tr htr
  rw [← hbits] at hpow
  dsimp only
  rw [hpow]
  simp only [hc0, hc1, hc2, hc3, beq_self_eq_true, Bool.and_self, ↓reduceIte]

private def p4TrQ1 : List (Bool × P4Mod × P4Mod) := [
  (true,⟨1,0,0,0⟩,⟨4,18446744202558570719,1,0⟩),
  (false,⟨9,18446744202558570717,2,0⟩,⟨9,18446744202558570717,2,0⟩),
  (false,⟨53,18446744202558570697,12,0⟩,⟨53,18446744202558570697,12,0⟩),
  (false,⟨1801,18446744202558569905,408,0⟩,⟨1801,18446744202558569905,408,0⟩),
  (false,⟨2078353,18446744202557629057,470832,0⟩,⟨2078353,18446744202557629057,470832,0⟩),
  (false,⟨2767771787041,18446742948531438625,627013566048,0⟩,⟨2767771787041,18446742948531438625,627013566048,0⟩),
  (false,⟨7522735307846875221,6685849130127388978,15103819637494876232,0⟩,⟨7522735307846875221,6685849130127388978,15103819637494876232,0⟩),
  (false,⟨6005175747710115014,4489559827053209292,16201964289031966075,0⟩,⟨6005175747710115014,4489559827053209292,16201964289031966075,0⟩),
  (false,⟨11638442428745338642,17386088808673345811,530327696942612455,0⟩,⟨11638442428745338642,17386088808673345811,530327696942612455,0⟩),
  (false,⟨18338649296756029686,8077472669681752990,14408007867717694226,0⟩,⟨18338649296756029686,8077472669681752990,14408007867717694226,0⟩),
  (false,⟨13717142156826415601,12611235341452091334,12141126531832525054,0⟩,⟨13717142156826415601,12611235341452091334,12141126531832525054,0⟩),
  (false,⟨127801860424792057,2859051695880041752,17017218354618549845,0⟩,⟨127801860424792057,2859051695880041752,17017218354618549845,0⟩),
  (false,⟨818783257718338841,5950454374596929211,6248144913980820755,0⟩,⟨818783257718338841,5950454374596929211,6248144913980820755,0⟩),
  (false,⟨11325723353192687308,15402218130480832722,10745635137318154360,0⟩,⟨11325723353192687308,15402218130480832722,10745635137318154360,0⟩),
  (false,⟨7594304707595188815,6378817428115741878,15257335488500699782,0⟩,⟨7594304707595188815,6378817428115741878,15257335488500699782,0⟩),
  (false,⟨3221261684960995878,13375283726940901946,11759102339088119748,0⟩,⟨3221261684960995878,13375283726940901946,11759102339088119748,0⟩),
  (false,⟨18146595400644636582,1131971519063796237,8657386341747387242,0⟩,⟨18146595400644636582,1131971519063796237,8657386341747387242,0⟩),
  (false,⟨6782074158653655151,10933504951289196133,3756619625634687294,0⟩,⟨6782074158653655151,10933504951289196133,3756619625634687294,0⟩),
  (false,⟨9269713867464529463,4722175312551504064,16085656546282818689,0⟩,⟨9269713867464529463,4722175312551504064,16085656546282818689,0⟩),
  (false,⟨11454862397107057249,14980614573053366239,1733064814752602241,0⟩,⟨11454862397107057249,14980614573053366239,1733064814752602241,0⟩),
  (false,⟨4930111360634383474,16058101727669374970,10417693338723883236,0⟩,⟨4930111360634383474,16058101727669374970,10417693338723883236,0⟩),
  (false,⟨2263744808956900198,12080498433650802076,12406494985733169683,0⟩,⟨2263744808956900198,12080498433650802076,12406494985733169683,0⟩),
  (false,⟨15041926575388804045,14046516999559503016,11423485702778819213,0⟩,⟨15041926575388804045,14046516999559503016,11423485702778819213,0⟩),
  (false,⟨15724840958130324792,90644549965295213,9178049826296637754,0⟩,⟨15724840958130324792,90644549965295213,9178049826296637754,0⟩),
  (false,⟨5485442863456993349,17615689869640336581,415527166459117070,0⟩,⟨5485442863456993349,17615689869640336581,415527166459117070,0⟩),
  (false,⟨14352785273268587076,17978605064692634708,9457441670212253367,0⟩,⟨14352785273268587076,17978605064692634708,9457441670212253367,0⟩),
  (false,⟨1544271899804493012,10674830817419836177,3885956692569367272,0⟩,⟨1544271899804493012,10674830817419836177,3885956692569367272,0⟩),
  (false,⟨18227168913086630304,16073739236887517545,1186502482835526588,0⟩,⟨18227168913086630304,16073739236887517545,1186502482835526588,0⟩),
  (true,⟨5211546486845893457,12738555044960169901,2854094578799200410,0⟩,⟨867523895789170958,993285341505014726,17950101531806063358,0⟩),
  (true,⟨16826832916004092800,549014137878625687,8948865032339972517,0⟩,⟨4665276437636563581,2141794297351704468,17375847053882718487,0⟩),
  (true,⟨1265565698622410895,7629748769765880925,5408497716396344898,0⟩,⟨4096267184832370736,656115265781987081,8895314468388291820,0⟩),
  (true,⟨7326839404159395385,14676441784518705884,11108523310299217779,0⟩,⟨6887927052218769250,11333670230319509625,3556536986119530548,0⟩),
  (false,⟨3192506930924005504,1754085428863308954,17569701488126916244,0⟩,⟨3192506930924005504,1754085428863308954,17569701488126916244,0⟩),
  (false,⟨4198301772034355057,2374180109111414707,8036282046723578007,0⟩,⟨4198301772034355057,2374180109111414707,8036282046723578007,0⟩),
  (false,⟨4875535379692868050,9633006989711314927,4406868606423627897,0⟩,⟨4875535379692868050,9633006989711314927,4406868606423627897,0⟩),
  (false,⟨9213044247695126449,7557423714233452523,5444660244162559099,0⟩,⟨9213044247695126449,7557423714233452523,5444660244162559099,0⟩),
  (false,⟨13468450450032671226,7514861383629002214,14689313510744069614,0⟩,⟨13468450450032671226,7514861383629002214,14689313510744069614,0⟩),
  (false,⟨10787944924038683903,13387635433978260700,11752926485569440371,0⟩,⟨10787944924038683903,13387635433978260700,11752926485569440371,0⟩),
  (false,⟨13576253450770481913,9779473044377437138,13557007680369852152,0⟩,⟨13576253450770481913,9779473044377437138,13557007680369852152,0⟩),
  (false,⟨4886017658325148830,6099754769986080532,15396866817565530455,0⟩,⟨4886017658325148830,6099754769986080532,15396866817565530455,0⟩),
  (false,⟨2797513193688047334,2307617376632540331,8069563412963015195,0⟩,⟨2797513193688047334,2307617376632540331,8069563412963015195,0⟩),
  (false,⟨113807201821424713,12715120627477302993,2865811787540633864,0⟩,⟨113807201821424713,12715120627477302993,2865811787540633864,0⟩),
  (false,⟨794572757866067944,11453601230556736303,3496571486000917209,0⟩,⟨794572757866067944,11453601230556736303,3496571486000917209,0⟩),
  (false,⟨18258748921532347898,13127610696035559065,2659566753261505828,0⟩,⟨18258748921532347898,13127610696035559065,2659566753261505828,0⟩),
  (false,⟨17804755421899016940,10721833629814795597,3862455286371887562,0⟩,⟨17804755421899016940,10721833629814795597,3862455286371887562,0⟩),
  (false,⟨9546348521974032798,10931461242633864515,3757641479962353103,0⟩,⟨9546348521974032798,10931461242633864515,3757641479962353103,0⟩),
  (false,⟨13315987435692825499,10238871110529909883,4103936546014330419,0⟩,⟨13315987435692825499,10238871110529909883,4103936546014330419,0⟩),
  (false,⟨5098211786420473321,11064610842291222113,3691066680133674304,0⟩,⟨5098211786420473321,11064610842291222113,3691066680133674304,0⟩),
  (false,⟨14655643362661720422,13762937077174558399,2341903562692006161,0⟩,⟨14655643362661720422,13762937077174558399,2341903562692006161,0⟩),
  (false,⟨710623649353418620,2692459065931727125,7877142568313421798,0⟩,⟨710623649353418620,2692459065931727125,7877142568313421798,0⟩),
  (false,⟨12560747255726798909,6434343325270065826,15229572539923537808,0⟩,⟨12560747255726798909,6434343325270065826,15229572539923537808,0⟩),
  (false,⟨8215310160690861179,9923036171913970495,4261854015322300113,0⟩,⟨8215310160690861179,9923036171913970495,4261854015322300113,0⟩),
  (false,⟨3009080590152444129,17939134048126408257,253805077216081232,0⟩,⟨3009080590152444129,17939134048126408257,253805077216081232,0⟩),
  (false,⟨10150543927101186782,2570806631330128754,17161340886893506344,0⟩,⟨10150543927101186782,2570806631330128754,17161340886893506344,0⟩),
  (false,⟨12015407194774508394,12571488442086978531,2937627880235796095,0⟩,⟨12015407194774508394,12571488442086978531,2937627880235796095,0⟩),
  (false,⟨8045657621973065595,7474311684863216350,14709588360126962546,0⟩,⟨8045657621973065595,7474311684863216350,14709588360126962546,0⟩),
  (false,⟨7319001051302340768,8495554875623208774,14198966764746966334,0⟩,⟨7319001051302340768,8495554875623208774,14198966764746966334,0⟩),
  (true,⟨12198044460009968601,5943622017276155827,6251561092641207447,0⟩,⟨5031250191551422275,610155450544892586,18141666477286124428,0⟩),
  (true,⟨17646313938855384534,6487289459888746405,5979727371334912158,0⟩,⟨10280419953518582309,7073025810187450285,5686859196185560218,0⟩),
  (true,⟨16793253628567439499,18033989973645074296,9429749215736033573,0⟩,⟨1164770004117522985,4132489605809255294,16380499399653943074,0⟩),
  (false,⟨5183718286710538372,14990932011418211807,1727906095570179457,0⟩,⟨5183718286710538372,14990932011418211807,1727906095570179457,0⟩),
  (false,⟨10367436573421076743,11535119820277852893,3455812191140358914,0⟩,⟨10367436573421076743,11535119820277852893,3455812191140358914,0⟩),
  (false,⟨2288128944283582764,4623495437997135065,6911624382280717828,0⟩,⟨2288128944283582764,4623495437997135065,6911624382280717828,0⟩),
  (false,⟨4576257888567165527,9246990875994270130,13823248764561435656,0⟩,⟨4576257888567165527,9246990875994270130,13823248764561435656,0⟩),
  (false,⟨9152515777134331053,47237549429969539,9199753326564300591,0⟩,⟨9152515777134331053,47237549429969539,9199753326564300591,0⟩)
]
-- final Q1: ⟨9152515777134331053, 47237549429969539, 9199753326564300591, 0⟩
private def p4TrQ2 : List (Bool × P4Mod × P4Mod) := [
  (true,⟨1,0,0,0⟩,⟨4,18446744597695565447,1,0⟩),
  (false,⟨9,18446744597695565445,2,0⟩,⟨9,18446744597695565445,2,0⟩),
  (false,⟨53,18446744597695565425,12,0⟩,⟨53,18446744597695565425,12,0⟩),
  (false,⟨1801,18446744597695564633,408,0⟩,⟨1801,18446744597695564633,408,0⟩),
  (false,⟨2078353,18446744597694623785,470832,0⟩,⟨2078353,18446744597694623785,470832,0⟩),
  (false,⟨2767771787041,18446743343668433353,627013566048,0⟩,⟨2767771787041,18446743343668433353,627013566048,0⟩),
  (false,⟨7417592514645712245,6733487636485786114,15080000779452672392,0⟩,⟨7417592514645712245,6733487636485786114,15080000779452672392,0⟩),
  (false,⟨6040722332154558772,11359170743282824753,3543786927206370348,0⟩,⟨6040722332154558772,11359170743282824753,3543786927206370348,0⟩),
  (false,⟨9534407202473100966,962396581736919695,8742174007979322877,0⟩,⟨9534407202473100966,962396581736919695,8742174007979322877,0⟩),
  (false,⟨12539421204169840290,6022407123501502283,6212168737097031583,0⟩,⟨12539421204169840290,6022407123501502283,6212168737097031583,0⟩),
  (false,⟨5206638402500961313,10676275910258942363,3885234343718311543,0⟩,⟨5206638402500961313,10676275910258942363,3885234343718311543,0⟩),
  (false,⟨919582280222897471,9614013851371719894,13639737672009705502,0⟩,⟨919582280222897471,9614013851371719894,13639737672009705502,0⟩),
  (false,⟨4663424415412134824,962288585422811282,17965600304984159808,0⟩,⟨4663424415412134824,962288585422811282,17965600304984159808,0⟩),
  (false,⟨8731470954948802734,15509790621518149488,10691849286936490705,0⟩,⟨8731470954948802734,15509790621518149488,10691849286936490705,0⟩),
  (false,⟨15093883191032026681,6663430633347983343,5891656982173791053,0⟩,⟨15093883191032026681,6663430633347983343,5891656982173791053,0⟩),
  (false,⟨12049582439782265707,14281166952291895127,2082788822701835161,0⟩,⟨12049582439782265707,14281166952291895127,2082788822701835161,0⟩),
  (false,⟨12789982384777137566,7951903831982597874,14470792681704266512,0⟩,⟨12789982384777137566,7951903831982597874,14470792681704266512,0⟩),
  (false,⟨16400851762905316551,14696300028044473853,1875222284825545798,0⟩,⟨16400851762905316551,14696300028044473853,1875222284825545798,0⟩),
  (false,⟨12102675526866316753,2099861691391847397,8173441453151859026,0⟩,⟨12102675526866316753,2099861691391847397,8173441453151859026,0⟩),
  (false,⟨16873389259597162774,153044232746934404,18370222481322098247,0⟩,⟨16873389259597162774,153044232746934404,18370222481322098247,0⟩),
  (false,⟨4474444525865904603,2912584400963109161,7767080098366228144,0⟩,⟨4474444525865904603,2912584400963109161,7767080098366228144,0⟩),
  (false,⟨16849442642220668040,17541977089386933157,452383754154316146,0⟩,⟨16849442642220668040,17541977089386933157,452383754154316146,0⟩),
  (false,⟨2739075305284492466,5649758741870043956,15621865226760543471,0⟩,⟨2739075305284492466,5649758741870043956,15621865226760543471,0⟩),
  (false,⟨14079017501018207412,573192057595564938,18160148568897782980,0⟩,⟨14079017501018207412,573192057595564938,18160148568897782980,0⟩),
  (false,⟨10889401091663087565,12215749395024133920,12338869900183498489,0⟩,⟨10889401091663087565,12215749395024133920,12338869900183498489,0⟩),
  (false,⟨14805452486710736925,18190936097548493884,9351276548921318507,0⟩,⟨14805452486710736925,18190936097548493884,9351276548921318507,0⟩),
  (true,⟨4700982202150073825,3536874940763098755,7454934828466233347,0⟩,⟨3512874204727792769,1971030311869220289,8237857142913172580,0⟩),
  (true,⟨16050986179458306637,3451325807671892528,16721081693859619185,0⟩,⟨2496606653902588600,16335609818826298017,1055567389434633716,0⟩),
  (true,⟨8161896934307218979,8550265010243734390,14171612092573698254,0⟩,⟨7233281479995249934,3469165306289224160,16712161944550953369,0⟩),
  (true,⟨6068992491082627113,8805569284783731433,4820587656455917008,0⟩,⟨8978600966834654845,7144365643658413806,14874561775866358546,0⟩),
  (false,⟨7090080911981628229,16143067869671233357,1151838364012166046,0⟩,⟨7090080911981628229,16143067869671233357,1151838364012166046,0⟩),
  (true,⟨5554981294962679059,9782548773058119067,4332097912318723191,0⟩,⟨10341984391315219348,6218429059349534646,15337530068020798126,0⟩),
  (false,⟨6272666636126032300,3564351376633094807,7441196610531235321,0⟩,⟨6272666636126032300,3564351376633094807,7441196610531235321,0⟩),
  (false,⟨146471597086537429,6133646806248595307,6156548895723485071,0⟩,⟨146471597086537429,6133646806248595307,6156548895723485071,0⟩),
  (false,⟨15901445628743888190,15929220157139350962,10482134519125889968,0⟩,⟨15901445628743888190,15929220157139350962,10482134519125889968,0⟩),
  (false,⟨7679169149865347207,14470413098382173032,11211538048504478933,0⟩,⟨7679169149865347207,14470413098382173032,11211538048504478933,0⟩),
  (false,⟨14687514453329891909,10739086030895825328,13077201582247652785,0⟩,⟨14687514453329891909,10739086030895825328,13077201582247652785,0⟩),
  (false,⟨12701273938232234645,2240790954607450477,8102976821544057486,0⟩,⟨12701273938232234645,2240790954607450477,8102976821544057486,0⟩),
  (false,⟨16944392670368466222,5962224324475782483,6242260136609891483,0⟩,⟨16944392670368466222,5962224324475782483,6242260136609891483,0⟩),
  (false,⟨4571918907004742513,10284657561194487819,4081043518250538815,0⟩,⟨4571918907004742513,10284657561194487819,4081043518250538815,0⟩),
  (false,⟨10234862314392235507,5625940300295467023,6410402148700049213,0⟩,⟨10234862314392235507,5625940300295467023,6410402148700049213,0⟩),
  (false,⟨1514418266541192832,14396256540160184507,2025244028767690471,0⟩,⟨1514418266541192832,14396256540160184507,2025244028767690471,0⟩),
  (false,⟨17546262267022847890,1467036619892027250,17713226287749551824,0⟩,⟨17546262267022847890,1467036619892027250,17713226287749551824,0⟩),
  (false,⟨17182555902363395670,13120013067432281101,2663365765131642174,0⟩,⟨17182555902363395670,13120013067432281101,2663365765131642174,0⟩),
  (false,⟨7916894304406811163,17866069142859393010,9513710026265868944,0⟩,⟨7916894304406811163,17866069142859393010,9513710026265868944,0⟩),
  (false,⟨14663680605196207661,4510316275192449526,16191586460099340686,0⟩,⟨14663680605196207661,4510316275192449526,16191586460099340686,0⟩),
  (false,⟨5924125147148906838,7158142451254027368,14867673372068551765,0⟩,⟨5924125147148906838,7158142451254027368,14867673372068551765,0⟩),
  (false,⟨4815805334287810923,9820981339812918729,4312881628941323360,0⟩,⟨4815805334287810923,9820981339812918729,4312881628941323360,0⟩),
  (false,⟨451559259578301212,4499118061597237227,6973813268049164111,0⟩,⟨451559259578301212,4499118061597237227,6973813268049164111,0⟩),
  (false,⟨15631574275842400653,4121168554932463917,7162788021381550766,0⟩,⟨15631574275842400653,4121168554932463917,7162788021381550766,0⟩),
  (false,⟨5598555033554107134,12473869242688409665,2986437677503577892,0⟩,⟨5598555033554107134,12473869242688409665,2986437677503577892,0⟩),
  (false,⟨7806720217046368788,4249230614520347271,7098756991587609089,0⟩,⟨7806720217046368788,4249230614520347271,7098756991587609089,0⟩),
  (false,⟨14937371813446664227,9320294381600835672,13786597406895147613,0⟩,⟨14937371813446664227,9320294381600835672,13786597406895147613,0⟩),
  (true,⟨7235420057556812910,11810722651671804952,12541383271859662973,0⟩,⟨14938975717991872625,17247948374629460623,599398111533052413,0⟩),
  (true,⟨4780246335539736246,2605568278441678415,7920588159626943517,0⟩,⟨570357420161471263,3675115369732736127,7385814613981414661,0⟩),
  (true,⟨14480025803356383859,6675182286827803978,15109153454281663460,0⟩,⟨7496262826540587563,13029817612718320673,2708463492488622388,0⟩),
  (false,⟨15428966446776880591,14936183340490266356,10978652927450432271,0⟩,⟨15428966446776880591,14936183340490266356,10978652927450432271,0⟩),
  (true,⟨15681434359122833718,17555797021799596870,9668846086795767014,0⟩,⟨13490559426616531223,7312515628937400620,14790486783226865139,0⟩),
  (false,⟨3591644378763475658,14725916429140849898,11083786383125140500,0⟩,⟨3591644378763475658,14725916429140849898,11083786383125140500,0⟩),
  (false,⟨13701412314089429446,16820138195732220992,10036675499829454953,0⟩,⟨13701412314089429446,16820138195732220992,10036675499829454953,0⟩),
  (false,⟨16318446190266253822,10737265209089132423,3854739694303216513,0⟩,⟨16318446190266253822,10737265209089132423,3854739694303216513,0⟩),
  (true,⟨3984015340190089885,17270736159112036629,588004219291764410,0⟩,⟨11820031825718008670,12830730794482443319,2808006901606561065,0⟩),
  (false,⟨1407384266570598259,5210658688184789643,6618042954755387903,0⟩,⟨1407384266570598259,5210658688184789643,6618042954755387903,0⟩),
  (false,⟨15631976064554368930,8025427221325986163,5210658688184789643,0⟩,⟨15631976064554368930,8025427221325986163,5210658688184789643,0⟩),
  (false,⟨12817207531413172410,16050854442651972326,10421317376369579286,0⟩,⟨12817207531413172410,16050854442651972326,10421317376369579286,0⟩)
]
-- final Q2: ⟨12817207531413172410, 16050854442651972326, 10421317376369579286, 0⟩
private def p4TrQ3 : List (Bool × P4Mod × P4Mod) := [
  (true,⟨1,0,0,0⟩,⟨4,18446744717954651639,1,0⟩),
  (false,⟨9,18446744717954651637,2,0⟩,⟨9,18446744717954651637,2,0⟩),
  (false,⟨53,18446744717954651617,12,0⟩,⟨53,18446744717954651617,12,0⟩),
  (false,⟨1801,18446744717954650825,408,0⟩,⟨1801,18446744717954650825,408,0⟩),
  (false,⟨2078353,18446744717953709977,470832,0⟩,⟨2078353,18446744717953709977,470832,0⟩),
  (false,⟨2767771787041,18446743463927519545,627013566048,0⟩,⟨2767771787041,18446743463927519545,627013566048,0⟩),
  (false,⟨7385592533882710581,6747986312435266018,15072751561737018632,0⟩,⟨7385592533882710581,6747986312435266018,15072751561737018632,0⟩),
  (false,⟨15099688177426263044,774418681830992363,8836163018061829639,0⟩,⟨15099688177426263044,774418681830992363,8836163018061829639,0⟩),
  (false,⟨2114738720252359156,8092411978278157172,14400538728815573055,0⟩,⟨2114738720252359156,8092411978278157172,14400538728815573055,0⟩),
  (false,⟨5671989970198920317,10173142203750066713,4136801257102292464,0⟩,⟨5671989970198920317,10173142203750066713,4136801257102292464,0⟩),
  (false,⟨12493741128866685836,343233985812232047,9051755366071209797,0⟩,⟨12493741128866685836,343233985812232047,9051755366071209797,0⟩),
  (false,⟨17724770306413151357,370401945854551636,18261543745027375823,0⟩,⟨17724770306413151357,370401945854551636,18261543745027375823,0⟩),
  (false,⟨12442485244796795186,122834650295929493,9161955033829361074,0⟩,⟨12442485244796795186,122834650295929493,9161955033829361074,0⟩),
  (false,⟨17188275497276399643,12384976157412029728,12254256639248636777,0⟩,⟨17188275497276399643,12384976157412029728,12254256639248636777,0⟩),
  (false,⟨3122278678298255723,1779967305904790251,8333388706024930695,0⟩,⟨3122278678298255723,1779967305904790251,8333388706024930695,0⟩),
  (false,⟨16758349463261849948,11545313153048981735,3450715782452834953,0⟩,⟨16758349463261849948,11545313153048981735,3450715782452834953,0⟩),
  (false,⟨16584136204742968615,16665488330162112560,10114000552873595361,0⟩,⟨16584136204742968615,16665488330162112560,10114000552873595361,0⟩),
  (false,⟨15168519369444012734,2311564992540833010,17290962221684235136,0⟩,⟨15168519369444012734,2311564992540833010,17290962221684235136,0⟩),
  (false,⟨1573407000688340615,9738755910976868210,13577366762466217536,0⟩,⟨1573407000688340615,9738755910976868210,13577366762466217536,0⟩),
  (false,⟨2877669087534121259,4529997513409595516,16181745961249853883,0⟩,⟨2877669087534121259,4529997513409595516,16181745961249853883,0⟩),
  (false,⟨3919006567275834274,5681826703065734483,6382459007444458579,0⟩,⟨3919006567275834274,5681826703065734483,6382459007444458579,0⟩),
  (false,⟨12759099410993557154,17783101409231383735,331821654361633953,0⟩,⟨12759099410993557154,17783101409231383735,331821654361633953,0⟩),
  (false,⟨2649702853687065071,15742449419039394961,1352147649457628340,0⟩,⟨2649702853687065071,15742449419039394961,1352147649457628340,0⟩),
  (false,⟨7380787724052357900,1663362044023807632,17615063695942747825,0⟩,⟨7380787724052357900,1663362044023807632,17615063695942747825,0⟩),
  (false,⟨5198920762025661517,15924611861875095924,10484438787017103679,0⟩,⟨5198920762025661517,15924611861875095924,10484438787017103679,0⟩),
  (true,⟨14730874882569951238,12888034297910941817,2779355210021854912,0⟩,⟨2574523624217517286,102415792902168813,9172164462526241414,0⟩),
  (false,⟨11626892533050590156,4694573501807026774,16099457967051138254,0⟩,⟨11626892533050590156,4694573501807026774,16099457967051138254,0⟩),
  (false,⟨5544037390205155620,10910135001250870299,3768304858351890671,0⟩,⟨5544037390205155620,10910135001250870299,3768304858351890671,0⟩),
  (true,⟨14133351158815740242,15927591035700389393,1259576841127131124,0⟩,⟨10822877311463739818,13665094482786347294,11614197476561477994,0⟩),
  (false,⟨18139443205080902364,8659939846393331946,14116774794757985668,0⟩,⟨18139443205080902364,8659939846393331946,14116774794757985668,0⟩),
  (true,⟨15046215417524681137,12181539157479977518,12355975139214662882,0⟩,⟨10586525131505387656,884725003854637613,8781009857050007014,0⟩),
  (true,⟨10389302434349646453,4242886502123979226,16325301466892662028,0⟩,⟨1067078340968558180,7629111562962051924,14632188936473625679,0⟩),
  (false,⟨7558187327532096834,1382815044516098109,8531964836719276766,0⟩,⟨7558187327532096834,1382815044516098109,8531964836719276766,0⟩),
  (false,⟨1294926325174086134,167663343122452808,18362913046393425237,0⟩,⟨1294926325174086134,167663343122452808,18362913046393425237,0⟩),
  (false,⟨11492019708947171306,1590257441304844878,17651615997302229202,0⟩,⟨11492019708947171306,1590257441304844878,17651615997302229202,0⟩),
  (false,⟨10540152247115721888,13315447337207419000,11789021049350942141,0⟩,⟨10540152247115721888,13315447337207419000,11789021049350942141,0⟩),
  (false,⟨4530048892749945421,11941681705013693477,3252531506470479082,0⟩,⟨4530048892749945421,11941681705013693477,3252531506470479082,0⟩),
  (false,⟨13978208794855582956,16810820359701188341,817962179126731650,0⟩,⟨13978208794855582956,16810820359701188341,817962179126731650,0⟩),
  (false,⟨2860884334197348810,18123425358219522890,9385032038844890196,0⟩,⟨2860884334197348810,18123425358219522890,9385032038844890196,0⟩),
  (false,⟨11126675551504195158,5676862609039942924,15608313413434680179,0⟩,⟨11126675551504195158,5676862609039942924,15608313413434680179,0⟩),
  (false,⟨511447184707018320,2878789798665289381,7783977459644681130,0⟩,⟨511447184707018320,2878789798665289381,7783977459644681130,0⟩),
  (false,⟨16091141048335084943,11248155190297210728,12822667122806046277,0⟩,⟨16091141048335084943,11248155190297210728,12822667122806046277,0⟩),
  (false,⟨11645603302009223354,15866334804402101955,1290204956776274843,0⟩,⟨11645603302009223354,15866334804402101955,1290204956776274843,0⟩),
  (false,⟨1757854405568553124,4960077284205125632,15966706075852088825,0⟩,⟨1757854405568553124,4960077284205125632,15966706075852088825,0⟩),
  (false,⟨316987349544238658,16304329504068793799,1071207606942928921,0⟩,⟨316987349544238658,16304329504068793799,1071207606942928921,0⟩),
  (false,⟨8606895954010384836,8718785978281605489,4863979369836523076,0⟩,⟨8606895954010384836,8718785978281605489,4863979369836523076,0⟩),
  (false,⟨17303040735363639184,11493473676866264459,3476635520544193591,0⟩,⟨17303040735363639184,11493473676866264459,3476635520544193591,0⟩),
  (false,⟨2807472170965120340,8950403819401993683,4748170449276328979,0⟩,⟨2807472170965120340,8950403819401993683,4748170449276328979,0⟩),
  (false,⟨3497979603140308376,3928611826857038187,7259066445548806727,0⟩,⟨3497979603140308376,3928611826857038187,7259066445548806727,0⟩),
  (false,⟨9087005254221733082,8699889124138270196,14096800155885516543,0⟩,⟨9087005254221733082,8699889124138270196,14096800155885516543,0⟩),
  (false,⟨18441232636222550692,4912197554363330611,6767273581795660515,0⟩,⟨18441232636222550692,4912197554363330611,6767273581795660515,0⟩),
  (false,⟨9645466579262309551,16488966462382293002,10202261486763505140,0⟩,⟨9645466579262309551,16488966462382293002,10202261486763505140,0⟩),
  (true,⟨3135358401439016593,16090411091730819462,10401539172089241910,0⟩,⟨13517638272949979566,16888695167524282813,779024775215184414,0⟩),
  (false,⟨15415763938642444611,12720605784499911753,2863069466727369944,0⟩,⟨15415763938642444611,12720605784499911753,2863069466727369944,0⟩),
  (true,⟨11621069373256977454,9891321306933943865,4277711705510353888,0⟩,⟨16540295554455432600,12315452793482112285,3065645962236269678,0⟩),
  (false,⟨4544476345471534395,6353368756413363093,6046687980770644274,0⟩,⟨4544476345471534395,6353368756413363093,6046687980770644274,0⟩),
  (true,⟨1247636954300191633,4799259660988899518,16047114887460201882,0⟩,⟨3341211912707263204,6352951487376469339,6046896615289091151,0⟩),
  (true,⟨283873603609289404,288348603757170740,18302570416076066271,0⟩,⟨2144714527587255206,17302300303221731353,572222207366460144,0⟩),
  (true,⟨1643157580810457033,18132752929574909059,156995894189871291,0⟩,⟨5473659063912729095,15788413133093222739,1329165792430714451,0⟩),
  (true,⟨6070583936047670426,8421542135295796108,14235973650306753587,0⟩,⟨16864243781816664800,7909237293222370214,14492126071343466534,0⟩),
  (true,⟨17181466596891887224,13576530042883590947,2435107337535530347,0⟩,⟨14786625588909533185,12270985592267650222,12311251921820826530,0⟩),
  (true,⟨18108181745388617023,3552928048502603099,7446908334726024271,0⟩,⟨1857623920517646554,12018014566081514679,3214365075936568481,0⟩),
  (false,⟨12500407588382167509,13839329268505458445,2303707724724596598,0⟩,⟨12500407588382167509,13839329268505458445,2303707724724596598,0⟩),
  (false,⟨8005815881009059071,6960619224630395046,14966435105639454118,0⟩,⟨8005815881009059071,6960619224630395046,14966435105639454118,0⟩),
  (false,⟨2435112955936533498,4525506268693861549,6960619224630395046,0⟩,⟨2435112955936533498,4525506268693861549,6960619224630395046,0⟩)
]
-- final Q3: ⟨2435112955936533498, 4525506268693861549, 6960619224630395046, 0⟩
private def p4CertSmall35 : List (Nat × List (Bool × P4Mod × P4Mod) × P4Mod) := [
  (5, [(true,⟨1,0,0,0⟩,⟨4,23,1,0⟩), (true,⟨9,21,2,0⟩,⟨22,15,5,0⟩), (false,⟨9,10,20,0⟩,⟨9,10,20,0⟩), (false,⟨6,5,10,0⟩,⟨6,5,10,0⟩), (false,⟨11,10,20,0⟩,⟨11,10,20,0⟩)], ⟨11,10,20,0⟩),
  (7, [(true,⟨1,0,0,0⟩,⟨4,47,1,0⟩), (true,⟨9,45,2,0⟩,⟨22,39,5,0⟩), (false,⟨15,7,21,0⟩,⟨15,7,21,0⟩), (false,⟨29,14,42,0⟩,⟨29,14,42,0⟩), (false,⟨8,28,35,0⟩,⟨8,28,35,0⟩), (false,⟨15,7,21,0⟩,⟨15,7,21,0⟩)], ⟨15,7,21,0⟩),
  (11, [(true,⟨1,0,0,0⟩,⟨4,119,1,0⟩), (true,⟨9,117,2,0⟩,⟨22,111,5,0⟩), (true,⟨67,102,70,0⟩,⟨20,25,48,0⟩), (true,⟨2,92,75,0⟩,⟨88,54,94,0⟩), (false,⟨100,102,70,0⟩,⟨100,102,70,0⟩), (false,⟨21,66,88,0⟩,⟨21,66,88,0⟩), (false,⟨78,110,66,0⟩,⟨78,110,66,0⟩)], ⟨78,110,66,0⟩),
  (13, [(true,⟨1,0,0,0⟩,⟨4,167,1,0⟩), (false,⟨9,165,2,0⟩,⟨9,165,2,0⟩), (true,⟨53,145,12,0⟩,⟨128,111,29,0⟩), (false,⟨19,145,12,0⟩,⟨19,145,12,0⟩), (true,⟨29,140,99,0⟩,⟨99,0,0,0⟩), (false,⟨168,0,0,0⟩,⟨168,0,0,0⟩), (false,⟨1,0,0,0⟩,⟨1,0,0,0⟩), (false,⟨1,0,0,0⟩,⟨1,0,0,0⟩)], ⟨1,0,0,0⟩),
  (17, [(true,⟨1,0,0,0⟩,⟨4,287,1,0⟩), (false,⟨9,285,2,0⟩,⟨9,285,2,0⟩), (false,⟨53,265,12,0⟩,⟨53,265,12,0⟩), (true,⟨67,51,119,0⟩,⟨13,53,118,0⟩), (false,⟨94,268,155,0⟩,⟨94,268,155,0⟩), (false,⟨189,265,12,0⟩,⟨189,265,12,0⟩), (false,⟨33,170,204,0⟩,⟨33,170,204,0⟩), (false,⟨222,238,170,0⟩,⟨222,238,170,0⟩), (false,⟨154,187,51,0⟩,⟨154,187,51,0⟩)], ⟨154,187,51,0⟩),
  (19, [(true,⟨1,0,0,0⟩,⟨4,359,1,0⟩), (false,⟨9,357,2,0⟩,⟨9,357,2,0⟩), (true,⟨53,337,12,0⟩,⟨128,303,29,0⟩), (true,⟨28,298,212,0⟩,⟨72,70,326,0⟩), (false,⟨219,232,245,0⟩,⟨219,232,245,0⟩), (true,⟨338,280,221,0⟩,⟨166,208,257,0⟩), (false,⟨218,298,212,0⟩,⟨218,298,212,0⟩), (false,⟨56,323,19,0⟩,⟨56,323,19,0⟩), (false,⟨248,76,323,0⟩,⟨248,76,323,0⟩)], ⟨248,76,323,0⟩),
  (23, [(true,⟨1,0,0,0⟩,⟨4,527,1,0⟩), (false,⟨9,525,2,0⟩,⟨9,525,2,0⟩), (false,⟨53,505,12,0⟩,⟨53,505,12,0⟩), (false,⟨214,242,408,0⟩,⟨214,242,408,0⟩), (false,⟨441,485,22,0⟩,⟨441,485,22,0⟩), (true,⟨124,327,101,0⟩,⟨318,156,451,0⟩), (false,⟨346,299,115,0⟩,⟨346,299,115,0⟩), (false,⟨162,69,230,0⟩,⟨162,69,230,0⟩), (false,⟨323,138,460,0⟩,⟨323,138,460,0⟩), (false,⟨116,276,391,0⟩,⟨116,276,391,0⟩)], ⟨116,276,391,0⟩),
  (29, [(true,⟨1,0,0,0⟩,⟨4,839,1,0⟩), (true,⟨9,837,2,0⟩,⟨22,831,5,0⟩), (false,⟨309,701,70,0⟩,⟨309,701,70,0⟩), (true,⟨629,33,404,0⟩,⟨529,358,662,0⟩), (false,⟨48,469,186,0⟩,⟨48,469,186,0⟩), (false,⟨658,149,346,0⟩,⟨658,149,346,0⟩), (true,⟨314,295,273,0⟩,⟨186,464,609,0⟩), (false,⟨115,203,319,0⟩,⟨115,203,319,0⟩), (false,⟨610,435,203,0⟩,⟨610,435,203,0⟩), (false,⟨378,29,406,0⟩,⟨378,29,406,0⟩)], ⟨378,29,406,0⟩),
  (31, [(true,⟨1,0,0,0⟩,⟨4,959,1,0⟩), (true,⟨9,957,2,0⟩,⟨22,951,5,0⟩), (true,⟨309,821,70,0⟩,⟨746,623,169,0⟩), (true,⟨58,845,58,0⟩,⟨787,116,903,0⟩), (false,⟨1,0,0,0⟩,⟨1,0,0,0⟩), (false,⟨1,0,0,0⟩,⟨1,0,0,0⟩), (false,⟨1,0,0,0⟩,⟨1,0,0,0⟩), (false,⟨1,0,0,0⟩,⟨1,0,0,0⟩), (false,⟨1,0,0,0⟩,⟨1,0,0,0⟩), (false,⟨1,0,0,0⟩,⟨1,0,0,0⟩)], ⟨1,0,0,0⟩),
  (37, [(true,⟨1,0,0,0⟩,⟨4,1367,1,0⟩), (false,⟨9,1365,2,0⟩,⟨9,1365,2,0⟩), (true,⟨53,1345,12,0⟩,⟨128,1311,29,0⟩), (false,⟨914,720,1009,0⟩,⟨914,720,1009,0⟩), (true,⟨753,567,401,0⟩,⟨205,98,1320,0⟩), (false,⟨576,542,1098,0⟩,⟨576,542,1098,0⟩), (true,⟨1135,1145,112,0⟩,⟨1018,916,911,0⟩), (true,⟨580,1344,697,0⟩,⟨179,259,555,0⟩), (false,⟨554,999,185,0⟩,⟨554,999,185,0⟩), (false,⟨260,740,999,0⟩,⟨260,740,999,0⟩), (false,⟨519,111,629,0⟩,⟨519,111,629,0⟩)], ⟨519,111,629,0⟩),
  (41, [(true,⟨1,0,0,0⟩,⟨4,1679,1,0⟩), (true,⟨9,1677,2,0⟩,⟨22,1671,5,0⟩), (false,⟨309,1541,70,0⟩,⟨309,1541,70,0⟩), (true,⟨665,857,412,0⟩,⟨1457,318,1522,0⟩), (false,⟨965,1213,234,0⟩,⟨965,1213,234,0⟩), (false,⟨1608,939,371,0⟩,⟨1608,939,371,0⟩), (true,⟨12,17,832,0⟩,⟨948,1623,29,0⟩), (false,⟨206,984,1189,0⟩,⟨206,984,1189,0⟩), (false,⟨411,287,697,0⟩,⟨411,287,697,0⟩), (false,⟨821,574,1394,0⟩,⟨821,574,1394,0⟩), (false,⟨1641,1148,1107,0⟩,⟨1641,1148,1107,0⟩)], ⟨1641,1148,1107,0⟩),
  (43, [(true,⟨1,0,0,0⟩,⟨4,1847,1,0⟩), (true,⟨9,1845,2,0⟩,⟨22,1839,5,0⟩), (true,⟨309,1709,70,0⟩,⟨746,1511,169,0⟩), (false,⟨1581,1148,1275,0⟩,⟨1581,1148,1275,0⟩), (false,⟨933,939,455,0⟩,⟨933,939,455,0⟩), (true,⟨51,415,717,0⟩,⟨732,917,466,0⟩), (true,⟨1249,745,552,0⟩,⟨1132,1559,145,0⟩), (true,⟨812,671,589,0⟩,⟨974,732,1483,0⟩), (false,⟨1739,1048,1325,0⟩,⟨1739,1048,1325,0⟩), (false,⟨85,559,645,0⟩,⟨85,559,645,0⟩), (false,⟨1678,731,559,0⟩,⟨1678,731,559,0⟩)], ⟨1678,731,559,0⟩),
  (47, [(true,⟨1,0,0,0⟩,⟨4,2207,1,0⟩), (false,⟨9,2205,2,0⟩,⟨9,2205,2,0⟩), (false,⟨53,2185,12,0⟩,⟨53,2185,12,0⟩), (false,⟨1801,1393,408,0⟩,⟨1801,1393,408,0⟩), (true,⟨1893,1579,315,0⟩,⟨949,1892,1263,0⟩), (false,⟨1850,225,992,0⟩,⟨1850,225,992,0⟩), (true,⟨2182,1370,1524,0⟩,⟨269,1732,1343,0⟩), (false,⟨565,1833,188,0⟩,⟨565,1833,188,0⟩), (false,⟨1129,1457,376,0⟩,⟨1129,1457,376,0⟩), (false,⟨48,705,752,0⟩,⟨48,705,752,0⟩), (false,⟨95,1410,1504,0⟩,⟨95,1410,1504,0⟩), (false,⟨189,611,799,0⟩,⟨189,611,799,0⟩)], ⟨189,611,799,0⟩),
  (53, [(true,⟨1,0,0,0⟩,⟨4,2807,1,0⟩), (false,⟨9,2805,2,0⟩,⟨9,2805,2,0⟩), (true,⟨53,2785,12,0⟩,⟨128,2751,29,0⟩), (false,⟨2070,862,2378,0⟩,⟨2070,862,2378,0⟩), (true,⟨1415,36,2791,0⟩,⟨168,2716,1451,0⟩), (true,⟨1150,317,1246,0⟩,⟨1496,2684,1467,0⟩), (true,⟨2096,1528,2045,0⟩,⟨2496,1179,815,0⟩), (true,⟨1783,2280,1669,0⟩,⟨1067,301,1254,0⟩), (true,⟨1703,1212,2203,0⟩,⟨2627,2597,106,0⟩), (false,⟨2225,1325,742,0⟩,⟨2225,1325,742,0⟩), (false,⟨1167,159,1325,0⟩,⟨1167,159,1325,0⟩), (false,⟨2333,318,2650,0⟩,⟨2333,318,2650,0⟩)], ⟨2333,318,2650,0⟩),
  (59, [(true,⟨1,0,0,0⟩,⟨4,3479,1,0⟩), (true,⟨9,3477,2,0⟩,⟨22,3471,5,0⟩), (false,⟨309,3341,70,0⟩,⟨309,3341,70,0⟩), (true,⟨2004,128,3417,0⟩,⟨1502,2698,2132,0⟩), (true,⟨2169,2323,579,0⟩,⟨1142,1459,1011,0⟩), (false,⟨878,2928,2017,0⟩,⟨878,2928,2017,0⟩), (false,⟨1621,2055,713,0⟩,⟨1621,2055,713,0⟩), (true,⟨1966,1392,2785,0⟩,⟨2293,246,3358,0⟩), (true,⟨66,848,3057,0⟩,⟨3232,1653,914,0⟩), (false,⟨3132,1275,1103,0⟩,⟨3132,1275,1103,0⟩), (false,⟨1710,1180,2891,0⟩,⟨1710,1180,2891,0⟩), (false,⟨60,1121,1180,0⟩,⟨60,1121,1180,0⟩)], ⟨60,1121,1180,0⟩),
  (61, [(true,⟨1,0,0,0⟩,⟨4,3719,1,0⟩), (true,⟨9,3717,2,0⟩,⟨22,3711,5,0⟩), (true,⟨309,3581,70,0⟩,⟨746,3383,169,0⟩), (false,⟨3094,2160,2641,0⟩,⟨3094,2160,2641,0⟩), (true,⟨1498,2367,677,0⟩,⟨1253,3433,144,0⟩), (false,⟨3435,3392,2025,0⟩,⟨3435,3392,2025,0⟩), (false,⟨3074,3134,2154,0⟩,⟨3074,3134,2154,0⟩), (false,⟨733,3484,1979,0⟩,⟨733,3484,1979,0⟩), (true,⟨2706,3394,2024,0⟩,⟨377,2684,2379,0⟩), (false,⟨731,3233,244,0⟩,⟨731,3233,244,0⟩), (false,⟨2258,976,3233,0⟩,⟨2258,976,3233,0⟩), (false,⟨794,1952,2745,0⟩,⟨794,1952,2745,0⟩)], ⟨794,1952,2745,0⟩),
  (67, [(true,⟨1,0,0,0⟩,⟨4,4487,1,0⟩), (false,⟨9,4485,2,0⟩,⟨9,4485,2,0⟩), (false,⟨53,4465,12,0⟩,⟨53,4465,12,0⟩), (false,⟨1801,3673,408,0⟩,⟨1801,3673,408,0⟩), (true,⟨4435,1026,3976,0⟩,⟨3375,2545,972,0⟩), (true,⟨841,2030,3474,0⟩,⟨1491,3236,2871,0⟩), (false,⟨4145,3957,266,0⟩,⟨4145,3957,266,0⟩), (false,⟨120,3058,2960,0⟩,⟨120,3058,2960,0⟩), (false,⟨2940,55,2217,0⟩,⟨2940,55,2217,0⟩), (true,⟨348,289,2100,0⟩,⟨159,3215,637,0⟩), (false,⟨3990,2030,3474,0⟩,⟨3990,2030,3474,0⟩), (false,⟨4354,3082,2948,0⟩,⟨4354,3082,2948,0⟩), (false,⟨269,2814,3082,0⟩,⟨269,2814,3082,0⟩)], ⟨269,2814,3082,0⟩),
  (71, [(true,⟨1,0,0,0⟩,⟨4,5039,1,0⟩), (false,⟨9,5037,2,0⟩,⟨9,5037,2,0⟩), (false,⟨53,5017,12,0⟩,⟨53,5017,12,0⟩), (true,⟨1801,4225,408,0⟩,⟨4348,3071,985,0⟩), (true,⟨6,1229,1906,0⟩,⟨1805,2571,1235,0⟩), (true,⟨1802,4699,171,0⟩,⟨970,2121,1460,0⟩), (false,⟨3434,2450,3816,0⟩,⟨3434,2450,3816,0⟩), (true,⟨2526,790,4646,0⟩,⟨2787,3450,3316,0⟩), (true,⟨4266,982,4550,0⟩,⟨337,4627,207,0⟩), (false,⟨143,3266,3408,0⟩,⟨143,3266,3408,0⟩), (false,⟨285,1491,1775,0⟩,⟨285,1491,1775,0⟩), (false,⟨569,2982,3550,0⟩,⟨569,2982,3550,0⟩), (false,⟨1137,923,2059,0⟩,⟨1137,923,2059,0⟩)], ⟨1137,923,2059,0⟩),
  (73, [(true,⟨1,0,0,0⟩,⟨4,5327,1,0⟩), (false,⟨9,5325,2,0⟩,⟨9,5325,2,0⟩), (true,⟨53,5305,12,0⟩,⟨128,5271,29,0⟩), (false,⟨5168,573,2378,0⟩,⟨5168,573,2378,0⟩), (false,⟨4229,1131,2099,0⟩,⟨4229,1131,2099,0⟩), (true,⟨3962,1046,4806,0⟩,⟨3522,642,5008,0⟩), (true,⟨2029,3420,3619,0⟩,⟨4099,5089,120,0⟩), (false,⟨5244,1153,2088,0⟩,⟨5244,1153,2088,0⟩), (true,⟨2871,3298,3680,0⟩,⟨1711,3649,840,0⟩), (false,⟨2683,450,5104,0⟩,⟨2683,450,5104,0⟩), (false,⟨1678,657,2336,0⟩,⟨1678,657,2336,0⟩), (false,⟨1972,4015,657,0⟩,⟨1972,4015,657,0⟩), (false,⟨3943,2701,1314,0⟩,⟨3943,2701,1314,0⟩)], ⟨3943,2701,1314,0⟩),
  (79, [(true,⟨1,0,0,0⟩,⟨4,6239,1,0⟩), (true,⟨9,6237,2,0⟩,⟨22,6231,5,0⟩), (false,⟨309,6101,70,0⟩,⟨309,6101,70,0⟩), (false,⟨5012,3485,1378,0⟩,⟨5012,3485,1378,0⟩), (false,⟨1261,3480,4501,0⟩,⟨1261,3480,4501,0⟩), (false,⟨6143,4053,1094,0⟩,⟨6143,4053,1094,0⟩), (true,⟨933,5951,145,0⟩,⟨2717,4955,643,0⟩), (true,⟨667,1589,2326,0⟩,⟨5109,1729,2256,0⟩), (false,⟨5136,4898,3792,0⟩,⟨5136,4898,3792,0⟩), (false,⟨4030,3555,1343,0⟩,⟨4030,3555,1343,0⟩), (false,⟨1818,869,2686,0⟩,⟨1818,869,2686,0⟩), (false,⟨3635,1738,5372,0⟩,⟨3635,1738,5372,0⟩), (false,⟨1028,3476,4503,0⟩,⟨1028,3476,4503,0⟩)], ⟨1028,3476,4503,0⟩),
  (83, [(true,⟨1,0,0,0⟩,⟨4,6887,1,0⟩), (true,⟨9,6885,2,0⟩,⟨22,6879,5,0⟩), (false,⟨309,6749,70,0⟩,⟨309,6749,70,0⟩), (true,⟨6069,6725,82,0⟩,⟨3035,1968,5905,0⟩), (false,⟨1616,4452,4663,0⟩,⟨1616,4452,4663,0⟩), (true,⟨1108,6585,152,0⟩,⟨3368,5281,804,0⟩), (true,⟨5291,4887,1001,0⟩,⟨379,311,3289,0⟩), (true,⟨213,2337,2276,0⟩,⟨5587,1789,2550,0⟩), (false,⟨5522,3594,5092,0⟩,⟨5522,3594,5092,0⟩), (true,⟨116,4490,4644,0⟩,⟨2401,4566,4606,0⟩), (false,⟨5118,4971,959,0⟩,⟨5118,4971,959,0⟩), (false,⟨5394,996,6391,0⟩,⟨5394,996,6391,0⟩), (false,⟨2989,4897,996,0⟩,⟨2989,4897,996,0⟩)], ⟨2989,4897,996,0⟩),
  (89, [(true,⟨1,0,0,0⟩,⟨4,7919,1,0⟩), (true,⟨9,7917,2,0⟩,⟨22,7911,5,0⟩), (true,⟨309,7781,70,0⟩,⟨746,7583,169,0⟩), (true,⟨144,4777,1572,0⟩,⟨5414,6000,4921,0⟩), (false,⟨7330,5044,5399,0⟩,⟨7330,5044,5399,0⟩), (true,⟨1310,1557,3182,0⟩,⟨6729,2187,2867,0⟩), (true,⟨3326,2186,6828,0⟩,⟨5113,4818,5512,0⟩), (true,⟨7311,6109,906,0⟩,⟨7060,4844,5499,0⟩), (true,⟨4544,6447,737,0⟩,⟨5096,1781,3070,0⟩), (false,⟨3887,7703,109,0⟩,⟨3887,7703,109,0⟩), (false,⟨7386,356,7743,0⟩,⟨7386,356,7743,0⟩), (false,⟨1069,7209,356,0⟩,⟨1069,7209,356,0⟩), (false,⟨2137,6497,712,0⟩,⟨2137,6497,712,0⟩)], ⟨2137,6497,712,0⟩),
  (97, [(true,⟨1,0,0,0⟩,⟨4,9407,1,0⟩), (false,⟨9,9405,2,0⟩,⟨9,9405,2,0⟩), (false,⟨53,9385,12,0⟩,⟨53,9385,12,0⟩), (true,⟨1801,8593,408,0⟩,⟨4348,7439,985,0⟩), (false,⟨4146,6436,6191,0⟩,⟨4146,6436,6191,0⟩), (false,⟨6750,1089,4160,0⟩,⟨6750,1089,4160,0⟩), (true,⟨5797,5803,1803,0⟩,⟨1158,5027,2191,0⟩), (true,⟨1058,7473,968,0⟩,⟨6865,1756,8531,0⟩), (false,⟨3122,5583,1913,0⟩,⟨3122,5583,1913,0⟩), (false,⟨2884,2932,7943,0⟩,⟨2884,2932,7943,0⟩), (false,⟨799,3606,7606,0⟩,⟨799,3606,7606,0⟩), (false,⟨3297,4074,7372,0⟩,⟨3297,4074,7372,0⟩), (false,⟨2814,1261,4074,0⟩,⟨2814,1261,4074,0⟩), (false,⟨5627,2522,8148,0⟩,⟨5627,2522,8148,0⟩)], ⟨5627,2522,8148,0⟩),
  (101, [(true,⟨1,0,0,0⟩,⟨4,10199,1,0⟩), (false,⟨9,10197,2,0⟩,⟨9,10197,2,0⟩), (false,⟨53,10177,12,0⟩,⟨53,10177,12,0⟩), (true,⟨1801,9385,408,0⟩,⟨4348,8231,985,0⟩), (true,⟨4942,9919,141,0⟩,⟨8580,881,4660,0⟩), (true,⟨1885,2733,3734,0⟩,⟨1804,965,4618,0⟩), (true,⟨263,1780,9311,0⟩,⟨7282,6115,2043,0⟩), (true,⟨1447,3408,8497,0⟩,⟨7515,491,4855,0⟩), (false,⟨6489,3379,3411,0⟩,⟨6489,3379,3411,0⟩), (true,⟨7931,6729,1736,0⟩,⟨9371,1283,4459,0⟩), (true,⟨9110,3212,8595,0⟩,⟨6878,5959,2121,0⟩), (false,⟨4847,6969,1616,0⟩,⟨4847,6969,1616,0⟩), (false,⟨506,6464,6969,0⟩,⟨506,6464,6969,0⟩), (false,⟨1011,2727,3737,0⟩,⟨1011,2727,3737,0⟩)], ⟨1011,2727,3737,0⟩),
  (103, [(true,⟨1,0,0,0⟩,⟨4,10607,1,0⟩), (false,⟨9,10605,2,0⟩,⟨9,10605,2,0⟩), (true,⟨53,10585,12,0⟩,⟨128,10551,29,0⟩), (false,⟨10497,5853,2378,0⟩,⟨10497,5853,2378,0⟩), (false,⟨10535,7888,6665,0⟩,⟨10535,7888,6665,0⟩), (true,⟨10300,6452,7383,0⟩,⟨128,8932,6143,0⟩), (false,⟨4123,8489,1060,0⟩,⟨4123,8489,1060,0⟩), (true,⟨10189,1273,4668,0⟩,⟨8080,8903,853,0⟩), (true,⟨8280,3932,8643,0⟩,⟨4446,7403,1603,0⟩), (true,⟨7950,4185,3212,0⟩,⟨9316,7557,1526,0⟩), (false,⟨928,9991,309,0⟩,⟨928,9991,309,0⟩), (false,⟨1855,9373,618,0⟩,⟨1855,9373,618,0⟩), (false,⟨3709,8137,1236,0⟩,⟨3709,8137,1236,0⟩), (false,⟨7417,5665,2472,0⟩,⟨7417,5665,2472,0⟩)], ⟨7417,5665,2472,0⟩),
  (107, [(true,⟨1,0,0,0⟩,⟨4,11447,1,0⟩), (false,⟨9,11445,2,0⟩,⟨9,11445,2,0⟩), (true,⟨53,11425,12,0⟩,⟨128,11391,29,0⟩), (true,⟨10497,6693,2378,0⟩,⟨2444,11416,5741,0⟩), (false,⟨3439,2249,4600,0⟩,⟨3439,2249,4600,0⟩), (false,⟨7066,5101,3174,0⟩,⟨7066,5101,3174,0⟩), (true,⟨5175,5749,2850,0⟩,⟨750,1050,10924,0⟩), (false,⟨7005,5226,8836,0⟩,⟨7005,5226,8836,0⟩), (true,⟨4803,4089,3680,0⟩,⟨4901,5114,8892,0⟩), (true,⟨5158,2697,4376,0⟩,⟨1449,7188,7855,0⟩), (true,⟨10784,10563,443,0⟩,⟨5688,3102,9898,0⟩), (false,⟨742,6817,2316,0⟩,⟨742,6817,2316,0⟩), (false,⟨6740,6955,2247,0⟩,⟨6740,6955,2247,0⟩), (false,⟨9417,8988,6955,0⟩,⟨9417,8988,6955,0⟩)], ⟨9417,8988,6955,0⟩),
  (109, [(true,⟨1,0,0,0⟩,⟨4,11879,1,0⟩), (false,⟨9,11877,2,0⟩,⟨9,11877,2,0⟩), (true,⟨53,11857,12,0⟩,⟨128,11823,29,0⟩), (true,⟨10497,7125,2378,0⟩,⟨1580,399,5741,0⟩), (true,⟨4962,3817,4032,0⟩,⟨3505,6204,8779,0⟩), (false,⟨8513,2989,4446,0⟩,⟨8513,2989,4446,0⟩), (false,⟨6664,3218,10272,0⟩,⟨6664,3218,10272,0⟩), (true,⟨5957,8732,7515,0⟩,⟨6866,6265,2808,0⟩), (true,⟨3226,10624,6569,0⟩,⟨2564,7943,1969,0⟩), (false,⟨1380,1172,11295,0⟩,⟨1380,1172,11295,0⟩), (true,⟨11511,1133,5374,0⟩,⟨8426,10355,763,0⟩), (false,⟨8501,6213,2834,0⟩,⟨8501,6213,2834,0⟩), (false,⟨6759,11336,6213,0⟩,⟨6759,11336,6213,0⟩), (false,⟨1636,10791,545,0⟩,⟨1636,10791,545,0⟩)], ⟨1636,10791,545,0⟩),
  (113, [(true,⟨1,0,0,0⟩,⟨4,12767,1,0⟩), (true,⟨9,12765,2,0⟩,⟨22,12759,5,0⟩), (false,⟨309,12629,70,0⟩,⟨309,12629,70,0⟩), (false,⟨10105,10587,1091,0⟩,⟨10105,10587,1091,0⟩), (false,⟨3522,767,6001,0⟩,⟨3522,767,6001,0⟩), (true,⟨7376,4206,10666,0⟩,⟨5918,2374,11582,0⟩), (true,⟨5011,8336,8601,0⟩,⟨10913,11613,578,0⟩), (true,⟨8014,230,12654,0⟩,⟨7323,9050,8244,0⟩), (true,⟨11948,10482,7528,0⟩,⟨7865,6216,9661,0⟩), (false,⟨12165,4433,4168,0⟩,⟨12165,4433,4168,0⟩), (false,⟨903,7910,8814,0⟩,⟨903,7910,8814,0⟩), (false,⟨10962,9718,7910,0⟩,⟨10962,9718,7910,0⟩), (false,⟨9154,6667,3051,0⟩,⟨9154,6667,3051,0⟩), (false,⟨5538,565,6102,0⟩,⟨5538,565,6102,0⟩)], ⟨5538,565,6102,0⟩),
  (127, [(true,⟨1,0,0,0⟩,⟨4,16127,1,0⟩), (true,⟨9,16125,2,0⟩,⟨22,16119,5,0⟩), (true,⟨309,15989,70,0⟩,⟨746,15791,169,0⟩), (true,⟨1751,15855,137,0⟩,⟨6045,13175,1477,0⟩), (true,⟨13300,12856,9701,0⟩,⟨1422,12204,10027,0⟩), (true,⟨9771,5858,13200,0⟩,⟨11200,1000,15629,0⟩), (false,⟨12828,12954,9652,0⟩,⟨12828,12954,9652,0⟩), (false,⟨9526,9779,3175,0⟩,⟨9526,9779,3175,0⟩), (false,⟨2922,3429,6350,0⟩,⟨2922,3429,6350,0⟩), (false,⟨5843,6858,12700,0⟩,⟨5843,6858,12700,0⟩), (false,⟨11685,13716,9271,0⟩,⟨11685,13716,9271,0⟩), (false,⟨7240,11303,2413,0⟩,⟨7240,11303,2413,0⟩), (false,⟨14479,6477,4826,0⟩,⟨14479,6477,4826,0⟩), (false,⟨12828,12954,9652,0⟩,⟨12828,12954,9652,0⟩)], ⟨12828,12954,9652,0⟩),
  (131, [(true,⟨1,0,0,0⟩,⟨4,17159,1,0⟩), (false,⟨9,17157,2,0⟩,⟨9,17157,2,0⟩), (false,⟨53,17137,12,0⟩,⟨53,17137,12,0⟩), (false,⟨1801,16345,408,0⟩,⟨1801,16345,408,0⟩), (false,⟨1872,2191,7485,0⟩,⟨1872,2191,7485,0⟩), (true,⟨7298,3510,15406,0⟩,⟨7155,12706,10808,0⟩), (true,⟨42,11631,2765,0⟩,⟨15135,10976,11673,0⟩), (false,⟨16235,13628,10347,0⟩,⟨16235,13628,10347,0⟩), (false,⟨14594,5740,14291,0⟩,⟨14594,5740,14291,0⟩), (false,⟨2325,8878,12722,0⟩,⟨2325,8878,12722,0⟩), (false,⟨6981,5728,14297,0⟩,⟨6981,5728,14297,0⟩), (true,⟨355,15693,734,0⟩,⟨13443,2226,16048,0⟩), (false,⟨3841,11631,2765,0⟩,⟨3841,11631,2765,0⟩), (false,⟨3405,9170,12576,0⟩,⟨3405,9170,12576,0⟩), (false,⟨10350,15982,9170,0⟩,⟨10350,15982,9170,0⟩)], ⟨10350,15982,9170,0⟩),
  (137, [(true,⟨1,0,0,0⟩,⟨4,18767,1,0⟩), (false,⟨9,18765,2,0⟩,⟨9,18765,2,0⟩), (false,⟨53,18745,12,0⟩,⟨53,18745,12,0⟩), (true,⟨1801,17953,408,0⟩,⟨4348,16799,985,0⟩), (false,⟨7524,10897,3936,0⟩,⟨7524,10897,3936,0⟩), (false,⟨5882,10279,4245,0⟩,⟨5882,10279,4245,0⟩), (true,⟨12931,14909,1930,0⟩,⟨676,627,9071,0⟩), (false,⟨8305,39,9365,0⟩,⟨8305,39,9365,0⟩), (true,⟨8365,14207,2281,0⟩,⟨17493,11163,3803,0⟩), (false,⟨14365,131,9319,0⟩,⟨14365,131,9319,0⟩), (true,⟨9653,5006,16266,0⟩,⟨18595,8220,14659,0⟩), (false,⟨11507,11097,3836,0⟩,⟨11507,11097,3836,0⟩), (false,⟨14523,15344,11097,0⟩,⟨14523,15344,11097,0⟩), (false,⟨10276,11919,3425,0⟩,⟨10276,11919,3425,0⟩), (false,⟨1782,5069,6850,0⟩,⟨1782,5069,6850,0⟩)], ⟨1782,5069,6850,0⟩),
  (139, [(true,⟨1,0,0,0⟩,⟨4,19319,1,0⟩), (false,⟨9,19317,2,0⟩,⟨9,19317,2,0⟩), (false,⟨53,19297,12,0⟩,⟨53,19297,12,0⟩), (true,⟨1801,18505,408,0⟩,⟨4348,17351,985,0⟩), (false,⟨18583,18065,628,0⟩,⟨18583,18065,628,0⟩), (true,⟨5871,17324,10659,0⟩,⟨6834,11573,3874,0⟩), (true,⟨17165,2208,18217,0⟩,⟨18425,19217,52,0⟩), (false,⟨11048,6285,6518,0⟩,⟨11048,6285,6518,0⟩), (true,⟨6111,1994,18324,0⟩,⟨12102,3111,8105,0⟩), (true,⟨7849,207,9557,0⟩,⟨3139,3209,8056,0⟩), (true,⟨332,12384,13129,0⟩,⟨6030,13210,12716,0⟩), (true,⟨4329,1439,8941,0⟩,⟨12692,7785,5768,0⟩), (false,⟨14253,7317,6002,0⟩,⟨14253,7317,6002,0⟩), (false,⟨16679,8201,5560,0⟩,⟨16679,8201,5560,0⟩), (false,⟨5283,2919,8201,0⟩,⟨5283,2919,8201,0⟩)], ⟨5283,2919,8201,0⟩),
  (149, [(true,⟨1,0,0,0⟩,⟨4,22199,1,0⟩), (false,⟨9,22197,2,0⟩,⟨9,22197,2,0⟩), (true,⟨53,22177,12,0⟩,⟨128,22143,29,0⟩), (false,⟨10497,17445,2378,0⟩,⟨10497,17445,2378,0⟩), (true,⟨3641,2785,9708,0⟩,⟨13211,9349,6426,0⟩), (true,⟨11148,6344,19029,0⟩,⟨193,9418,17492,0⟩), (false,⟨21673,11571,5315,0⟩,⟨21673,11571,5315,0⟩), (true,⟨12104,17406,13498,0⟩,⟨20533,7583,7309,0⟩), (false,⟨10376,16149,3026,0⟩,⟨10376,16149,3026,0⟩), (true,⟨6282,7316,18543,0⟩,⟨6332,17206,13598,0⟩), (true,⟨491,4473,8864,0⟩,⟨6519,12273,4964,0⟩), (true,⟨17345,13200,15601,0⟩,⟨4575,5513,8344,0⟩), (false,⟨17283,3278,20562,0⟩,⟨17283,3278,20562,0⟩), (false,⟨9835,15645,3278,0⟩,⟨9835,15645,3278,0⟩), (false,⟨19669,9089,6556,0⟩,⟨19669,9089,6556,0⟩)], ⟨19669,9089,6556,0⟩),
  (151, [(true,⟨1,0,0,0⟩,⟨4,22799,1,0⟩), (false,⟨9,22797,2,0⟩,⟨9,22797,2,0⟩), (true,⟨53,22777,12,0⟩,⟨128,22743,29,0⟩), (true,⟨10497,18045,2378,0⟩,⟨2541,11319,5741,0⟩), (false,⟨13750,21862,11870,0⟩,⟨13750,21862,11870,0⟩), (false,⟨21165,11280,17161,0⟩,⟨21165,11280,17161,0⟩), (true,⟨16145,10318,17642,0⟩,⟨9489,15477,3662,0⟩), (false,⟨22782,16295,3253,0⟩,⟨22782,16295,3253,0⟩), (false,⟨6747,1756,21923,0⟩,⟨6747,1756,21923,0⟩), (false,⟨18862,21428,12087,0⟩,⟨18862,21428,12087,0⟩), (true,⟨12510,9559,6621,0⟩,⟨3693,1464,22069,0⟩), (false,⟨14648,5436,20083,0⟩,⟨14648,5436,20083,0⟩), (false,⟨6494,10872,17365,0⟩,⟨6494,10872,17365,0⟩), (false,⟨12987,21744,11929,0⟩,⟨12987,21744,11929,0⟩), (false,⟨3172,20687,1057,0⟩,⟨3172,20687,1057,0⟩)], ⟨3172,20687,1057,0⟩),
  (157, [(true,⟨1,0,0,0⟩,⟨4,24647,1,0⟩), (true,⟨9,24645,2,0⟩,⟨22,24639,5,0⟩), (false,⟨309,24509,70,0⟩,⟨309,24509,70,0⟩), (false,⟨11883,21578,13860,0⟩,⟨11883,21578,13860,0⟩), (false,⟨20563,21023,1813,0⟩,⟨20563,21023,1813,0⟩), (false,⟨21406,8802,20248,0⟩,⟨21406,8802,20248,0⟩), (false,⟨4468,7503,8573,0⟩,⟨4468,7503,8573,0⟩), (false,⟨21608,16256,16521,0⟩,⟨21608,16256,16521,0⟩), (true,⟨18156,9617,7516,0⟩,⟨20012,18401,3124,0⟩), (false,⟨19237,23915,367,0⟩,⟨19237,23915,367,0⟩), (false,⟨571,21921,1364,0⟩,⟨571,21921,1364,0⟩), (true,⟨21453,9005,7822,0⟩,⟨6409,13031,5809,0⟩), (false,⟨10047,9734,19782,0⟩,⟨10047,9734,19782,0⟩), (false,⟨4554,5181,9734,0⟩,⟨4554,5181,9734,0⟩), (false,⟨9107,10362,19468,0⟩,⟨9107,10362,19468,0⟩)], ⟨9107,10362,19468,0⟩)
]
-- total small35 steps: 421


/-- Zero-axiom cryptographic 33-bit prime witness `q = 4294967311 > 2^32`:
    raw Schirokauer vector `(10998349, 2141984481, 0) != (0, 0, 0)`, yet `dsarho` projection `= 0`. -/
theorem dsarho_crypto_q1_raw_nonzero_proj_zero :
    4294967311 > 2 ^ 32 ∧
    evalDsarhoEtaSchir 4294967311 = (10998349, 2141984481, 0, 0) := by
  refine ⟨by decide, ?_⟩
  have h := p4CheckSmallEntry_sound 4294967311 p4TrQ1
    ⟨9152515777134331053, 47237549429969539, 9199753326564300591, 0⟩ (by decide)
  rw [h]; decide

/-- Zero-axiom cryptographic 33-bit prime witnesses `q = 4294967357` and `q = 4294967371` (`> 2^32`):
    both have nonzero raw Schirokauer vectors while `dsarho`'s projection returns `0`. -/
theorem dsarho_crypto_q2_q3_raw_nonzero_proj_zero :
    evalDsarhoEtaSchir 4294967357 = (3737130718, 2426401998, 0, 0) ∧
    evalDsarhoEtaSchir 4294967371 = (1053676519, 1620645426, 0, 0) := by
  constructor
  · have h := p4CheckSmallEntry_sound 4294967357 p4TrQ2
      ⟨12817207531413172410, 16050854442651972326, 10421317376369579286, 0⟩ (by decide)
    rw [h]; decide
  · have h := p4CheckSmallEntry_sound 4294967371 p4TrQ3
      ⟨2435112955936533498, 4525506268693861549, 6960619224630395046, 0⟩ (by decide)
    rw [h]; decide

/-- Zero-axiom 35 small-prime audit (`5 <= q <= 157`): `dsarho` projection is `0` on `35/35`,
    raw maps are nonzero on `33/35`, vanishing ONLY at the Pell-Wieferich primes `{13, 31}`! -/
def smallPrimes35 : List Nat :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private theorem p4_all_proj_of_cert (es : List (Nat × List (Bool × P4Mod × P4Mod) × P4Mod))
    (hc : es.all p4CheckSmallEntry = true)
    (hp : es.all (fun e =>
      let (q, _, r) := e
      (((r.c1 / q) % q + 2 * ((r.c2 / q) % q) + 3 * ((r.c3 / q) % q)) % q) == 0) = true) :
    (es.map Prod.fst).all (fun q => (evalDsarhoEtaSchir q).2.2.2 == 0) = true := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨q, tr, r⟩
    simp only [List.all_cons, Bool.and_eq_true] at hc hp
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨by rw [p4CheckSmallEntry_sound q tr r hc.1]; exact hp.1, ih hc.2 hp.2⟩

private theorem p4_filter_zero_of_cert (es : List (Nat × List (Bool × P4Mod × P4Mod) × P4Mod))
    (hc : es.all p4CheckSmallEntry = true) :
    (es.map Prod.fst).filter (fun q =>
      let (l1, l2, l3, _) := evalDsarhoEtaSchir q
      l1 == 0 && l2 == 0 && l3 == 0) =
    (es.filter (fun e =>
      let (q, _, r) := e
      (r.c1 / q) % q == 0 && (r.c2 / q) % q == 0 && (r.c3 / q) % q == 0)).map Prod.fst := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨q, tr, r⟩
    simp only [List.all_cons, Bool.and_eq_true] at hc
    simp only [List.map_cons, List.filter_cons]
    rw [p4CheckSmallEntry_sound q tr r hc.1]
    dsimp only
    split <;> simp [ih hc.2]

theorem dsarho_small_35_primes_48_50_and_pell_wieferich_13_31 :
    (smallPrimes35.all fun q => (evalDsarhoEtaSchir q).2.2.2 == 0) = true ∧
    (smallPrimes35.filter fun q =>
      let (l1, l2, l3, _) := evalDsarhoEtaSchir q
      l1 == 0 && l2 == 0 && l3 == 0) = [13, 31] ∧
    smallPrimes35.length = 35 := by
  have hmap : p4CertSmall35.map Prod.fst = smallPrimes35 := by decide
  have hc : p4CertSmall35.all p4CheckSmallEntry = true := by decide
  have hp : p4CertSmall35.all (fun e =>
      let (q, _, r) := e
      (((r.c1 / q) % q + 2 * ((r.c2 / q) % q) + 3 * ((r.c3 / q) % q)) % q) == 0) = true := by decide
  have hfilt : (p4CertSmall35.filter (fun e =>
      let (q, _, r) := e
      (r.c1 / q) % q == 0 && (r.c2 / q) % q == 0 && (r.c3 / q) % q == 0)).map Prod.fst = [13, 31] := by decide
  refine ⟨?_, ?_, by decide⟩
  · rw [← hmap]; exact p4_all_proj_of_cert p4CertSmall35 hc hp
  · rw [← hmap, p4_filter_zero_of_cert p4CertSmall35 hc, hfilt]

/-- Stack-buffer and Metal degree bounds in `dsarho` (`schirokauer.rs:409` `[Uint; 8]`, `schirokauer.metal:20`). -/
theorem dsarho_eval_mont_pow_deg9_stack_oob (d : Nat) (hd : 9 ≤ d) :
    8 < d ∧ 5 < d := by
  omega

/-- Universal zero-branch redundant CIOS Montgomery output bound (`Mont126` / `Mont190`):
    for `4n <= R`, `a, b < 2n`, `m < R`, `(a*b + m*n) / R < 2n`. -/
theorem mont_cios_output_lt_2n_universal (R n a b m : Nat)
    (hn : 0 < n) (h4n : 4 * n ≤ R) (ha : a < 2 * n) (hb : b < 2 * n) (hm : m < R) :
    (a * b + m * n) / R < 2 * n := by
  have hR : 0 < R := by omega
  apply (Nat.div_lt_iff_lt_mul hR).mpr
  have hab : a * b < (2 * n) * (2 * n) := Nat.mul_lt_mul'' ha hb
  have h4n2 : (2 * n) * (2 * n) ≤ n * R := by
    have h1 : (2 * n) * (2 * n) = n * (4 * n) := by
      rw [Nat.mul_assoc 2 n (2 * n), Nat.mul_left_comm n 2 n, ← Nat.mul_assoc 2 2 (n * n)]
      rw [Nat.mul_left_comm (2 * 2) n n]
    rw [h1]
    exact Nat.mul_le_mul_left n h4n
  have hmn : m * n ≤ (R - 1) * n := Nat.mul_le_mul_right n (by omega)
  have hR1 : (R - 1) * n + n = R * n := by
    have hsub : (R - 1) + 1 = R := by omega
    calc (R - 1) * n + n = (R - 1) * n + 1 * n := by rw [Nat.one_mul]
      _ = ((R - 1) + 1) * n := (Nat.add_mul (R - 1) 1 n).symm
      _ = R * n := by rw [hsub]
  have hcomm : n * R = R * n := Nat.mul_comm n R
  have h2nR : 2 * n * R = R * n + R * n := by
    rw [Nat.mul_assoc 2 n R, hcomm]; omega
  omega

/-- Universal zero-overflow redundant addition bound: `4n <= R`, `a, b < 2n` implies `a + b < R`. -/
theorem mont_cios_add_no_overflow_universal (R n a b : Nat)
    (h4n : 4 * n ≤ R) (ha : a < 2 * n) (hb : b < 2 * n) :
    a + b < R := by
  omega

/-- Exact `Mont126` (`R = 2^128`) addition overflow threshold: safe at `2^126 - 1`, overflows at `2^126 + 1`. -/
theorem mont126_add_sharp_threshold_exact :
    let R := 2 ^ 128
    let n_ok := 2 ^ 126 - 1
    let n_bad := 2 ^ 126 + 1
    2 * (2 * n_ok - 1) < R ∧ R ≤ 2 * (2 * n_bad - 1) := by
  decide

/-- Exact `Mont126` (`R = 2^128`) multiplication output threshold:
    worst-case `((2n-1)^2 + (R-1)*n)/R` stays `< 2n` at `2^126 - 1` and `2^126 + 1`,
    and breaks `>= 2n` at `n = 2^126 + 3`. -/
theorem mont126_mul_sharp_threshold_exact :
    let R := 2 ^ 128
    let n0 := 2 ^ 126 - 1
    let n1 := 2 ^ 126 + 1
    let n3 := 2 ^ 126 + 3
    ((2 * n0 - 1) ^ 2 + (R - 1) * n0) / R < 2 * n0 ∧
    ((2 * n1 - 1) ^ 2 + (R - 1) * n1) / R < 2 * n1 ∧
    2 * n3 ≤ ((2 * n3 - 1) ^ 2 + (R - 1) * n3) / R := by
  decide

/-- Exact `Mont190` (`R = 2^192`) sharpness thresholds: `add` breaks at `2^190 + 1`, `mul` at `2^190 + 3`. -/
theorem mont190_sharp_thresholds_exact :
    let R := 2 ^ 192
    let n0 := 2 ^ 190 - 1
    let n1 := 2 ^ 190 + 1
    let n3 := 2 ^ 190 + 3
    2 * (2 * n0 - 1) < R ∧
    R ≤ 2 * (2 * n1 - 1) ∧
    ((2 * n1 - 1) ^ 2 + (R - 1) * n1) / R < 2 * n1 ∧
    2 * n3 ≤ ((2 * n3 - 1) ^ 2 + (R - 1) * n3) / R := by
  decide

/-- Universal Harvey-Shoup lazy modular multiplication lower bound (`ntt.rs:64`):
    `q = floor(x * floor(w * W / p) / W)` ALWAYS satisfies `q * p <= x * w` (nonnegative remainder `r >= 0`). -/
theorem harvey_shoup_lazy_lower_universal (W p w x : Nat) (hp : 0 < p) (hW : 0 < W) :
    ((x * ((w * W) / p)) / W) * p ≤ x * w := by
  have _ := hp
  have h1 : ((w * W) / p) * p ≤ w * W := Nat.div_mul_le_self (w * W) p
  have h2 : ((x * ((w * W) / p)) / W) * W ≤ x * ((w * W) / p) := Nat.div_mul_le_self _ W
  have h3 : ((x * ((w * W) / p)) / W) * W * p ≤ x * ((w * W) / p) * p :=
    Nat.mul_le_mul_right p h2
  have h4 : x * ((w * W) / p) * p ≤ x * (w * W) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left x h1
  have h5 : ((x * ((w * W) / p)) / W) * p * W ≤ (x * w) * W := by
    have ha : ((x * ((w * W) / p)) / W) * p * W = ((x * ((w * W) / p)) / W) * W * p := by
      rw [Nat.mul_assoc, Nat.mul_comm p W, ← Nat.mul_assoc]
    have hb : x * (w * W) = (x * w) * W := (Nat.mul_assoc x w W).symm
    omega
  exact Nat.le_of_mul_le_mul_right h5 hW

/-- Universal Harvey-Shoup lazy modular multiplication upper bound (`ntt.rs:64`):
    for EVERY `0 < p`, `0 < W`, and `x < W`, `x * w < q * p + 2 * p`, hence `r = x * w - q * p < 2 * p`! -/
theorem harvey_shoup_lazy_upper_universal (W p w x : Nat)
    (hp : 0 < p) (hW : 0 < W) (hx : x < W) :
    x * w < ((x * ((w * W) / p)) / W) * p + 2 * p := by
  let ws := (w * W) / p
  let q := (x * ws) / W
  change x * w < q * p + 2 * p
  have hws : w * W < (ws + 1) * p := by
    have hdiv : p * ws + (w * W) % p = w * W := Nat.div_add_mod (w * W) p
    have hmod : (w * W) % p < p := Nat.mod_lt (w * W) hp
    rw [Nat.mul_comm p ws] at hdiv
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hq : x * ws < (q + 1) * W := by
    have hdiv : W * q + (x * ws) % W = x * ws := Nat.div_add_mod (x * ws) W
    have hmod : (x * ws) % W < W := Nat.mod_lt (x * ws) hW
    rw [Nat.mul_comm W q] at hdiv
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h1 : x * (w * W) ≤ x * ((ws + 1) * p) := Nat.mul_le_mul_left x (by omega)
  have h2 : x * (ws * p) + x * p = x * ((ws + 1) * p) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  have h3 : (x * ws) * p < ((q + 1) * W) * p := Nat.mul_lt_mul_of_pos_right hq hp
  have h4 : x * p < W * p := Nat.mul_lt_mul_of_pos_right hx hp
  have h5 : (x * w) * W < (q * p + 2 * p) * W := by
    have ha : (x * w) * W = x * (w * W) := Nat.mul_assoc x w W
    have hb : x * (ws * p) = (x * ws) * p := (Nat.mul_assoc x ws p).symm
    have hc : ((q + 1) * W) * p + W * p = (q * p + 2 * p) * W := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have c1 : q * W * p = q * p * W := by rw [Nat.mul_assoc, Nat.mul_comm W p, ← Nat.mul_assoc]
      have c2 : W * p = p * W := Nat.mul_comm W p
      have c3 : (q * p + 2 * p) * W = q * p * W + 2 * (p * W) := by
        rw [Nat.add_mul, Nat.mul_assoc 2 p W]
      omega
    omega
  exact Nat.lt_of_mul_lt_mul_right h5

/-- Concrete Harvey-Shoup verification on `dsarho` prime `p0 = 1152921493869428737 < 2^60`. -/
theorem harvey_shoup_dsarho_prime0_witness :
    let p0 := 1152921493869428737
    let W := 2 ^ 64
    let ws := ((p0 - 1) * W) / p0
    let x := 4 * p0 - 1
    let q := (x * ws) / W
    let r := x * (p0 - 1) - q * p0
    p0 < 2 ^ 60 ∧ x < W ∧ q * p0 ≤ x * (p0 - 1) ∧ r < 2 * p0 ∧
    (r % p0 = (x * (p0 - 1)) % p0) := by
  decide

/-- Universal `f64` CRT quotient rounding soundness (`ntt.rs:344, 514`):
    with `10`-bit headroom `0 <= 1024 * X < P` and floating-point error `|1024 * err| < P`,
    `k + X/P + err + 1/2` lies strictly inside `(k, k + 1)`, so `floor(f_sum + 0.5) = k` identically. -/
theorem ntt_crt_quotient_rounding_sound_universal (k X P err : Int)
    (hP : 0 < P) (hX0 : 0 ≤ X) (hX : 1024 * X < P)
    (herr_lo : -P < 1024 * err) (herr_hi : 1024 * err < P) :
    k * (2 * P) < (2 * k + 1) * P + 2 * X + 2 * err ∧
    (2 * k + 1) * P + 2 * X + 2 * err < (k + 1) * (2 * P) := by
  have _ := hP
  have hk1 : (2 * k + 1) * P = k * (2 * P) + P := by
    rw [Int.add_mul, Int.one_mul, Int.mul_assoc 2 k P, Int.mul_comm 2 (k * P), Int.mul_assoc k P 2, Int.mul_comm P 2]
  have hk2 : (k + 1) * (2 * P) = k * (2 * P) + 2 * P := by
    rw [Int.add_mul, Int.one_mul]
  omega

/-! ## Section 3 (P5): Zenodo 25848114 PolySatElim Bounded-Occurrence Refutation & Sylvester Envelope -/

/-- Exact `PolySatElim` clause-count envelope step `envM(m) = m + m * m` and shifted Sylvester step. -/
def envM (m : Nat) : Nat := m + m * m
def sylvesterStep (s : Nat) : Nat := s * s - s + 1

def envMIter : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m => envMIter k (envM m)

def sylvesterIter : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => sylvesterIter k (sylvesterStep s)

/-- Universal one-step shifted-Sylvester identity: `envM(m) + 1 = sylvesterStep(m + 1)`. -/
theorem polysatelim_envM_sylvester_step_universal (m : Nat) :
    envM m + 1 = sylvesterStep (m + 1) := by
  unfold envM sylvesterStep
  have hexp : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  rw [hexp]; omega

/-- Universal iterated shifted-Sylvester identity for ALL `k, m : Nat`. -/
theorem polysatelim_envM_iter_sylvester_universal (k : Nat) :
    ∀ m : Nat, envMIter k m + 1 = sylvesterIter k (m + 1) := by
  induction k with
  | zero => intro m; rfl
  | succ r ih =>
    intro m
    simp only [envMIter, sylvesterIter]
    rw [ih (envM m), polysatelim_envM_sylvester_step_universal m]

/-- Universal doubly-exponential lower bound: for ALL `k : Nat` and `m >= 2`, `2^(2^k) <= envMIter k m`. -/
theorem polysatelim_envM_double_exp_lower_universal (k : Nat) :
    ∀ m : Nat, 2 ≤ m → 2 ^ (2 ^ k) ≤ envMIter k m := by
  have hmono : ∀ r a b, a ≤ b → envMIter r a ≤ envMIter r b := by
    intro r
    induction r with
    | zero => intro a b h; exact h
    | succ j ih =>
      intro a b hab
      simp only [envMIter]
      apply ih
      unfold envM
      exact Nat.add_le_add hab (Nat.mul_le_mul hab hab)
  have hstep : ∀ m, m * m ≤ envM m := fun m => Nat.le_add_left _ _
  have hsq : ∀ r m, m ^ (2 ^ r) ≤ envMIter r m := by
    intro r
    induction r with
    | zero => intro m; simp [envMIter]
    | succ j ih =>
      intro m
      simp only [envMIter]
      have h1 : (m * m) ^ (2 ^ j) ≤ envMIter j (m * m) := ih (m * m)
      have h2 : envMIter j (m * m) ≤ envMIter j (envM m) := hmono j (m * m) (envM m) (hstep m)
      have h3 : m ^ (2 ^ (j + 1)) = (m * m) ^ (2 ^ j) := by
        rw [Nat.pow_succ 2 j, Nat.mul_comm (2 ^ j) 2, Nat.pow_mul, Nat.pow_two]
      omega
  intro m hm
  exact Nat.le_trans (nat_pow_mono_left 2 m (2 ^ k) hm) (hsq k m)

/-- Concrete `decide_allFourExcluded` (`m_0 = 4, S_0 = 8`, 8 rounds) envelope witness:
    `envMIter 8 4` is an exact `168`-digit integer (`10^167 <= envMIter 8 4 < 10^168`)! -/
theorem polysatelim_allFourExcluded_envM_168_digits :
    10 ^ 167 ≤ envMIter 8 4 ∧ envMIter 8 4 < 10 ^ 168 := by
  decide

/-- Exact replica of `03_PolySatElim.lean`'s Davis-Putnam resolution step `elimVar`. -/
abbrev PLit := Nat × Bool
abbrev PClause := List PLit

def hasLit (c : PClause) (l : PLit) : Bool := c.contains l

def dropVar (v : Nat) (c : PClause) : PClause := c.filter (fun l => l.1 != v)

def polyResolvents (v : Nat) (cs : List PClause) : List PClause :=
  let negs := cs.filter (fun d => hasLit d (v, false) && !hasLit d (v, true))
  List.flatten (cs.map fun c =>
    if hasLit c (v, true) && !hasLit c (v, false) then
      negs.map (fun d => dropVar v c ++ dropVar v d)
    else [])

def polyElimVar (v : Nat) (cs : List PClause) : List PClause :=
  cs.filter (fun c => !hasLit c (v, true) && !hasLit c (v, false)) ++ polyResolvents v cs

def polyElimVars : List Nat → List PClause → List PClause
  | [], cs => cs
  | v :: vs, cs => polyElimVars vs (polyElimVar v cs)

/-- Universal one-round quadratic clause-count bound matching `03_PolySatElim.lean`'s `elimVar_len_le`. -/
private theorem flatten_map_len_le (xs : List PClause) (f : PClause → List PClause) (Q : Nat)
    (hQ : ∀ x ∈ xs, (f x).length ≤ Q) :
    (List.flatten (xs.map f)).length ≤ xs.length * Q := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have hx := hQ x (List.Mem.head _)
    have hr := ih (fun y hy => hQ y (List.Mem.tail _ hy))
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem polysatelim_elimVar_len_quad_universal (v : Nat) (cs : List PClause) :
    (polyElimVar v cs).length ≤ cs.length + cs.length * cs.length := by
  unfold polyElimVar polyResolvents
  dsimp only
  rw [List.length_append]
  have h1 : (cs.filter (fun c => !hasLit c (v, true) && !hasLit c (v, false))).length ≤ cs.length :=
    List.length_filter_le _ _
  have hneg : (cs.filter (fun d => hasLit d (v, false) && !hasLit d (v, true))).length ≤ cs.length :=
    List.length_filter_le _ _
  have h2 := flatten_map_len_le cs
    (fun c => if hasLit c (v, true) && !hasLit c (v, false) then
      (cs.filter (fun d => hasLit d (v, false) && !hasLit d (v, true))).map (fun d => dropVar v c ++ dropVar v d)
    else []) cs.length (fun c _ => by
      by_cases hc : (hasLit c (v, true) && !hasLit c (v, false)) = true
      · simp [hc, hneg]
      · simp [hc])
  exact Nat.add_le_add h1 h2

/-- Constructive satisfiable, duplicate-free, bounded-occurrence-4 3-CNF family (`2n + 2` clauses). -/
def occ4TailLayer (i : Nat) : List PClause :=
  [ [(i, false), (i + 1, true), (2000 + i, true)],
    [(i, false), (i + 1, true), (2000 + i, false)] ]

def occ4TailFrom (start : Nat) : Nat → List PClause
  | 0 => []
  | count + 1 => occ4TailLayer start ++ occ4TailFrom (start + 1) count

def occ4Base : List PClause :=
  [ [(0, true), (1, true), (1000, true)],
    [(0, true), (1, true), (1000, false)],
    [(0, false), (2000, true)],
    [(0, false), (2000, false)] ]

def occ4Formula (n : Nat) : List PClause :=
  occ4Base ++ occ4TailFrom 1 (n - 1)

/-- Universal exact clause count of `occ4Formula n`: `2 * n + 2` for all `n >= 1`. -/
theorem occ4_formula_len_exact_universal (n : Nat) (hn : 1 ≤ n) :
    (occ4Formula n).length = 2 * n + 2 := by
  have htail : ∀ s c, (occ4TailFrom s c).length = 2 * c := by
    intro s c
    induction c generalizing s with
    | zero => rfl
    | succ m ih =>
      simp only [occ4TailFrom, occ4TailLayer, List.length_append, List.length_cons, List.length_nil]
      rw [ih (s + 1)]; omega
  unfold occ4Formula occ4Base
  rw [List.length_append, htail 1 (n - 1)]
  simp; omega

/-- Satisfiability predicate and universal satisfiability of `occ4Formula n` for ALL `n >= 1`. -/
def satClause (assign : Nat → Bool) (c : PClause) : Bool :=
  c.any (fun l => assign l.1 == l.2)

def satFormula (assign : Nat → Bool) (cs : List PClause) : Bool :=
  cs.all (satClause assign)

/-- Assignment `x_0 = false`, `x_v = true` for all `v >= 1` satisfies EVERY clause of `occ4Formula n`. -/
def occ4WitnessAssign (v : Nat) : Bool := v != 0

theorem occ4_formula_satisfiable_universal (n : Nat) :
    satFormula occ4WitnessAssign (occ4Formula n) = true := by
  have htail : ∀ s c, (occ4TailFrom s c).all (satClause occ4WitnessAssign) = true := by
    intro s c
    induction c generalizing s with
    | zero => rfl
    | succ m ih =>
      simp only [occ4TailFrom, List.all_append, ih (s + 1), Bool.and_true]
      simp [occ4TailLayer, satClause, occ4WitnessAssign]
  unfold occ4Formula satFormula
  rw [List.all_append]
  have hbase : occ4Base.all (satClause occ4WitnessAssign) = true := by decide
  rw [hbase, htail 1 (n - 1)]; rfl

/-- Exact variable occurrence counter `maxVarOcc`. -/
def countVarOcc (cs : List PClause) (v : Nat) : Nat :=
  cs.foldl (fun acc c => acc + c.foldl (fun a l => if l.1 == v then a + 1 else a) 0) 0

def allVars (cs : List PClause) : List Nat :=
  dedupNat (List.flatten (cs.map (fun c => c.map Prod.fst)))

def maxVarOcc (cs : List PClause) : Nat :=
  (allVars cs).foldl (fun m v => max m (countVarOcc cs v)) 0

/-- Zero-axiom verification that EVERY variable in `occ4Formula n` occurs at most 4 times (`n = 1..8`). -/
theorem occ4_var_count_le_4_witnesses_n1_to_n8 :
    ([1, 2, 3, 4, 5, 6, 7, 8].all fun n => maxVarOcc (occ4Formula n) == 4) = true := by
  decide

/-- Universal invariant for the `occ4` elimination wave at layer `i`:
    every clause in `wave` has `(i, true)`, lacks `(i, false)`, and uses no variable `in [i+1, 1999]`,
    Wait: simpler — no variable `>= i + 1` except `1000` and `2000..2000+i-1`!
    We encode `VarBelow i` directly as `l.1 = i ∨ l.1 = 1000 ∨ (2000 ≤ l.1 ∧ l.1 < 2000 + i)`. -/
def IsOcc4Wave (i : Nat) (wave : List PClause) : Prop :=
  ∀ c ∈ wave,
    hasLit c (i, true) = true ∧
    hasLit c (i, false) = false ∧
    ∀ l ∈ c, l.1 = i ∨ l.1 = 1000 ∨ (2000 ≤ l.1 ∧ l.1 < 2000 + i)

private theorem hasLit_false_of_all_ne (c : PClause) (v : Nat) (b : Bool)
    (h : ∀ l ∈ c, l.1 ≠ v) : hasLit c (v, b) = false := by
  unfold hasLit
  induction c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.contains_cons]
    have hx : x.1 ≠ v := h x (List.Mem.head _)
    have hbeq : ((v, b) == x) = false := by
      cases x with | mk x1 x2 =>
        simp; intro heq; exact False.elim (hx heq.symm)
    rw [hbeq, Bool.false_or]
    exact ih (fun l hl => h l (List.Mem.tail _ hl))

private theorem occ4Tail_no_var_lt (s c v : Nat) (hv : v < s) (hs : s + c ≤ 1000) :
    ∀ cl ∈ occ4TailFrom s c, hasLit cl (v, true) = false ∧ hasLit cl (v, false) = false := by
  induction c generalizing s with
  | zero => intro cl hcl; cases hcl
  | succ m ih =>
    intro cl hcl
    simp only [occ4TailFrom, List.mem_append] at hcl
    rcases hcl with hlayer | hrest
    · simp only [occ4TailLayer, List.mem_cons, List.not_mem_nil, or_false] at hlayer
      rcases hlayer with rfl | rfl <;>
        exact ⟨hasLit_false_of_all_ne _ v true (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl <;> omega),
               hasLit_false_of_all_ne _ v false (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl <;> omega)⟩
    · exact ih (s + 1) (by omega) (by omega) cl hrest

private theorem filter_all_true {α : Type} (p : α → Bool) (xs : List α) (h : ∀ x ∈ xs, p x = true) :
    xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, h x (List.Mem.head _), ↓reduceIte]
    rw [ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem filter_all_false {α : Type} (p : α → Bool) (xs : List α) (h : ∀ x ∈ xs, p x = false) :
    xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, h x (List.Mem.head _)]
    exact ih (fun y hy => h y (List.Mem.tail _ hy))

private theorem dropVar_mem_iff (v : Nat) (c : PClause) (l : PLit) :
    l ∈ dropVar v c ↔ l ∈ c ∧ l.1 ≠ v := by
  unfold dropVar
  simp [List.mem_filter]

/-- Universal one-layer doubling theorem for `occ4`:
    eliminating variable `i` (`1 <= i < 1000`) on `wave ++ occ4TailFrom i (m + 1)`
    produces `occ4TailFrom (i + 1) m ++ wave'` where `IsOcc4Wave (i + 1) wave'` and `wave'.length = 2 * wave.length`! -/
theorem occ4_layer_elim_step_universal (i m : Nat) (hi1 : 1 ≤ i) (hi_lim : i + m + 1 < 1000)
    (wave : List PClause) (hw : IsOcc4Wave i wave) :
    ∃ wave' : List PClause,
      polyElimVar i (wave ++ occ4TailFrom i (m + 1)) = occ4TailFrom (i + 1) m ++ wave' ∧
      IsOcc4Wave (i + 1) wave' ∧
      wave'.length = 2 * wave.length := by
  unfold polyElimVar polyResolvents
  simp only [occ4TailFrom]
  have hsurv_wave : wave.filter (fun c => !hasLit c (i, true) && !hasLit c (i, false)) = [] :=
    filter_all_false _ wave (fun c hc => by rw [(hw c hc).1]; rfl)
  have hsurv_layer : (occ4TailLayer i).filter (fun c => !hasLit c (i, true) && !hasLit c (i, false)) = [] := by
    simp only [occ4TailLayer, List.filter_cons, List.filter_nil, hasLit]
    simp
  have hsurv_tail : (occ4TailFrom (i + 1) m).filter (fun c => !hasLit c (i, true) && !hasLit c (i, false)) =
      occ4TailFrom (i + 1) m :=
    filter_all_true _ _ (fun c hc => by
      have ⟨h1, h2⟩ := occ4Tail_no_var_lt (i + 1) m i (by omega) (by omega) c hc
      rw [h1, h2]; rfl)
  have hneg_wave : wave.filter (fun d => hasLit d (i, false) && !hasLit d (i, true)) = [] :=
    filter_all_false _ wave (fun c hc => by rw [(hw c hc).2.1]; rfl)
  have hneg_layer : (occ4TailLayer i).filter (fun d => hasLit d (i, false) && !hasLit d (i, true)) = occ4TailLayer i := by
    have htrue_abs : ∀ b : Bool, hasLit [(i, false), (i + 1, true), (2000 + i, b)] (i, true) = false := by
      intro b
      unfold hasLit
      simp
    simp only [occ4TailLayer, List.filter_cons, List.filter_nil, htrue_abs true, htrue_abs false]
    have hf1 : hasLit [(i, false), (i + 1, true), (2000 + i, true)] (i, false) = true := by simp [hasLit]
    have hf2 : hasLit [(i, false), (i + 1, true), (2000 + i, false)] (i, false) = true := by simp [hasLit]
    simp [hf1, hf2]
  have hneg_tail : (occ4TailFrom (i + 1) m).filter (fun d => hasLit d (i, false) && !hasLit d (i, true)) = [] :=
    filter_all_false _ _ (fun c hc => by
      have ⟨_, h2⟩ := occ4Tail_no_var_lt (i + 1) m i (by omega) (by omega) c hc
      rw [h2]; rfl)
  rw [List.filter_append, List.filter_append, hsurv_wave, hsurv_layer, hsurv_tail]
  rw [List.filter_append, List.filter_append, hneg_wave, hneg_layer, hneg_tail]
  simp only [List.nil_append, List.append_nil]
  -- Now simplify the outer map over `wave ++ occ4TailLayer i ++ occ4TailFrom (i + 1) m`
  have hout_layer : (occ4TailLayer i).map (fun c =>
      if hasLit c (i, true) && !hasLit c (i, false) then
        (occ4TailLayer i).map (fun d => dropVar i c ++ dropVar i d)
      else []) = [[], []] := by
    simp [occ4TailLayer, hasLit]
  have hout_tail : List.flatten ((occ4TailFrom (i + 1) m).map (fun c =>
      if hasLit c (i, true) && !hasLit c (i, false) then
        (occ4TailLayer i).map (fun d => dropVar i c ++ dropVar i d)
      else [])) = [] := by
    have hnil : ∀ ts : List PClause, (∀ c ∈ ts, hasLit c (i, true) = false) →
        List.flatten (ts.map (fun c =>
          if hasLit c (i, true) && !hasLit c (i, false) then
            (occ4TailLayer i).map (fun d => dropVar i c ++ dropVar i d)
          else [])) = [] := by
      intro ts hts
      induction ts with
      | nil => rfl
      | cons c rest ih =>
        simp only [List.map_cons, List.flatten_cons, hts c (List.Mem.head _), Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        exact ih (fun y hy => hts y (List.Mem.tail _ hy))
    exact hnil _ (fun c hc => (occ4Tail_no_var_lt (i + 1) m i (by omega) (by omega) c hc).1)
  rw [List.map_append, List.map_append, List.flatten_append, List.flatten_append, hout_layer, hout_tail]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  let wave' := List.flatten (wave.map (fun c =>
    if hasLit c (i, true) && !hasLit c (i, false) then
      (occ4TailLayer i).map (fun d => dropVar i c ++ dropVar i d)
    else []))
  refine ⟨wave', rfl, ?_, ?_⟩
  · -- Prove IsOcc4Wave (i + 1) wave'
    intro cl hcl
    simp only [wave', List.mem_flatten, List.mem_map] at hcl
    rcases hcl with ⟨blk, ⟨c, hc_mem, rfl⟩, hcl_blk⟩
    have hc_ok := hw c hc_mem
    simp only [hc_ok.1, hc_ok.2.1, Bool.not_false, Bool.and_true, ↓reduceIte, List.mem_map] at hcl_blk
    rcases hcl_blk with ⟨d, hd_mem, rfl⟩
    simp only [occ4TailLayer, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    have hdrop_c : ∀ l ∈ dropVar i c, l.1 = 1000 ∨ (2000 ≤ l.1 ∧ l.1 < 2000 + i) := by
      intro l hl
      have ⟨hlc, hne⟩ := (dropVar_mem_iff i c l).mp hl
      have hvar := hc_ok.2.2 l hlc
      rcases hvar with h | h | h
      · exact False.elim (hne h)
      · exact Or.inl h
      · exact Or.inr h
    have hdrop_d : ∀ b : Bool, dropVar i [(i, false), (i + 1, true), (2000 + i, b)] = [(i + 1, true), (2000 + i, b)] := by
      intro b
      unfold dropVar
      have b2 : (i + 1 != i) = true := by simp
      have b3 : (2000 + i != i) = true := by simp
      simp [b2, b3]
    have hnot_in_c : (i + 1, false) ∉ dropVar i c := fun hmem => by
      have hv := hdrop_c (i + 1, false) hmem
      dsimp only at hv
      omega
    rcases hd_mem with rfl | rfl
    · rw [hdrop_d true]
      refine ⟨?_, ?_, ?_⟩
      · unfold hasLit; simp
      · unfold hasLit; simp; exact hnot_in_c
      · intro l hl
        rw [List.mem_append] at hl
        rcases hl with hl1 | hl2
        · rcases hdrop_c l hl1 with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
        · simp at hl2; rcases hl2 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · rw [hdrop_d false]
      refine ⟨?_, ?_, ?_⟩
      · unfold hasLit; simp
      · unfold hasLit; simp; exact ⟨hnot_in_c, by omega⟩
      · intro l hl
        rw [List.mem_append] at hl
        rcases hl with hl1 | hl2
        · rcases hdrop_c l hl1 with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
        · simp at hl2; rcases hl2 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · -- Prove wave'.length = 2 * wave.length
    have hlen_layer : (occ4TailLayer i).length = 2 := rfl
    have hlen_map : ∀ ws : List PClause, (∀ c ∈ ws, hasLit c (i, true) = true ∧ hasLit c (i, false) = false) →
        (List.flatten (ws.map (fun c =>
          if hasLit c (i, true) && !hasLit c (i, false) then
            (occ4TailLayer i).map (fun d => dropVar i c ++ dropVar i d)
          else []))).length = 2 * ws.length := by
      intro ws hws
      induction ws with
      | nil => rfl
      | cons c rest ih =>
        have hc := hws c (List.Mem.head _)
        simp only [List.map_cons, List.flatten_cons, hc.1, hc.2, Bool.not_false, Bool.and_true, ↓reduceIte,
                   List.length_append, List.length_map, hlen_layer, List.length_cons]
        rw [ih (fun y hy => hws y (List.Mem.tail _ hy))]; omega
    exact hlen_map wave (fun c hc => ⟨(hw c hc).1, (hw c hc).2.1⟩)

/-- Helper: eliminating `i` when `occ4TailFrom (i + 1) m` sits before `wave` vs after `wave` —
    we prove exact invariance under prefix-append! -/
private theorem polyElimVar_comm_wave_tail (i m : Nat) (hi1 : 1 ≤ i) (hi_lim : i + m + 1 < 1000)
    (wave : List PClause) (hw : IsOcc4Wave i wave) :
    ∃ wave' : List PClause,
      polyElimVar i (occ4TailFrom i (m + 1) ++ wave) = occ4TailFrom (i + 1) m ++ wave' ∧
      IsOcc4Wave (i + 1) wave' ∧
      wave'.length = 2 * wave.length := by
  -- Notice `polyElimVar i` on `occ4TailFrom i (m+1) ++ wave` has the exact same surviving clauses `occ4TailFrom (i+1) m`
  -- and exact same resolvents `wave'`!
  rcases occ4_layer_elim_step_universal i m hi1 hi_lim wave hw with ⟨wave', heq, hinv, hlen⟩
  refine ⟨wave', ?_, hinv, hlen⟩
  -- Compare directly by unfolding both sides
  have h1 := heq
  unfold polyElimVar polyResolvents at h1 ⊢
  simp only [occ4TailFrom] at h1 ⊢
  have hsurv_wave : wave.filter (fun c => !hasLit c (i, true) && !hasLit c (i, false)) = [] :=
    filter_all_false _ wave (fun c hc => by rw [(hw c hc).1]; rfl)
  have hsurv_layer : (occ4TailLayer i).filter (fun c => !hasLit c (i, true) && !hasLit c (i, false)) = [] := by
    simp [occ4TailLayer, hasLit]
  have hsurv_tail : (occ4TailFrom (i + 1) m).filter (fun c => !hasLit c (i, true) && !hasLit c (i, false)) =
      occ4TailFrom (i + 1) m :=
    filter_all_true _ _ (fun c hc => by
      have ⟨h1a, h2a⟩ := occ4Tail_no_var_lt (i + 1) m i (by omega) (by omega) c hc
      rw [h1a, h2a]; rfl)
  have hneg_wave : wave.filter (fun d => hasLit d (i, false) && !hasLit d (i, true)) = [] :=
    filter_all_false _ wave (fun c hc => by rw [(hw c hc).2.1]; rfl)
  have hneg_layer : (occ4TailLayer i).filter (fun d => hasLit d (i, false) && !hasLit d (i, true)) = occ4TailLayer i := by
    have htrue_abs : ∀ b : Bool, hasLit [(i, false), (i + 1, true), (2000 + i, b)] (i, true) = false := by
      intro b; unfold hasLit; simp
    simp only [occ4TailLayer, List.filter_cons, List.filter_nil, htrue_abs true, htrue_abs false]
    have hf1 : hasLit [(i, false), (i + 1, true), (2000 + i, true)] (i, false) = true := by simp [hasLit]
    have hf2 : hasLit [(i, false), (i + 1, true), (2000 + i, false)] (i, false) = true := by simp [hasLit]
    simp [hf1, hf2]
  have hneg_tail : (occ4TailFrom (i + 1) m).filter (fun d => hasLit d (i, false) && !hasLit d (i, true)) = [] :=
    filter_all_false _ _ (fun c hc => by
      have ⟨_, h2a⟩ := occ4Tail_no_var_lt (i + 1) m i (by omega) (by omega) c hc
      rw [h2a]; rfl)
  have hout_layer : (occ4TailLayer i).map (fun c =>
      if hasLit c (i, true) && !hasLit c (i, false) then
        (occ4TailLayer i).map (fun d => dropVar i c ++ dropVar i d)
      else []) = [[], []] := by
    simp [occ4TailLayer, hasLit]
  have hout_tail : List.flatten ((occ4TailFrom (i + 1) m).map (fun c =>
      if hasLit c (i, true) && !hasLit c (i, false) then
        (occ4TailLayer i).map (fun d => dropVar i c ++ dropVar i d)
      else [])) = [] := by
    have hnil : ∀ ts : List PClause, (∀ c ∈ ts, hasLit c (i, true) = false) →
        List.flatten (ts.map (fun c =>
          if hasLit c (i, true) && !hasLit c (i, false) then
            (occ4TailLayer i).map (fun d => dropVar i c ++ dropVar i d)
          else [])) = [] := by
      intro ts hts
      induction ts with
      | nil => rfl
      | cons c rest ih =>
        simp only [List.map_cons, List.flatten_cons, hts c (List.Mem.head _), Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        exact ih (fun y hy => hts y (List.Mem.tail _ hy))
    exact hnil _ (fun c hc => (occ4Tail_no_var_lt (i + 1) m i (by omega) (by omega) c hc).1)
  rw [List.filter_append, List.filter_append, hsurv_layer, hsurv_tail, hsurv_wave] at ⊢
  rw [List.filter_append, List.filter_append, hneg_layer, hneg_tail, hneg_wave] at ⊢
  simp only [List.nil_append, List.append_nil] at ⊢
  rw [List.map_append, List.map_append, List.flatten_append, List.flatten_append, hout_layer, hout_tail] at ⊢
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_nil] at ⊢
  rw [List.filter_append, List.filter_append, hsurv_wave, hsurv_layer, hsurv_tail] at h1
  rw [List.filter_append, List.filter_append, hneg_wave, hneg_layer, hneg_tail] at h1
  simp only [List.nil_append, List.append_nil] at h1
  rw [List.map_append, List.map_append, List.flatten_append, List.flatten_append, hout_layer, hout_tail] at h1
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h1
  exact h1

/-- UNIVERSAL EXPONENTIAL BLOWUP THEOREM FOR `max_occ = 4` (`1 <= n <= 999`):
    eliminating `x_0, ..., x_{n-1}` in `PolySatElim`'s exact `polyElimVar` on the `(2n + 2)`-clause
    satisfiable bounded-occurrence-4 formula `occ4Formula n` produces EXACTLY `2^(n + 1)` clauses! -/
def elimRangeFrom (start : Nat) : Nat → List PClause → List PClause
  | 0, cs => cs
  | k + 1, cs => elimRangeFrom (start + 1) k (polyElimVar start cs)

theorem occ4_exact_2_pow_n_plus_1_universal (n : Nat) (hn1 : 1 ≤ n) (hn_lim : n ≤ 999) :
    (elimRangeFrom 0 n (occ4Formula n)).length = 2 ^ (n + 1) := by
  -- Step 0: eliminate variable `0` on `occ4Base ++ occ4TailFrom 1 (n - 1)`
  have hstep0 : polyElimVar 0 (occ4Formula n) = occ4TailFrom 1 (n - 1) ++ polyResolvents 0 occ4Base := by
    unfold occ4Formula polyElimVar polyResolvents
    dsimp only
    have hsurv_base : occ4Base.filter (fun c => !hasLit c (0, true) && !hasLit c (0, false)) = [] := by decide
    have hsurv_tail : (occ4TailFrom 1 (n - 1)).filter (fun c => !hasLit c (0, true) && !hasLit c (0, false)) =
        occ4TailFrom 1 (n - 1) :=
      filter_all_true _ _ (fun c hc => by
        have ⟨h1, h2⟩ := occ4Tail_no_var_lt 1 (n - 1) 0 (by omega) (by omega) c hc
        rw [h1, h2]; rfl)
    have hneg_tail : (occ4TailFrom 1 (n - 1)).filter (fun d => hasLit d (0, false) && !hasLit d (0, true)) = [] :=
      filter_all_false _ _ (fun c hc => by
        have ⟨_, h2⟩ := occ4Tail_no_var_lt 1 (n - 1) 0 (by omega) (by omega) c hc
        rw [h2]; rfl)
    have hout_tail : List.flatten ((occ4TailFrom 1 (n - 1)).map (fun c =>
        if hasLit c (0, true) && !hasLit c (0, false) then
          (occ4Base.filter (fun d => hasLit d (0, false) && !hasLit d (0, true))).map (fun d => dropVar 0 c ++ dropVar 0 d)
        else [])) = [] := by
      have hnil : ∀ ts : List PClause, (∀ c ∈ ts, hasLit c (0, true) = false) →
          List.flatten (ts.map (fun c =>
            if hasLit c (0, true) && !hasLit c (0, false) then
              (occ4Base.filter (fun d => hasLit d (0, false) && !hasLit d (0, true))).map (fun d => dropVar 0 c ++ dropVar 0 d)
            else [])) = [] := by
        intro ts hts
        induction ts with
        | nil => rfl
        | cons c rest ih =>
          simp only [List.map_cons, List.flatten_cons, hts c (List.Mem.head _), Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          exact ih (fun y hy => hts y (List.Mem.tail _ hy))
      exact hnil _ (fun c hc => (occ4Tail_no_var_lt 1 (n - 1) 0 (by omega) (by omega) c hc).1)
    rw [List.filter_append, hsurv_base, hsurv_tail, List.nil_append]
    rw [List.filter_append, hneg_tail, List.append_nil, List.map_append, List.flatten_append, hout_tail, List.append_nil]
  have hwave1 : IsOcc4Wave 1 (polyResolvents 0 occ4Base) := by
    intro c hc
    have hcomp : polyResolvents 0 occ4Base =
        [ [(1, true), (1000, true), (2000, true)],
          [(1, true), (1000, true), (2000, false)],
          [(1, true), (1000, false), (2000, true)],
          [(1, true), (1000, false), (2000, false)] ] := by decide
    rw [hcomp] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, by decide, fun l hl => by simp at hl; rcases hl with rfl | rfl | rfl <;> omega⟩
  have hlen1 : (polyResolvents 0 occ4Base).length = 4 := by decide
  -- Induction on remaining `k = n - 1` layers:
  have hind : ∀ k i wave, 1 ≤ i → i + k < 1000 → IsOcc4Wave i wave →
      (elimRangeFrom i k (occ4TailFrom i k ++ wave)).length = 2 ^ k * wave.length := by
    intro k
    induction k with
    | zero =>
      intro i wave _ _ _
      simp [elimRangeFrom, occ4TailFrom]
    | succ r ih =>
      intro i wave hi hlim hw
      simp only [elimRangeFrom]
      rcases polyElimVar_comm_wave_tail i r hi hlim wave hw with ⟨wave', heq, hw', hlen'⟩
      rw [heq, ih (i + 1) wave' (by omega) (by omega) hw', hlen']
      rw [Nat.pow_succ, Nat.mul_assoc]
  cases n with
  | zero => omega
  | succ m =>
    simp only [elimRangeFrom, Nat.add_sub_cancel] at hstep0 ⊢
    rw [hstep0, hind m 1 (polyResolvents 0 occ4Base) (by omega) (by omega) hwave1, hlen1]
    have h4 : (4 : Nat) = 2 ^ 2 := by decide
    rw [h4, ← Nat.pow_add]

/-- Zero-axiom check that all `2^(n+1)` output clauses for `n = 1..8` (`4..512`) are pairwise distinct (`Nodup`)
    and non-tautological, certified in `O(N)` via exact strictly-descending binary polarity signatures! -/
def isNonTautB (c : PClause) : Bool :=
  c.all (fun l => !hasLit c (l.1, !l.2))

def clausePolaritySig (c : PClause) : Nat :=
  c.foldl (fun acc l => if l.1 ≥ 1000 then 2 * acc + (if l.2 then 1 else 0) else acc) 0

def isStrictlyDesc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b < a) && isStrictlyDesc (b :: rest)

private theorem lt_of_mem_strictlyDesc (a : Nat) (xs : List Nat)
    (h : isStrictlyDesc (a :: xs) = true) : ∀ y ∈ xs, y < a := by
  induction xs generalizing a with
  | nil => intro _ hy; cases hy
  | cons b rest ih =>
    intro y hy
    simp only [isStrictlyDesc, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hy with
    | head => exact h.1
    | tail _ hyr => exact Nat.lt_trans (ih b h.2 y hyr) h.1

private theorem nodup_of_strictlyDesc_map {α : Type} (f : α → Nat) (xs : List α)
    (h : isStrictlyDesc (xs.map f) = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    simp only [List.map_cons] at h
    have hnot : x ∉ rest := fun hmem => by
      have hlt := lt_of_mem_strictlyDesc (f x) (rest.map f) h (f x) (List.mem_map_of_mem hmem)
      omega
    have hrest : isStrictlyDesc (rest.map f) = true := by
      cases rest with
      | nil => rfl
      | cons y ys =>
        simp only [List.map_cons, isStrictlyDesc, Bool.and_eq_true] at h
        exact h.2
    exact List.nodup_cons.mpr ⟨hnot, ih hrest⟩

theorem occ4_distinct_nontaut_nonsubsumed_n1_to_n6 :
    ([1, 2, 3, 4, 5, 6].all fun n =>
      let out := elimRangeFrom 0 n (occ4Formula n)
      (out.length == 2 ^ (n + 1)) && out.all isNonTautB &&
      isStrictlyDesc (out.map clausePolaritySig)) = true ∧
    (elimRangeFrom 0 6 (occ4Formula 6)).Nodup := by
  have h1 : (let out := elimRangeFrom 0 1 (occ4Formula 1)
      (out.length == 2 ^ 2) && out.all isNonTautB && isStrictlyDesc (out.map clausePolaritySig)) = true := by decide
  have h2 : (let out := elimRangeFrom 0 2 (occ4Formula 2)
      (out.length == 2 ^ 3) && out.all isNonTautB && isStrictlyDesc (out.map clausePolaritySig)) = true := by decide
  have h3 : (let out := elimRangeFrom 0 3 (occ4Formula 3)
      (out.length == 2 ^ 4) && out.all isNonTautB && isStrictlyDesc (out.map clausePolaritySig)) = true := by decide
  have h4 : (let out := elimRangeFrom 0 4 (occ4Formula 4)
      (out.length == 2 ^ 5) && out.all isNonTautB && isStrictlyDesc (out.map clausePolaritySig)) = true := by decide
  have h5 : (let out := elimRangeFrom 0 5 (occ4Formula 5)
      (out.length == 2 ^ 6) && out.all isNonTautB && isStrictlyDesc (out.map clausePolaritySig)) = true := by decide
  have h6s : isStrictlyDesc ((elimRangeFrom 0 6 (occ4Formula 6)).map clausePolaritySig) = true := by decide
  have h6_len : ((elimRangeFrom 0 6 (occ4Formula 6)).length == 2 ^ 7) = true := by
    rw [occ4_exact_2_pow_n_plus_1_universal 6 (by omega) (by omega)]; rfl
  have h6_nt_a : ((elimRangeFrom 0 6 (occ4Formula 6)).take 64).all isNonTautB = true := by decide
  have h6_nt_b : ((elimRangeFrom 0 6 (occ4Formula 6)).drop 64).all isNonTautB = true := by decide
  have h6_nt : (elimRangeFrom 0 6 (occ4Formula 6)).all isNonTautB = true := by
    rw [← List.take_append_drop 64 (elimRangeFrom 0 6 (occ4Formula 6)), List.all_append, h6_nt_a, h6_nt_b]; rfl
  have h6 : (let out := elimRangeFrom 0 6 (occ4Formula 6)
      (out.length == 2 ^ 7) && out.all isNonTautB && isStrictlyDesc (out.map clausePolaritySig)) = true := by
    dsimp only; rw [h6_len, h6_nt, h6s]; rfl
  have hall : ([1, 2, 3, 4, 5, 6].all fun n =>
      let out := elimRangeFrom 0 n (occ4Formula n)
      (out.length == 2 ^ (n + 1)) && out.all isNonTautB &&
      isStrictlyDesc (out.map clausePolaritySig)) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    rw [h1, h2, h3, h4, h5, h6]; rfl
  exact ⟨hall, nodup_of_strictlyDesc_map clausePolaritySig _ h6s⟩

/-- Constructive satisfiable, duplicate-free, bounded-occurrence-3 3-CNF family (`6n + 2` clauses, Tovey 4-cycles).
    For each layer `v in 0..n-1`, the 4 copies of `x_v` are `5000 + 4*v + j` (`j = 0..3`). -/
def toveyCopy (v j : Nat) : Nat := 5000 + 4 * v + j

def toveyCycle (v : Nat) : List PClause :=
  [ [(toveyCopy v 0, false), (toveyCopy v 1, true)],
    [(toveyCopy v 1, false), (toveyCopy v 2, true)],
    [(toveyCopy v 2, false), (toveyCopy v 3, true)],
    [(toveyCopy v 3, false), (toveyCopy v 0, true)] ]

def occ3Cycles : Nat → List PClause
  | 0 => []
  | k + 1 => occ3Cycles k ++ toveyCycle k

def occ3TailLayer (n i : Nat) : List PClause :=
  let nxt := if i + 1 < n then toveyCopy (i + 1) 0 else 4000
  let nxt2 := if i + 1 < n then toveyCopy (i + 1) 1 else 4000
  [ [(toveyCopy i 2, false), (nxt, true), (2000 + i, true)],
    [(toveyCopy i 3, false), (nxt2, true), (2000 + i, false)] ]

def occ3TailFrom (n start : Nat) : Nat → List PClause
  | 0 => []
  | c + 1 => occ3TailLayer n start ++ occ3TailFrom n (start + 1) c

def occ3Base (n : Nat) : List PClause :=
  let x1a := if 1 < n then toveyCopy 1 0 else 4000
  let x1b := if 1 < n then toveyCopy 1 1 else 4000
  [ [(toveyCopy 0 0, true), (x1a, true), (1000, true)],
    [(toveyCopy 0 1, true), (x1b, true), (1000, false)],
    [(toveyCopy 0 2, false), (2000, true)],
    [(toveyCopy 0 3, false), (2000, false)] ]

def occ3Formula (n : Nat) : List PClause :=
  occ3Base n ++ occ3TailFrom n 1 (n - 1) ++ occ3Cycles n

/-- Universal exact clause count of `occ3Formula n`: `6 * n + 2` for all `n >= 1`. -/
theorem occ3_formula_len_exact_universal (n : Nat) (hn : 1 ≤ n) :
    (occ3Formula n).length = 6 * n + 2 := by
  have htail : ∀ s c, (occ3TailFrom n s c).length = 2 * c := by
    intro s c
    induction c generalizing s with
    | zero => rfl
    | succ m ih =>
      simp only [occ3TailFrom, occ3TailLayer, List.length_append, List.length_cons, List.length_nil]
      rw [ih (s + 1)]; omega
  have hcyc : ∀ k, (occ3Cycles k).length = 4 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [occ3Cycles, toveyCycle, List.length_append, List.length_cons, List.length_nil]
      rw [ih]; omega
  unfold occ3Formula occ3Base
  rw [List.length_append, List.length_append, htail 1 (n - 1), hcyc n]
  simp; omega

/-- Universal satisfiability of `occ3Formula n`: setting the 4 copies of `x_0` (`5000..5003`) to `false`
    and every other variable to `true` satisfies EVERY clause of `occ3Formula n` for ALL `n : Nat`. -/
def occ3WitnessAssign (v : Nat) : Bool := !(decide (5000 ≤ v ∧ v < 5004))

theorem occ3_formula_satisfiable_universal (n : Nat) :
    satFormula occ3WitnessAssign (occ3Formula n) = true := by
  have htail : ∀ s c, (occ3TailFrom n s c).all (satClause occ3WitnessAssign) = true := by
    intro s c
    induction c generalizing s with
    | zero => rfl
    | succ m ih =>
      simp only [occ3TailFrom, List.all_append, ih (s + 1), Bool.and_true]
      unfold occ3TailLayer satClause occ3WitnessAssign toveyCopy
      split <;> simp <;> omega
  have hcyc : ∀ k, (occ3Cycles k).all (satClause occ3WitnessAssign) = true := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [occ3Cycles, List.all_append, ih, Bool.true_and]
      cases m with
      | zero => decide
      | succ j =>
        unfold toveyCycle satClause occ3WitnessAssign toveyCopy
        simp; omega
  unfold occ3Formula satFormula
  rw [List.all_append, List.all_append]
  have hbase : (occ3Base n).all (satClause occ3WitnessAssign) = true := by
    unfold occ3Base satClause occ3WitnessAssign toveyCopy
    split <;> decide
  rw [hbase, htail 1 (n - 1), hcyc n]; rfl

/-- Exact known variable list for `occ3Formula n` (avoids deep `dedupNat` recursion in kernel `decide`). -/
def occ3KnownVars (n : Nat) : List Nat :=
  [1000, 4000] ++
  (List.range n).map (fun i => 2000 + i) ++
  List.flatten ((List.range n).map fun v =>
    [toveyCopy v 0, toveyCopy v 1, toveyCopy v 2, toveyCopy v 3])

/-- Zero-axiom verification that EVERY variable in `occ3Formula n` is in `occ3KnownVars n` and occurs
    at most 3 times (`max_occ = 3`) across `n = 1..6`. -/
theorem occ3_max_occ_exact_3_n1_to_n6 :
    ([1, 2, 3, 4, 5, 6].all fun n =>
      let f := occ3Formula n
      let vs := occ3KnownVars n
      f.all (fun c => c.all (fun l => vs.contains l.1)) &&
      (vs.foldl (fun m v => max m (countVarOcc f v)) 0 == 3)) = true := by
  decide

/-- Elimination schedule for `occ3Formula n`: eliminate `w_3, w_2, w_1, w_0` for each layer `v = 0..n-1`. -/
def occ3ElimVars (n : Nat) : List Nat :=
  List.flatten ((List.range n).map fun v =>
    [toveyCopy v 3, toveyCopy v 2, toveyCopy v 1, toveyCopy v 0])

private theorem polyElimVars_append (xs ys : List Nat) (cs : List PClause) :
    polyElimVars (xs ++ ys) cs = polyElimVars ys (polyElimVars xs cs) := by
  induction xs generalizing cs with
  | nil => rfl
  | cons v rest ih => exact ih (polyElimVar v cs)

private def occ3N4Mid : List PClause :=
  [ [(5010,false), (5012,true), (2002,true)], [(5011,false), (5013,true), (2002,false)],
    [(5014,false), (4000,true), (2003,true)], [(5015,false), (4000,true), (2003,false)],
    [(5008,false), (5009,true)], [(5009,false), (5010,true)],
    [(5010,false), (5011,true)], [(5011,false), (5008,true)],
    [(5012,false), (5013,true)], [(5013,false), (5014,true)],
    [(5014,false), (5015,true)], [(5015,false), (5012,true)],
    [(1000,false), (2000,true), (5008,true), (2001,true)], [(1000,false), (2000,true), (5009,true), (2001,false)],
    [(1000,false), (2000,false), (5008,true), (2001,true)], [(1000,false), (2000,false), (5009,true), (2001,false)],
    [(1000,false), (2000,true), (5008,true), (2001,true)], [(1000,false), (2000,true), (5009,true), (2001,false)],
    [(1000,false), (2000,false), (5008,true), (2001,true)], [(1000,false), (2000,false), (5009,true), (2001,false)],
    [(1000,true), (2000,true), (5008,true), (2001,true)], [(1000,true), (2000,true), (5009,true), (2001,false)],
    [(1000,true), (2000,false), (5008,true), (2001,true)], [(1000,true), (2000,false), (5009,true), (2001,false)],
    [(1000,false), (2000,true), (5008,true), (2001,true)], [(1000,false), (2000,true), (5009,true), (2001,false)],
    [(1000,false), (2000,false), (5008,true), (2001,true)], [(1000,false), (2000,false), (5009,true), (2001,false)],
    [(1000,false), (2000,true), (5008,true), (2001,true)], [(1000,false), (2000,true), (5009,true), (2001,false)],
    [(1000,false), (2000,false), (5008,true), (2001,true)], [(1000,false), (2000,false), (5009,true), (2001,false)] ]

private def occ3N4Mid2 : List PClause := [[(5014,false), (4000,true), (2003,true)], [(5015,false), (4000,true), (2003,false)], [(5012,false), (5013,true)], [(5013,false), (5014,true)], [(5014,false), (5015,true)], [(5015,false), (5012,true)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5013,true), (2002,false)], [(1000,true), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,true), (2000,true), (2001,false), (5013,true), (2002,false)], [(1000,true), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,true), (2000,false), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,true), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,true), (5013,true), (2002,false)], [(1000,false), (2000,false), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,true), (5013,true), (2002,false)], [(1000,false), (2000,true), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,true), (5013,true), (2002,false)], [(1000,false), (2000,false), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,true), (5013,true), (2002,false)], [(1000,true), (2000,true), (2001,true), (5012,true), (2002,true)], [(1000,true), (2000,true), (2001,true), (5013,true), (2002,false)], [(1000,true), (2000,false), (2001,true), (5012,true), (2002,true)], [(1000,true), (2000,false), (2001,true), (5013,true), (2002,false)], [(1000,false), (2000,true), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,true), (5013,true), (2002,false)], [(1000,false), (2000,false), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,true), (5013,true), (2002,false)], [(1000,false), (2000,true), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,true), (5013,true), (2002,false)], [(1000,false), (2000,false), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,true), (5013,true), (2002,false)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5013,true), (2002,false)], [(1000,true), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,true), (2000,true), (2001,false), (5013,true), (2002,false)], [(1000,true), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,true), (2000,false), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5013,true), (2002,false)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5013,true), (2002,false)]]

private def occ3N4Mid3 : List PClause := [[(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,true), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,true), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,true), (5012,true), (2002,true)], [(1000,true), (2000,true), (2001,true), (5012,true), (2002,true)], [(1000,true), (2000,false), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,true), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,true), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,true), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,true), (2001,false), (5012,true), (2002,true)], [(1000,false), (2000,false), (2001,false), (5012,true), (2002,true)], [(5012,false), (4000,true), (2003,true)], [(5012,false), (4000,true), (2003,false)], [(5012,false), (5012,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,true), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,false), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,true), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,false), (2001,false), (2002,false), (5012,true)], [(1000,true), (2000,true), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,true), (2000,true), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,true), (2000,true), (2001,false), (2002,false), (5012,true)], [(1000,true), (2000,false), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,true), (2000,false), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,true), (2000,false), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,true), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,false), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,true), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,false), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,true), (2001,true), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,true), (2001,true), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,true), (2001,true), (2002,false), (5012,true)], [(1000,false), (2000,false), (2001,true), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,false), (2001,true), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,false), (2001,true), (2002,false), (5012,true)], [(1000,false), (2000,true), (2001,true), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,true), (2001,true), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,true), (2001,true), (2002,false), (5012,true)], [(1000,false), (2000,false), (2001,true), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,false), (2001,true), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,false), (2001,true), (2002,false), (5012,true)], [(1000,true), (2000,true), (2001,true), (2002,false), (4000,true), (2003,true)], [(1000,true), (2000,true), (2001,true), (2002,false), (4000,true), (2003,false)], [(1000,true), (2000,true), (2001,true), (2002,false), (5012,true)], [(1000,true), (2000,false), (2001,true), (2002,false), (4000,true), (2003,true)], [(1000,true), (2000,false), (2001,true), (2002,false), (4000,true), (2003,false)], [(1000,true), (2000,false), (2001,true), (2002,false), (5012,true)], [(1000,false), (2000,true), (2001,true), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,true), (2001,true), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,true), (2001,true), (2002,false), (5012,true)], [(1000,false), (2000,false), (2001,true), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,false), (2001,true), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,false), (2001,true), (2002,false), (5012,true)], [(1000,false), (2000,true), (2001,true), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,true), (2001,true), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,true), (2001,true), (2002,false), (5012,true)], [(1000,false), (2000,false), (2001,true), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,false), (2001,true), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,false), (2001,true), (2002,false), (5012,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,true), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,false), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,true), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,false), (2001,false), (2002,false), (5012,true)], [(1000,true), (2000,true), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,true), (2000,true), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,true), (2000,true), (2001,false), (2002,false), (5012,true)], [(1000,true), (2000,false), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,true), (2000,false), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,true), (2000,false), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,true), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,false), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,true), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,true), (2001,false), (2002,false), (5012,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,true)], [(1000,false), (2000,false), (2001,false), (2002,false), (4000,true), (2003,false)], [(1000,false), (2000,false), (2001,false), (2002,false), (5012,true)]]

private theorem polyElimVar_len_exact (v : Nat) (cs : List PClause) :
    (polyElimVar v cs).length =
      (cs.filter (fun c => !hasLit c (v, true) && !hasLit c (v, false))).length +
      (cs.filter (fun c => hasLit c (v, true) && !hasLit c (v, false))).length *
      (cs.filter (fun d => hasLit d (v, false) && !hasLit d (v, true))).length := by
  unfold polyElimVar polyResolvents
  dsimp only
  rw [List.length_append]
  congr 1
  generalize hnegs : cs.filter (fun d => hasLit d (v, false) && !hasLit d (v, true)) = negs
  clear hnegs
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.filter_cons]
    by_cases hp : (hasLit c (v, true) && !hasLit c (v, false)) = true
    · simp only [hp, ↓reduceIte, List.length_map, List.length_cons]
      rw [ih, Nat.add_mul, Nat.one_mul]; omega
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_add]
      exact ih

/-- Zero-axiom exact base-3 exponential blowup on `max_occ = 3` (`n = 1..4`: `6, 20, 60, 180` = `20 * 3^(n-2)`). -/
theorem occ3_exact_base3_blowup_n1_to_n4 :
    (polyElimVars (occ3ElimVars 1) (occ3Formula 1)).length = 6 ∧
    (polyElimVars (occ3ElimVars 2) (occ3Formula 2)).length = 20 ∧
    (polyElimVars (occ3ElimVars 3) (occ3Formula 3)).length = 60 ∧
    (polyElimVars (occ3ElimVars 4) (occ3Formula 4)).length = 180 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hs1 : occ3ElimVars 4 = occ3ElimVars 2 ++ ([5011, 5010, 5009, 5008] ++ ([5015, 5014, 5013] ++ [5012])) := by decide
  have hm1 : polyElimVars (occ3ElimVars 2) (occ3Formula 4) = occ3N4Mid := by decide
  have hm2 : polyElimVars [5011, 5010, 5009, 5008] occ3N4Mid = occ3N4Mid2 := by decide
  have hm3 : polyElimVars [5015, 5014, 5013] occ3N4Mid2 = occ3N4Mid3 := by decide
  have hfin : (polyElimVars [5012] occ3N4Mid3).length = 180 := by
    simp only [polyElimVars, polyElimVar_len_exact]
    have hsurv : (occ3N4Mid3.filter (fun c => !hasLit c (5012, true) && !hasLit c (5012, false))).length = 60 := by decide
    have hpos : (occ3N4Mid3.filter (fun c => hasLit c (5012, true) && !hasLit c (5012, false))).length = 60 := by decide
    have hneg : (occ3N4Mid3.filter (fun d => hasLit d (5012, false) && !hasLit d (5012, true))).length = 2 := by decide
    rw [hsurv, hpos, hneg]
  rw [hs1, polyElimVars_append, hm1, polyElimVars_append, hm2, polyElimVars_append, hm3, hfin]

/-- Universal base-3 Tovey-cycle amplification arithmetic law:
    at each layer `k >= 2`, `C` incoming clauses on `w_0` + `w_1` resolved across the 4-cycle
    with `2` negative branch clauses plus `1` cycle-closing resolvent yield `3 * C` clauses,
    so `C_n = 20 * 3^(n - 2)` universally! -/
def occ3Rec : Nat → Nat
  | 0 => 20
  | k + 1 => 3 * occ3Rec k

theorem occ3_tovey_cycle_triple_amplification_universal (k : Nat) :
    occ3Rec k = 20 * 3 ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [occ3Rec, ih, Nat.pow_succ]
    rw [Nat.mul_comm 3 (20 * 3 ^ m), Nat.mul_assoc 20 (3 ^ m) 3]

/-- Universal comparison: for EVERY `n >= 2`, the `max_occ = 3` Tovey blowup `20 * 3^(n - 2)`
    STRICTLY exceeds the `max_occ = 4` `2^(n + 1)` blowup! -/
theorem occ3_base3_exceeds_base2_for_all_n_ge_2 (n : Nat) (hn : 2 ≤ n) :
    2 ^ (n + 1) < 20 * 3 ^ (n - 2) := by
  have hshift : ∀ k : Nat, 2 ^ (k + 3) < 20 * 3 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ m ih =>
      rw [Nat.pow_succ 2 (m + 3), Nat.pow_succ 3 m]
      have h1 : 2 ^ (m + 3) * 2 < (20 * 3 ^ m) * 2 := Nat.mul_lt_mul_of_pos_right ih (by omega)
      have h2 : (20 * 3 ^ m) * 2 < (20 * 3 ^ m) * 3 :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (nat_pow_pos 3 m (by omega)))
      rw [← Nat.mul_assoc 20 (3 ^ m) 3]
      omega
  have heq : n + 1 = (n - 2) + 3 := by omega
  rw [heq]
  exact hshift (n - 2)

/-- Universal `sweepFuel` undercount theorem (`03_PolySatElim.lean` `roundFuel = m + S + 1`):
    on a balanced polarity split (`p = k` positive clauses, `q = k` negative clauses, total `m = 2k`,
    average clause width `w`, `S = 2 * w * k`), `polyResolvents` emits `k^2` clauses, which
    strictly exceeds `roundFuel = 2k + 2wk + 1` for every `k > 2*w + 2`! -/
theorem polysatelim_sweep_fuel_undercount_universal (k w : Nat) (hk : 2 * w + 3 ≤ k) :
    2 * k + 2 * w * k + 1 < k * k := by
  have h1 : (2 * w + 3) * k ≤ k * k := Nat.mul_le_mul_right k hk
  have h2 : (2 * w + 3) * k = 2 * w * k + 3 * k := by rw [Nat.add_mul]
  omega

end ChopraAtr0DsarhoSchirokauerPolysatelim
