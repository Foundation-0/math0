/-
  General Rank-Deficit Lifting Lower Bound — algebraic core (Init-only, Lean 4.37.1).

  Tensors are functions `Nat → Nat → Nat → Int`; only indices i<a, j<b, k<c matter.
  A term is a triple of vectors (u,v,w); its tensor is u(i)·v(j)·w(k).

  1. `triple_expand`   (u+2x)(v+2y)(w+2z) = uvw + 2(xvw+uyw+uvz) + 4(⋯)
  2. `lift_expand`     Σ_r lifted terms = F + 2·J(δ) + 4·Q   (entrywise, any number of terms)
  3. `coset_reduction` if  Σ_r lifted terms + 2·e = T  and  F - T = 2β, then
                        e + β + J(δ) ≡ 0 (mod 2)  entrywise,  i.e. e ∈ b + im J over F2.
  4. `extra_even_factor` an extra integer term with an even factor contributes 2·(rank-one).
  5. `dual_certificate_excludes` (flattening 1)  if λ ⊥ im J (λ ∈ ker Jᵀ mod 2),
        ⟨λ,β⟩ odd and pᵀΛ ≡ 0 for each p in a list `ps`, then NO perturbation δ and NO
        matrices Q_t give  β + J(δ) ≡ Σ_t p_t ⊗ Q_t (mod 2).
  6. `lifting_lower_bound_mode1`: a lift with Δ extra terms, each with an even factor,
        yields flattening-1 rank ≤ Δ representative of the coset; hence if the dual criterion
        holds for every Δ-tuple of column vectors, no such lift exists:  Δ ≥ μ₁(D).
     Modes 2 and 3 follow by permuting factor roles (`lifting_lower_bound_mode2/3`).
-/
namespace RamseyMod4.Lifting

/-! ### finite sums -/
def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => S n f + f n

theorem S_add (n : Nat) (f g : Nat → Int) : S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih]; omega

theorem S_mul_left (n : Nat) (c : Int) (f : Nat → Int) : S n (fun i => c * f i) = c * S n f := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S, ih, Int.mul_add]

theorem S_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) : S n f = S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [S]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem S_swap (n m : Nat) (f : Nat → Nat → Int) :
    S n (fun i => S m (fun j => f i j)) = S m (fun j => S n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [S]
    induction m with
    | zero => rfl
    | succ m ih => simp only [S, ← ih]; rfl
  | succ n ih =>
    simp only [S]; rw [ih, ← S_add]

theorem S_dvd (n : Nat) (d : Int) (f : Nat → Int) (h : ∀ i, i < n → d ∣ f i) : d ∣ S n f := by
  induction n with
  | zero => exact ⟨0, by simp [S]⟩
  | succ n ih =>
    simp only [S]
    exact Int.dvd_add (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- sum over a list of items -/
def LS {α : Type} (L : List α) (f : α → Int) : Int := (L.map f).sum

theorem LS_nil {α : Type} (f : α → Int) : LS [] f = 0 := rfl
theorem LS_cons {α : Type} (x : α) (L : List α) (f : α → Int) : LS (x :: L) f = f x + LS L f := by
  simp [LS]

theorem LS_add {α : Type} (L : List α) (f g : α → Int) : LS L (fun x => f x + g x) = LS L f + LS L g := by
  induction L with
  | nil => simp [LS]
  | cons x L ih => rw [LS_cons, LS_cons, LS_cons, ih]; omega

theorem LS_S_swap {α : Type} (L : List α) (n : Nat) (f : α → Nat → Int) :
    LS L (fun x => S n (fun i => f x i)) = S n (fun i => LS L (fun x => f x i)) := by
  induction L with
  | nil => simp only [LS_nil]; induction n with
    | zero => rfl
    | succ n ih => simp only [S, ← ih]; rfl
  | cons x L ih =>
    rw [LS_cons, ih, ← S_add]; apply S_congr; intro i _; rw [LS_cons]

theorem LS_dvd {α : Type} (L : List α) (d : Int) (f : α → Int) (h : ∀ x ∈ L, d ∣ f x) : d ∣ LS L f := by
  induction L with
  | nil => exact ⟨0, by simp [LS]⟩
  | cons x L ih =>
    rw [LS_cons]
    exact Int.dvd_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem mul_LS {α : Type} (c : Int) (L : List α) (f : α → Int) : c * LS L f = LS L (fun x => c * f x) := by
  induction L with
  | nil => simp [LS]
  | cons x L ih => rw [LS_cons, LS_cons, Int.mul_add, ih]

theorem S_sub (n : Nat) (f g : Nat → Int) : S n f - S n g = S n (fun i => f i - g i) := by
  induction n with
  | zero => simp [S]
  | succ n ih => simp only [S]; omega

theorem dvd_mul_l {d x : Int} (h : d ∣ x) (y : Int) : d ∣ y * x := by
  obtain ⟨q, hq⟩ := h
  exact ⟨y * q, by rw [hq, Int.mul_left_comm]⟩

theorem S3_swap_last (a b c : Nat) (F : Nat → Nat → Nat → Int) :
    S a (fun i => S b (fun j => S c (fun k => F i j k))) = S c (fun k => S a (fun i => S b (fun j => F i j k))) := by
  have : S a (fun i => S b (fun j => S c (fun k => F i j k))) = S a (fun i => S c (fun k => S b (fun j => F i j k))) := by
    apply S_congr; intro i _; exact S_swap b c (fun j k => F i j k)
  rw [this]; exact S_swap a c (fun i k => S b (fun j => F i j k))

/-! ### 1. the mod-4 parity expansion identity -/
theorem triple_expand (u v w x y z : Int) :
    (u + 2 * x) * (v + 2 * y) * (w + 2 * z) =
      u * v * w + 2 * (x * v * w + u * y * w + u * v * z) +
        4 * (x * y * w + x * v * z + u * y * z + 2 * (x * y * z)) := by
  simp only [Int.add_mul, Int.mul_add]
  grind

/-! ### terms, lifts and the Jacobian -/
structure Term where
  u : Nat → Int
  v : Nat → Int
  w : Nat → Int

abbrev Tensor := Nat → Nat → Nat → Int

def Term.ten (t : Term) : Tensor := fun i j k => t.u i * t.v j * t.w k

/-- evaluation of a list of terms -/
def eval (L : List Term) : Tensor := fun i j k => LS L (fun t => t.ten i j k)

/-- a binary term together with its perturbation δ = (x,y,z) -/
structure Pert where
  base : Term
  dlt : Term

def Pert.lifted (p : Pert) : Term :=
  ⟨fun i => p.base.u i + 2 * p.dlt.u i, fun j => p.base.v j + 2 * p.dlt.v j,
   fun k => p.base.w k + 2 * p.dlt.w k⟩

/-- first-order Jacobian applied to δ -/
def Pert.jac (p : Pert) : Tensor := fun i j k =>
  p.dlt.u i * p.base.v j * p.base.w k + p.base.u i * p.dlt.v j * p.base.w k +
    p.base.u i * p.base.v j * p.dlt.w k

def Pert.quad (p : Pert) : Tensor := fun i j k =>
  p.dlt.u i * p.dlt.v j * p.base.w k + p.dlt.u i * p.base.v j * p.dlt.w k +
    p.base.u i * p.dlt.v j * p.dlt.w k + 2 * (p.dlt.u i * p.dlt.v j * p.dlt.w k)

def liftedL (P : List Pert) : List Term := P.map Pert.lifted
def baseL (P : List Pert) : List Term := P.map Pert.base
def jacL (P : List Pert) : Tensor := fun i j k => LS P (fun p => p.jac i j k)
def quadL (P : List Pert) : Tensor := fun i j k => LS P (fun p => p.quad i j k)

theorem LS_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) : LS (L.map g) f = LS L (fun x => f (g x)) := by
  simp [LS, List.map_map]; rfl

/-- 2. entrywise expansion of the lifted decomposition -/
theorem lift_expand (P : List Pert) (i j k : Nat) :
    eval (liftedL P) i j k = eval (baseL P) i j k + 2 * jacL P i j k + 4 * quadL P i j k := by
  simp only [eval, liftedL, baseL, jacL, quadL, LS_map]
  induction P with
  | nil => simp [LS]
  | cons p P ih =>
    simp only [LS_cons, ih]
    simp only [Term.ten, Pert.lifted, Pert.jac, Pert.quad]
    rw [triple_expand]; omega

/-- 3. coset reduction: the parity of the extra contribution lies in β + im J. -/
theorem coset_reduction (P : List Pert) (T β e : Tensor) (i j k : Nat)
    (hlift : eval (liftedL P) i j k + 2 * e i j k = T i j k)
    (hbase : eval (baseL P) i j k - T i j k = 2 * β i j k) :
    2 ∣ e i j k + β i j k + jacL P i j k := by
  have h := lift_expand P i j k
  refine ⟨-(quadL P i j k), ?_⟩
  omega

/-- 4. an extra term with an even first/second/third factor equals 2 · (rank-one term) -/
def halve (t : Term) (which : Nat) : Term :=
  match which with
  | 0 => ⟨fun i => t.u i / 2, t.v, t.w⟩
  | 1 => ⟨t.u, fun j => t.v j / 2, t.w⟩
  | _ => ⟨t.u, t.v, fun k => t.w k / 2⟩

def EvenFactor (t : Term) (which : Nat) : Prop :=
  match which with
  | 0 => ∀ i, 2 ∣ t.u i
  | 1 => ∀ j, 2 ∣ t.v j
  | _ => ∀ k, 2 ∣ t.w k

theorem extra_even_factor (t : Term) (which : Nat) (h : EvenFactor t which) (i j k : Nat) :
    t.ten i j k = 2 * (halve t which).ten i j k := by
  unfold EvenFactor at h; unfold halve
  match which, h with
  | 0, h =>
    obtain ⟨q, hq⟩ := h i
    have e : 2 * q / 2 = q := by omega
    simp only [Term.ten, hq, e]; grind
  | 1, h =>
    obtain ⟨q, hq⟩ := h j
    have e : 2 * q / 2 = q := by omega
    simp only [Term.ten, hq, e]; grind
  | n + 2, h =>
    obtain ⟨q, hq⟩ := h k
    have e : 2 * q / 2 = q := by omega
    simp only [Term.ten, hq, e]; grind

/-- an extra term list: each term carries the index of an even factor -/
def extraHalf (X : List (Term × Nat)) : List Term := X.map fun x => halve x.1 x.2

theorem extra_eval (X : List (Term × Nat)) (h : ∀ x ∈ X, EvenFactor x.1 x.2) (i j k : Nat) :
    eval (X.map Prod.fst) i j k = 2 * eval (extraHalf X) i j k := by
  simp only [eval, extraHalf, LS_map]
  induction X with
  | nil => simp [LS]
  | cons x X ih =>
    rw [LS_cons, LS_cons, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
    rw [extra_even_factor x.1 x.2 (h x List.mem_cons_self)]; omega

/-! ### 5. pairings and the dual certificate (flattening 1) -/

/-- ⟨λ, E⟩ over the box a × b × c -/
def pair (a b c : Nat) (lam E : Tensor) : Int :=
  S a (fun i => S b (fun j => S c (fun k => lam i j k * E i j k)))

/-- λ annihilates im J modulo 2 (i.e. λ ∈ ker Jᵀ over F2), written coordinatewise -/
def KerJT (a b c : Nat) (lam : Tensor) (base : List Term) : Prop :=
  ∀ t ∈ base,
    (∀ i, i < a → 2 ∣ S b (fun j => S c (fun k => lam i j k * (t.v j * t.w k)))) ∧
    (∀ j, j < b → 2 ∣ S a (fun i => S c (fun k => lam i j k * (t.u i * t.w k)))) ∧
    (∀ k, k < c → 2 ∣ S a (fun i => S b (fun j => lam i j k * (t.u i * t.v j))))

/-- `p` lies in the left kernel of flatten₁(λ) modulo 2 -/
def LeftAnn (a b c : Nat) (lam : Tensor) (p : Nat → Int) : Prop :=
  ∀ j k, j < b → k < c → 2 ∣ S a (fun i => p i * lam i j k)

/-- E has a flattening-1 representative Σ_t p_t ⊗ Q_t modulo 2 -/
def flat1 (ps : List ((Nat → Int) × (Nat → Nat → Int))) : Tensor := fun i j k =>
  LS ps (fun pq => pq.1 i * pq.2 j k)

theorem pair_add (a b c : Nat) (lam E F : Tensor) :
    pair a b c lam (fun i j k => E i j k + F i j k) = pair a b c lam E + pair a b c lam F := by
  unfold pair
  rw [← S_add]; apply S_congr; intro i _
  rw [← S_add]; apply S_congr; intro j _
  rw [← S_add]; apply S_congr; intro k _
  rw [Int.mul_add]

theorem pair_congr_mod2 (a b c : Nat) (lam E F : Tensor)
    (h : ∀ i j k, 2 ∣ E i j k - F i j k) : 2 ∣ pair a b c lam E - pair a b c lam F := by
  have : pair a b c lam E - pair a b c lam F =
      pair a b c lam (fun i j k => E i j k - F i j k) := by
    unfold pair
    rw [S_sub]; apply S_congr; intro i _
    rw [S_sub]; apply S_congr; intro j _
    rw [S_sub]; apply S_congr; intro k _
    rw [Int.mul_sub]
  rw [this]
  unfold pair
  apply S_dvd; intro i _; apply S_dvd; intro j _; apply S_dvd; intro k _
  exact dvd_mul_l (h i j k) _

/-- ⟨λ, J δ⟩ is even whenever λ ∈ ker Jᵀ (mod 2). -/
theorem pair_jac_even (a b c : Nat) (lam : Tensor) (P : List Pert)
    (hK : KerJT a b c lam (baseL P)) : 2 ∣ pair a b c lam (jacL P) := by
  have expand : pair a b c lam (jacL P) = LS P (fun p => pair a b c lam p.jac) := by
    unfold pair jacL
    rw [LS_S_swap]; apply S_congr; intro i _
    rw [LS_S_swap]; apply S_congr; intro j _
    rw [LS_S_swap]; apply S_congr; intro k _
    exact mul_LS _ _ _
  rw [expand]
  apply LS_dvd
  intro p hp
  have ⟨h1, h2, h3⟩ := hK p.base (by simp only [baseL]; exact List.mem_map_of_mem hp)
  have split : pair a b c lam p.jac =
      pair a b c lam (fun i j k => p.dlt.u i * p.base.v j * p.base.w k) +
      pair a b c lam (fun i j k => p.base.u i * p.dlt.v j * p.base.w k) +
      pair a b c lam (fun i j k => p.base.u i * p.base.v j * p.dlt.w k) := by
    unfold Pert.jac; rw [pair_add, pair_add]
  rw [split]
  refine Int.dvd_add (Int.dvd_add ?_ ?_) ?_
  · -- Σ_i x_i Σ_{jk} λ v w
    unfold pair
    have : ∀ i, S b (fun j => S c (fun k => lam i j k * (p.dlt.u i * p.base.v j * p.base.w k))) =
        p.dlt.u i * S b (fun j => S c (fun k => lam i j k * (p.base.v j * p.base.w k))) := by
      intro i; rw [← S_mul_left]; apply S_congr; intro j _; rw [← S_mul_left]; apply S_congr
      intro k _; grind
    simp only [this]
    apply S_dvd; intro i hi; exact dvd_mul_l (h1 i hi) _
  · unfold pair
    rw [S_swap]
    have : ∀ j, S a (fun i => S c (fun k => lam i j k * (p.base.u i * p.dlt.v j * p.base.w k))) =
        p.dlt.v j * S a (fun i => S c (fun k => lam i j k * (p.base.u i * p.base.w k))) := by
      intro j; rw [← S_mul_left]; apply S_congr; intro i _; rw [← S_mul_left]; apply S_congr
      intro k _; grind
    simp only [this]
    apply S_dvd; intro j hj; exact dvd_mul_l (h2 j hj) _
  · unfold pair
    rw [S3_swap_last a b c (fun i j k => lam i j k * (p.base.u i * p.base.v j * p.dlt.w k))]
    have : ∀ k, S a (fun i => S b (fun j => lam i j k * (p.base.u i * p.base.v j * p.dlt.w k))) =
        p.dlt.w k * S a (fun i => S b (fun j => lam i j k * (p.base.u i * p.base.v j))) := by
      intro k; rw [← S_mul_left]; apply S_congr; intro i _; rw [← S_mul_left]; apply S_congr
      intro j _; grind
    simp only [this]
    apply S_dvd; intro k hk; exact dvd_mul_l (h3 k hk) _

/-- ⟨λ, Σ_t p_t ⊗ Q_t⟩ is even when every p_t is in the left kernel of flatten₁ λ. -/
theorem pair_flat1_even (a b c : Nat) (lam : Tensor) (ps : List ((Nat → Int) × (Nat → Nat → Int)))
    (hA : ∀ pq ∈ ps, LeftAnn a b c lam pq.1) : 2 ∣ pair a b c lam (flat1 ps) := by
  have expand : pair a b c lam (flat1 ps) =
      LS ps (fun pq => S b (fun j => S c (fun k => pq.2 j k * S a (fun i => pq.1 i * lam i j k)))) := by
    unfold pair flat1
    have : S a (fun i => S b (fun j => S c (fun k => lam i j k * LS ps (fun pq => pq.1 i * pq.2 j k)))) =
        LS ps (fun pq => S a (fun i => S b (fun j => S c (fun k => lam i j k * (pq.1 i * pq.2 j k))))) := by
      rw [LS_S_swap]; apply S_congr; intro i _
      rw [LS_S_swap]; apply S_congr; intro j _
      rw [LS_S_swap]; apply S_congr; intro k _
      exact mul_LS _ _ _
    rw [this]
    simp only [LS]; congr 1; apply List.map_congr_left; intro pq _
    rw [S_swap]; apply S_congr; intro j _
    rw [S_swap]; apply S_congr; intro k _
    rw [← S_mul_left]; apply S_congr; intro i _; grind
  rw [expand]
  apply LS_dvd; intro pq hpq
  apply S_dvd; intro j hj; apply S_dvd; intro k hk
  exact dvd_mul_l (hA pq hpq j k hj hk) _

/-- A dual certificate for a list of column vectors -/
structure Cert (a b c : Nat) (base : List Term) (β : Tensor) (cols : List (Nat → Int)) where
  lam : Tensor
  ker : KerJT a b c lam base
  odd : ¬ 2 ∣ pair a b c lam β
  ann : ∀ p ∈ cols, LeftAnn a b c lam p

/-- 5. **Dual certificate criterion.** A certificate for the columns `ps.map Prod.fst`
excludes every representative β + Jδ ≡ Σ_t p_t ⊗ Q_t (mod 2) on the box. -/
theorem dual_certificate_excludes (a b c : Nat) (P : List Pert) (β : Tensor)
    (ps : List ((Nat → Int) × (Nat → Nat → Int)))
    (C : Cert a b c (baseL P) β (ps.map Prod.fst)) :
    ¬ (∀ i j k, i < a → j < b → k < c → 2 ∣ (β i j k + jacL P i j k) - flat1 ps i j k) := by
  intro h
  -- restrict congruence to the box by zeroing λ outside is unnecessary: pair only reads the box
  have hbox : 2 ∣ pair a b c C.lam (fun i j k => β i j k + jacL P i j k) - pair a b c C.lam (flat1 ps) := by
    have : pair a b c C.lam (fun i j k => β i j k + jacL P i j k) - pair a b c C.lam (flat1 ps) =
        S a (fun i => S b (fun j => S c (fun k =>
          C.lam i j k * ((β i j k + jacL P i j k) - flat1 ps i j k)))) := by
      unfold pair
      rw [S_sub]; apply S_congr; intro i _
      rw [S_sub]; apply S_congr; intro j _
      rw [S_sub]; apply S_congr; intro k _
      rw [Int.mul_sub]
    rw [this]
    apply S_dvd; intro i hi; apply S_dvd; intro j hj; apply S_dvd; intro k hk
    exact dvd_mul_l (h i j k hi hj hk) _
  have hjac := pair_jac_even a b c C.lam P C.ker
  have hflat := pair_flat1_even a b c C.lam ps (fun pq hpq => C.ann pq.1 (List.mem_map_of_mem hpq))
  rw [pair_add] at hbox
  apply C.odd
  have := Int.dvd_sub (Int.dvd_add hbox hflat) hjac
  have e : pair a b c C.lam β + pair a b c C.lam (jacL P) - pair a b c C.lam (flat1 ps) +
      pair a b c C.lam (flat1 ps) - pair a b c C.lam (jacL P) = pair a b c C.lam β := by omega
  rwa [e] at this

/-! ### 6. the lifting lower bound (flattening 1) -/

/-- A rank-one term contributes a flattening-1 piece u ⊗ (v w). -/
def toFlat1 (t : Term) : (Nat → Int) × (Nat → Nat → Int) := (t.u, fun j k => t.v j * t.w k)

theorem eval_eq_flat1 (L : List Term) (i j k : Nat) : eval L i j k = flat1 (L.map toFlat1) i j k := by
  simp only [eval, flat1, LS_map, toFlat1, Term.ten]
  simp only [LS]; congr 1; apply List.map_congr_left; intro t _; rw [Int.mul_assoc]

/-- **General Rank-Deficit Lifting Lower Bound (mode 1).**
Let the binary terms `baseL P` satisfy F - T = 2β.  Suppose an integer decomposition consists
of the lifted terms (u+2x, v+2y, w+2z) plus Δ extra terms, each having an even factor, and
equals T on the box.  If for EVERY list of Δ column vectors there is a dual certificate, this
is impossible.  (Contrapositive: Δ ≥ μ₁(D).) -/
theorem lifting_lower_bound_mode1 (a b c : Nat) (P : List Pert) (X : List (Term × Nat)) (T β : Tensor)
    (hbase : ∀ i j k, i < a → j < b → k < c → eval (baseL P) i j k - T i j k = 2 * β i j k)
    (hX : ∀ x ∈ X, EvenFactor x.1 x.2)
    (hlift : ∀ i j k, i < a → j < b → k < c →
      eval (liftedL P) i j k + eval (X.map Prod.fst) i j k = T i j k)
    (cert : ∀ cols : List (Nat → Int), cols.length = X.length → Cert a b c (baseL P) β cols) :
    False := by
  let H := extraHalf X
  let ps := H.map toFlat1
  have hred : ∀ i j k, i < a → j < b → k < c → 2 ∣ (β i j k + jacL P i j k) - flat1 ps i j k := by
    intro i j k hi hj hk
    have h1 := coset_reduction P T β (eval H) i j k
      (by rw [← extra_eval X hX]; exact hlift i j k hi hj hk) (hbase i j k hi hj hk)
    rw [← eval_eq_flat1]
    have : (β i j k + jacL P i j k) - eval H i j k =
        (eval H i j k + β i j k + jacL P i j k) - 2 * eval H i j k := by omega
    rw [this]; exact Int.dvd_sub h1 (Int.dvd_mul_right 2 _)
  have hlen : (ps.map Prod.fst).length = X.length := by simp [ps, H, extraHalf]
  exact dual_certificate_excludes a b c P β ps (cert _ hlen) hred

/-! ### modes 2 and 3 by permuting factor roles -/

def Term.sw12 (t : Term) : Term := ⟨t.v, t.u, t.w⟩
def Term.sw13 (t : Term) : Term := ⟨t.w, t.v, t.u⟩
def Pert.sw12 (p : Pert) : Pert := ⟨p.base.sw12, p.dlt.sw12⟩
def Pert.sw13 (p : Pert) : Pert := ⟨p.base.sw13, p.dlt.sw13⟩
def tsw12 (E : Tensor) : Tensor := fun i j k => E j i k
def tsw13 (E : Tensor) : Tensor := fun i j k => E k j i

theorem eval_sw12 (L : List Term) (i j k : Nat) : eval (L.map Term.sw12) i j k = eval L j i k := by
  simp only [eval, LS_map, Term.ten, Term.sw12]; simp only [LS]; congr 1
  apply List.map_congr_left; intro t _; grind

theorem eval_sw13 (L : List Term) (i j k : Nat) : eval (L.map Term.sw13) i j k = eval L k j i := by
  simp only [eval, LS_map, Term.ten, Term.sw13]; simp only [LS]; congr 1
  apply List.map_congr_left; intro t _; grind

theorem lifted_sw12 (P : List Pert) : liftedL (P.map Pert.sw12) = (liftedL P).map Term.sw12 := by
  simp only [liftedL, List.map_map]; rfl
theorem lifted_sw13 (P : List Pert) : liftedL (P.map Pert.sw13) = (liftedL P).map Term.sw13 := by
  simp only [liftedL, List.map_map]; rfl
theorem base_sw12 (P : List Pert) : baseL (P.map Pert.sw12) = (baseL P).map Term.sw12 := by
  simp only [baseL, List.map_map]; rfl
theorem base_sw13 (P : List Pert) : baseL (P.map Pert.sw13) = (baseL P).map Term.sw13 := by
  simp only [baseL, List.map_map]; rfl

def evenIdx12 (n : Nat) : Nat := match n with | 0 => 1 | 1 => 0 | _ => 2
def evenIdx13 (n : Nat) : Nat := match n with | 0 => 2 | 1 => 1 | _ => 0

theorem even_sw12 (t : Term) (n : Nat) (h : EvenFactor t n) : EvenFactor t.sw12 (evenIdx12 n) := by
  unfold EvenFactor at *; unfold evenIdx12
  match n, h with
  | 0, h => exact h
  | 1, h => exact h
  | m + 2, h => exact h

theorem even_sw13 (t : Term) (n : Nat) (h : EvenFactor t n) : EvenFactor t.sw13 (evenIdx13 n) := by
  unfold EvenFactor at *; unfold evenIdx13
  match n, h with
  | 0, h => exact h
  | 1, h => exact h
  | m + 2, h => exact h

/-- **Mode 2** (columns indexed by the second factor): certificates for flatten₁ of the
role-swapped problem, i.e. vectors p with Σ_j p_j λ(i,j,k) ≡ 0. -/
theorem lifting_lower_bound_mode2 (a b c : Nat) (P : List Pert) (X : List (Term × Nat)) (T β : Tensor)
    (hbase : ∀ i j k, i < a → j < b → k < c → eval (baseL P) i j k - T i j k = 2 * β i j k)
    (hX : ∀ x ∈ X, EvenFactor x.1 x.2)
    (hlift : ∀ i j k, i < a → j < b → k < c →
      eval (liftedL P) i j k + eval (X.map Prod.fst) i j k = T i j k)
    (cert : ∀ cols : List (Nat → Int), cols.length = X.length →
      Cert b a c (baseL (P.map Pert.sw12)) (tsw12 β) cols) : False := by
  let X' := X.map (fun x => (x.1.sw12, evenIdx12 x.2))
  apply lifting_lower_bound_mode1 b a c (P.map Pert.sw12) X' (tsw12 T) (tsw12 β)
  · intro i j k hi hj hk; rw [base_sw12, eval_sw12]; exact hbase j i k hj hi hk
  · intro x hx
    simp only [X', List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact even_sw12 y.1 y.2 (hX y hy)
  · intro i j k hi hj hk
    have : X'.map Prod.fst = (X.map Prod.fst).map Term.sw12 := by simp [X', List.map_map]
    rw [lifted_sw12, eval_sw12, this, eval_sw12]; exact hlift j i k hj hi hk
  · intro cols hc; exact cert cols (by simpa [X'] using hc)

/-- **Mode 3** (columns indexed by the third factor). -/
theorem lifting_lower_bound_mode3 (a b c : Nat) (P : List Pert) (X : List (Term × Nat)) (T β : Tensor)
    (hbase : ∀ i j k, i < a → j < b → k < c → eval (baseL P) i j k - T i j k = 2 * β i j k)
    (hX : ∀ x ∈ X, EvenFactor x.1 x.2)
    (hlift : ∀ i j k, i < a → j < b → k < c →
      eval (liftedL P) i j k + eval (X.map Prod.fst) i j k = T i j k)
    (cert : ∀ cols : List (Nat → Int), cols.length = X.length →
      Cert c b a (baseL (P.map Pert.sw13)) (tsw13 β) cols) : False := by
  let X' := X.map (fun x => (x.1.sw13, evenIdx13 x.2))
  apply lifting_lower_bound_mode1 c b a (P.map Pert.sw13) X' (tsw13 T) (tsw13 β)
  · intro i j k hi hj hk; rw [base_sw13, eval_sw13]; exact hbase k j i hk hj hi
  · intro x hx
    simp only [X', List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact even_sw13 y.1 y.2 (hX y hy)
  · intro i j k hi hj hk
    have : X'.map Prod.fst = (X.map Prod.fst).map Term.sw13 := by simp [X', List.map_map]
    rw [lifted_sw13, eval_sw13, this, eval_sw13]; exact hlift k j i hk hj hi
  · intro cols hc; exact cert cols (by simpa [X'] using hc)

/-- Δ = 0 special case: a single certificate (no column condition) blocks every lift of
rank R whose terms reduce to the binary ones — the classical mod-4 obstruction. -/
theorem no_lift_rank_R (a b c : Nat) (P : List Pert) (T β : Tensor)
    (hbase : ∀ i j k, i < a → j < b → k < c → eval (baseL P) i j k - T i j k = 2 * β i j k)
    (hlift : ∀ i j k, i < a → j < b → k < c → eval (liftedL P) i j k = T i j k)
    (C : Cert a b c (baseL P) β []) : False :=
  lifting_lower_bound_mode1 a b c P [] T β hbase (by simp)
    (fun i j k hi hj hk => by simp only [List.map_nil]; rw [show eval [] i j k = 0 from rfl]; simpa using hlift i j k hi hj hk)
    (fun cols hc => by
      have : cols = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
      subst this; exact C)

end RamseyMod4.Lifting
