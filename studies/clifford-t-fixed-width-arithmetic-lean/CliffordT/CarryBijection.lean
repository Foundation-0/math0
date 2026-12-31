import CliffordT.ANF

/-!
# The carry change of coordinates

Input wire `i` is written as `X i ⊕ G i (X 0, …, X (i-1))`.  Such a map is unitriangular,
hence a bijection of `n`-bit inputs; both directions are proved by forward induction on the
wire index.  `carryCoords` computes the coordinates of a carry chain from its stage list.
-/

namespace CliffordT

/-- Every correction polynomial only mentions strictly earlier wires. -/
def triangular : Nat → List (List Nat) → Bool
  | _, [] => true
  | i, G :: Gs => G.all (fun m => Nat.blt m (2 ^ i)) && triangular (i + 1) Gs

/-- Coordinate polynomials: wire `i` is `X i ⊕ G i`. -/
def coords : Nat → List (List Nat) → List (List Nat)
  | _, [] => []
  | i, G :: Gs => ins (2 ^ i) G :: coords (i + 1) Gs

theorem coords_length (i Gs) : (coords i Gs).length = Gs.length := by
  induction Gs generalizing i with
  | nil => rfl
  | cons G Gs ih => simp [coords, ih]

theorem poly_below {N i : Nat} {G : List Nat} {X X' : Env}
    (hG : G.all (fun m => Nat.blt m (2 ^ i)) = true) (h : ∀ j, j < i → X j = X' j) :
    poly N G X = poly N G X' := by
  apply poly_congr
  intro m hm j hj
  apply h
  have hlt : m < 2 ^ i := by
    have := List.all_eq_true.mp hG m hm
    simpa [Nat.blt_eq] using this
  rcases Nat.lt_or_ge j i with h' | h'
  · exact h'
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) h'))]
      at hj
    cases hj

/-- **Surjectivity.**  Every input assignment is the image of some coordinate vector. -/
theorem coords_surjective {N : Nat} (x : Env) :
    ∀ (Gs : List (List Nat)) (i : Nat) (X0 : Env), triangular i Gs = true →
    i + Gs.length ≤ N →
    ∃ X : Env, (∀ j, j < i → X j = X0 j) ∧
      ∀ j, j < Gs.length → poly N ((coords i Gs).getD j []) X = x (i + j) := by
  intro Gs
  induction Gs with
  | nil => intro i X0 _ _; exact ⟨X0, fun _ _ => rfl, fun j h => by simp at h⟩
  | cons G Gs ih =>
    intro i X0 ht hN
    simp only [triangular, Bool.and_eq_true] at ht
    simp only [List.length_cons] at hN
    obtain ⟨X, h1, h2⟩ := ih (i + 1) (upd X0 i (x i ^^ poly N G X0)) ht.2 (by omega)
    refine ⟨X, ?_, ?_⟩
    · intro j hj; rw [h1 j (by omega), upd_ne _ _ (by omega)]
    · intro j hj
      cases j with
      | zero =>
        have hi : decide (i < N) = true := decide_eq_true (by omega)
        have hb : poly N G X = poly N G X0 :=
          poly_below ht.1 fun j hj => by rw [h1 j (by omega), upd_ne _ _ (by omega)]
        simp only [coords, List.getD_cons_zero, poly_ins, mon_pow, hi, hb, h1 i (by omega),
          upd_same, Nat.add_zero, Bool.true_and]
        cases x i <;> cases poly N G X0 <;> rfl
      | succ j =>
        have := h2 j (by simpa using hj)
        simp only [coords, List.getD_cons_succ]
        rw [this]; congr 1; omega

/-- **Injectivity.**  Coordinate vectors with the same image agree on every wire. -/
theorem coords_injective {N : Nat} {X X' : Env} :
    ∀ (Gs : List (List Nat)) (i : Nat), triangular i Gs = true → i + Gs.length ≤ N →
    (∀ j, j < i → X j = X' j) →
    (∀ j, j < Gs.length → poly N ((coords i Gs).getD j []) X
      = poly N ((coords i Gs).getD j []) X') →
    ∀ j, j < i + Gs.length → X j = X' j := by
  intro Gs
  induction Gs with
  | nil => intro i _ _ h _ j hj; exact h j (by simpa using hj)
  | cons G Gs ih =>
    intro i ht hN hlow h j hj
    simp only [triangular, Bool.and_eq_true] at ht
    simp only [List.length_cons] at hN hj
    have hi : decide (i < N) = true := decide_eq_true (by omega)
    have h0 := h 0 (by simp)
    simp only [coords, List.getD_cons_zero, poly_ins, mon_pow, hi, Bool.true_and,
      poly_below ht.1 hlow] at h0
    have hXi : X i = X' i := by
      revert h0; cases X i <;> cases X' i <;> cases poly N G X' <;> simp
    refine ih (i + 1) ht.2 (by omega) ?_ ?_ j (by omega)
    · intro k hk
      rcases Nat.lt_or_ge k i with h' | h'
      · exact hlow k h'
      · have : k = i := by omega
        subst this; exact hXi
    · intro k hk
      have := h (k + 1) (by simp only [List.length_cons]; omega)
      simpa only [coords, List.getD_cons_succ] using this

/-! ## Carry chains -/

/-- Majority form of a carry step. -/
theorem carry_identity : ∀ a b r : Bool,
    ((a && b) ^^ ((a ^^ b) && r)) = (a ^^ ((a ^^ r) && (a ^^ b))) := by decide

theorem merge_identity : ∀ u v r s t : Bool,
    ((u && t) ^^ (r && (v ^^ (s && t)))) = (((u ^^ (s && r)) && t) ^^ (r && v)) := by decide

theorem share_identity : ∀ u c d p q w : Bool,
    ((u && (q ^^ w)) ^^ (c && (d ^^ (p && (q ^^ w)))))
      = (((u ^^ (c && p)) && (q ^^ w)) ^^ (c && d)) := by decide

/-- One carry stage: operands `a`, `b`, carry wire `z`, corrections `(j, w)`. -/
structure Stage where
  a : Nat
  b : Nat
  z : Nat
  corr : List (Nat × Nat)

/-- Correction `Σ g j · input w`; `gs` lists the earlier carry wires. -/
def corrPoly (gs : List Nat) : List (Nat × Nat) → Option (List Nat)
  | [] => some []
  | (j, w) :: J =>
    match gs[j]?, corrPoly gs J with
    | some z, some p => some (addP (mulP [2 ^ z] [2 ^ w]) p)
    | _, _ => none

/-- Corrections `u + (u + r) p + E` for each stage, keyed by carry wire. -/
def carryStages (inv : Bool) :
    List Nat → List Nat → List Stage → Option (List (Nat × List Nat))
  | _, _, [] => some []
  | gs, r, st :: rest =>
    let u := addP [2 ^ st.a] (if inv then [0] else [])
    let p := addP u [2 ^ st.b]
    match corrPoly gs st.corr, carryStages inv (gs ++ [st.z]) [2 ^ st.z] rest with
    | some E, some out => some ((st.z, addP (addP u (mulP (addP u r) p)) E) :: out)
    | _, _ => none

def lookupStage (i : Nat) : List (Nat × List Nat) → List Nat
  | [] => []
  | (z, p) :: rest => if Nat.beq z i then p else lookupStage i rest

/-- Corrections of an `n`-wire input register for a carry chain. -/
def carryCorrections (n : Nat) (inv : Bool) (stages : List Stage) : Option (List (List Nat)) :=
  match carryStages inv [] [] stages with
  | some out => some ((List.range n).map (lookupStage · out))
  | none => none

end CliffordT
