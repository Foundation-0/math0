import OAI.Jet
import OAI.Rational

namespace OAI.BalancedTransport.Jet
noncomputable section
open RationalCoding

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- Total computable folds, including operations on densely numbered rationals. -/
theorem compute_fold [Inhabited β] {f : α → List β} {g : α → γ} {h : α → β × γ → γ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldr (fun b s => h a (b,s)) (g a) := by
  let l (a : α) := (f a).reverse
  have hl : Computable l := Computable.list_reverse.comp hf
  let step (a : α) (p : ℕ × γ) := h a (((l a)[p.1]?).getD default, p.2)
  have hs : Computable₂ step := .mk <| hh.comp Computable.fst
    ((Computable.option_getD (Computable.list_getElem?.comp (hl.comp Computable.fst)
      (Computable.fst.comp Computable.snd)) (.const default)).pair
      (Computable.snd.comp Computable.snd))
  refine (Computable.nat_rec (Computable.list_length.comp hl) hg hs).of_eq ?_
  intro a
  have hi (n : ℕ) (hn : n ≤ (l a).length) :
      Nat.rec (motive := fun _ => γ) (g a) (fun y v => step a (y,v)) n =
      ((l a).take n).foldl (fun s b => h a (b,s)) (g a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.take_succ_eq_append_getElem hn,List.foldl_append, ← ih (by omega)]
      simp [step,List.getElem?_eq_getElem hn]
  rw [hi _ le_rfl,List.take_length]
  simp [l,List.foldl_reverse]

theorem compute_eval {r : α → A → ℚ} {p : α → P}
    (hr : Computable₂ r) (hp : Computable p) :
    Computable fun x => ((p x).map fun l => (l.map (r x)).prod).sum := by
  have hm : Computable₂ (fun x : α => fun l : List A => (l.map (r x)).prod) := by
    refine .mk <| (compute_fold (h := fun x : α × List A => fun s : A × ℚ =>
      r x.1 s.1 * s.2) Computable.snd (.const 1) (.mk <|
        ratMul.comp (hr.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp Computable.snd)) (Computable.snd.comp Computable.snd))).of_eq ?_
    rintro ⟨x,l⟩
    dsimp
    induction l <;> simp [*]
  refine (compute_fold (h := fun x : α => fun s : List A × ℚ =>
    (s.1.map (r x)).prod + s.2) hp (.const 0) (.mk <|
      ratAdd.comp (hm.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd))).of_eq ?_
  intro x
  induction p x <;> simp [*]

def inside (q : ℚ) := bif decide (-5 ≤ q) then decide (q ≤ 5) else false
def box (z : RationalPoint) :=
  bif decide (z.1 ≤ 1) then
    bif inside (z.2 0) then bif inside (z.2 1) then inside (z.2 2) else false
    else false
  else false

theorem box_comp : Computable box := by
  have c : Computable inside := Computable.cond (ratLe.comp (.const (-5)) Computable.id)
    (ratLe.comp Computable.id (.const 5)) (.const false)
  have f (i : Fin 3) : Computable (fun z : RationalPoint => inside (z.2 i)) :=
    c.comp (Computable.fin_app.comp Computable.snd (.const i))
  exact Computable.cond (ratLe.comp Computable.fst (.const 1))
    (Computable.cond (f 0) (Computable.cond (f 1) (f 2) (.const false)) (.const false))
    (.const false)

theorem box_iff (z : RationalPoint) :
    box z = true ↔ (z.1 : ℝ) ≤ 1 ∧ ‖rationalSpace z.2‖ ≤ 5 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 5)]
  simp only [Real.norm_eq_abs, abs_le, rationalSpace]
  simp [Fin.forall_fin_succ,box,inside]
  norm_cast

theorem loss_precision (n k : ℕ) : k * error (n+k) ≤ error n := by
  have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  unfold error
  rw [pow_add, mul_left_comm, inv_pow, inv_pow]
  calc
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * (2 ^ k * (2 ^ k)⁻¹) := by gcongr
    _ = _ := by simp

abbrev Table := ℕ × RationalPoint × A × ℕ → ℚ
abbrev Query := ℕ × MultiIndex × RationalPoint × ℕ

def readPoly (E : Table) (L : P → ℕ) (p : P) (x : Query) : ℚ :=
  let u := many p x.2.1
  let n := x.2.2.2 + L u
  let r := fun a : A => E (x.1,x.2.2.1,a,n)
  bif box x.2.2.1 then (u.map fun l => (l.map r).prod).sum else 0

theorem readPoly_comp {E : Table} {L : P → ℕ}
    (hE : Computable E) (hL : Primrec L) (p : P) : Computable (readPoly E L p) := by
  have hu : Primrec (fun x : Query => many p x.2.1) :=
    (prMany p).comp (Primrec.fst.comp Primrec.snd)
  have hn : Primrec (fun x : Query => x.2.2.2 + L (many p x.2.1)) :=
    Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (hL.comp hu)
  have hz : Computable (fun x : Query => x.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hr : Computable₂ (fun x : Query => fun a : A =>
      E (x.1,x.2.2.1,a,x.2.2.2 + L (many p x.2.1))) :=
    .mk <| hE.comp ((Computable.fst.comp Computable.fst).pair
      ((hz.comp Computable.fst).pair (Computable.snd.pair (hn.to_comp.comp Computable.fst))))
  exact Computable.cond (box_comp.comp hz) (compute_eval hr hu.to_comp) (.const 0)

theorem vec_comp {E : Table} {L : P → ℕ}
    (hE : Computable E) (hL : Primrec L) (p : Fin 3 → P) :
    Computable (fun x : Query => fun i => readPoly E L (p i) x) := by
  refine (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn
    (fun i => readPoly_comp hE hL (p i)))).of_eq ?_
  intro x
  funext i
  simp

def cap (S : P → ℕ) (p : Fin 3 → P) (a : MultiIndex) : ℕ :=
  S (many (p 0) a) + S (many (p 1) a) + S (many (p 2) a)

theorem cap_comp {S : P → ℕ} (hs : Primrec S) (p : Fin 3 → P) :
    Primrec (cap S p) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (hs.comp (prMany (p 0))) (hs.comp (prMany (p 1))))
    (hs.comp (prMany (p 2)))

theorem cap_le (S : P → ℕ) (p : Fin 3 → P) (a : MultiIndex) (i : Fin 3) :
    S (many (p i) a) ≤ cap S p a := by
  unfold cap
  fin_cases i <;> simp only [Fin.reduceFinMk] <;> omega

end
end OAI.BalancedTransport.Jet
