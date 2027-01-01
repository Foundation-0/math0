import OAI.AtomBound

namespace OAI.BalancedTransport.Jet
noncomputable section

/- At each multiplication the same integer controls both the exact
absolute value and the error divided by the input tolerance. -/
private def sizeM (l : List A) : ℕ :=
  l.foldr (fun a s => (atomBound a + 2) * s) 1

def sizeP (p : P) : ℕ := p.foldr (fun l s => sizeM l + s) 0
def loss : P → ℕ := sizeP
def reval (r : A → ℚ) (p : P) : ℚ := (p.map fun l => (l.map r).prod).sum

private lemma prM : Primrec sizeM :=
  Primrec.list_foldr (h := fun _ : List A => fun r : A × ℕ => (atomBound r.1 + 2) * r.2)
    Primrec.id (.const 1) (.mk <| Primrec.nat_mul.comp
      (Primrec.nat_add.comp (prAtomBound.comp (Primrec.fst.comp Primrec.snd)) (.const 2))
      (Primrec.snd.comp Primrec.snd))

theorem prSize : Primrec sizeP :=
  Primrec.list_foldr (h := fun _ : P => fun r : List A × ℕ => sizeM r.1 + r.2)
    Primrec.id (.const 0) (.mk <| Primrec.nat_add.comp
      (prM.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))

theorem prLoss : Primrec loss := prSize

private lemma mono_bound {v : A → ℝ} (hv : ∀ a, |v a| ≤ atomBound a) (l : List A) :
    |mono v l| ≤ sizeM l := by
  induction l with
  | nil => simp [mono,sizeM]
  | cons a l ih =>
    simp only [mono, List.map_cons, List.prod_cons, sizeM, List.foldr_cons, abs_mul,
      Nat.cast_mul, Nat.cast_add] at *
    exact mul_le_mul ((hv a).trans (le_add_of_nonneg_right (by positivity))) ih
      (abs_nonneg _) (by positivity)

theorem eval_bound (M : FiniteMachine) (w : Input M) (z : Z)
    (ht : z.1 ∈ Set.Icc 0 1) (hx : ‖z.2‖ ≤ 5) (p : P) :
    |eval (atom (signal M w) z) p| ≤ sizeP p := by
  induction p with
  | nil => simp [eval,sizeP]
  | cons l p ih =>
    simp only [eval, List.map_cons, List.sum_cons, sizeP, List.foldr_cons, Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (mono_bound (atom_le M w z ht hx) l) ih)

private lemma mono_error {v : A → ℝ} (hv : ∀ a, |v a| ≤ atomBound a)
    (l : List A) (n : ℕ) (r : A → ℚ) (hr : ∀ a, |(r a : ℝ) - v a| ≤ error n) :
    |((l.map r).prod : ℝ) - mono v l| ≤ sizeM l * error n := by
  have hn : 0 ≤ error n := by unfold error; positivity
  have hn' : error n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  induction l with
  | nil => simpa [mono,sizeM] using hn
  | cons a l ih =>
    have h : |(r a : ℝ)| ≤ (atomBound a : ℝ) + 1 := by
      calc
        _ = |v a + ((r a : ℝ) - v a)| := by ring_nf
        _ ≤ _ := (abs_add_le ..).trans (add_le_add (hv a) ((hr a).trans hn'))
    rw [List.map_cons, List.prod_cons, Rat.cast_mul]
    have eqm : mono v (a :: l) = v a * mono v l := by simp [mono]
    rw [eqm]
    calc
      _ = |(r a : ℝ) * (((l.map r).prod : ℝ) - mono v l) +
            ((r a : ℝ) - v a) * mono v l| := by ring_nf
      _ ≤ _ := abs_add_le ..
      _ ≤ ((atomBound a : ℝ) + 1) * (sizeM l * error n) +
          error n * sizeM l := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul h ih (abs_nonneg _) (by positivity))
          (mul_le_mul (hr a) (mono_bound hv l) (abs_nonneg _) hn)
      _ = _ := by simp only [sizeM,List.foldr_cons]; push_cast; ring

theorem eval_error (M : FiniteMachine) (w : Input M) (z : Z)
    (ht : z.1 ∈ Set.Icc 0 1) (hx : ‖z.2‖ ≤ 5) (p : P) (n : ℕ) (r : A → ℚ)
    (hr : ∀ a, |(r a : ℝ) - atom (signal M w) z a| ≤ error n) :
    |((reval r p : ℚ) : ℝ) - eval (atom (signal M w) z) p| ≤ loss p * error n := by
  induction p with
  | nil => simp [eval,reval,loss,sizeP]
  | cons l p ih =>
    simp only [reval,eval, List.map_cons, List.sum_cons, loss, sizeP, List.foldr_cons,
      Rat.cast_add, add_sub_add_comm, Nat.cast_add, add_mul]
    exact (abs_add_le ..).trans (add_le_add (mono_error (atom_le M w z ht hx) l n r hr) ih)

end
end OAI.BalancedTransport.Jet
