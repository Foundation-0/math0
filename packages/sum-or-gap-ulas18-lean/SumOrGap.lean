namespace SumOrGap

abbrev Mat (m n : Nat) := Fin m → Fin n → Bool

def b2n (b : Bool) : Nat := match b with | true => 1 | false => 0

def sumFin : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _+1, f => f 0 + sumFin (fun i => f i.succ)

def matWeight {m n : Nat} (M : Mat m n) :=
  sumFin (fun i => sumFin (fun j => b2n (M i j)))

def natEqb (a b : Nat) : Bool := if a = b then true else false

theorem natEqb_self (a : Nat) : natEqb a a = true := by
  unfold natEqb
  exact ite_eq_left rfl

theorem natEqb_false_of_ne {a b : Nat} (h : a ≠ b) : natEqb a b = false := by
  unfold natEqb
  exact ite_eq_right h

def idMat (N : Nat) : Mat N N := fun i j => natEqb i.val j.val

def pairIdx {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a*b) :=
  ⟨i.val*b+j.val, by
    have hi : i.val + 1 ≤ a := Nat.succ_le_of_lt i.isLt
    have hmul : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
    have hb : i.val * b + j.val < (i.val + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left j.isLt _
    exact Nat.lt_of_lt_of_le hb hmul⟩

def fstIdx {a b : Nat} (i : Fin (a*b)) : Fin a :=
  ⟨i.val/b, by
    by_cases hb : b = 0
    · subst hb
      exact Fin.elim0 i
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb
      exact (Nat.div_lt_iff_lt_mul hbpos).mpr i.isLt⟩

def sndIdx {a b : Nat} (i : Fin (a*b)) : Fin b :=
  ⟨i.val%b, by
    by_cases hb : b = 0
    · subst hb
      exact Fin.elim0 i
    · exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)⟩

def kron {m1 n1 m2 n2 : Nat} (A : Mat m1 n1) (B : Mat m2 n2) :
    Mat (m1*m2) (n1*n2) :=
  fun i j => A (fstIdx i) (fstIdx j) && B (sndIdx i) (sndIdx j)

def IsK22Free {m n : Nat} (M : Mat m n) :=
  ∀ (i1 i2 : Fin m) (j1 j2 : Fin n), i1 ≠ i2 → j1 ≠ j2 →
    M i1 j1 = true → M i1 j2 = true → M i2 j1 = true → M i2 j2 = true → False

abbrev Rect (m n : Nat) := (Fin m → Bool) × (Fin n → Bool)

def IsRectPartition {m n : Nat} (M : Mat m n) (k : Nat) (rects : Fin k → Rect m n) :=
  ∀ (i : Fin m) (j : Fin n),
    sumFin (fun r => b2n ((rects r).1 i && (rects r).2 j)) = b2n (M i j)

def HasSumRankLe {m n : Nat} (M : Mat m n) (k : Nat) :=
  ∃ rs : Fin k → Rect m n, IsRectPartition M k rs

def rectPWeight {m n k : Nat} (rs : Fin k → Rect m n) :=
  sumFin (fun r => sumFin (fun i => b2n ((rs r).1 i)))

def rectQWeight {m n k : Nat} (rs : Fin k → Rect m n) :=
  sumFin (fun r => sumFin (fun j => b2n ((rs r).2 j)))

theorem sumFin_succ {k : Nat} (f : Fin (k+1) → Nat) :
    sumFin f = f 0 + sumFin (fun i : Fin k => f i.succ) := rfl

theorem sumFin_congr {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [sumFin, sumFin, h 0,
        ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]

theorem sumFin_cast {k l : Nat} (h : k = l) (f : Fin k → Nat) :
    sumFin f = sumFin (fun x : Fin l => f (Fin.cast h.symm x)) := by
  subst h
  rfl

theorem sumFin_add {k : Nat} (f g : Fin k → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction k with
  | zero => rfl
  | succ n ih =>
      simp [sumFin, ih]
      omega

theorem sumFin_le {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      rw [sumFin, sumFin]
      exact Nat.add_le_add (h 0) (ih _ _ (fun i => h i.succ))

theorem sumFin_mul_left {k : Nat} (c : Nat) (f : Fin k → Nat) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [sumFin, sumFin, ih, Nat.mul_add]

theorem sumFin_const {k : Nat} (c : Nat) :
    sumFin (fun _ : Fin k => c) = k * c := by
  induction k with
  | zero => rw [sumFin, Nat.zero_mul]
  | succ n ih =>
      rw [sumFin, ih, Nat.succ_mul]
      omega

theorem sumFin_eq_zero_iff {k : Nat} (f : Fin k → Nat) :
    sumFin f = 0 ↔ ∀ i, f i = 0 := by
  induction k with
  | zero =>
      constructor
      · intro _ i
        exact Fin.elim0 i
      · intro _
        rfl
  | succ n ih =>
      constructor
      · intro h i
        rw [sumFin] at h
        have h0 : f 0 = 0 := by omega
        have ht : sumFin (fun x => f x.succ) = 0 := by omega
        cases i using Fin.cases with
        | zero => exact h0
        | succ x => exact (ih _).mp ht x
      · intro h
        rw [sumFin]
        have h0 : f 0 = 0 := h 0
        have ht : sumFin (fun x => f x.succ) = 0 := by
          apply (ih _).mpr
          intro x
          exact h x.succ
        omega

theorem sumFin_pos_of_mem {k : Nat} (f : Fin k → Nat) (i : Fin k) (h : 0 < f i) :
    0 < sumFin f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      rw [sumFin]
      cases i using Fin.cases with
      | zero => omega
      | succ x =>
          have ht : 0 < sumFin (fun y => f y.succ) := ih _ x h
          omega

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin (fun i => sumFin (fun j => f i j)) =
      sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
      symm
      apply (sumFin_eq_zero_iff _).mpr
      intro j
      rfl
  | succ p ih =>
      simp [sumFin, ih]
      rw [sumFin_add]

theorem sumFin_eq_single {k : Nat} (x : Fin k) (f : Fin k → Nat)
    (h : ∀ y, y ≠ x → f y = 0) : sumFin f = f x := by
  induction k with
  | zero => exact Fin.elim0 x
  | succ n ih =>
      rw [sumFin]
      cases x using Fin.cases with
      | zero =>
          have ht : sumFin (fun y => f y.succ) = 0 := by
            apply (sumFin_eq_zero_iff _).mpr
            intro y
            apply h
            intro hy
            exact Fin.succ_ne_zero y hy
          omega
      | succ x0 =>
          have h0 : f 0 = 0 := by
            apply h
            intro hz
            exact (Fin.succ_ne_zero x0) hz.symm
          have ht := ih x0 (fun y => f y.succ) (by
            intro y hy
            apply h
            intro hs
            apply hy
            exact Fin.succ_inj.mp hs)
          omega

theorem sumFin_delta {k : Nat} (x : Fin k) (c : Nat) :
    sumFin (fun y => if y = x then c else 0) = c := by
  have h := sumFin_eq_single x (fun y => if y = x then c else 0) (by
    intro y hy
    simp [hy])
  rw [h]
  simp

theorem fstIdx_pairIdx {a b : Nat} (i : Fin a) (j : Fin b) :
    fstIdx (pairIdx i j) = i := by
  apply Fin.ext
  by_cases hb : b = 0
  · subst hb
    exact Fin.elim0 j
  · change (i.val * b + j.val) / b = i.val
    rw [Nat.mul_comm i.val b, Nat.mul_add_div (Nat.pos_of_ne_zero hb)]
    have hj : j.val / b = 0 := Nat.div_eq_of_lt j.isLt
    omega

theorem sndIdx_pairIdx {a b : Nat} (i : Fin a) (j : Fin b) :
    sndIdx (pairIdx i j) = j := by
  apply Fin.ext
  by_cases hb : b = 0
  · subst hb
    exact Fin.elim0 j
  · change (i.val * b + j.val) % b = j.val
    rw [Nat.mul_comm i.val b, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt j.isLt

theorem pairIdx_fstIdx_sndIdx {a b : Nat} (x : Fin (a*b)) :
    pairIdx (fstIdx x) (sndIdx x) = x := by
  apply Fin.ext
  by_cases hb : b = 0
  · subst hb
    exact Fin.elim0 x
  · change (x.val / b) * b + x.val % b = x.val
    rw [Nat.mul_comm (x.val / b) b]
    exact Nat.div_add_mod x.val b

theorem sumFin_append {p q : Nat} (f : Fin (p+q) → Nat) :
    sumFin f =
      sumFin (fun i : Fin p => f ⟨i.val, Nat.lt_add_right q i.isLt⟩) +
      sumFin (fun j : Fin q => f ⟨p+j.val, Nat.add_lt_add_left j.isLt p⟩) := by
  induction p with
  | zero =>
      rw [sumFin_cast (Nat.zero_add q) f]
      simp [sumFin]
      apply sumFin_congr
      intro j
      rfl
  | succ p ih =>
      rw [sumFin_cast (Nat.succ_add p q) f]
      rw [sumFin]
      have hit := ih (fun x : Fin (p+q) => f (Fin.cast (Nat.succ_add p q).symm x.succ))
      rw [hit]
      rw [sumFin_succ (fun i : Fin (p+1) => f ⟨i.val, Nat.lt_add_right q i.isLt⟩)]
      have hhead : f (Fin.cast (Nat.succ_add p q).symm 0) =
          (fun i : Fin (p+1) => f ⟨i.val, Nat.lt_add_right q i.isLt⟩) 0 := by
        apply congrArg f
        apply Fin.ext
        rfl
      simp only [] at hhead
      have hfirst :
          sumFin (fun i : Fin p => f (Fin.cast (Nat.succ_add p q).symm
            ((⟨i.val, Nat.lt_add_right q i.isLt⟩ : Fin (p+q)).succ))) =
            sumFin (fun i : Fin p => f ⟨i.succ.val, Nat.lt_add_right q i.succ.isLt⟩) := by
        apply sumFin_congr
        intro i
        apply congrArg f
        apply Fin.ext
        rfl
      have hsecond :
          sumFin (fun j : Fin q => f (Fin.cast (Nat.succ_add p q).symm
            ((⟨p+j.val, Nat.add_lt_add_left j.isLt p⟩ : Fin (p+q)).succ))) =
            sumFin (fun j : Fin q => f ⟨p+1+j.val, Nat.add_lt_add_left j.isLt (p+1)⟩) := by
        apply sumFin_congr
        intro j
        apply congrArg f
        apply Fin.ext
        rw [Fin.val_cast, Fin.val_succ]
        change p + j.val + 1 = p + 1 + j.val
        omega
      omega

theorem sumFin_pairIdx {a b : Nat} (f : Fin (a*b) → Nat) :
    sumFin f = sumFin (fun i : Fin a => sumFin (fun j : Fin b => f (pairIdx i j))) := by
  induction a with
  | zero =>
      rw [sumFin_cast (Nat.zero_mul b) f]
      simp [sumFin]
  | succ p ih =>
      have hs : (p+1)*b = b+p*b := by
        rw [Nat.succ_mul, Nat.add_comm]
      rw [sumFin_cast hs f]
      rw [sumFin_append (fun x : Fin (b+p*b) => f (Fin.cast hs.symm x))]
      have hit := ih (fun x : Fin (p*b) =>
        f (Fin.cast hs.symm ⟨b+x.val, Nat.add_lt_add_left x.isLt b⟩))
      rw [hit]
      rw [sumFin_succ (fun i : Fin (p+1) => sumFin (fun j : Fin b => f (pairIdx i j)))]
      have hfirst :
          sumFin (fun x : Fin b => f (Fin.cast hs.symm ⟨x.val, Nat.lt_add_right (p*b) x.isLt⟩)) =
            sumFin (fun j : Fin b => f (pairIdx 0 j)) := by
        apply sumFin_congr
        intro x
        apply congrArg f
        apply Fin.ext
        rw [Fin.val_cast]
        change x.val = 0 * b + x.val
        omega
      have hrest :
          sumFin (fun i : Fin p => sumFin (fun j : Fin b =>
            f (Fin.cast hs.symm ⟨b+(pairIdx i j).val, by
              have hp : (pairIdx i j).val < p*b := (pairIdx i j).isLt
              exact Nat.add_lt_add_left hp b⟩))) =
            sumFin (fun i : Fin p => sumFin (fun j : Fin b => f (pairIdx i.succ j))) := by
        apply sumFin_congr
        intro i
        apply sumFin_congr
        intro j
        apply congrArg f
        apply Fin.ext
        rw [Fin.val_cast]
        change b + (i.val*b+j.val) = (i.val+1)*b+j.val
        rw [Nat.succ_mul]
        omega
      omega

def emptyRect {m n : Nat} : Rect m n := ((fun _ => false), (fun _ => false))

def padRectSeq {m n k : Nat} (rs : Fin k → Rect m n) : Fin (k+1) → Rect m n :=
  fun x => Fin.cases (motive := fun _ : Fin (k+1) => Rect m n) emptyRect rs x

theorem hasSumRankLe_mono {m n k1 k2 : Nat} {M : Mat m n} (h : k1 ≤ k2) :
    HasSumRankLe M k1 → HasSumRankLe M k2 := by
  induction h with
  | refl => exact id
  | step hle ih =>
      intro hk
      obtain ⟨rs, hp⟩ := ih hk
      refine ⟨padRectSeq rs, ?_⟩
      intro i j
      rw [sumFin]
      have htail :
          sumFin (fun x => b2n (((padRectSeq rs) x.succ).1 i &&
            ((padRectSeq rs) x.succ).2 j)) =
            sumFin (fun r => b2n ((rs r).1 i && (rs r).2 j)) := rfl
      rw [htail, hp i j]
      simp [padRectSeq, emptyRect, b2n]

theorem rank_sum_id_kron_upper {m n N r : Nat} (B : Mat m n) (hB : HasSumRankLe B r) :
    HasSumRankLe (kron (idMat N) B) (N*r) := by
  obtain ⟨rs, hp⟩ := hB
  let rs' : Fin (N*r) → Rect (N*m) (N*n) := fun s =>
    ((fun i => natEqb (fstIdx i).val (fstIdx s).val && (rs (sndIdx s)).1 (sndIdx i)),
     (fun j => natEqb (fstIdx j).val (fstIdx s).val && (rs (sndIdx s)).2 (sndIdx j)))
  refine ⟨rs', ?_⟩
  intro i j
  rw [sumFin_pairIdx (fun s : Fin (N*r) => b2n ((rs' s).1 i && (rs' s).2 j))]
  have houter := sumFin_eq_single (fstIdx i)
    (fun b : Fin N => sumFin (fun t : Fin r =>
      b2n ((rs' (pairIdx b t)).1 i && (rs' (pairIdx b t)).2 j))) (by
    intro y hy
    apply (sumFin_eq_zero_iff _).mpr
    intro t
    have hne : (fstIdx i).val ≠ y.val := by
      intro hxy
      exact hy (Fin.ext hxy.symm)
    have hb : natEqb (fstIdx i).val y.val = false := natEqb_false_of_ne hne
    change b2n ((natEqb (fstIdx i).val (fstIdx (pairIdx y t)).val && (rs (sndIdx (pairIdx y t))).1 (sndIdx i)) &&
      (natEqb (fstIdx j).val (fstIdx (pairIdx y t)).val && (rs (sndIdx (pairIdx y t))).2 (sndIdx j))) = 0
    rw [fstIdx_pairIdx, hb]
    rfl)
  rw [houter]
  by_cases hblocks : fstIdx j = fstIdx i
  · have hcover :
        sumFin (fun t : Fin r => b2n ((rs' (pairIdx (fstIdx i) t)).1 i &&
          (rs' (pairIdx (fstIdx i) t)).2 j)) =
          sumFin (fun t : Fin r => b2n ((rs t).1 (sndIdx i) && (rs t).2 (sndIdx j))) := by
      apply sumFin_congr
      intro t
      change b2n ((natEqb (fstIdx i).val (fstIdx (pairIdx (fstIdx i) t)).val &&
          (rs (sndIdx (pairIdx (fstIdx i) t))).1 (sndIdx i)) &&
        (natEqb (fstIdx j).val (fstIdx (pairIdx (fstIdx i) t)).val &&
          (rs (sndIdx (pairIdx (fstIdx i) t))).2 (sndIdx j))) =
        b2n ((rs t).1 (sndIdx i) && (rs t).2 (sndIdx j))
      rw [fstIdx_pairIdx, sndIdx_pairIdx, hblocks, natEqb_self]
      simp only [Bool.true_and]
    rw [hcover, hp (sndIdx i) (sndIdx j)]
    change b2n (B (sndIdx i) (sndIdx j)) =
      b2n (natEqb (fstIdx i).val (fstIdx j).val && B (sndIdx i) (sndIdx j))
    rw [hblocks, natEqb_self, Bool.true_and]
  · have hzero :
        sumFin (fun t : Fin r => b2n ((rs' (pairIdx (fstIdx i) t)).1 i &&
          (rs' (pairIdx (fstIdx i) t)).2 j)) = 0 := by
      apply (sumFin_eq_zero_iff _).mpr
      intro t
      have hne : (fstIdx j).val ≠ (fstIdx i).val := by
        intro hv
        exact hblocks (Fin.ext hv)
      have hb : natEqb (fstIdx j).val (fstIdx i).val = false := natEqb_false_of_ne hne
      change b2n ((natEqb (fstIdx i).val (fstIdx (pairIdx (fstIdx i) t)).val &&
          (rs (sndIdx (pairIdx (fstIdx i) t))).1 (sndIdx i)) &&
        (natEqb (fstIdx j).val (fstIdx (pairIdx (fstIdx i) t)).val &&
          (rs (sndIdx (pairIdx (fstIdx i) t))).2 (sndIdx j))) = 0
      rw [fstIdx_pairIdx, hb]
      simp only [Bool.false_and, Bool.and_false]
      rfl
    have hval : (fstIdx i).val ≠ (fstIdx j).val := by
      intro hv
      exact hblocks (Fin.ext hv.symm)
    have hid : natEqb (fstIdx i).val (fstIdx j).val = false := natEqb_false_of_ne hval
    rw [hzero]
    change 0 = b2n (natEqb (fstIdx i).val (fstIdx j).val && B (sndIdx i) (sndIdx j))
    rw [hid]
    rfl

theorem sumFin_bool_le_one_of_pairwise {k : Nat} (f : Fin k → Bool)
    (h : ∀ x y, x ≠ y → f x = true → f y = true → False) :
    sumFin (fun x => b2n (f x)) ≤ 1 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      rw [sumFin]
      cases h0 : f 0
      · have ht := ih (fun x => f x.succ) (by
          intro x y hxy hx hy
          exact h x.succ y.succ (by
            intro hs
            exact hxy (Fin.succ_inj.mp hs)) hx hy)
        change 0 + sumFin (fun x => b2n (f x.succ)) ≤ 1
        omega
      · have htz : sumFin (fun x => b2n (f x.succ)) = 0 := by
          apply (sumFin_eq_zero_iff _).mpr
          intro x
          have hx : f x.succ = false := by
            cases hxv : f x.succ
            · rfl
            · exact False.elim (h 0 x.succ (by
                intro hz
                exact (Fin.succ_ne_zero x) hz.symm) h0 hxv)
          simp [hx, b2n]
        rw [htz]
        change 1 + 0 ≤ 1
        omega

def consRectSeq {m n k : Nat} (r0 : Rect m n) (rs : Fin k → Rect m n) :
    Fin (k+1) → Rect m n :=
  fun x => Fin.cases (motive := fun _ : Fin (k+1) => Rect m n) r0 rs x

theorem compact_rects {m n k : Nat} (rs : Fin k → Rect m n) (keep : Fin k → Bool) :
    ∃ c : Nat, ∃ cs : Fin c → Rect m n,
      c = sumFin (fun s => b2n (keep s)) ∧
      ∀ (i : Fin m) (j : Fin n),
        sumFin (fun r => b2n ((cs r).1 i && (cs r).2 j)) =
          sumFin (fun s => b2n ((rs s).1 i && (rs s).2 j && keep s)) := by
  induction k with
  | zero =>
      refine ⟨0, (fun x => Fin.elim0 x), rfl, ?_⟩
      intro i j
      rfl
  | succ q ih =>
      obtain ⟨ct, cst, hcount, hcell⟩ :=
        ih (fun x => rs x.succ) (fun x => keep x.succ)
      cases h0 : keep 0
      · refine ⟨ct, cst, ?_, ?_⟩
        · rw [sumFin, hcount, h0]
          change sumFin (fun x => b2n (keep x.succ)) =
            0 + sumFin (fun x => b2n (keep x.succ))
          omega
        · intro i j
          rw [hcell i j]
          rw [sumFin]
          have hhead : b2n ((rs 0).1 i && (rs 0).2 j && keep 0) = 0 := by
            rw [h0, Bool.and_false]
            rfl
          omega
      · refine ⟨ct+1, consRectSeq (rs 0) cst, ?_, ?_⟩
        · rw [sumFin, h0, ← hcount]
          change ct + 1 = 1 + ct
          omega
        · intro i j
          rw [sumFin]
          have htail :
              sumFin (fun x => b2n (((consRectSeq (rs 0) cst) x.succ).1 i &&
                ((consRectSeq (rs 0) cst) x.succ).2 j)) =
                sumFin (fun r => b2n ((cst r).1 i && (cst r).2 j)) := rfl
          rw [htail, hcell i j]
          rw [sumFin]
          have hhead :
              b2n (((consRectSeq (rs 0) cst) 0).1 i && ((consRectSeq (rs 0) cst) 0).2 j) =
                b2n ((rs 0).1 i && (rs 0).2 j && keep 0) := by
            rw [h0, Bool.and_true]
            rfl
          omega

theorem dne_dec {p : Prop} [Decidable p] (h : ¬¬p) : p := by
  by_cases hp : p
  · exact hp
  · exact False.elim (h hp)

theorem exists_block_count_lt_of_total_lt {N r k : Nat} (hlt : k < N*r)
    (cost : Fin N → Fin k → Bool)
    (hone : ∀ s, sumFin (fun b => b2n (cost b s)) ≤ 1) :
    ∃ b, sumFin (fun s => b2n (cost b s)) < r := by
  apply dne_dec
  intro hno
  have hall : ∀ b, r ≤ sumFin (fun s => b2n (cost b s)) := by
    intro b
    have hnlt : ¬ sumFin (fun s => b2n (cost b s)) < r := by
      intro hb
      exact hno ⟨b, hb⟩
    omega
  have hlower : N*r ≤ sumFin (fun b => sumFin (fun s => b2n (cost b s))) := by
    have hl := sumFin_le (fun _ : Fin N => r)
      (fun b => sumFin (fun s => b2n (cost b s))) hall
    rw [sumFin_const] at hl
    exact hl
  have hupper : sumFin (fun b => sumFin (fun s => b2n (cost b s))) ≤ k := by
    have hu := sumFin_le (fun s => sumFin (fun b => b2n (cost b s)))
      (fun _ : Fin k => 1) hone
    rw [sumFin_const, Nat.mul_one] at hu
    have hcomm := sumFin_comm (fun b s => b2n (cost b s))
    omega
  omega

def blockActive {m n N k : Nat} (rs : Fin k → Rect (N*m) (N*n))
    (b : Fin N) (s : Fin k) : Bool :=
  decide ((∃ i, (rs s).1 (pairIdx b i) = true) ∧
    (∃ j, (rs s).2 (pairIdx b j) = true))

theorem blockActive_pairwise {m n N k : Nat} (B : Mat m n)
    (rs : Fin k → Rect (N*m) (N*n))
    (hp : IsRectPartition (kron (idMat N) B) k rs)
    (s : Fin k) (b1 b2 : Fin N) (hne : b1 ≠ b2) :
    blockActive rs b1 s = true → blockActive rs b2 s = true → False := by
  intro ha1 ha2
  have hc1 : (∃ i, (rs s).1 (pairIdx b1 i) = true) ∧
      (∃ j, (rs s).2 (pairIdx b1 j) = true) := of_decide_eq_true ha1
  have hc2 : (∃ i, (rs s).1 (pairIdx b2 i) = true) ∧
      (∃ j, (rs s).2 (pairIdx b2 j) = true) := of_decide_eq_true ha2
  obtain ⟨hrows1, _⟩ := hc1
  obtain ⟨_, hcols2⟩ := hc2
  obtain ⟨i1, hi1⟩ := hrows1
  obtain ⟨j2, hj2⟩ := hcols2
  let x : Fin (N*m) := pairIdx b1 i1
  let y : Fin (N*n) := pairIdx b2 j2
  have hcell := hp x y
  have hvalne : b1.val ≠ b2.val := by
    intro hv
    exact hne (Fin.ext hv)
  have hid : natEqb b1.val b2.val = false := natEqb_false_of_ne hvalne
  have hmzero : b2n (kron (idMat N) B x y) = 0 := by
    change b2n (natEqb (fstIdx (pairIdx b1 i1)).val (fstIdx (pairIdx b2 j2)).val &&
      B (sndIdx (pairIdx b1 i1)) (sndIdx (pairIdx b2 j2))) = 0
    rw [fstIdx_pairIdx, fstIdx_pairIdx, hid]
    rfl
  rw [hmzero] at hcell
  have hone : b2n ((rs s).1 x && (rs s).2 y) = 1 := by
    simp [x, y, hi1, hj2, b2n]
  have hpos : 0 < sumFin (fun r => b2n ((rs r).1 x && (rs r).2 y)) :=
    sumFin_pos_of_mem _ s (by rw [hone]; omega)
  omega

def restrictRect {m n N : Nat} (b : Fin N) (R : Rect (N*m) (N*n)) : Rect m n :=
  ((fun i => R.1 (pairIdx b i)), (fun j => R.2 (pairIdx b j)))

theorem blockActive_false_coverage {m n N k : Nat} (rs : Fin k → Rect (N*m) (N*n))
    (b : Fin N) (s : Fin k) (i : Fin m) (j : Fin n)
    (ha : blockActive rs b s = false) :
    ((rs s).1 (pairIdx b i) && (rs s).2 (pairIdx b j)) = false := by
  have hnot : ¬((∃ x, (rs s).1 (pairIdx b x) = true) ∧
      (∃ y, (rs s).2 (pairIdx b y) = true)) := of_decide_eq_false ha
  cases hr : (rs s).1 (pairIdx b i)
  · cases hc : (rs s).2 (pairIdx b j)
    · rfl
    · rfl
  · cases hc : (rs s).2 (pairIdx b j)
    · rfl
    · exact False.elim (hnot ⟨⟨i, hr⟩, ⟨j, hc⟩⟩)

theorem restricted_gated_partition_sum {m n N k : Nat} (B : Mat m n)
    (rs : Fin k → Rect (N*m) (N*n))
    (hp : IsRectPartition (kron (idMat N) B) k rs)
    (b : Fin N) (i : Fin m) (j : Fin n) :
    sumFin (fun s => b2n ((restrictRect b (rs s)).1 i &&
      (restrictRect b (rs s)).2 j && blockActive rs b s)) = b2n (B i j) := by
  let x : Fin (N*m) := pairIdx b i
  let y : Fin (N*n) := pairIdx b j
  have hcell := hp x y
  have hm : b2n (kron (idMat N) B x y) = b2n (B i j) := by
    change b2n (natEqb (fstIdx (pairIdx b i)).val (fstIdx (pairIdx b j)).val &&
      B (sndIdx (pairIdx b i)) (sndIdx (pairIdx b j))) = b2n (B i j)
    rw [fstIdx_pairIdx, fstIdx_pairIdx, sndIdx_pairIdx, sndIdx_pairIdx, natEqb_self, Bool.true_and]
  rw [hm] at hcell
  have hgate :
      sumFin (fun s => b2n ((rs s).1 x && (rs s).2 y)) =
        sumFin (fun s => b2n ((restrictRect b (rs s)).1 i &&
          (restrictRect b (rs s)).2 j && blockActive rs b s)) := by
    apply sumFin_congr
    intro s
    cases ha : blockActive rs b s
    · have hz := blockActive_false_coverage rs b s i j ha
      change b2n ((rs s).1 (pairIdx b i) && (rs s).2 (pairIdx b j)) =
        b2n ((rs s).1 (pairIdx b i) && (rs s).2 (pairIdx b j) && false)
      rw [hz]
      rfl
    · change b2n ((rs s).1 (pairIdx b i) && (rs s).2 (pairIdx b j)) =
        b2n ((rs s).1 (pairIdx b i) && (rs s).2 (pairIdx b j) && true)
      rw [Bool.and_true]
  rw [← hgate]
  exact hcell

theorem rank_sum_id_kron_lower {m n N r : Nat} (B : Mat m n)
    (hB : ∀ k < r, ¬ HasSumRankLe B k) :
    ∀ k < N * r, ¬ HasSumRankLe (kron (idMat N) B) k := by
  intro k hk hpart
  obtain ⟨rs, hp⟩ := hpart
  have hone : ∀ s, sumFin (fun b => b2n (blockActive rs b s)) ≤ 1 := by
    intro s
    apply sumFin_bool_le_one_of_pairwise
    exact blockActive_pairwise B rs hp s
  obtain ⟨b, hbcount⟩ := exists_block_count_lt_of_total_lt hk
    (fun b s => blockActive rs b s) hone
  obtain ⟨c, cs, hcount, hcells⟩ := compact_rects
    (fun s => restrictRect b (rs s)) (fun s => blockActive rs b s)
  have hpB : IsRectPartition B c cs := by
    intro i j
    rw [hcells i j]
    exact restricted_gated_partition_sum B rs hp b i j
  have hcB : HasSumRankLe B c := ⟨cs, hpB⟩
  have hcr : c < r := by
    rw [hcount]
    exact hbcount
  exact hB c hcr hcB

-- ============================================================================
-- Section 2: Fraction-Free Integer Elimination & Watson 5x5 Rank_SUM = 5
-- ============================================================================

def sumFinInt : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFinInt (fun i => f i.succ)

theorem sumFinInt_congr {k : Nat} (f g : Fin k → Int) (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g := by
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [sumFinInt, sumFinInt, h 0,
        ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]

theorem sumFinInt_zero {k : Nat} : sumFinInt (fun _ : Fin k => (0 : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [sumFinInt, ih, Int.zero_add]

theorem sumFinInt_add {k : Nat} (f g : Fin k → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [sumFinInt, sumFinInt, sumFinInt, ih]
      ac_rfl

theorem sumFinInt_sub {k : Nat} (f g : Fin k → Int) :
    sumFinInt (fun i => f i - g i) = sumFinInt f - sumFinInt g := by
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [sumFinInt, sumFinInt, sumFinInt, ih]
      simp only [Int.sub_eq_add_neg, Int.neg_add]
      ac_rfl

theorem sumFinInt_mul_left {k : Nat} (c : Int) (f : Fin k → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f := by
  induction k with
  | zero => simp [sumFinInt]
  | succ n ih =>
      rw [sumFinInt, sumFinInt, ih, Int.mul_add]

theorem sumFinInt_mul_right {k : Nat} (f : Fin k → Int) (c : Int) :
    sumFinInt (fun i => f i * c) = sumFinInt f * c := by
  induction k with
  | zero => simp [sumFinInt]
  | succ n ih =>
      rw [sumFinInt, sumFinInt, ih, Int.add_mul]

theorem sumFinInt_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
      sumFinInt (fun j => sumFinInt (fun i => f i j)) := by
  induction m with
  | zero =>
      symm
      change sumFinInt (fun j => (0 : Int)) = 0
      exact sumFinInt_zero
  | succ p ih =>
      rw [sumFinInt, ih]
      rw [← sumFinInt_add]
      apply sumFinInt_congr
      intro j
      rfl

theorem sumFinInt_eq_single {k : Nat} (x : Fin k) (f : Fin k → Int)
    (h : ∀ y, y ≠ x → f y = 0) : sumFinInt f = f x := by
  induction k with
  | zero => exact Fin.elim0 x
  | succ n ih =>
      rw [sumFinInt]
      cases x using Fin.cases with
      | zero =>
          have ht : sumFinInt (fun y => f y.succ) = 0 := by
            rw [sumFinInt_congr _ (fun _ => (0 : Int)) (fun y => h y.succ (Fin.succ_ne_zero y))]
            exact sumFinInt_zero
          rw [ht, Int.add_zero]
      | succ x0 =>
          have h0 : f 0 = 0 := h 0 (fun hz => Fin.succ_ne_zero x0 hz.symm)
          have ht := ih x0 (fun y => f y.succ) (fun y hy => h y.succ (fun hs => hy (Fin.succ_inj.mp hs)))
          rw [h0, Int.zero_add, ht]

theorem ofNat_add_eq (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl
theorem ofNat_mul_eq (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

theorem sumFinInt_ofNat {k : Nat} (f : Fin k → Nat) :
    Int.ofNat (sumFin f) = sumFinInt (fun i => Int.ofNat (f i)) := by
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [sumFin, sumFinInt, ofNat_add_eq, ih]

def skipFin {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : j.val < p.val then ⟨j.val, Nat.lt_trans h p.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem skipFin_ne {n : Nat} (p : Fin (n + 1)) (j : Fin n) : skipFin p j ≠ p := by
  unfold skipFin
  split
  · next h =>
      intro heq
      have hv : j.val = p.val := congrArg Fin.val heq
      omega
  · next h =>
      intro heq
      have hv : j.val + 1 = p.val := congrArg Fin.val heq
      omega

def unskipFin {n : Nat} (p j : Fin (n + 1)) (hne : j ≠ p) : Fin n :=
  if h : j.val < p.val then ⟨j.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩
  else ⟨j.val - 1, by
    have hv : j.val ≠ p.val := fun eq => hne (Fin.ext eq)
    have hgt : p.val < j.val := by omega
    omega⟩

theorem skipFin_val {n : Nat} (p : Fin (n + 1)) (j : Fin n) :
    (skipFin p j).val = if j.val < p.val then j.val else j.val + 1 := by
  unfold skipFin
  by_cases h : j.val < p.val
  · rw [dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, ite_eq_right h]

theorem unskipFin_val {n : Nat} (p j : Fin (n + 1)) (hne : j ≠ p) :
    (unskipFin p j hne).val = if j.val < p.val then j.val else j.val - 1 := by
  unfold unskipFin
  by_cases h : j.val < p.val
  · rw [dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, ite_eq_right h]

theorem unskipFin_skipFin {n : Nat} (p : Fin (n + 1)) (j : Fin n) :
    unskipFin p (skipFin p j) (skipFin_ne p j) = j := by
  apply Fin.ext
  rw [unskipFin_val, skipFin_val]
  by_cases h : j.val < p.val
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h]
    have hnot : ¬ (j.val + 1 < p.val) := by omega
    rw [ite_eq_right hnot]
    omega

theorem sumFinInt_split {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Int) :
    sumFinInt f = f p + sumFinInt (fun j : Fin n => f (skipFin p j)) := by
  induction n with
  | zero =>
      have hp : p = 0 := Fin.ext (by omega)
      subst hp
      rw [sumFinInt]
      change f 0 + 0 = f 0 + 0
      rfl
  | succ m ih =>
      cases p using Fin.cases with
      | zero =>
          rw [sumFinInt]
          apply congrArg (f 0 + ·)
          apply sumFinInt_congr
          intro j
          apply congrArg f
          apply Fin.ext
          unfold skipFin
          have hnot : ¬ (j.val < (0 : Fin (m + 2)).val) := Nat.not_lt_zero j.val
          rw [dite_eq_right hnot]
          rfl
      | succ p0 =>
          rw [sumFinInt, ih p0 (fun x => f x.succ), sumFinInt]
          have h0 : skipFin p0.succ 0 = 0 := by
            apply Fin.ext
            unfold skipFin
            have hlt : (0 : Fin (m + 1)).val < p0.succ.val := Nat.zero_lt_succ p0.val
            rw [dite_eq_left hlt]
            rfl
          rw [h0]
          have htail : sumFinInt (fun j : Fin m => f (skipFin p0.succ j.succ)) =
              sumFinInt (fun j : Fin m => f (skipFin p0 j).succ) := by
            apply sumFinInt_congr
            intro j
            apply congrArg f
            apply Fin.ext
            unfold skipFin
            by_cases hlt : j.val < p0.val
            · have hlt' : j.succ.val < p0.succ.val := Nat.succ_lt_succ hlt
              rw [dite_eq_left hlt', dite_eq_left hlt]
              rfl
            · have hlt' : ¬ (j.succ.val < p0.succ.val) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
              rw [dite_eq_right hlt', dite_eq_right hlt]
              rfl
          rw [htail]
          ac_rfl

def findNonzeroFin {k : Nat} (f : Fin k → Int) : Option (Fin k) :=
  match k with
  | 0 => none
  | m + 1 =>
      if f 0 ≠ 0 then some 0
      else match findNonzeroFin (fun i : Fin m => f i.succ) with
        | none => none
        | some j => some j.succ

theorem findNonzeroFin_some {k : Nat} {f : Fin k → Int} {j : Fin k}
    (h : findNonzeroFin f = some j) : f j ≠ 0 := by
  induction k with
  | zero => cases h
  | succ m ih =>
      unfold findNonzeroFin at h
      by_cases h0 : f 0 ≠ 0
      · rw [ite_eq_left h0] at h
        injection h with hj
        rw [← hj]
        exact h0
      · rw [ite_eq_right h0] at h
        cases hf : findNonzeroFin (fun i : Fin m => f i.succ) with
        | none => rw [hf] at h; cases h
        | some j0 =>
            rw [hf] at h
            injection h with hj
            rw [← hj]
            exact ih hf

theorem findNonzeroFin_none {k : Nat} {f : Fin k → Int}
    (h : findNonzeroFin f = none) : ∀ j : Fin k, f j = 0 := by
  induction k with
  | zero => intro j; exact Fin.elim0 j
  | succ m ih =>
      unfold findNonzeroFin at h
      by_cases h0 : f 0 ≠ 0
      · rw [ite_eq_left h0] at h
        cases h
      · rw [ite_eq_right h0] at h
        have h0eq : f 0 = 0 := dne_dec h0
        cases hf : findNonzeroFin (fun i : Fin m => f i.succ) with
        | none =>
            intro j
            cases j using Fin.cases with
            | zero => exact h0eq
            | succ j0 => exact ih hf j0
        | some j0 =>
            rw [hf] at h
            cases h

theorem exists_nonzero_right_ker :
    ∀ (n : Nat) (M : Fin n → Fin (n + 1) → Int),
      ∃ v : Fin (n + 1) → Int, (∃ j, v j ≠ 0) ∧
        ∀ i : Fin n, sumFinInt (fun j => M i j * v j) = 0 := by
  intro n
  induction n with
  | zero =>
      intro _
      refine ⟨fun _ => 1, ⟨0, by decide⟩, fun i => Fin.elim0 i⟩
  | succ m ih =>
      intro M
      cases hfind : findNonzeroFin (fun j : Fin (m + 2) => M 0 j) with
      | none =>
          have hrow0 : ∀ j : Fin (m + 2), M 0 j = 0 := findNonzeroFin_none hfind
          let M' : Fin m → Fin (m + 1) → Int := fun i j => M i.succ j.castSucc
          obtain ⟨u, ⟨j0, hj0⟩, hu⟩ := ih M'
          let v : Fin (m + 2) → Int := fun j =>
            if h : j.val < m + 1 then u ⟨j.val, h⟩ else 0
          refine ⟨v, ⟨j0.castSucc, ?_⟩, ?_⟩
          · dsimp only [v]
            have hlt : j0.castSucc.val < m + 1 := j0.isLt
            rw [dite_eq_left hlt]
            exact hj0
          · intro i
            cases i using Fin.cases with
            | zero =>
                rw [sumFinInt_congr _ (fun _ => (0 : Int)) (fun j => by rw [hrow0 j, Int.zero_mul])]
                exact sumFinInt_zero
            | succ i0 =>
                let lastIdx : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
                rw [sumFinInt_split lastIdx]
                have hlast : v lastIdx = 0 := by
                  dsimp only [v, lastIdx]
                  rw [dite_eq_right (Nat.lt_irrefl (m + 1))]
                rw [hlast, Int.mul_zero, Int.zero_add]
                have hEq : sumFinInt (fun j : Fin (m + 1) => M i0.succ (skipFin lastIdx j) * v (skipFin lastIdx j)) =
                    sumFinInt (fun j : Fin (m + 1) => M' i0 j * u j) := by
                  apply sumFinInt_congr
                  intro j
                  have hs : skipFin lastIdx j = j.castSucc := by
                    apply Fin.ext
                    unfold skipFin
                    rw [dite_eq_left j.isLt]
                    rfl
                  rw [hs]
                  dsimp only [v, M']
                  have hlt : j.castSucc.val < m + 1 := j.isLt
                  rw [dite_eq_left hlt]
                  rfl
                rw [hEq]
                exact hu i0
      | some j0 =>
          have ha : M 0 j0 ≠ 0 := findNonzeroFin_some hfind
          let a : Int := M 0 j0
          let M' : Fin m → Fin (m + 1) → Int := fun i k =>
            a * M i.succ (skipFin j0 k) - M i.succ j0 * M 0 (skipFin j0 k)
          obtain ⟨u, ⟨k0, hk0⟩, hu⟩ := ih M'
          let v : Fin (m + 2) → Int := fun j =>
            if h : j = j0 then -(sumFinInt (fun k : Fin (m + 1) => M 0 (skipFin j0 k) * u k))
            else a * u (unskipFin j0 j h)
          have hv_j0 : v j0 = -(sumFinInt (fun k : Fin (m + 1) => M 0 (skipFin j0 k) * u k)) := by
            dsimp only [v]
            rw [dite_eq_left rfl]
          have hv_skip : ∀ k : Fin (m + 1), v (skipFin j0 k) = a * u k := by
            intro k
            dsimp only [v]
            rw [dite_eq_right (skipFin_ne j0 k), unskipFin_skipFin]
          refine ⟨v, ⟨skipFin j0 k0, ?_⟩, ?_⟩
          · rw [hv_skip k0]
            intro hmul
            cases Int.mul_eq_zero.mp hmul with
            | inl h1 => exact ha h1
            | inr h2 => exact hk0 h2
          · intro i
            rw [sumFinInt_split j0]
            have htail_v : sumFinInt (fun k : Fin (m + 1) => M i (skipFin j0 k) * v (skipFin j0 k)) =
                sumFinInt (fun k : Fin (m + 1) => M i (skipFin j0 k) * (a * u k)) := by
              apply sumFinInt_congr
              intro k
              rw [hv_skip k]
            rw [htail_v, hv_j0]
            cases i using Fin.cases with
            | zero =>
                have hfac : sumFinInt (fun k : Fin (m + 1) => M 0 (skipFin j0 k) * (a * u k)) =
                    a * sumFinInt (fun k : Fin (m + 1) => M 0 (skipFin j0 k) * u k) := by
                  rw [← sumFinInt_mul_left]
                  apply sumFinInt_congr
                  intro k
                  ac_rfl
                rw [hfac]
                change a * -(sumFinInt (fun k : Fin (m + 1) => M 0 (skipFin j0 k) * u k)) +
                  a * sumFinInt (fun k : Fin (m + 1) => M 0 (skipFin j0 k) * u k) = 0
                rw [Int.mul_neg, Int.add_left_neg]
            | succ i0 =>
                have h1 : M i0.succ j0 * -(sumFinInt (fun k : Fin (m + 1) => M 0 (skipFin j0 k) * u k)) =
                    -(sumFinInt (fun k : Fin (m + 1) => (M i0.succ j0 * M 0 (skipFin j0 k)) * u k)) := by
                  rw [Int.mul_neg, ← sumFinInt_mul_left]
                  congr 1
                  apply sumFinInt_congr
                  intro k
                  ac_rfl
                have h2 : sumFinInt (fun k : Fin (m + 1) => M i0.succ (skipFin j0 k) * (a * u k)) =
                    sumFinInt (fun k : Fin (m + 1) => (a * M i0.succ (skipFin j0 k)) * u k) := by
                  apply sumFinInt_congr
                  intro k
                  ac_rfl
                rw [h1, h2, Int.add_comm, ← Int.sub_eq_add_neg, ← sumFinInt_sub]
                have h3 : sumFinInt (fun k : Fin (m + 1) =>
                    (a * M i0.succ (skipFin j0 k)) * u k - (M i0.succ j0 * M 0 (skipFin j0 k)) * u k) =
                    sumFinInt (fun k : Fin (m + 1) => M' i0 k * u k) := by
                  apply sumFinInt_congr
                  intro k
                  dsimp only [M']
                  rw [Int.sub_mul]
                rw [h3]
                exact hu i0

theorem left_ker_trivial_of_right_ker_trivial {n : Nat} (M : Fin n → Fin n → Int)
    (hR : ∀ v : Fin n → Int, (∀ i, sumFinInt (fun j => M i j * v j) = 0) → ∀ j, v j = 0) :
    ∀ w : Fin n → Int, (∀ j, sumFinInt (fun i => w i * M i j) = 0) → ∀ i, w i = 0 := by
  intro w hw i0
  apply dne_dec
  intro hne
  cases n with
  | zero => exact Fin.elim0 i0
  | succ m =>
      let Msub : Fin m → Fin (m + 1) → Int := fun i j => M (skipFin i0 i) j
      obtain ⟨v, ⟨j0, hj0⟩, hv⟩ := exists_nonzero_right_ker m Msub
      have htot : sumFinInt (fun i : Fin (m + 1) => w i * sumFinInt (fun j => M i j * v j)) = 0 := by
        have hswap : sumFinInt (fun i : Fin (m + 1) => w i * sumFinInt (fun j => M i j * v j)) =
            sumFinInt (fun j : Fin (m + 1) => (sumFinInt (fun i => w i * M i j)) * v j) := by
          have h1 : sumFinInt (fun i : Fin (m + 1) => w i * sumFinInt (fun j => M i j * v j)) =
              sumFinInt (fun i : Fin (m + 1) => sumFinInt (fun j => w i * M i j * v j)) := by
            apply sumFinInt_congr
            intro i
            rw [← sumFinInt_mul_left]
            apply sumFinInt_congr
            intro j
            ac_rfl
          rw [h1, sumFinInt_comm]
          apply sumFinInt_congr
          intro j
          rw [← sumFinInt_mul_right]
        rw [hswap]
        rw [sumFinInt_congr _ (fun _ => (0 : Int)) (fun j => by rw [hw j, Int.zero_mul])]
        exact sumFinInt_zero
      rw [sumFinInt_split i0] at htot
      have hrest : sumFinInt (fun i : Fin m =>
          w (skipFin i0 i) * sumFinInt (fun j => M (skipFin i0 i) j * v j)) = 0 := by
        rw [sumFinInt_congr _ (fun _ => (0 : Int)) (fun i => by rw [hv i, Int.mul_zero])]
        exact sumFinInt_zero
      rw [hrest, Int.add_zero] at htot
      have hi0_zero : sumFinInt (fun j => M i0 j * v j) = 0 := by
        cases Int.mul_eq_zero.mp htot with
        | inl h1 => exact False.elim (hne h1)
        | inr h2 => exact h2
      have hall : ∀ i : Fin (m + 1), sumFinInt (fun j => M i j * v j) = 0 := by
        intro i
        by_cases heq : i = i0
        · rw [heq]; exact hi0_zero
        · have hs : skipFin i0 (unskipFin i0 i heq) = i := by
            apply Fin.ext
            unfold skipFin unskipFin
            by_cases hlt : i.val < i0.val
            · rw [dite_eq_left hlt]
              dsimp only
              rw [dite_eq_left hlt]
            · rw [dite_eq_right hlt]
              dsimp only
              have hvne : i.val ≠ i0.val := fun eq => heq (Fin.ext eq)
              have hnot : ¬ (i.val - 1 < i0.val) := by omega
              rw [dite_eq_right hnot]
              dsimp only
              omega
          have hvi := hv (unskipFin i0 i heq)
          dsimp only [Msub] at hvi
          rw [hs] at hvi
          exact hvi
      exact hj0 (hR v hall j0)

-- Watson 5x5 matrix B: top 4x5 is vertex-edge incidence of K_4 \ {(2,3)} with det(T[:,:4]) = +2
def watsonB : Mat 5 5
  | ⟨0, _⟩, ⟨0, _⟩ => true | ⟨0, _⟩, ⟨1, _⟩ => false | ⟨0, _⟩, ⟨2, _⟩ => true | ⟨0, _⟩, ⟨3, _⟩ => true | ⟨0, _⟩, ⟨4, _⟩ => false
  | ⟨1, _⟩, ⟨0, _⟩ => true | ⟨1, _⟩, ⟨1, _⟩ => true  | ⟨1, _⟩, ⟨2, _⟩ => false | ⟨1, _⟩, ⟨3, _⟩ => false | ⟨1, _⟩, ⟨4, _⟩ => true
  | ⟨2, _⟩, ⟨0, _⟩ => false | ⟨2, _⟩, ⟨1, _⟩ => true | ⟨2, _⟩, ⟨2, _⟩ => true | ⟨2, _⟩, ⟨3, _⟩ => false | ⟨2, _⟩, ⟨4, _⟩ => false
  | ⟨3, _⟩, ⟨0, _⟩ => false | ⟨3, _⟩, ⟨1, _⟩ => false | ⟨3, _⟩, ⟨2, _⟩ => false | ⟨3, _⟩, ⟨3, _⟩ => true | ⟨3, _⟩, ⟨4, _⟩ => true
  | ⟨4, _⟩, _      => true

def watsonT : Mat 4 5 := fun i j => watsonB ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j

def watsonTLeft4 : Fin 4 → Fin 4 → Int :=
  fun i j => Int.ofNat (b2n (watsonT i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))

def watsonTAdj : Fin 4 → Fin 4 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1  | ⟨0, _⟩, ⟨1, _⟩ => 1  | ⟨0, _⟩, ⟨2, _⟩ => -1 | ⟨0, _⟩, ⟨3, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => -1 | ⟨1, _⟩, ⟨1, _⟩ => 1  | ⟨1, _⟩, ⟨2, _⟩ => 1  | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1  | ⟨2, _⟩, ⟨1, _⟩ => -1 | ⟨2, _⟩, ⟨2, _⟩ => 1  | ⟨2, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨0, _⟩ => 0  | ⟨3, _⟩, ⟨1, _⟩ => 0  | ⟨3, _⟩, ⟨2, _⟩ => 0  | ⟨3, _⟩, ⟨3, _⟩ => 2

def det3 (M : Fin 3 → Fin 3 → Int) : Int :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1)
  - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0)
  + M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

def det4 (M : Fin 4 → Fin 4 → Int) : Int :=
  M 0 0 * det3 (fun i j => M i.succ (skipFin 0 j))
  - M 0 1 * det3 (fun i j => M i.succ (skipFin 1 j))
  + M 0 2 * det3 (fun i j => M i.succ (skipFin 2 j))
  - M 0 3 * det3 (fun i j => M i.succ (skipFin 3 j))

theorem watsonB_weight : matWeight watsonB = 15 := rfl

theorem watsonBB_weight : matWeight (kron watsonB watsonB) = 225 := rfl

theorem watsonT_left4_det : det4 watsonTLeft4 = 2 := rfl

theorem watsonT_k22_free : IsK22Free watsonT := by
  unfold IsK22Free
  decide

theorem watsonB_row_sum_eq_two_row4 :
    ∀ j : Fin 5, sumFin (fun i : Fin 4 => b2n (watsonB ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) =
      2 * b2n (watsonB ⟨4, by decide⟩ j) := by
  decide

theorem watsonTAdj_mul_left :
    ∀ i j : Fin 4, sumFinInt (fun k => watsonTAdj i k * watsonTLeft4 k j) =
      if i = j then 2 else 0 := by
  decide

theorem watsonTAdj_mul_right :
    ∀ i j : Fin 4, sumFinInt (fun k => watsonTLeft4 i k * watsonTAdj k j) =
      if i = j then 2 else 0 := by
  decide

theorem exists_two_true_of_sumFin_ge_2 {k : Nat} (f : Fin k → Bool)
    (h : 2 ≤ sumFin (fun i => b2n (f i))) :
    ∃ i1 i2 : Fin k, i1 ≠ i2 ∧ f i1 = true ∧ f i2 = true := by
  apply dne_dec
  intro hno
  have hpair : ∀ x y : Fin k, x ≠ y → f x = true → f y = true → False := by
    intro x y hxy hx hy
    exact hno ⟨x, y, hxy, hx, hy⟩
  have hle := sumFin_bool_le_one_of_pairwise f hpair
  omega

theorem watsonB_no_4_partition : ¬ HasSumRankLe watsonB 4 := by
  intro ⟨rs, hp⟩
  let P : Fin 5 → Fin 4 → Int := fun i r => Int.ofNat (b2n ((rs r).1 i))
  let Q : Fin 5 → Fin 4 → Int := fun j r => Int.ofNat (b2n ((rs r).2 j))
  let Ptop : Fin 4 → Fin 4 → Int := fun i r => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ r
  let QleftT : Fin 4 → Fin 4 → Int := fun r j => Q ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ r
  have hPQ : ∀ (i : Fin 5) (j : Fin 5),
      sumFinInt (fun r : Fin 4 => P i r * Q j r) = Int.ofNat (b2n (watsonB i j)) := by
    intro i j
    rw [← hp i j, sumFinInt_ofNat]
    apply sumFinInt_congr
    intro r
    dsimp only [P, Q]
    cases (rs r).1 i <;> cases (rs r).2 j <;> rfl
  have htop : ∀ i j : Fin 4,
      sumFinInt (fun r : Fin 4 => Ptop i r * QleftT r j) = watsonTLeft4 i j := by
    intro i j
    exact hPQ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  -- 1. QleftT has trivial right kernel, hence trivial left kernel
  have hQ_rker : ∀ v : Fin 4 → Int,
      (∀ r, sumFinInt (fun j => QleftT r j * v j) = 0) → ∀ j, v j = 0 := by
    intro v hv j0
    have h1 : sumFinInt (fun k : Fin 4 => watsonTLeft4 k j0 * 0) = 0 := by
      rw [sumFinInt_congr _ (fun _ => (0 : Int)) (fun _ => Int.mul_zero _)]
      exact sumFinInt_zero
    have h2 : sumFinInt (fun i : Fin 4 => watsonTAdj j0 i * sumFinInt (fun j => watsonTLeft4 i j * v j)) = 0 := by
      have hmid : ∀ i : Fin 4, sumFinInt (fun j => watsonTLeft4 i j * v j) = 0 := by
        intro i
        have hsub : sumFinInt (fun j => watsonTLeft4 i j * v j) =
            sumFinInt (fun r => Ptop i r * sumFinInt (fun j => QleftT r j * v j)) := by
          have ha : sumFinInt (fun j => watsonTLeft4 i j * v j) =
              sumFinInt (fun j => sumFinInt (fun r => Ptop i r * QleftT r j * v j)) := by
            apply sumFinInt_congr
            intro j
            rw [← htop i j, ← sumFinInt_mul_right]
          rw [ha, sumFinInt_comm]
          apply sumFinInt_congr
          intro r
          rw [← sumFinInt_mul_left]
          apply sumFinInt_congr
          intro j
          ac_rfl
        rw [hsub]
        rw [sumFinInt_congr _ (fun _ => (0 : Int)) (fun r => by rw [hv r, Int.mul_zero])]
        exact sumFinInt_zero
      rw [sumFinInt_congr _ (fun _ => (0 : Int)) (fun i => by rw [hmid i, Int.mul_zero])]
      exact sumFinInt_zero
    have h3 : sumFinInt (fun i : Fin 4 => watsonTAdj j0 i * sumFinInt (fun j => watsonTLeft4 i j * v j)) =
        2 * v j0 := by
      have hswap : sumFinInt (fun i : Fin 4 => watsonTAdj j0 i * sumFinInt (fun j => watsonTLeft4 i j * v j)) =
          sumFinInt (fun j : Fin 4 => (sumFinInt (fun i => watsonTAdj j0 i * watsonTLeft4 i j)) * v j) := by
        have ha : sumFinInt (fun i : Fin 4 => watsonTAdj j0 i * sumFinInt (fun j => watsonTLeft4 i j * v j)) =
            sumFinInt (fun i : Fin 4 => sumFinInt (fun j => watsonTAdj j0 i * watsonTLeft4 i j * v j)) := by
          apply sumFinInt_congr
          intro i
          rw [← sumFinInt_mul_left]
          apply sumFinInt_congr
          intro j
          ac_rfl
        rw [ha, sumFinInt_comm]
        apply sumFinInt_congr
        intro j
        rw [← sumFinInt_mul_right]
      rw [hswap]
      rw [sumFinInt_congr _ (fun j => (if j0 = j then (2 : Int) else 0) * v j)
        (fun j => by rw [watsonTAdj_mul_left j0 j])]
      rw [sumFinInt_eq_single j0 _ (fun y hy => by rw [ite_eq_right (fun h => hy h.symm), Int.zero_mul])]
      rw [ite_eq_left rfl]
    rw [h3] at h2
    cases Int.mul_eq_zero.mp h2 with
    | inl htwo => cases htwo
    | inr hv0 => exact hv0
  have hQ_lker := left_ker_trivial_of_right_ker_trivial QleftT hQ_rker
  -- 2. w(r) = sum_{i<4} Ptop i r - 2 * P 4 r is in left kernel of QleftT
  let w : Fin 4 → Int := fun r => sumFinInt (fun i : Fin 4 => Ptop i r) - 2 * P ⟨4, by decide⟩ r
  have hw_ker : ∀ j : Fin 4, sumFinInt (fun r : Fin 4 => w r * QleftT r j) = 0 := by
    intro j
    have h1 : sumFinInt (fun r : Fin 4 => w r * QleftT r j) =
        sumFinInt (fun i : Fin 4 => sumFinInt (fun r => Ptop i r * QleftT r j)) -
        2 * sumFinInt (fun r => P ⟨4, by decide⟩ r * QleftT r j) := by
      have ha : sumFinInt (fun r : Fin 4 => w r * QleftT r j) =
          sumFinInt (fun r : Fin 4 => (sumFinInt (fun i : Fin 4 => Ptop i r)) * QleftT r j) -
          sumFinInt (fun r : Fin 4 => (2 * P ⟨4, by decide⟩ r) * QleftT r j) := by
        rw [← sumFinInt_sub]
        apply sumFinInt_congr
        intro r
        dsimp only [w]
        rw [Int.sub_mul]
      rw [ha]
      congr 1
      · rw [sumFinInt_comm]
        apply sumFinInt_congr
        intro r
        rw [← sumFinInt_mul_right]
      · rw [← sumFinInt_mul_left]
        apply sumFinInt_congr
        intro r
        ac_rfl
    rw [h1]
    have hL : sumFinInt (fun i : Fin 4 => sumFinInt (fun r => Ptop i r * QleftT r j)) =
        Int.ofNat (sumFin (fun i : Fin 4 => b2n (watsonB ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))) := by
      rw [sumFinInt_ofNat]
      apply sumFinInt_congr
      intro i
      exact htop i j
    have hR2 : sumFinInt (fun r => P ⟨4, by decide⟩ r * QleftT r j) =
        Int.ofNat (b2n (watsonB ⟨4, by decide⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) :=
      hPQ ⟨4, by decide⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    rw [hL, hR2, watsonB_row_sum_eq_two_row4 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ofNat_mul_eq]
    exact Int.sub_self _
  have hw_zero : ∀ r : Fin 4, sumFinInt (fun i : Fin 4 => Ptop i r) = 2 * P ⟨4, by decide⟩ r := by
    intro r
    have hwr := hQ_lker w hw_ker r
    dsimp only [w] at hwr
    exact Int.eq_of_sub_eq_zero hwr
  -- 3. Ptop^T has trivial right kernel, hence trivial left kernel => no column of Ptop is all-zero
  have hPt_rker : ∀ u : Fin 4 → Int,
      (∀ r, sumFinInt (fun i => Ptop i r * u i) = 0) → ∀ i, u i = 0 := by
    intro u hu i0
    have h2 : sumFinInt (fun j : Fin 4 => sumFinInt (fun i => u i * watsonTLeft4 i j) * watsonTAdj j i0) = 0 := by
      have hmid : ∀ j : Fin 4, sumFinInt (fun i => u i * watsonTLeft4 i j) = 0 := by
        intro j
        have ha : sumFinInt (fun i => u i * watsonTLeft4 i j) =
            sumFinInt (fun r => QleftT r j * sumFinInt (fun i => Ptop i r * u i)) := by
          have hb : sumFinInt (fun i => u i * watsonTLeft4 i j) =
              sumFinInt (fun i => sumFinInt (fun r => QleftT r j * (Ptop i r * u i))) := by
            apply sumFinInt_congr
            intro i
            rw [← htop i j, ← sumFinInt_mul_left]
            apply sumFinInt_congr
            intro r
            ac_rfl
          rw [hb, sumFinInt_comm]
          apply sumFinInt_congr
          intro r
          rw [← sumFinInt_mul_left]
        rw [ha]
        rw [sumFinInt_congr _ (fun _ => (0 : Int)) (fun r => by rw [hu r, Int.mul_zero])]
        exact sumFinInt_zero
      rw [sumFinInt_congr _ (fun _ => (0 : Int)) (fun j => by rw [hmid j, Int.zero_mul])]
      exact sumFinInt_zero
    have h3 : sumFinInt (fun j : Fin 4 => sumFinInt (fun i => u i * watsonTLeft4 i j) * watsonTAdj j i0) =
        u i0 * 2 := by
      have hswap : sumFinInt (fun j : Fin 4 => sumFinInt (fun i => u i * watsonTLeft4 i j) * watsonTAdj j i0) =
          sumFinInt (fun i : Fin 4 => u i * sumFinInt (fun j => watsonTLeft4 i j * watsonTAdj j i0)) := by
        have ha : sumFinInt (fun j : Fin 4 => sumFinInt (fun i => u i * watsonTLeft4 i j) * watsonTAdj j i0) =
            sumFinInt (fun j : Fin 4 => sumFinInt (fun i => u i * (watsonTLeft4 i j * watsonTAdj j i0))) := by
          apply sumFinInt_congr
          intro j
          rw [← sumFinInt_mul_right]
          apply sumFinInt_congr
          intro i
          ac_rfl
        rw [ha, sumFinInt_comm]
        apply sumFinInt_congr
        intro i
        rw [← sumFinInt_mul_left]
      rw [hswap]
      rw [sumFinInt_congr _ (fun i => u i * (if i = i0 then (2 : Int) else 0))
        (fun i => by rw [watsonTAdj_mul_right i i0])]
      rw [sumFinInt_eq_single i0 _ (fun y hy => by rw [ite_eq_right hy, Int.mul_zero])]
      rw [ite_eq_left rfl]
    rw [h3] at h2
    cases Int.mul_eq_zero.mp h2 with
    | inl hu0 => exact hu0
    | inr htwo => cases htwo
  have hPt_lker := left_ker_trivial_of_right_ker_trivial (fun r i => Ptop i r) hPt_rker
  -- 4. Every rect r has >= 2 rows in watsonT, hence <= 1 column
  have hcol_le1 : ∀ r : Fin 4, sumFin (fun j : Fin 5 => b2n ((rs r).2 j)) ≤ 1 := by
    intro r
    have hpos_top : sumFin (fun i : Fin 4 => b2n ((rs r).1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) ≥ 1 := by
      apply dne_dec
      intro hnot
      have hzero : sumFin (fun i : Fin 4 => b2n ((rs r).1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) = 0 := by omega
      have hall0 : ∀ i : Fin 4, Ptop i r = 0 := by
        intro i
        have hi := (sumFin_eq_zero_iff _).mp hzero i
        dsimp only [Ptop, P]
        rw [hi]
        rfl
      let er : Fin 4 → Int := fun s => if s = r then 1 else 0
      have her_ker : ∀ i : Fin 4, sumFinInt (fun s : Fin 4 => er s * Ptop i s) = 0 := by
        intro i
        rw [sumFinInt_eq_single r _ (fun s hs => by dsimp only [er]; rw [ite_eq_right hs, Int.zero_mul])]
        dsimp only [er]
        rw [ite_eq_left rfl, Int.one_mul, hall0 i]
      have hcontr := hPt_lker er her_ker r
      dsimp only [er] at hcontr
      rw [ite_eq_left rfl] at hcontr
      cases hcontr
    have hnat_eq : sumFin (fun i : Fin 4 => b2n ((rs r).1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
        2 * b2n ((rs r).1 ⟨4, by decide⟩) := by
      have hzi := hw_zero r
      rw [← sumFinInt_ofNat] at hzi
      change Int.ofNat (sumFin (fun i : Fin 4 => b2n ((rs r).1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) =
        Int.ofNat 2 * Int.ofNat (b2n ((rs r).1 ⟨4, by decide⟩)) at hzi
      rw [← ofNat_mul_eq] at hzi
      exact Int.ofNat.inj hzi
    have hge2 : 2 ≤ sumFin (fun i : Fin 4 => b2n ((rs r).1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
      cases h4 : (rs r).1 ⟨4, by decide⟩
      · rw [h4] at hnat_eq
        change sumFin (fun i : Fin 4 => b2n ((rs r).1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) = 2 * 0 at hnat_eq
        omega
      · rw [h4] at hnat_eq
        change sumFin (fun i : Fin 4 => b2n ((rs r).1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) = 2 * 1 at hnat_eq
        omega
    obtain ⟨i1, i2, hne_i, hi1, hi2⟩ := exists_two_true_of_sumFin_ge_2
      (fun i : Fin 4 => (rs r).1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hge2
    apply sumFin_bool_le_one_of_pairwise
    intro j1 j2 hne_j hj1 hj2
    have hcov : ∀ (i : Fin 4) (j : Fin 5),
        (rs r).1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = true → (rs r).2 j = true →
        watsonT i j = true := by
      intro i j hi hj
      have hcell := hp ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j
      have hpos : 0 < sumFin (fun s => b2n ((rs s).1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ && (rs s).2 j)) :=
        sumFin_pos_of_mem _ r (by rw [hi, hj]; decide)
      rw [hcell] at hpos
      cases hw : watsonT i j
      · change b2n (watsonT i j) > 0 at hpos
        rw [hw] at hpos
        cases hpos
      · rfl
    exact watsonT_k22_free i1 i2 j1 j2 hne_i hne_j
      (hcov i1 j1 hi1 hj1) (hcov i1 j2 hi1 hj2) (hcov i2 j1 hi2 hj1) (hcov i2 j2 hi2 hj2)
  -- 5. Row 4 has 5 ones, but 4 rects cover at most 4 ones
  have hrow4_sum : sumFin (fun j : Fin 5 => b2n (watsonB ⟨4, by decide⟩ j)) = 5 := rfl
  have hrow4_cov : sumFin (fun j : Fin 5 => b2n (watsonB ⟨4, by decide⟩ j)) ≤ 4 := by
    have h1 : sumFin (fun j : Fin 5 => b2n (watsonB ⟨4, by decide⟩ j)) =
        sumFin (fun r : Fin 4 => sumFin (fun j : Fin 5 => b2n ((rs r).1 ⟨4, by decide⟩ && (rs r).2 j))) := by
      rw [sumFin_comm]
      apply sumFin_congr
      intro j
      exact (hp ⟨4, by decide⟩ j).symm
    rw [h1]
    have h2 : sumFin (fun r : Fin 4 => sumFin (fun j : Fin 5 => b2n ((rs r).1 ⟨4, by decide⟩ && (rs r).2 j))) ≤
        sumFin (fun r : Fin 4 => sumFin (fun j : Fin 5 => b2n ((rs r).2 j))) := by
      apply sumFin_le
      intro r
      apply sumFin_le
      intro j
      cases (rs r).1 ⟨4, by decide⟩ <;> cases (rs r).2 j <;> decide
    have h3 : sumFin (fun r : Fin 4 => sumFin (fun j : Fin 5 => b2n ((rs r).2 j))) ≤
        sumFin (fun _ : Fin 4 => 1) := sumFin_le _ _ hcol_le1
    rw [sumFin_const] at h3
    omega
  omega

theorem watsonB_rank_sum_ge_5 : ∀ k < 5, ¬ HasSumRankLe watsonB k := by
  intro k hk hle
  have h4 : HasSumRankLe watsonB 4 := hasSumRankLe_mono (by omega) hle
  exact watsonB_no_4_partition h4

theorem watsonB_rank_sum_le_5 : HasSumRankLe watsonB 5 := by
  refine ⟨fun r => (fun i => natEqb i.val r.val, fun j => watsonB r j), ?_⟩
  intro i j
  rw [sumFin_eq_single i _ (fun y hy => by
    dsimp only
    have hne : i.val ≠ y.val := fun hv => hy (Fin.ext hv.symm)
    rw [natEqb_false_of_ne hne]
    rfl)]
  dsimp only
  rw [natEqb_self, Bool.true_and]

-- ============================================================================
-- Section 3: Clean-Room 24-Rectangle Partition of B (x) B (|P|=89, |Q|=65, sum=154)
-- ============================================================================

def watsonBB_rowBool (r : Fin 24) (i : Fin 25) : Bool :=
  match r.val with
  |  0 => match i.val with | 0 | 4 | 15 | 20 => true | _ => false
  |  1 => match i.val with | 2 | 12 | 22 | 24 => true | _ => false
  |  2 => match i.val with | 3 | 13 | 23 | 24 => true | _ => false
  |  3 => match i.val with | 1 | 4 | 21 => true | _ => false
  |  4 => match i.val with | 6 | 9 | 21 => true | _ => false
  |  5 => match i.val with | 8 | 13 | 23 | 24 => true | _ => false
  |  6 => match i.val with | 2 | 17 | 19 | 22 | 24 => true | _ => false
  |  7 => match i.val with | 1 | 24 => true | _ => false
  |  8 => match i.val with | 5 | 9 | 10 | 14 | 20 => true | _ => false
  |  9 => match i.val with | 8 | 18 | 19 | 23 | 24 => true | _ => false
  | 10 => match i.val with | 11 | 14 => true | _ => false
  | 11 => match i.val with | 19 | 21 => true | _ => false
  | 12 => match i.val with | 0 | 4 | 5 | 20 => true | _ => false
  | 13 => match i.val with | 7 | 17 | 19 | 22 | 24 => true | _ => false
  | 14 => match i.val with | 0 | 4 | 10 | 14 | 20 => true | _ => false
  | 15 => match i.val with | 3 | 18 | 19 | 23 | 24 => true | _ => false
  | 16 => match i.val with | 7 | 12 | 22 | 24 => true | _ => false
  | 17 => match i.val with | 6 | 24 => true | _ => false
  | 18 => match i.val with | 3 | 8 | 9 | 23 | 24 => true | _ => false
  | 19 => match i.val with | 1 | 4 | 6 | 21 => true | _ => false
  | 20 => match i.val with | 16 => true | _ => false
  | 21 => match i.val with | 11 | 21 => true | _ => false
  | 22 => match i.val with | 5 | 9 | 15 | 20 => true | _ => false
  | 23 => match i.val with | 2 | 7 | 9 | 22 | 24 => true | _ => false
  | _ => false

def watsonBB_colBool (r : Fin 24) (j : Fin 25) : Bool :=
  match r.val with
  |  0 => match j.val with | 15 | 17 | 18 => true | _ => false
  |  1 => match j.val with | 11 | 12 => true | _ => false
  |  2 => match j.val with | 13 | 14 => true | _ => false
  |  3 => match j.val with | 11 | 14 | 16 | 19 => true | _ => false
  |  4 => match j.val with | 0 | 6 | 9 | 21 | 24 => true | _ => false
  |  5 => match j.val with | 8 | 9 => true | _ => false
  |  6 => match j.val with | 16 | 17 => true | _ => false
  |  7 => match j.val with | 0 | 10 | 15 => true | _ => false
  |  8 => match j.val with | 5 | 7 | 8 => true | _ => false
  |  9 => match j.val with | 23 | 24 => true | _ => false
  | 10 => match j.val with | 6 | 9 | 11 | 14 => true | _ => false
  | 11 => match j.val with | 15 | 20 => true | _ => false
  | 12 => match j.val with | 0 | 2 | 3 => true | _ => false
  | 13 => match j.val with | 21 | 22 => true | _ => false
  | 14 => match j.val with | 10 | 12 | 13 => true | _ => false
  | 15 => match j.val with | 18 | 19 => true | _ => false
  | 16 => match j.val with | 6 | 7 => true | _ => false
  | 17 => match j.val with | 5 | 20 => true | _ => false
  | 18 => match j.val with | 3 | 4 => true | _ => false
  | 19 => match j.val with | 1 | 4 => true | _ => false
  | 20 => match j.val with | 15 | 16 | 19 | 20 | 21 | 24 => true | _ => false
  | 21 => match j.val with | 5 | 10 => true | _ => false
  | 22 => match j.val with | 20 | 22 | 23 => true | _ => false
  | 23 => match j.val with | 1 | 2 => true | _ => false
  | _ => false

def watsonBB_rects24 : Fin 24 → Rect 25 25 :=
  fun r => (watsonBB_rowBool r, watsonBB_colBool r)

theorem watsonBB_partition24 :
    IsRectPartition (kron watsonB watsonB) 24 watsonBB_rects24 := by
  unfold IsRectPartition
  decide

theorem watsonBB_P_weight : rectPWeight watsonBB_rects24 = 89 := rfl

theorem watsonBB_Q_weight : rectQWeight watsonBB_rects24 = 65 := rfl

theorem watsonBB_PQ_sum :
    rectPWeight watsonBB_rects24 + rectQWeight watsonBB_rects24 = 154 := rfl

theorem watsonBB_rank_sum_le_24 : HasSumRankLe (kron watsonB watsonB) 24 :=
  ⟨watsonBB_rects24, watsonBB_partition24⟩

-- ============================================================================
-- Section 4: Constructive Primality, Modular Inverse, & Projective Plane PG(2, p)
-- ============================================================================

def NatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ p → p % d ≠ 0

def checkPrimeLoop (p d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
      if d * d > p then true
      else if p % d = 0 then false
      else checkPrimeLoop p (d + 1) fuel

theorem checkPrimeLoop_sound (p : Nat) :
    ∀ (fuel d : Nat), checkPrimeLoop p d fuel = true →
      ∀ k : Nat, d ≤ k → k * k ≤ p → p % k ≠ 0 := by
  intro fuel
  induction fuel with
  | zero =>
      intro d h
      cases h
  | succ f ih =>
      intro d h k hdk hsq
      unfold checkPrimeLoop at h
      by_cases hgt : d * d > p
      · have hle : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
      · rw [ite_eq_right hgt] at h
        by_cases hmod : p % d = 0
        · rw [ite_eq_left hmod] at h
          cases h
        · rw [ite_eq_right hmod] at h
          by_cases heq : k = d
          · rw [heq]; exact hmod
          · exact ih (d + 1) h k (by omega) hsq

theorem natPrime_of_check (p fuel : Nat) (h2 : 2 ≤ p) (hc : checkPrimeLoop p 2 fuel = true) :
    NatPrime p :=
  ⟨h2, fun d hd hsq => checkPrimeLoop_sound p fuel 2 hc d hd hsq⟩

theorem prime_2 : NatPrime 2 := natPrime_of_check 2 4 (by omega) rfl
theorem prime_3 : NatPrime 3 := natPrime_of_check 3 4 (by omega) rfl
theorem prime_5 : NatPrime 5 := natPrime_of_check 5 4 (by omega) rfl
theorem prime_7 : NatPrime 7 := natPrime_of_check 7 4 (by omega) rfl
theorem prime_157 : NatPrime 157 := natPrime_of_check 157 20 (by omega) rfl

theorem natPrime_no_proper_dvd {p d : Nat} (hp : NatPrime p) (hd : d ∣ p) :
    d = 1 ∨ d = p := by
  obtain ⟨k, hk⟩ := hd
  by_cases hd0 : d = 0
  · rw [hd0, Nat.zero_mul] at hk
    have := hp.1
    omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hk1 : k = 1
      · rw [hk1, Nat.mul_one] at hk
        exact Or.inr hk.symm
      · by_cases hk0 : k = 0
        · rw [hk0, Nat.mul_zero] at hk
          have := hp.1
          omega
        · by_cases hle : d ≤ k
          · have hsq : d * d ≤ p := by
              rw [hk]
              exact Nat.mul_le_mul_left d hle
            have hmod : p % d = 0 := by rw [hk, Nat.mul_mod_right]
            exact False.elim (hp.2 d (by omega) hsq hmod)
          · have hsq : k * k ≤ p := by
              rw [hk]
              exact Nat.mul_le_mul_right k (by omega)
            have hmod : p % k = 0 := by rw [hk, Nat.mul_mod_left]
            exact False.elim (hp.2 k (by omega) hsq hmod)

theorem natPrime_gcd_eq_one {p a : Nat} (hp : NatPrime p) :
    a % p ≠ 0 → Nat.gcd a p = 1 := by
  intro hmod
  have hdvd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  cases natPrime_no_proper_dvd hp hdvd with
  | inl h1 => exact h1
  | inr hp_eq =>
      have hdvd_a : p ∣ a := by
        rw [← hp_eq]
        exact Nat.gcd_dvd_left a p
      obtain ⟨q, hq⟩ := hdvd_a
      have h0 : a % p = 0 := by rw [hq, Nat.mul_mod_right]
      exact False.elim (hmod h0)

-- Constructive Extended Euclidean Algorithm (structural recursion on fuel)
def extGcdAux : Nat → Nat → Nat → Int × Int
  | 0, _, _ => (1, 0)
  | fuel + 1, a, b =>
      if b = 0 then (1, 0)
      else
        let r := extGcdAux fuel b (a % b)
        (r.2, r.1 - Int.ofNat (a / b) * r.2)

theorem extGcdAux_spec :
    ∀ (fuel a b : Nat), b < fuel →
      Int.ofNat a * (extGcdAux fuel a b).1 + Int.ofNat b * (extGcdAux fuel a b).2 =
        Int.ofNat (Nat.gcd a b) := by
  intro fuel
  induction fuel with
  | zero =>
      intro a b hlt
      exact False.elim (Nat.not_lt_zero b hlt)
  | succ f ih =>
      intro a b hlt
      unfold extGcdAux
      by_cases hb : b = 0
      · rw [ite_eq_left hb, hb, Nat.gcd_zero_right]
        have h0I : Int.ofNat 0 = 0 := rfl
        simp only [h0I, Int.mul_one, Int.zero_mul, Int.add_zero]
      · rw [ite_eq_right hb]
        dsimp only
        have hpos : 0 < b := Nat.pos_of_ne_zero hb
        have hlt_mod : a % b < f := Nat.lt_of_lt_of_le (Nat.mod_lt a hpos) (Nat.le_of_lt_succ hlt)
        have hrec := ih b (a % b) hlt_mod
        have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
          rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
        rw [hgcd, ← hrec]
        have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
        have hdivI : Int.ofNat a = Int.ofNat b * Int.ofNat (a / b) + Int.ofNat (a % b) := by
          conv => lhs; rw [hdiv]
          rw [ofNat_add_eq, ofNat_mul_eq]
        rw [hdivI]
        let x := (extGcdAux f b (a % b)).1
        let y := (extGcdAux f b (a % b)).2
        change (Int.ofNat b * Int.ofNat (a / b) + Int.ofNat (a % b)) * y +
            Int.ofNat b * (x - Int.ofNat (a / b) * y) =
            Int.ofNat b * x + Int.ofNat (a % b) * y
        rw [Int.add_mul, Int.mul_sub]
        have h1 : Int.ofNat b * Int.ofNat (a / b) * y = Int.ofNat b * (Int.ofNat (a / b) * y) := by ac_rfl
        rw [h1]
        simp only [Int.sub_eq_add_neg]
        have h2 : Int.ofNat b * (Int.ofNat (a / b) * y) + Int.ofNat (a % b) * y +
            (Int.ofNat b * x + -(Int.ofNat b * (Int.ofNat (a / b) * y))) =
            (Int.ofNat b * (Int.ofNat (a / b) * y) + -(Int.ofNat b * (Int.ofNat (a / b) * y))) +
            (Int.ofNat b * x + Int.ofNat (a % b) * y) := by ac_rfl
        rw [h2, Int.add_right_neg, Int.zero_add]

theorem int_dvd_iff_emod_zero {p : Nat} (_hp : 0 < p) (z : Int) :
    (∃ k : Int, z = Int.ofNat p * k) ↔ z % Int.ofNat p = 0 := by
  constructor
  · intro ⟨k, hk⟩
    rw [hk, Int.mul_emod_right]
  · intro hmod
    refine ⟨z / Int.ofNat p, ?_⟩
    have h := Int.mul_ediv_add_emod z (Int.ofNat p)
    rw [hmod, Int.add_zero] at h
    exact h.symm

theorem emod_zero_neg {p : Nat} (hp : 0 < p) {a : Int} (h : a % Int.ofNat p = 0) :
    (-a) % Int.ofNat p = 0 := by
  obtain ⟨k, hk⟩ := (int_dvd_iff_emod_zero hp a).mpr h
  apply (int_dvd_iff_emod_zero hp (-a)).mp
  refine ⟨-k, ?_⟩
  rw [hk, Int.mul_neg]

theorem prime_dvd_mul_int {p : Nat} (hp : NatPrime p) (u v : Int)
    (h : (u * v) % Int.ofNat p = 0) :
    u % Int.ofNat p = 0 ∨ v % Int.ofNat p = 0 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpI_pos : (0 : Int) < Int.ofNat p := Int.natCast_pos.mpr hp_pos
  by_cases hu : u % Int.ofNat p = 0
  · exact Or.inl hu
  · apply Or.inr
    have hnonneg : 0 ≤ u % Int.ofNat p := Int.emod_nonneg u (Int.ofNat_ne_zero.mpr (by omega))
    have hlt_p : u % Int.ofNat p < Int.ofNat p := Int.emod_lt_of_pos u hpI_pos
    let a : Nat := (u % Int.ofNat p).toNat
    have ha_eq : Int.ofNat a = u % Int.ofNat p := Int.toNat_of_nonneg hnonneg
    have ha_lt : a < p := by
      have : Int.ofNat a < Int.ofNat p := by rw [ha_eq]; exact hlt_p
      exact Int.ofNat_lt.mp this
    have ha_pos : 0 < a := by
      by_cases ha0 : a = 0
      · rw [ha0] at ha_eq
        exact False.elim (hu ha_eq.symm)
      · exact Nat.pos_of_ne_zero ha0
    have ha_mod : a % p ≠ 0 := by
      rw [Nat.mod_eq_of_lt ha_lt]
      omega
    have hgcd : Nat.gcd a p = 1 := natPrime_gcd_eq_one hp ha_mod
    have hbez := extGcdAux_spec (p + 1) a p (Nat.lt_succ_self p)
    rw [hgcd] at hbez
    let x := (extGcdAux (p + 1) a p).1
    let y := (extGcdAux (p + 1) a p).2
    have hu_div := Int.mul_ediv_add_emod u (Int.ofNat p)
    rw [← ha_eq] at hu_div
    obtain ⟨m, hm⟩ := (int_dvd_iff_emod_zero hp_pos (u * v)).mpr h
    have hav_dvd : ∃ k : Int, Int.ofNat a * v = Int.ofNat p * k := by
      refine ⟨m - (u / Int.ofNat p) * v, ?_⟩
      calc Int.ofNat a * v
          = (Int.ofNat p * (u / Int.ofNat p) + Int.ofNat a) * v -
              Int.ofNat p * ((u / Int.ofNat p) * v) := by
            rw [Int.add_mul]
            have h2 : Int.ofNat p * (u / Int.ofNat p) * v = Int.ofNat p * ((u / Int.ofNat p) * v) := by ac_rfl
            rw [h2, Int.add_comm, Int.add_sub_cancel]
        _ = u * v - Int.ofNat p * ((u / Int.ofNat p) * v) := by rw [hu_div]
        _ = Int.ofNat p * m - Int.ofNat p * ((u / Int.ofNat p) * v) := by rw [hm]
        _ = Int.ofNat p * (m - (u / Int.ofNat p) * v) := by rw [Int.mul_sub]
    obtain ⟨k, hk⟩ := hav_dvd
    apply (int_dvd_iff_emod_zero hp_pos v).mp
    refine ⟨k * x + y * v, ?_⟩
    calc v = (Int.ofNat a * x + Int.ofNat p * y) * v := by
            change v = (Int.ofNat a * (extGcdAux (p + 1) a p).1 + Int.ofNat p * (extGcdAux (p + 1) a p).2) * v
            rw [hbez]
            change v = 1 * v
            rw [Int.one_mul]
      _ = Int.ofNat a * x * v + Int.ofNat p * y * v := Int.add_mul _ _ _
      _ = Int.ofNat p * (k * x) + Int.ofNat p * (y * v) := by
            have hterm1 : Int.ofNat a * x * v = Int.ofNat p * (k * x) := by
              calc Int.ofNat a * x * v = (Int.ofNat a * v) * x := by ac_rfl
                _ = (Int.ofNat p * k) * x := by rw [hk]
                _ = Int.ofNat p * (k * x) := by ac_rfl
            have hterm2 : Int.ofNat p * y * v = Int.ofNat p * (y * v) := by ac_rfl
            rw [hterm1, hterm2]
      _ = Int.ofNat p * (k * x + y * v) := (Int.mul_add _ _ _).symm

def modInv (p a : Nat) : Nat :=
  ((extGcdAux (p + 1) a p).1 % Int.ofNat p).toNat

theorem modInv_lt {p a : Nat} (hp : NatPrime p) : modInv p a < p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpI_pos : (0 : Int) < Int.ofNat p := Int.natCast_pos.mpr hp_pos
  have hnonneg : 0 ≤ (extGcdAux (p + 1) a p).1 % Int.ofNat p :=
    Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (by omega))
  have hlt : (extGcdAux (p + 1) a p).1 % Int.ofNat p < Int.ofNat p :=
    Int.emod_lt_of_pos _ hpI_pos
  have hcoe : Int.ofNat (modInv p a) = (extGcdAux (p + 1) a p).1 % Int.ofNat p :=
    Int.toNat_of_nonneg hnonneg
  have hltI : Int.ofNat (modInv p a) < Int.ofNat p := by rw [hcoe]; exact hlt
  exact Int.ofNat_lt.mp hltI

theorem modInv_mul {p a : Nat} (hp : NatPrime p) (ha0 : 0 < a) (halt : a < p) :
    (a * modInv p a) % p = 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hmod : a % p ≠ 0 := by rw [Nat.mod_eq_of_lt halt]; omega
  have hgcd : Nat.gcd a p = 1 := natPrime_gcd_eq_one hp hmod
  have hbez := extGcdAux_spec (p + 1) a p (Nat.lt_succ_self p)
  rw [hgcd] at hbez
  let x := (extGcdAux (p + 1) a p).1
  let y := (extGcdAux (p + 1) a p).2
  have hnonneg : 0 ≤ x % Int.ofNat p := Int.emod_nonneg x (Int.ofNat_ne_zero.mpr (by omega))
  have hcoe : Int.ofNat (modInv p a) = x % Int.ofNat p := Int.toNat_of_nonneg hnonneg
  have hxdiv := Int.mul_ediv_add_emod x (Int.ofNat p)
  have hmodI : (Int.ofNat a * Int.ofNat (modInv p a)) % Int.ofNat p = 1 := by
    rw [hcoe]
    have h1 : Int.ofNat a * (x % Int.ofNat p) =
        Int.ofNat 1 + Int.ofNat p * (-(y + Int.ofNat a * (x / Int.ofNat p))) := by
      have hax : Int.ofNat a * x = Int.ofNat 1 - Int.ofNat p * y := by
        have hb : Int.ofNat a * x + Int.ofNat p * y = Int.ofNat 1 := hbez
        have hsub := congrArg (fun z => z - Int.ofNat p * y) hb
        rw [Int.add_sub_cancel] at hsub
        exact hsub
      have hxm : x % Int.ofNat p = x - Int.ofNat p * (x / Int.ofNat p) := by
        have hsub := congrArg (fun z => z - Int.ofNat p * (x / Int.ofNat p)) hxdiv
        rw [Int.add_comm, Int.add_sub_cancel] at hsub
        exact hsub
      rw [hxm, Int.mul_sub, hax]
      simp only [Int.sub_eq_add_neg, Int.mul_neg, Int.neg_add, Int.mul_add]
      have ha2 : Int.ofNat a * (Int.ofNat p * (x / Int.ofNat p)) =
          Int.ofNat p * (Int.ofNat a * (x / Int.ofNat p)) := by ac_rfl
      rw [ha2]
      ac_rfl
    rw [h1, Int.add_mul_emod_self_left]
    change Int.ofNat (1 % p) = Int.ofNat 1
    rw [Nat.mod_eq_of_lt (by have := hp.1; omega)]
  have hnatI : Int.ofNat ((a * modInv p a) % p) = Int.ofNat 1 := by
    change (Int.ofNat (a * modInv p a)) % Int.ofNat p = Int.ofNat 1
    rw [ofNat_mul_eq]
    exact hmodI
  exact Int.ofNat.inj hnatI

-- Canonical Projective Plane PG(2, p)
def pg2Size (p : Nat) : Nat := p * p + p + 1

def pg2Vec (p : Nat) (idx : Fin (pg2Size p)) : Nat × Nat × Nat :=
  if idx.val < p * p then (idx.val / p, idx.val % p, 1)
  else if idx.val < p * p + p then (idx.val - p * p, 1, 0)
  else (1, 0, 0)

def pg2Mat (p : Nat) : Mat (pg2Size p) (pg2Size p) :=
  fun i j =>
    let u := pg2Vec p i
    let v := pg2Vec p j
    natEqb ((u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2) % p) 0

theorem pg2Mat_symm (p : Nat) (i j : Fin (pg2Size p)) :
    pg2Mat p i j = pg2Mat p j i := by
  unfold pg2Mat
  dsimp only
  have h1 : (pg2Vec p i).1 * (pg2Vec p j).1 = (pg2Vec p j).1 * (pg2Vec p i).1 := Nat.mul_comm _ _
  have h2 : (pg2Vec p i).2.1 * (pg2Vec p j).2.1 = (pg2Vec p j).2.1 * (pg2Vec p i).2.1 := Nat.mul_comm _ _
  have h3 : (pg2Vec p i).2.2 * (pg2Vec p j).2.2 = (pg2Vec p j).2.2 * (pg2Vec p i).2.2 := Nat.mul_comm _ _
  rw [h1, h2, h3]

-- Vector cross product & Lagrange triple product mod p for K_{2,2}-freeness
def crossI (u v : Int × Int × Int) : Int × Int × Int :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

def dotI (u v : Int × Int × Int) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def vec3ZeroMod (p : Nat) (u : Int × Int × Int) : Prop :=
  u.1 % Int.ofNat p = 0 ∧ u.2.1 % Int.ofNat p = 0 ∧ u.2.2 % Int.ofNat p = 0

def toInt3 (v : Nat × Nat × Nat) : Int × Int × Int :=
  (Int.ofNat v.1, Int.ofNat v.2.1, Int.ofNat v.2.2)

theorem lagrange_triple_1 (v w1 w2 : Int × Int × Int) :
    (crossI v (crossI w1 w2)).1 = dotI v w2 * w1.1 - dotI v w1 * w2.1 := by
  unfold crossI dotI
  dsimp only
  simp only [Int.mul_sub, Int.add_mul]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have h1 : v.2.1 * (w1.1 * w2.2.1) = v.2.1 * w2.2.1 * w1.1 := by ac_rfl
  have h2 : v.2.1 * (w1.2.1 * w2.1) = v.2.1 * w1.2.1 * w2.1 := by ac_rfl
  have h3 : v.2.2 * (w1.2.2 * w2.1) = v.2.2 * w1.2.2 * w2.1 := by ac_rfl
  have h4 : v.2.2 * (w1.1 * w2.2.2) = v.2.2 * w2.2.2 * w1.1 := by ac_rfl
  have h5 : v.1 * w2.1 * w1.1 = v.1 * w1.1 * w2.1 := by ac_rfl
  rw [h1, h2, h3, h4, h5]
  have hcancel : v.1 * w1.1 * w2.1 + v.2.1 * w2.2.1 * w1.1 + v.2.2 * w2.2.2 * w1.1 +
      (-(v.1 * w1.1 * w2.1) + -(v.2.1 * w1.2.1 * w2.1) + -(v.2.2 * w1.2.2 * w2.1)) =
      (v.1 * w1.1 * w2.1 + -(v.1 * w1.1 * w2.1)) +
      ((v.2.1 * w2.2.1 * w1.1 + -(v.2.1 * w1.2.1 * w2.1)) +
       (-(v.2.2 * w1.2.2 * w2.1) + v.2.2 * w2.2.2 * w1.1)) := by ac_rfl
  rw [hcancel, Int.add_right_neg, Int.zero_add]

theorem lagrange_triple_2 (v w1 w2 : Int × Int × Int) :
    (crossI v (crossI w1 w2)).2.1 = dotI v w2 * w1.2.1 - dotI v w1 * w2.2.1 := by
  unfold crossI dotI
  dsimp only
  simp only [Int.mul_sub, Int.add_mul]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have h1 : v.2.2 * (w1.2.1 * w2.2.2) = v.2.2 * w2.2.2 * w1.2.1 := by ac_rfl
  have h2 : v.2.2 * (w1.2.2 * w2.2.1) = v.2.2 * w1.2.2 * w2.2.1 := by ac_rfl
  have h3 : v.1 * (w1.1 * w2.2.1) = v.1 * w1.1 * w2.2.1 := by ac_rfl
  have h4 : v.1 * (w1.2.1 * w2.1) = v.1 * w2.1 * w1.2.1 := by ac_rfl
  have h5 : v.2.1 * w2.2.1 * w1.2.1 = v.2.1 * w1.2.1 * w2.2.1 := by ac_rfl
  rw [h1, h2, h3, h4, h5]
  have hcancel : v.1 * w2.1 * w1.2.1 + v.2.1 * w1.2.1 * w2.2.1 + v.2.2 * w2.2.2 * w1.2.1 +
      (-(v.1 * w1.1 * w2.2.1) + -(v.2.1 * w1.2.1 * w2.2.1) + -(v.2.2 * w1.2.2 * w2.2.1)) =
      (v.2.1 * w1.2.1 * w2.2.1 + -(v.2.1 * w1.2.1 * w2.2.1)) +
      ((v.2.2 * w2.2.2 * w1.2.1 + -(v.2.2 * w1.2.2 * w2.2.1)) +
       (-(v.1 * w1.1 * w2.2.1) + v.1 * w2.1 * w1.2.1)) := by ac_rfl
  rw [hcancel, Int.add_right_neg, Int.zero_add]

theorem lagrange_triple_3 (v w1 w2 : Int × Int × Int) :
    (crossI v (crossI w1 w2)).2.2 = dotI v w2 * w1.2.2 - dotI v w1 * w2.2.2 := by
  unfold crossI dotI
  dsimp only
  simp only [Int.mul_sub, Int.add_mul]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have h1 : v.1 * (w1.2.2 * w2.1) = v.1 * w2.1 * w1.2.2 := by ac_rfl
  have h2 : v.1 * (w1.1 * w2.2.2) = v.1 * w1.1 * w2.2.2 := by ac_rfl
  have h3 : v.2.1 * (w1.2.1 * w2.2.2) = v.2.1 * w1.2.1 * w2.2.2 := by ac_rfl
  have h4 : v.2.1 * (w1.2.2 * w2.2.1) = v.2.1 * w2.2.1 * w1.2.2 := by ac_rfl
  have h5 : v.2.2 * w2.2.2 * w1.2.2 = v.2.2 * w1.2.2 * w2.2.2 := by ac_rfl
  rw [h1, h2, h3, h4, h5]
  have hcancel : v.1 * w2.1 * w1.2.2 + v.2.1 * w2.2.1 * w1.2.2 + v.2.2 * w1.2.2 * w2.2.2 +
      (-(v.1 * w1.1 * w2.2.2) + -(v.2.1 * w1.2.1 * w2.2.2) + -(v.2.2 * w1.2.2 * w2.2.2)) =
      (v.2.2 * w1.2.2 * w2.2.2 + -(v.2.2 * w1.2.2 * w2.2.2)) +
      ((v.1 * w2.1 * w1.2.2 + -(v.1 * w1.1 * w2.2.2)) +
       (-(v.2.1 * w1.2.1 * w2.2.2) + v.2.1 * w2.2.1 * w1.2.2)) := by ac_rfl
  rw [hcancel, Int.add_right_neg, Int.zero_add]

theorem emod_zero_sub {p : Nat} {a b : Int}
    (ha : a % Int.ofNat p = 0) (hb : b % Int.ofNat p = 0) :
    (a - b) % Int.ofNat p = 0 := by
  rw [Int.sub_emod, ha, hb]
  simp

theorem emod_zero_mul_right {p : Nat} {a : Int} (b : Int)
    (ha : a % Int.ofNat p = 0) : (a * b) % Int.ofNat p = 0 := by
  rw [Int.mul_emod, ha, Int.zero_mul, Int.zero_emod]

theorem emod_zero_mul_left {p : Nat} (a : Int) {b : Int}
    (hb : b % Int.ofNat p = 0) : (a * b) % Int.ofNat p = 0 := by
  rw [Int.mul_emod, hb, Int.mul_zero, Int.zero_emod]

theorem emod_zero_add {p : Nat} {a b : Int}
    (ha : a % Int.ofNat p = 0) (hb : b % Int.ofNat p = 0) :
    (a + b) % Int.ofNat p = 0 := by
  rw [Int.add_emod, ha, hb]
  simp

theorem cross_id_same (u1 u2 u3 v12 v13 v21 v22 v23 : Int) :
    u1 * (v12 * v23 - v13 * v22) =
      v12 * (v23 * u1 - v21 * u3) - v13 * (v22 * u1 - v21 * u2) + v21 * (v12 * u3 - v13 * u2) := by
  simp only [Int.mul_sub]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have h1 : v12 * (v23 * u1) = u1 * (v12 * v23) := by ac_rfl
  have h2 : v13 * (v22 * u1) = u1 * (v13 * v22) := by ac_rfl
  have h3 : v12 * (v21 * u3) = v21 * (v12 * u3) := by ac_rfl
  have h4 : v13 * (v21 * u2) = v21 * (v13 * u2) := by ac_rfl
  rw [h1, h2, h3, h4]
  have hc : u1 * (v12 * v23) + -(v21 * (v12 * u3)) + (-(u1 * (v13 * v22)) + v21 * (v13 * u2)) +
      (v21 * (v12 * u3) + -(v21 * (v13 * u2))) =
      (v21 * (v12 * u3) + -(v21 * (v12 * u3))) +
      (v21 * (v13 * u2) + -(v21 * (v13 * u2))) +
      (u1 * (v12 * v23) + -(u1 * (v13 * v22))) := by ac_rfl
  rw [hc, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]

theorem cross_id_other (u1 u3 v11 v13 v21 v23 : Int) :
    u1 * (v13 * v21 - v11 * v23) =
      v21 * (v13 * u1 - v11 * u3) - v11 * (v23 * u1 - v21 * u3) := by
  simp only [Int.mul_sub]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have h1 : v21 * (v13 * u1) = u1 * (v13 * v21) := by ac_rfl
  have h2 : v11 * (v23 * u1) = u1 * (v11 * v23) := by ac_rfl
  have h3 : v21 * (v11 * u3) = v11 * (v21 * u3) := by ac_rfl
  rw [h1, h2, h3]
  have hc : u1 * (v13 * v21) + -(v11 * (v21 * u3)) + (-(u1 * (v11 * v23)) + v11 * (v21 * u3)) =
      (v11 * (v21 * u3) + -(v11 * (v21 * u3))) +
      (u1 * (v13 * v21) + -(u1 * (v11 * v23))) := by ac_rfl
  rw [hc, Int.add_right_neg, Int.zero_add]

theorem cross_zero_trans_first {p : Nat} (hp : NatPrime p)
    (u v1 v2 : Int × Int × Int)
    (hu1 : u.1 % Int.ofNat p ≠ 0)
    (h1 : vec3ZeroMod p (crossI v1 u))
    (h2 : vec3ZeroMod p (crossI v2 u)) :
    vec3ZeroMod p (crossI v1 v2) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  rcases h1 with ⟨a1, a2, a3⟩
  rcases h2 with ⟨b1, b2, b3⟩
  unfold crossI at a1 a2 a3 b1 b2 b3
  dsimp only at a1 a2 a3 b1 b2 b3
  have a3' : (v1.2.1 * u.1 - v1.1 * u.2.1) % Int.ofNat p = 0 := by
    have hneg : v1.2.1 * u.1 - v1.1 * u.2.1 = -(v1.1 * u.2.1 - v1.2.1 * u.1) := by
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]; ac_rfl
    rw [hneg]
    exact emod_zero_neg hp_pos a3
  have b3' : (v2.2.1 * u.1 - v2.1 * u.2.1) % Int.ofNat p = 0 := by
    have hneg : v2.2.1 * u.1 - v2.1 * u.2.1 = -(v2.1 * u.2.1 - v2.2.1 * u.1) := by
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]; ac_rfl
    rw [hneg]
    exact emod_zero_neg hp_pos b3
  have m1 : (u.1 * (crossI v1 v2).1) % Int.ofNat p = 0 := by
    unfold crossI; dsimp only
    rw [cross_id_same u.1 u.2.1 u.2.2 v1.2.1 v1.2.2 v2.1 v2.2.1 v2.2.2]
    exact emod_zero_add
      (emod_zero_sub (emod_zero_mul_left v1.2.1 b2) (emod_zero_mul_left v1.2.2 b3'))
      (emod_zero_mul_left v2.1 a1)
  have m2 : (u.1 * (crossI v1 v2).2.1) % Int.ofNat p = 0 := by
    unfold crossI; dsimp only
    rw [cross_id_other u.1 u.2.2 v1.1 v1.2.2 v2.1 v2.2.2]
    exact emod_zero_sub (emod_zero_mul_left v2.1 a2) (emod_zero_mul_left v1.1 b2)
  have m3 : (u.1 * (crossI v1 v2).2.2) % Int.ofNat p = 0 := by
    unfold crossI; dsimp only
    have hflip : u.1 * (v1.1 * v2.2.1 - v1.2.1 * v2.1) = -(u.1 * (v1.2.1 * v2.1 - v1.1 * v2.2.1)) := by
      simp only [Int.mul_sub]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      ac_rfl
    rw [hflip, cross_id_other u.1 u.2.1 v1.1 v1.2.1 v2.1 v2.2.1]
    have hm : (v2.1 * (v1.2.1 * u.1 - v1.1 * u.2.1) - v1.1 * (v2.2.1 * u.1 - v2.1 * u.2.1)) % Int.ofNat p = 0 :=
      emod_zero_sub (emod_zero_mul_left v2.1 a3') (emod_zero_mul_left v1.1 b3')
    exact emod_zero_neg hp_pos hm
  refine ⟨?_, ?_, ?_⟩
  · cases prime_dvd_mul_int hp u.1 _ m1 with | inl h => exact False.elim (hu1 h) | inr h => exact h
  · cases prime_dvd_mul_int hp u.1 _ m2 with | inl h => exact False.elim (hu1 h) | inr h => exact h
  · cases prime_dvd_mul_int hp u.1 _ m3 with | inl h => exact False.elim (hu1 h) | inr h => exact h

def rot3 (v : Int × Int × Int) : Int × Int × Int := (v.2.1, v.2.2, v.1)

theorem crossI_rot3 (u v : Int × Int × Int) :
    crossI (rot3 u) (rot3 v) = rot3 (crossI u v) := rfl

theorem vec3ZeroMod_rot3 {p : Nat} {v : Int × Int × Int} :
    vec3ZeroMod p (rot3 v) ↔ vec3ZeroMod p v := by
  unfold vec3ZeroMod rot3; dsimp only
  constructor
  · intro ⟨h1, h2, h3⟩; exact ⟨h3, h1, h2⟩
  · intro ⟨h1, h2, h3⟩; exact ⟨h2, h3, h1⟩

theorem cross_zero_trans_mod_p {p : Nat} (hp : NatPrime p)
    (u v1 v2 : Int × Int × Int)
    (hu : ¬ vec3ZeroMod p u)
    (h1 : vec3ZeroMod p (crossI v1 u))
    (h2 : vec3ZeroMod p (crossI v2 u)) :
    vec3ZeroMod p (crossI v1 v2) := by
  by_cases hu1 : u.1 % Int.ofNat p ≠ 0
  · exact cross_zero_trans_first hp u v1 v2 hu1 h1 h2
  · by_cases hu2 : u.2.1 % Int.ofNat p ≠ 0
    · have h := cross_zero_trans_first hp (rot3 u) (rot3 v1) (rot3 v2) hu2
        (by rw [crossI_rot3]; exact vec3ZeroMod_rot3.mpr h1)
        (by rw [crossI_rot3]; exact vec3ZeroMod_rot3.mpr h2)
      rw [crossI_rot3] at h
      exact vec3ZeroMod_rot3.mp h
    · by_cases hu3 : u.2.2 % Int.ofNat p ≠ 0
      · have h := cross_zero_trans_first hp (rot3 (rot3 u)) (rot3 (rot3 v1)) (rot3 (rot3 v2)) hu3
          (by rw [crossI_rot3, crossI_rot3]; exact vec3ZeroMod_rot3.mpr (vec3ZeroMod_rot3.mpr h1))
          (by rw [crossI_rot3, crossI_rot3]; exact vec3ZeroMod_rot3.mpr (vec3ZeroMod_rot3.mpr h2))
        rw [crossI_rot3, crossI_rot3] at h
        exact vec3ZeroMod_rot3.mp (vec3ZeroMod_rot3.mp h)
      · exact False.elim (hu ⟨dne_dec hu1, dne_dec hu2, dne_dec hu3⟩)

theorem int_sub_emod_zero_eq {p a b : Nat} (ha : a < p) (hb : b < p)
    (h : (Int.ofNat a - Int.ofNat b) % Int.ofNat p = 0) : a = b := by
  have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  obtain ⟨k, hk⟩ := (int_dvd_iff_emod_zero hp_pos _).mpr h
  have haI : Int.ofNat a < Int.ofNat p := Int.ofNat_lt.mpr ha
  have hbI : Int.ofNat b < Int.ofNat p := Int.ofNat_lt.mpr hb
  have ha0 : (0 : Int) ≤ Int.ofNat a := Int.natCast_nonneg a
  have hb0 : (0 : Int) ≤ Int.ofNat b := Int.natCast_nonneg b
  have hk0 : k = 0 := by
    by_cases hpos : 1 ≤ k
    · have hm : Int.ofNat p * 1 ≤ Int.ofNat p * k :=
        Int.mul_le_mul_of_nonneg_left hpos (Int.natCast_nonneg p)
      rw [Int.mul_one, ← hk] at hm
      omega
    · by_cases hneg : k ≤ -1
      · have hm : Int.ofNat p * k ≤ Int.ofNat p * (-1) :=
          Int.mul_le_mul_of_nonneg_left hneg (Int.natCast_nonneg p)
        rw [Int.mul_neg, Int.mul_one, ← hk] at hm
        omega
      · omega
  rw [hk0, Int.mul_zero] at hk
  exact Int.ofNat.inj (Int.eq_of_sub_eq_zero hk)

theorem one_emod_ne_zero {p : Nat} (hp : 2 ≤ p) : (1 : Int) % Int.ofNat p ≠ 0 := by
  change Int.ofNat (1 % p) ≠ Int.ofNat 0
  rw [Nat.mod_eq_of_lt (by omega)]
  intro h
  cases Int.ofNat.inj h

theorem neg_one_emod_ne_zero {p : Nat} (hp : 2 ≤ p) : (-1 : Int) % Int.ofNat p ≠ 0 := by
  intro h
  have h1 : (1 : Int) % Int.ofNat p = 0 := by
    have heq : (1 : Int) = -(-1 : Int) := rfl
    rw [heq]
    exact emod_zero_neg (by omega) h
  exact one_emod_ne_zero hp h1

theorem pg2Vec_canon_eq_of_cross_zero {p : Nat} (hp : 2 ≤ p)
    (i j : Fin (pg2Size p))
    (h : vec3ZeroMod p (crossI (toInt3 (pg2Vec p i)) (toInt3 (pg2Vec p j)))) :
    i = j := by
  have hp_pos : 0 < p := by omega
  have h0I : Int.ofNat 0 = 0 := rfl
  have h1I : Int.ofNat 1 = 1 := rfl
  rcases h with ⟨h1, h2, h3⟩
  unfold crossI toInt3 pg2Vec at h1 h2 h3
  by_cases hi1 : i.val < p * p
  · rw [ite_eq_left hi1] at h1 h2 h3
    by_cases hj1 : j.val < p * p
    · rw [ite_eq_left hj1] at h1 h2 h3
      dsimp only at h1 h2 h3
      simp only [h1I, Int.mul_one, Int.one_mul] at h1 h2
      have hy : i.val % p = j.val % p :=
        int_sub_emod_zero_eq (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) h1
      have hx : j.val / p = i.val / p :=
        int_sub_emod_zero_eq ((Nat.div_lt_iff_lt_mul hp_pos).mpr hj1)
          ((Nat.div_lt_iff_lt_mul hp_pos).mpr hi1) h2
      apply Fin.ext
      have hi_eq := Nat.div_add_mod i.val p
      have hj_eq := Nat.div_add_mod j.val p
      rw [← hx, hy] at hi_eq
      omega
    · rw [ite_eq_right hj1] at h1 h2 h3
      by_cases hj2 : j.val < p * p + p
      · rw [ite_eq_left hj2] at h1 h2 h3
        dsimp only at h1 h2 h3
        simp only [h0I, h1I, Int.mul_zero, Int.zero_sub, Int.one_mul] at h1
        exact False.elim (neg_one_emod_ne_zero hp h1)
      · rw [ite_eq_right hj2] at h1 h2 h3
        dsimp only at h1 h2 h3
        simp only [h0I, h1I, Int.mul_zero, Int.sub_zero, Int.one_mul] at h2
        exact False.elim (one_emod_ne_zero hp h2)
  · rw [ite_eq_right hi1] at h1 h2 h3
    by_cases hi2 : i.val < p * p + p
    · rw [ite_eq_left hi2] at h1 h2 h3
      by_cases hj1 : j.val < p * p
      · rw [ite_eq_left hj1] at h1 h2 h3
        dsimp only at h1 h2 h3
        simp only [h0I, h1I, Int.mul_one, Int.zero_mul, Int.sub_zero] at h1
        exact False.elim (one_emod_ne_zero hp h1)
      · rw [ite_eq_right hj1] at h1 h2 h3
        by_cases hj2 : j.val < p * p + p
        · rw [ite_eq_left hj2] at h1 h2 h3
          dsimp only at h1 h2 h3
          simp only [h1I, Int.mul_one, Int.one_mul] at h3
          have hx : i.val - p * p = j.val - p * p :=
            int_sub_emod_zero_eq (by omega) (by omega) h3
          apply Fin.ext
          omega
        · rw [ite_eq_right hj2] at h1 h2 h3
          dsimp only at h1 h2 h3
          simp only [h0I, h1I, Int.mul_zero, Int.zero_sub, Int.one_mul] at h3
          exact False.elim (neg_one_emod_ne_zero hp h3)
    · rw [ite_eq_right hi2] at h1 h2 h3
      by_cases hj1 : j.val < p * p
      · rw [ite_eq_left hj1] at h1 h2 h3
        dsimp only at h1 h2 h3
        simp only [h0I, h1I, Int.zero_mul, Int.zero_sub, Int.one_mul] at h2
        exact False.elim (neg_one_emod_ne_zero hp h2)
      · rw [ite_eq_right hj1] at h1 h2 h3
        by_cases hj2 : j.val < p * p + p
        · rw [ite_eq_left hj2] at h1 h2 h3
          dsimp only at h1 h2 h3
          simp only [h0I, h1I, Int.one_mul, Int.zero_mul, Int.sub_zero] at h3
          exact False.elim (one_emod_ne_zero hp h3)
        · rw [ite_eq_right hj2] at h1 h2 h3
          apply Fin.ext
          have hi_lt : i.val < p * p + p + 1 := i.isLt
          have hj_lt : j.val < p * p + p + 1 := j.isLt
          omega

theorem pg2Mat_true_iff_dot_zero (p : Nat) (i j : Fin (pg2Size p)) :
    pg2Mat p i j = true →
      dotI (toInt3 (pg2Vec p i)) (toInt3 (pg2Vec p j)) % Int.ofNat p = 0 := by
  intro h
  unfold pg2Mat natEqb at h
  dsimp only at h
  by_cases hm : ((pg2Vec p i).1 * (pg2Vec p j).1 + (pg2Vec p i).2.1 * (pg2Vec p j).2.1 +
      (pg2Vec p i).2.2 * (pg2Vec p j).2.2) % p = 0
  · unfold dotI toInt3
    dsimp only
    rw [← ofNat_mul_eq, ← ofNat_mul_eq, ← ofNat_mul_eq, ← ofNat_add_eq, ← ofNat_add_eq]
    change Int.ofNat (((pg2Vec p i).1 * (pg2Vec p j).1 + (pg2Vec p i).2.1 * (pg2Vec p j).2.1 +
      (pg2Vec p i).2.2 * (pg2Vec p j).2.2) % p) = Int.ofNat 0
    rw [hm]
  · rw [ite_eq_right hm] at h
    cases h

theorem dotI_symm (u v : Int × Int × Int) : dotI u v = dotI v u := by
  unfold dotI
  rw [Int.mul_comm u.1 v.1, Int.mul_comm u.2.1 v.2.1, Int.mul_comm u.2.2 v.2.2]

theorem pg2Mat_k22_free {p : Nat} (hp : NatPrime p) : IsK22Free (pg2Mat p) := by
  intro i1 i2 j1 j2 hne_i hne_j h11 h12 h21 h22
  let L1 := toInt3 (pg2Vec p i1)
  let L2 := toInt3 (pg2Vec p i2)
  let P1 := toInt3 (pg2Vec p j1)
  let P2 := toInt3 (pg2Vec p j2)
  let u := crossI L1 L2
  have hu : ¬ vec3ZeroMod p u := fun hz => hne_i (pg2Vec_canon_eq_of_cross_zero hp.1 i1 i2 hz)
  have hd11 : dotI P1 L1 % Int.ofNat p = 0 := by rw [dotI_symm]; exact pg2Mat_true_iff_dot_zero p i1 j1 h11
  have hd12 : dotI P2 L1 % Int.ofNat p = 0 := by rw [dotI_symm]; exact pg2Mat_true_iff_dot_zero p i1 j2 h12
  have hd21 : dotI P1 L2 % Int.ofNat p = 0 := by rw [dotI_symm]; exact pg2Mat_true_iff_dot_zero p i2 j1 h21
  have hd22 : dotI P2 L2 % Int.ofNat p = 0 := by rw [dotI_symm]; exact pg2Mat_true_iff_dot_zero p i2 j2 h22
  have hP1 : vec3ZeroMod p (crossI P1 u) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [lagrange_triple_1]; exact emod_zero_sub (emod_zero_mul_right _ hd21) (emod_zero_mul_right _ hd11)
    · rw [lagrange_triple_2]; exact emod_zero_sub (emod_zero_mul_right _ hd21) (emod_zero_mul_right _ hd11)
    · rw [lagrange_triple_3]; exact emod_zero_sub (emod_zero_mul_right _ hd21) (emod_zero_mul_right _ hd11)
  have hP2 : vec3ZeroMod p (crossI P2 u) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [lagrange_triple_1]; exact emod_zero_sub (emod_zero_mul_right _ hd22) (emod_zero_mul_right _ hd12)
    · rw [lagrange_triple_2]; exact emod_zero_sub (emod_zero_mul_right _ hd22) (emod_zero_mul_right _ hd12)
    · rw [lagrange_triple_3]; exact emod_zero_sub (emod_zero_mul_right _ hd22) (emod_zero_mul_right _ hd12)
  have hP12 := cross_zero_trans_mod_p hp u P1 P2 hu hP1 hP2
  exact hne_j (pg2Vec_canon_eq_of_cross_zero hp.1 j1 j2 hP12)

-- Exact degree p + 1 for every column & row of PG(2, p)
theorem sumFin_mod_linear_eq_one {p : Nat} (hp : NatPrime p) (c d : Nat)
    (hc0 : 0 < c) (hclt : c < p) :
    sumFin (fun x : Fin p => b2n (natEqb ((c * x.val + d) % p) 0)) = 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let x0val : Nat := ((p - d % p) * modInv p c) % p
  have hx0_lt : x0val < p := Nat.mod_lt _ hp_pos
  let x0 : Fin p := ⟨x0val, hx0_lt⟩
  have hx0_sol : (c * x0.val + d) % p = 0 := by
    have h1 : (c * x0.val + d) % p = ((c * ((p - d % p) * modInv p c)) % p + d % p) % p := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h1]
    have h2 : (c * ((p - d % p) * modInv p c)) % p = ((p - d % p) * (c * modInv p c)) % p := by
      congr 1; ac_rfl
    rw [h2, Nat.mul_mod, modInv_mul hp hc0 hclt, Nat.mul_one, Nat.mod_mod]
    have hdm : d % p < p := Nat.mod_lt d hp_pos
    have hsum : p - d % p + d % p = p := by omega
    rw [Nat.mod_add_mod, hsum, Nat.mod_self]
  rw [sumFin_eq_single x0]
  · change b2n (natEqb ((c * x0.val + d) % p) 0) = 1
    rw [hx0_sol, natEqb_self]
    rfl
  · intro y hy
    change b2n (natEqb ((c * y.val + d) % p) 0) = 0
    have hne : (c * y.val + d) % p ≠ 0 := by
      intro hy_sol
      have hdiff : (Int.ofNat c * (Int.ofNat y.val - Int.ofNat x0.val)) % Int.ofNat p = 0 := by
        have hcy : Int.ofNat (c * y.val + d) % Int.ofNat p = 0 := by
          change Int.ofNat ((c * y.val + d) % p) = Int.ofNat 0
          rw [hy_sol]
        have hcx : Int.ofNat (c * x0.val + d) % Int.ofNat p = 0 := by
          change Int.ofNat ((c * x0.val + d) % p) = Int.ofNat 0
          rw [hx0_sol]
        have hsub := emod_zero_sub hcy hcx
        have heq : Int.ofNat (c * y.val + d) - Int.ofNat (c * x0.val + d) =
            Int.ofNat c * (Int.ofNat y.val - Int.ofNat x0.val) := by
          rw [Int.mul_sub]
          simp only [ofNat_add_eq, ofNat_mul_eq, Int.sub_eq_add_neg, Int.neg_add]
          have hc' : Int.ofNat c * Int.ofNat y.val + Int.ofNat d +
              (-(Int.ofNat c * Int.ofNat x0.val) + -Int.ofNat d) =
              (Int.ofNat d + -Int.ofNat d) +
              (Int.ofNat c * Int.ofNat y.val + -(Int.ofNat c * Int.ofNat x0.val)) := by ac_rfl
          rw [hc', Int.add_right_neg, Int.zero_add]
        rw [← heq]
        exact hsub
      cases prime_dvd_mul_int hp (Int.ofNat c) (Int.ofNat y.val - Int.ofNat x0.val) hdiff with
      | inl hc_zero =>
          have hcn : c % p = 0 := Int.ofNat.inj hc_zero
          rw [Nat.mod_eq_of_lt hclt] at hcn
          omega
      | inr hyx =>
          exact hy (Fin.ext (int_sub_emod_zero_eq y.isLt x0.isLt hyx))
    rw [natEqb_false_of_ne hne]
    rfl

theorem pg2Vec_affine (p : Nat) (x y : Fin p) :
    pg2Vec p ⟨(pairIdx x y).val, Nat.lt_add_right (p + 1) (pairIdx x y).isLt⟩ = (x.val, y.val, 1) := by
  unfold pg2Vec
  have hlt : (pairIdx x y).val < p * p := (pairIdx x y).isLt
  rw [ite_eq_left hlt]
  have hf : (pairIdx x y).val / p = x.val := congrArg Fin.val (fstIdx_pairIdx x y)
  have hs : (pairIdx x y).val % p = y.val := congrArg Fin.val (sndIdx_pairIdx x y)
  rw [hf, hs]

theorem pg2Vec_lineInf (p : Nat) (x : Fin p) :
    pg2Vec p ⟨p * p + x.val, by have := x.isLt; unfold pg2Size; omega⟩ = (x.val, 1, 0) := by
  unfold pg2Vec
  have h1 : ¬ (p * p + x.val < p * p) := by omega
  have h2 : p * p + x.val < p * p + p := by have := x.isLt; omega
  rw [ite_eq_right h1, ite_eq_left h2]
  have hsub : p * p + x.val - p * p = x.val := by omega
  rw [hsub]

theorem pg2Vec_ptInf (p : Nat) :
    pg2Vec p ⟨p * p + p, by unfold pg2Size; omega⟩ = (1, 0, 0) := by
  unfold pg2Vec
  have h1 : ¬ (p * p + p < p * p) := by omega
  have h2 : ¬ (p * p + p < p * p + p) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

theorem pg2Mat_col_weight {p : Nat} (hp : NatPrime p) (j : Fin (pg2Size p)) :
    sumFin (fun i : Fin (pg2Size p) => b2n (pg2Mat p i j)) = p + 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_pos : 0 < p := by omega
  -- Split Fin (p*p + p + 1) into (p*p) + p + 1
  have hsplit : sumFin (fun i : Fin (pg2Size p) => b2n (pg2Mat p i j)) =
      sumFin (fun x : Fin p => sumFin (fun y : Fin p =>
        b2n (natEqb ((x.val * (pg2Vec p j).1 + y.val * (pg2Vec p j).2.1 + 1 * (pg2Vec p j).2.2) % p) 0))) +
      sumFin (fun x : Fin p =>
        b2n (natEqb ((x.val * (pg2Vec p j).1 + 1 * (pg2Vec p j).2.1 + 0 * (pg2Vec p j).2.2) % p) 0)) +
      b2n (natEqb ((1 * (pg2Vec p j).1 + 0 * (pg2Vec p j).2.1 + 0 * (pg2Vec p j).2.2) % p) 0) := by
    unfold pg2Size
    rw [sumFin_append (p := p * p + p) (q := 1)]
    rw [sumFin_append (p := p * p) (q := p)]
    congr 1
    · congr 1
      · rw [sumFin_pairIdx]
        apply sumFin_congr; intro x
        apply sumFin_congr; intro y
        unfold pg2Mat; dsimp only
        have ha := pg2Vec_affine p x y
        change b2n (natEqb (((pg2Vec p ⟨(pairIdx x y).val, Nat.lt_add_right (p + 1) (pairIdx x y).isLt⟩).1 * (pg2Vec p j).1 +
          (pg2Vec p ⟨(pairIdx x y).val, Nat.lt_add_right (p + 1) (pairIdx x y).isLt⟩).2.1 * (pg2Vec p j).2.1 +
          (pg2Vec p ⟨(pairIdx x y).val, Nat.lt_add_right (p + 1) (pairIdx x y).isLt⟩).2.2 * (pg2Vec p j).2.2) % p) 0) = _
        rw [ha]
      · apply sumFin_congr; intro x
        unfold pg2Mat; dsimp only
        have hl := pg2Vec_lineInf p x
        change b2n (natEqb (((pg2Vec p ⟨p * p + x.val, by have := x.isLt; unfold pg2Size; omega⟩).1 * (pg2Vec p j).1 +
          (pg2Vec p ⟨p * p + x.val, by have := x.isLt; unfold pg2Size; omega⟩).2.1 * (pg2Vec p j).2.1 +
          (pg2Vec p ⟨p * p + x.val, by have := x.isLt; unfold pg2Size; omega⟩).2.2 * (pg2Vec p j).2.2) % p) 0) = _
        rw [hl]
    · rw [sumFin]
      change b2n (pg2Mat p ⟨p * p + p + 0, _⟩ j) + 0 = _
      rw [Nat.add_zero]
      unfold pg2Mat; dsimp only
      have hidx : (⟨p * p + p + 0, by unfold pg2Size; omega⟩ : Fin (pg2Size p)) =
          ⟨p * p + p, by unfold pg2Size; omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hidx, pg2Vec_ptInf p]
  rw [hsplit]
  have hj_lt : j.val < p * p + p + 1 := j.isLt
  have hbounds : (pg2Vec p j).1 < p ∧ (pg2Vec p j).2.1 < p ∧ (pg2Vec p j).2.2 < p ∧
      ((pg2Vec p j).1 ≠ 0 ∨ (pg2Vec p j).2.1 ≠ 0 ∨ (pg2Vec p j).2.2 = 1) := by
    unfold pg2Vec
    by_cases h1 : j.val < p * p
    · rw [ite_eq_left h1]
      dsimp only
      exact ⟨(Nat.div_lt_iff_lt_mul hp_pos).mpr h1, Nat.mod_lt _ hp_pos, by omega, Or.inr (Or.inr rfl)⟩
    · rw [ite_eq_right h1]
      by_cases h2 : j.val < p * p + p
      · rw [ite_eq_left h2]
        dsimp only
        exact ⟨by omega, by omega, by omega, Or.inr (Or.inl (by omega))⟩
      · rw [ite_eq_right h2]
        dsimp only
        exact ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
  rcases hbounds with ⟨ha_lt, hb_lt, hc_lt, hnz⟩
  generalize (pg2Vec p j).1 = a at ha_lt hnz ⊢
  generalize (pg2Vec p j).2.1 = b at hb_lt hnz ⊢
  generalize (pg2Vec p j).2.2 = c at hc_lt hnz ⊢
  by_cases hb0 : b = 0
  · subst hb0
    by_cases ha0 : a = 0
    · subst ha0
      have hc1 : c = 1 := by
        rcases hnz with h | h | h
        · exact False.elim (h rfl)
        · exact False.elim (h rfl)
        · exact h
      subst hc1
      have haff : sumFin (fun x : Fin p => sumFin (fun y : Fin p =>
          b2n (natEqb ((x.val * 0 + y.val * 0 + 1 * 1) % p) 0))) = 0 := by
        apply (sumFin_eq_zero_iff _).mpr; intro x
        apply (sumFin_eq_zero_iff _).mpr; intro y
        have hne : (x.val * 0 + y.val * 0 + 1 * 1) % p ≠ 0 := by
          simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.mod_eq_of_lt (by omega : 1 < p)]
          omega
        rw [natEqb_false_of_ne hne]; rfl
      have hlin : sumFin (fun x : Fin p =>
          b2n (natEqb ((x.val * 0 + 1 * 0 + 0 * 1) % p) 0)) = p := by
        have hcongr : sumFin (fun x : Fin p => b2n (natEqb ((x.val * 0 + 1 * 0 + 0 * 1) % p) 0)) =
            sumFin (fun _ : Fin p => 1) := by
          apply sumFin_congr; intro x
          have hz : (x.val * 0 + 1 * 0 + 0 * 1) % p = 0 := by simp
          rw [hz, natEqb_self]; rfl
        rw [hcongr, sumFin_const, Nat.mul_one]
      have hpt : b2n (natEqb ((1 * 0 + 0 * 0 + 0 * 1) % p) 0) = 1 := by
        have hz : (1 * 0 + 0 * 0 + 0 * 1) % p = 0 := by simp
        rw [hz, natEqb_self]; rfl
      rw [haff, hlin, hpt]; omega
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      have haff : sumFin (fun x : Fin p => sumFin (fun y : Fin p =>
          b2n (natEqb ((x.val * a + y.val * 0 + 1 * c) % p) 0))) = p := by
        rw [sumFin_comm]
        have hcongr : sumFin (fun y : Fin p => sumFin (fun x : Fin p =>
            b2n (natEqb ((x.val * a + y.val * 0 + 1 * c) % p) 0))) =
            sumFin (fun _ : Fin p => 1) := by
          apply sumFin_congr; intro y
          have hinner : sumFin (fun x : Fin p => b2n (natEqb ((x.val * a + y.val * 0 + 1 * c) % p) 0)) =
              sumFin (fun x : Fin p => b2n (natEqb ((a * x.val + c) % p) 0)) := by
            apply sumFin_congr; intro x
            have heq : x.val * a + y.val * 0 + 1 * c = a * x.val + c := by
              rw [Nat.mul_comm x.val a]; omega
            rw [heq]
          rw [hinner]
          exact sumFin_mod_linear_eq_one hp a c ha_pos ha_lt
        rw [hcongr, sumFin_const, Nat.mul_one]
      have hlin : sumFin (fun x : Fin p =>
          b2n (natEqb ((x.val * a + 1 * 0 + 0 * c) % p) 0)) = 1 := by
        have hinner : sumFin (fun x : Fin p => b2n (natEqb ((x.val * a + 1 * 0 + 0 * c) % p) 0)) =
            sumFin (fun x : Fin p => b2n (natEqb ((a * x.val + 0) % p) 0)) := by
          apply sumFin_congr; intro x
          have heq : x.val * a + 1 * 0 + 0 * c = a * x.val + 0 := by rw [Nat.mul_comm x.val a]; omega
          rw [heq]
        rw [hinner]
        exact sumFin_mod_linear_eq_one hp a 0 ha_pos ha_lt
      have hpt : b2n (natEqb ((1 * a + 0 * 0 + 0 * c) % p) 0) = 0 := by
        have hne : (1 * a + 0 * 0 + 0 * c) % p ≠ 0 := by
          have heq : 1 * a + 0 * 0 + 0 * c = a := by omega
          rw [heq, Nat.mod_eq_of_lt ha_lt]; omega
        rw [natEqb_false_of_ne hne]; rfl
      rw [haff, hlin, hpt]
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
    have haff : sumFin (fun x : Fin p => sumFin (fun y : Fin p =>
        b2n (natEqb ((x.val * a + y.val * b + 1 * c) % p) 0))) = p := by
      have hcongr : sumFin (fun x : Fin p => sumFin (fun y : Fin p =>
          b2n (natEqb ((x.val * a + y.val * b + 1 * c) % p) 0))) =
          sumFin (fun _ : Fin p => 1) := by
        apply sumFin_congr; intro x
        have hinner : sumFin (fun y : Fin p => b2n (natEqb ((x.val * a + y.val * b + 1 * c) % p) 0)) =
            sumFin (fun y : Fin p => b2n (natEqb ((b * y.val + (x.val * a + c)) % p) 0)) := by
          apply sumFin_congr; intro y
          have heq : x.val * a + y.val * b + 1 * c = b * y.val + (x.val * a + c) := by
            rw [Nat.mul_comm y.val b]; omega
          rw [heq]
        rw [hinner]
        exact sumFin_mod_linear_eq_one hp b (x.val * a + c) hb_pos hb_lt
      rw [hcongr, sumFin_const, Nat.mul_one]
    by_cases ha0 : a = 0
    · subst ha0
      have hlin : sumFin (fun x : Fin p =>
          b2n (natEqb ((x.val * 0 + 1 * b + 0 * c) % p) 0)) = 0 := by
        apply (sumFin_eq_zero_iff _).mpr; intro x
        have hne : (x.val * 0 + 1 * b + 0 * c) % p ≠ 0 := by
          have heq : x.val * 0 + 1 * b + 0 * c = b := by omega
          rw [heq, Nat.mod_eq_of_lt hb_lt]; omega
        rw [natEqb_false_of_ne hne]; rfl
      have hpt : b2n (natEqb ((1 * 0 + 0 * b + 0 * c) % p) 0) = 1 := by
        have hz : (1 * 0 + 0 * b + 0 * c) % p = 0 := by simp
        rw [hz, natEqb_self]; rfl
      rw [haff, hlin, hpt]
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      have hlin : sumFin (fun x : Fin p =>
          b2n (natEqb ((x.val * a + 1 * b + 0 * c) % p) 0)) = 1 := by
        have hinner : sumFin (fun x : Fin p => b2n (natEqb ((x.val * a + 1 * b + 0 * c) % p) 0)) =
            sumFin (fun x : Fin p => b2n (natEqb ((a * x.val + b) % p) 0)) := by
          apply sumFin_congr; intro x
          have heq : x.val * a + 1 * b + 0 * c = a * x.val + b := by rw [Nat.mul_comm x.val a]; omega
          rw [heq]
        rw [hinner]
        exact sumFin_mod_linear_eq_one hp a b ha_pos ha_lt
      have hpt : b2n (natEqb ((1 * a + 0 * b + 0 * c) % p) 0) = 0 := by
        have hne : (1 * a + 0 * b + 0 * c) % p ≠ 0 := by
          have heq : 1 * a + 0 * b + 0 * c = a := by omega
          rw [heq, Nat.mod_eq_of_lt ha_lt]; omega
        rw [natEqb_false_of_ne hne]; rfl
      rw [haff, hlin, hpt]

theorem pg2Mat_row_weight {p : Nat} (hp : NatPrime p) (i : Fin (pg2Size p)) :
    sumFin (fun j : Fin (pg2Size p) => b2n (pg2Mat p i j)) = p + 1 := by
  have hcongr : sumFin (fun j : Fin (pg2Size p) => b2n (pg2Mat p i j)) =
      sumFin (fun j : Fin (pg2Size p) => b2n (pg2Mat p j i)) := by
    apply sumFin_congr; intro j; rw [pg2Mat_symm]
  rw [hcongr]
  exact pg2Mat_col_weight hp i

theorem pg2Mat_weight {p : Nat} (hp : NatPrime p) :
    matWeight (pg2Mat p) = (p + 1) * pg2Size p := by
  unfold matWeight
  have hcongr : sumFin (fun i : Fin (pg2Size p) => sumFin (fun j => b2n (pg2Mat p i j))) =
      sumFin (fun _ : Fin (pg2Size p) => p + 1) :=
    sumFin_congr _ _ (fun i => pg2Mat_row_weight hp i)
  rw [hcongr, sumFin_const, Nat.mul_comm]

theorem pg2Size_157 : pg2Size 157 = 24807 := rfl
theorem pg2Weight_157 : matWeight (pg2Mat 157) = 3919506 := by
  rw [pg2Mat_weight prime_157]
  rfl

-- ============================================================================
-- Section 5.1: SUM-Circuit Model (Acyclic Unambiguous DAG)
-- ============================================================================

structure SumCircuit (m n : Nat) where
  numInternal : Nat
  edges : List (Nat × Nat)
  valid : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n + numInternal + m ∧ n ≤ e.2 ∧ e.1 < n + numInternal

def SumCircuit.totalNodes {m n : Nat} (C : SumCircuit m n) : Nat := n + C.numInternal + m

def SumCircuit.wires {m n : Nat} (C : SumCircuit m n) : Nat := C.edges.length

def SumCircuit.inNode {m n : Nat} (_C : SumCircuit m n) (j : Fin n) : Nat := j.val

def SumCircuit.outNode {m n : Nat} (C : SumCircuit m n) (i : Fin m) : Nat := n + C.numInternal + i.val

abbrev listSum (xs : List Nat) := xs.sum

def pathCountAux (edges : List (Nat × Nat)) : Nat → Nat → Nat → Nat
  | 0, u, v => if u = v then 1 else 0
  | f+1, u, v => (if u = v then 1 else 0) + listSum (edges.map fun e => if e.1 = u then pathCountAux edges f e.2 v else 0)

def pathCount {m n : Nat} (C : SumCircuit m n) (u v : Nat) : Nat := pathCountAux C.edges (C.totalNodes-u) u v

theorem listSum_map_eq_zero_of_forall (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 0) : listSum (xs.map f) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : f x = 0 := h x List.mem_cons_self
      have htail : ∀ y ∈ xs, f y = 0 := by
        intro y hy
        exact h y (List.mem_cons_of_mem x hy)
      simp [hx, ih htail]

theorem listSum_map_congr (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) :
    listSum (xs.map f) = listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : f x = g x := h x List.mem_cons_self
      have htail : ∀ y ∈ xs, f y = g y := by
        intro y hy
        exact h y (List.mem_cons_of_mem x hy)
      simp [hx, ih htail]

theorem listSum_map_le_of_le (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => exact Nat.zero_le 0
  | cons x xs ih =>
      have hx : f x ≤ g x := h x List.mem_cons_self
      have htail : ∀ y ∈ xs, f y ≤ g y := by
        intro y hy
        exact h y (List.mem_cons_of_mem x hy)
      exact Nat.add_le_add hx (ih htail)

theorem listSum_map_mul_right (xs : List α) (f : α → Nat) (c : Nat) :
    listSum (xs.map f) * c = listSum (xs.map fun x => f x * c) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp [Nat.add_mul, ih]

theorem listSum_map_mul_left (xs : List α) (f : α → Nat) (c : Nat) :
    c * listSum (xs.map f) = listSum (xs.map fun x => c * f x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp [Nat.mul_add, ih]

theorem listSum_map_le_of_mem (xs : List α) (f : α → Nat) {x : α}
    (hx : x ∈ xs) : f x ≤ listSum (xs.map f) := by
  induction xs with
  | nil =>
      cases hx
  | cons y ys ih =>
      cases List.mem_cons.mp hx with
      | inl hxy =>
          subst hxy
          exact Nat.le_add_right (f x) (listSum (ys.map f))
      | inr hxs =>
          have htail := ih hxs
          exact Nat.le_trans htail (Nat.le_add_left (listSum (ys.map f)) (f y))

theorem edge_source_lt_total {m n : Nat} (C : SumCircuit m n) {e : Nat × Nat}
    (he : e ∈ C.edges) : e.1 < C.totalNodes := by
  have hv := C.valid e he
  exact Nat.lt_trans hv.1 hv.2.1

theorem edge_target_lt_total {m n : Nat} (C : SumCircuit m n) {e : Nat × Nat}
    (he : e ∈ C.edges) : e.2 < C.totalNodes := by
  exact (C.valid e he).2.1

theorem edge_source_lt_target {m n : Nat} (C : SumCircuit m n) {e : Nat × Nat}
    (he : e ∈ C.edges) : e.1 < e.2 := by
  exact (C.valid e he).1

theorem pathCountAux_eq_delta_of_source_ge {m n : Nat} (C : SumCircuit m n) :
    ∀ (f u v : Nat), n + C.numInternal ≤ u →
      pathCountAux C.edges f u v = if u = v then 1 else 0 := by
  intro f
  induction f with
  | zero =>
      intro u v _
      rfl
  | succ f ih =>
      intro u v hu
      have hsum : listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges f e.2 v else 0) = 0 := by
        apply listSum_map_eq_zero_of_forall
        intro e he
        by_cases hsrc : e.1 = u
        · have hlt : e.1 < n + C.numInternal := (C.valid e he).2.2.2
          omega
        · rw [ite_eq_right hsrc]
      change (if u = v then 1 else 0) + listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges f e.2 v else 0) = if u = v then 1 else 0
      rw [hsum, Nat.add_zero]

theorem pathCountAux_eq_zero_of_target_lt {m n : Nat} (C : SumCircuit m n) :
    ∀ (f u v : Nat), v < u → pathCountAux C.edges f u v = 0 := by
  intro f
  induction f with
  | zero =>
      intro u v hlt
      have hne : u ≠ v := by omega
      exact ite_eq_right hne
  | succ f ih =>
      intro u v hlt
      have hsum : listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges f e.2 v else 0) = 0 := by
        apply listSum_map_eq_zero_of_forall
        intro e he
        by_cases hsrc : e.1 = u
        · rw [ite_eq_left hsrc]
          have helt : e.1 < e.2 := edge_source_lt_target C he
          apply ih
          omega
        · rw [ite_eq_right hsrc]
      change (if u = v then 1 else 0) + listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges f e.2 v else 0) = 0
      have hne : u ≠ v := by omega
      rw [ite_eq_right hne, hsum]

theorem pathCountAux_diag {m n : Nat} (C : SumCircuit m n) :
    ∀ (f u : Nat), pathCountAux C.edges f u u = 1 := by
  intro f
  induction f with
  | zero =>
      intro u
      exact ite_eq_left rfl
  | succ f ih =>
      intro u
      have hsum : listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges f e.2 u else 0) = 0 := by
        apply listSum_map_eq_zero_of_forall
        intro e he
        by_cases hsrc : e.1 = u
        · rw [ite_eq_left hsrc]
          have helt : e.1 < e.2 := edge_source_lt_target C he
          apply pathCountAux_eq_zero_of_target_lt C f e.2 u
          omega
        · rw [ite_eq_right hsrc]
      change (if u = u then 1 else 0) + listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges f e.2 u else 0) = 1
      rw [ite_eq_left rfl, hsum]

theorem pathCount_diag {m n : Nat} (C : SumCircuit m n) (u : Nat) :
    pathCount C u u = 1 := by
  unfold pathCount
  exact pathCountAux_diag C (C.totalNodes - u) u


theorem pathCountAux_eq_of_fuel_ge {m n : Nat} (C : SumCircuit m n) :
    ∀ (k u v f g : Nat), C.totalNodes - u ≤ k → k ≤ f → k ≤ g →
      pathCountAux C.edges f u v = pathCountAux C.edges g u v := by
  intro k
  induction k with
  | zero =>
      intro u v f g hu _ _
      have hu0 : C.totalNodes - u = 0 := Nat.eq_zero_of_le_zero hu
      have hTu : C.totalNodes ≤ u := Nat.le_of_sub_eq_zero hu0
      have hno : n + C.numInternal ≤ u := by
        unfold SumCircuit.totalNodes at hTu
        omega
      rw [pathCountAux_eq_delta_of_source_ge C f u v hno,
        pathCountAux_eq_delta_of_source_ge C g u v hno]
  | succ k ih =>
      intro u v f g hu hf hg
      cases f with
      | zero => omega
      | succ f' =>
          cases g with
          | zero => omega
          | succ g' =>
              change (if u = v then 1 else 0) +
                  listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges f' e.2 v else 0) =
                (if u = v then 1 else 0) +
                  listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges g' e.2 v else 0)
              have hsum :
                  listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges f' e.2 v else 0) =
                    listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges g' e.2 v else 0) := by
                apply listSum_map_congr
                intro e he
                by_cases hsrc : e.1 = u
                · rw [ite_eq_left hsrc, ite_eq_left hsrc]
                  apply ih
                  · have helt : e.1 < e.2 := edge_source_lt_target C he
                    have htot : e.2 < C.totalNodes := edge_target_lt_total C he
                    omega
                  · omega
                  · omega
                · rw [ite_eq_right hsrc, ite_eq_right hsrc]
              rw [hsum]

theorem pathCount_unfold {m n : Nat} (C : SumCircuit m n) (u v : Nat) :
    pathCount C u v = (if u = v then 1 else 0) +
      listSum (C.edges.map fun e => if e.1 = u then pathCount C e.2 v else 0) := by
  unfold pathCount
  have hsource :
      pathCountAux C.edges (C.totalNodes - u) u v =
        pathCountAux C.edges (C.totalNodes - u + 1) u v :=
    pathCountAux_eq_of_fuel_ge C (C.totalNodes - u) u v
      (C.totalNodes - u) (C.totalNodes - u + 1) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _)
  rw [hsource]
  change (if u = v then 1 else 0) +
      listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges (C.totalNodes - u) e.2 v else 0) =
    (if u = v then 1 else 0) +
      listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges (C.totalNodes - e.2) e.2 v else 0)
  have hsum :
      listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges (C.totalNodes - u) e.2 v else 0) =
        listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges (C.totalNodes - e.2) e.2 v else 0) := by
    apply listSum_map_congr
    intro e he
    by_cases hsrc : e.1 = u
    · rw [ite_eq_left hsrc, ite_eq_left hsrc]
      apply pathCountAux_eq_of_fuel_ge C (C.totalNodes - e.2) e.2 v
      · exact Nat.le_refl _
      · have helt : e.1 < e.2 := edge_source_lt_target C he
        have htot : e.2 < C.totalNodes := edge_target_lt_total C he
        omega
      · exact Nat.le_refl _
    · rw [ite_eq_right hsrc, ite_eq_right hsrc]
  rw [hsum]

theorem pathCount_out_sink {m n : Nat} (C : SumCircuit m n) (i : Fin m) (v : Nat) :
    pathCount C (C.outNode i) v = if C.outNode i = v then 1 else 0 := by
  unfold pathCount
  apply pathCountAux_eq_delta_of_source_ge
  unfold SumCircuit.outNode
  omega



theorem pathCount_ge_mul_aux {m n : Nat} (C : SumCircuit m n) :
    ∀ (k u w v : Nat), C.totalNodes - u ≤ k →
      pathCount C u w * pathCount C w v ≤ pathCount C u v := by
  intro k
  induction k with
  | zero =>
      intro u w v hu
      by_cases huw : u = w
      · subst huw
        rw [pathCount_diag, Nat.one_mul]
        exact Nat.le_refl _
      · have hu0 : C.totalNodes - u = 0 := Nat.eq_zero_of_le_zero hu
        have hTu : C.totalNodes ≤ u := Nat.le_of_sub_eq_zero hu0
        have hno : n + C.numInternal ≤ u := by
          unfold SumCircuit.totalNodes at hTu
          omega
        have hdelta : pathCount C u w = if u = w then 1 else 0 := by
          unfold pathCount
          exact pathCountAux_eq_delta_of_source_ge C (C.totalNodes - u) u w hno
        rw [hdelta, ite_eq_right huw, Nat.zero_mul]
        exact Nat.zero_le _
  | succ k ih =>
      intro u w v hu
      by_cases huw : u = w
      · subst huw
        rw [pathCount_diag, Nat.one_mul]
        exact Nat.le_refl _
      · have hpcuw : pathCount C u w =
            listSum (C.edges.map fun e => if e.1 = u then pathCount C e.2 w else 0) := by
          rw [pathCount_unfold, ite_eq_right huw, Nat.zero_add]
        rw [hpcuw, listSum_map_mul_right, pathCount_unfold C u v]
        have hpoint : ∀ e ∈ C.edges,
            (if e.1 = u then pathCount C e.2 w else 0) * pathCount C w v ≤
              if e.1 = u then pathCount C e.2 v else 0 := by
          intro e he
          by_cases hsrc : e.1 = u
          · rw [ite_eq_left hsrc, ite_eq_left hsrc]
            apply ih
            have helt : e.1 < e.2 := edge_source_lt_target C he
            have htot : e.2 < C.totalNodes := edge_target_lt_total C he
            omega
          · rw [ite_eq_right hsrc, ite_eq_right hsrc, Nat.zero_mul]
            exact Nat.le_refl 0
        have hsum := listSum_map_le_of_le C.edges
          (fun e => (if e.1 = u then pathCount C e.2 w else 0) * pathCount C w v)
          (fun e => if e.1 = u then pathCount C e.2 v else 0) hpoint
        exact Nat.le_trans hsum (Nat.le_add_left _ _)

theorem pathCount_ge_mul {m n : Nat} (C : SumCircuit m n) (u w v : Nat) :
    pathCount C u w * pathCount C w v ≤ pathCount C u v := by
  exact pathCount_ge_mul_aux C (C.totalNodes - u) u w v (Nat.le_refl _)



theorem pathCount_pos_of_edge {m n : Nat} (C : SumCircuit m n) {u w : Nat}
    (h : (u, w) ∈ C.edges) : 0 < pathCount C u w := by
  let f : Nat × Nat → Nat := fun e => if e.1 = u then pathCount C e.2 w else 0
  have hterm : f (u, w) = 1 := by
    change (if u = u then pathCount C w w else 0) = 1
    rw [ite_eq_left rfl, pathCount_diag]
  have hle : f (u, w) ≤ listSum (C.edges.map f) :=
    listSum_map_le_of_mem C.edges f h
  rw [hterm] at hle
  have hsum_le : listSum (C.edges.map f) ≤ pathCount C u w := by
    rw [pathCount_unfold C u w]
    exact Nat.le_add_left _ _
  exact Nat.le_trans hle hsum_le

theorem pathCount_ge_edge {m n : Nat} (C : SumCircuit m n) {u w : Nat}
    (h : (u, w) ∈ C.edges) :
    (∀ v : Nat, pathCount C w v ≤ pathCount C u v) ∧
      (∀ s t : Nat, pathCount C s u * pathCount C w t ≤ pathCount C s t) := by
  have hpos : 0 < pathCount C u w := pathCount_pos_of_edge C h
  constructor
  · intro v
    have hfactor : pathCount C w v ≤ pathCount C u w * pathCount C w v := by
      calc pathCount C w v = 1 * pathCount C w v := (Nat.one_mul _).symm
        _ ≤ pathCount C u w * pathCount C w v := Nat.mul_le_mul_right _ hpos
    exact Nat.le_trans hfactor (pathCount_ge_mul C u w v)
  · intro s t
    have hfactor : pathCount C w t ≤ pathCount C u w * pathCount C w t := by
      calc pathCount C w t = 1 * pathCount C w t := (Nat.one_mul _).symm
        _ ≤ pathCount C u w * pathCount C w t := Nat.mul_le_mul_right _ hpos
    calc pathCount C s u * pathCount C w t
        ≤ pathCount C s u * (pathCount C u w * pathCount C w t) :=
          Nat.mul_le_mul_left _ hfactor
      _ = (pathCount C s u * pathCount C u w) * pathCount C w t :=
          (Nat.mul_assoc _ _ _).symm
      _ ≤ pathCount C s w * pathCount C w t :=
          Nat.mul_le_mul_right _ (pathCount_ge_mul C s u w)
      _ ≤ pathCount C s t := pathCount_ge_mul C s w t

def ComputesSum {m n : Nat} (C : SumCircuit m n) (M : Mat m n) : Prop :=
  ∀ (i : Fin m) (j : Fin n), pathCount C (C.inNode j) (C.outNode i) = b2n (M i j)

-- ============================================================================
-- Section 5.2: Constructive Cylinder-Cut Lower Bound
-- ============================================================================

theorem b2n_and (a b : Bool) : b2n (a && b) = b2n a * b2n b := by
  cases a <;> cases b <;> rfl

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b <;> decide

theorem exists_true_of_sumFin_pos :
    ∀ {k : Nat} (f : Fin k → Bool), 0 < sumFin (fun i => b2n (f i)) → ∃ i : Fin k, f i = true
  | 0, _, h => by simp [sumFin] at h
  | k + 1, f, h => by
      rw [sumFin_succ] at h
      cases h0 : f 0 with
      | true => exact ⟨0, h0⟩
      | false =>
          rw [h0] at h
          have hprev : 0 < sumFin (fun i : Fin k => b2n (f i.succ)) := by
            change 0 < 0 + sumFin (fun i : Fin k => b2n (f i.succ)) at h
            omega
          rcases exists_true_of_sumFin_pos (fun i : Fin k => f i.succ) hprev with ⟨i, hi⟩
          exact ⟨i.succ, hi⟩

theorem listSum_map_add (xs : List α) (f g : α → Nat) :
    listSum (xs.map fun x => f x + g x) = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change (f x + g x) + listSum (xs.map fun y => f y + g y) =
        (f x + listSum (xs.map f)) + (g x + listSum (xs.map g))
      rw [ih]
      omega

theorem listSum_map_comm (xs : List α) (ys : List β) (f : α → β → Nat) :
    listSum (xs.map fun x => listSum (ys.map fun y => f x y)) =
      listSum (ys.map fun y => listSum (xs.map fun x => f x y)) := by
  induction xs with
  | nil =>
      symm
      exact listSum_map_eq_zero_of_forall ys _ (fun _ _ => rfl)
  | cons x xs ih =>
      change listSum (ys.map fun y => f x y) +
          listSum (xs.map fun a => listSum (ys.map fun y => f a y)) =
        listSum (ys.map fun y => f x y + listSum (xs.map fun a => f a y))
      rw [ih, listSum_map_add]

theorem listSum_map_filter (xs : List α) (p : α → Bool) (f : α → Nat) :
    listSum ((xs.filter p).map f) = listSum (xs.map fun x => if p x = true then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hp : p x with
      | true =>
          simp [List.filter, hp, ih]
      | false =>
          simp [List.filter, hp, ih]

theorem listSum_map_const (xs : List α) (c : Nat) :
    listSum (xs.map fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      change c + listSum (xs.map fun _ => c) = (xs.length + 1) * c
      rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem filter_length_eq_listSum_b2n (xs : List α) (p : α → Bool) :
    (xs.filter p).length = listSum (xs.map fun x => b2n (p x)) := by
  have h1 : (xs.filter p).length = listSum ((xs.filter p).map fun _ => 1) := by
    rw [listSum_map_const, Nat.mul_one]
  rw [h1, listSum_map_filter]
  apply listSum_map_congr
  intro x _
  cases p x <;> rfl

theorem sumFin_listSum_map {k : Nat} (xs : List α) (f : Fin k → α → Nat) :
    sumFin (fun i => listSum (xs.map fun x => f i x)) =
      listSum (xs.map fun x => sumFin (fun i => f i x)) := by
  induction xs with
  | nil =>
      exact (sumFin_eq_zero_iff _).mpr (fun _ => rfl)
  | cons x xs ih =>
      have hsplit : sumFin (fun i : Fin k => f i x + listSum (xs.map fun y => f i y)) =
          sumFin (fun i : Fin k => f i x) + sumFin (fun i : Fin k => listSum (xs.map fun y => f i y)) :=
        sumFin_add _ _
      change sumFin (fun i : Fin k => f i x + listSum (xs.map fun y => f i y)) =
        sumFin (fun i : Fin k => f i x) + listSum (xs.map fun y => sumFin (fun i : Fin k => f i y))
      rw [hsplit, ih]

theorem sumFin_list_get (xs : List α) (f : α → Nat) :
    sumFin (fun i : Fin xs.length => f (xs.get i)) = listSum (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [sumFin_succ]
      change f x + sumFin (fun i : Fin xs.length => f (xs.get i)) = f x + listSum (xs.map f)
      rw [ih]

theorem sumFin_mul_right {k : Nat} (f : Fin k → Nat) (c : Nat) :
    sumFin f * c = sumFin (fun i => f i * c) := by
  rw [Nat.mul_comm, ← sumFin_mul_left]
  apply sumFin_congr
  intro i
  exact Nat.mul_comm c (f i)

def reachesOut {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (w : Nat) (a : Fin m) (x : Fin N) : Bool :=
  decide (0 < pathCount C w (C.outNode (pairIdx a x)))

def reachedFromIn {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (w : Nat) (c : Fin n) (y : Fin N) : Bool :=
  decide (0 < pathCount C (C.inNode (pairIdx c y)) w)

def outBlock {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (w : Nat) (x : Fin N) : Bool :=
  decide (0 < sumFin (fun a : Fin m => b2n (reachesOut C w a x)))

def inBlock {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (w : Nat) (y : Fin N) : Bool :=
  decide (0 < sumFin (fun c : Fin n => b2n (reachedFromIn C w c y)))

def outCard {m n N : Nat} (C : SumCircuit (m * N) (n * N)) (w : Nat) : Nat :=
  sumFin (fun x : Fin N => b2n (outBlock C w x))

def inCard {m n N : Nat} (C : SumCircuit (m * N) (n * N)) (w : Nat) : Nat :=
  sumFin (fun y : Fin N => b2n (inBlock C w y))

theorem reachesOut_eq_true_iff {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (w : Nat) (a : Fin m) (x : Fin N) :
    reachesOut C w a x = true ↔ 0 < pathCount C w (C.outNode (pairIdx a x)) := by
  unfold reachesOut
  exact decide_eq_true_iff

theorem reachedFromIn_eq_true_iff {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (w : Nat) (c : Fin n) (y : Fin N) :
    reachedFromIn C w c y = true ↔ 0 < pathCount C (C.inNode (pairIdx c y)) w := by
  unfold reachedFromIn
  exact decide_eq_true_iff

theorem outBlock_eq_true_iff {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (w : Nat) (x : Fin N) :
    outBlock C w x = true ↔ ∃ a : Fin m, reachesOut C w a x = true := by
  unfold outBlock
  constructor
  · intro h
    exact exists_true_of_sumFin_pos _ (decide_eq_true_iff.mp h)
  · rintro ⟨a, ha⟩
    apply decide_eq_true_iff.mpr
    apply sumFin_pos_of_mem (fun a' : Fin m => b2n (reachesOut C w a' x)) a
    rw [ha]
    decide

theorem inBlock_eq_true_iff {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (w : Nat) (y : Fin N) :
    inBlock C w y = true ↔ ∃ c : Fin n, reachedFromIn C w c y = true := by
  unfold inBlock
  constructor
  · intro h
    exact exists_true_of_sumFin_pos _ (decide_eq_true_iff.mp h)
  · rintro ⟨c, hc⟩
    apply decide_eq_true_iff.mpr
    apply sumFin_pos_of_mem (fun c' : Fin n => b2n (reachedFromIn C w c' y)) c
    rw [hc]
    decide

theorem kron_pairIdx {m1 n1 m2 n2 : Nat} (A : Mat m1 n1) (B : Mat m2 n2)
    (a : Fin m1) (x : Fin m2) (c : Fin n1) (y : Fin n2) :
    kron A B (pairIdx a x) (pairIdx c y) = (A a c && B x y) := by
  unfold kron
  rw [fstIdx_pairIdx, fstIdx_pairIdx, sndIdx_pairIdx, sndIdx_pairIdx]

theorem reaches_sound {m n N : Nat} {B : Mat m n} {H : Mat N N}
    {C : SumCircuit (m * N) (n * N)} (hC : ComputesSum C (kron B H))
    {w : Nat} {a : Fin m} {x : Fin N} {c : Fin n} {y : Fin N}
    (hin : reachedFromIn C w c y = true) (hout : reachesOut C w a x = true) :
    B a c = true ∧ H x y = true := by
  have h1 : 0 < pathCount C (C.inNode (pairIdx c y)) w :=
    (reachedFromIn_eq_true_iff C w c y).mp hin
  have h2 : 0 < pathCount C w (C.outNode (pairIdx a x)) :=
    (reachesOut_eq_true_iff C w a x).mp hout
  have hmul : 0 < pathCount C (C.inNode (pairIdx c y)) w * pathCount C w (C.outNode (pairIdx a x)) :=
    Nat.mul_pos h1 h2
  have hle : pathCount C (C.inNode (pairIdx c y)) w * pathCount C w (C.outNode (pairIdx a x)) ≤
      pathCount C (C.inNode (pairIdx c y)) (C.outNode (pairIdx a x)) :=
    pathCount_ge_mul C _ _ _
  have hpos : 0 < b2n (B a c && H x y) := by
    have hpc := hC (pairIdx a x) (pairIdx c y)
    rw [kron_pairIdx] at hpc
    omega
  cases hB : B a c <;> cases hH : H x y <;> simp [hB, hH, b2n] at hpos ⊢

theorem block_sound {m n N : Nat} {B : Mat m n} {H : Mat N N}
    {C : SumCircuit (m * N) (n * N)} (hC : ComputesSum C (kron B H))
    {w : Nat} {x y : Fin N}
    (hin : inBlock C w y = true) (hout : outBlock C w x = true) :
    H x y = true := by
  rcases (inBlock_eq_true_iff C w y).mp hin with ⟨c, hc⟩
  rcases (outBlock_eq_true_iff C w x).mp hout with ⟨a, ha⟩
  exact (reaches_sound hC hc ha).2

theorem k22_dichotomy {m n N : Nat} {B : Mat m n} {H : Mat N N}
    {C : SumCircuit (m * N) (n * N)} (hC : ComputesSum C (kron B H))
    (hK22 : IsK22Free H) {w : Nat} (h2 : 2 ≤ outCard C w) :
    inCard C w ≤ 1 := by
  by_cases hle : inCard C w ≤ 1
  · exact hle
  · exfalso
    have hin2 : 2 ≤ inCard C w := by omega
    rcases exists_two_true_of_sumFin_ge_2 (fun x : Fin N => outBlock C w x) h2 with ⟨x1, x2, hxne, hx1, hx2⟩
    rcases exists_two_true_of_sumFin_ge_2 (fun y : Fin N => inBlock C w y) hin2 with ⟨y1, y2, hyne, hy1, hy2⟩
    exact hK22 x1 x2 y1 y2 hxne hyne
      (block_sound hC hy1 hx1) (block_sound hC hy2 hx1)
      (block_sound hC hy1 hx2) (block_sound hC hy2 hx2)

theorem outBlock_mono_of_pathCount_pos {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    {u v : Nat} (huv : 0 < pathCount C u v) (x : Fin N)
    (hx : outBlock C v x = true) : outBlock C u x = true := by
  rcases (outBlock_eq_true_iff C v x).mp hx with ⟨a, ha⟩
  apply (outBlock_eq_true_iff C u x).mpr
  refine ⟨a, (reachesOut_eq_true_iff C u a x).mpr ?_⟩
  have h2 : 0 < pathCount C v (C.outNode (pairIdx a x)) :=
    (reachesOut_eq_true_iff C v a x).mp ha
  have hmul : 0 < pathCount C u v * pathCount C v (C.outNode (pairIdx a x)) :=
    Nat.mul_pos huv h2
  exact Nat.lt_of_lt_of_le hmul (pathCount_ge_mul C u v _)

theorem outCard_le_of_pathCount_pos {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    {u v : Nat} (huv : 0 < pathCount C u v) : outCard C v ≤ outCard C u := by
  unfold outCard
  apply sumFin_le
  intro x
  cases hx : outBlock C v x with
  | false => exact Nat.zero_le _
  | true =>
      rw [outBlock_mono_of_pathCount_pos C huv x hx]
      exact Nat.le_refl 1

theorem pathCount_eq_zero_of_outCard_lt {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    {u v : Nat} (hlt : outCard C u < outCard C v) : pathCount C u v = 0 := by
  cases h : pathCount C u v with
  | zero => rfl
  | succ k =>
      exfalso
      have hpos : 0 < pathCount C u v := by omega
      have hle := outCard_le_of_pathCount_pos C hpos
      omega

theorem pathCount_to_out_eq_zero_of_outCard_zero {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    {u : Nat} (h0 : outCard C u = 0) (a : Fin m) (x : Fin N) :
    pathCount C u (C.outNode (pairIdx a x)) = 0 := by
  cases h : pathCount C u (C.outNode (pairIdx a x)) with
  | zero => rfl
  | succ k =>
      exfalso
      have hpos : 0 < pathCount C u (C.outNode (pairIdx a x)) := by omega
      have hout : outBlock C u x = true :=
        (outBlock_eq_true_iff C u x).mpr ⟨a, (reachesOut_eq_true_iff C u a x).mpr hpos⟩
      have hcard : 0 < outCard C u := by
        unfold outCard
        apply sumFin_pos_of_mem (fun x' : Fin N => b2n (outBlock C u x')) x
        rw [hout]
        decide
      omega

theorem outNode_outBlock_eq {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (a : Fin m) (x x' : Fin N) :
    b2n (outBlock C (C.outNode (pairIdx a x)) x') = if x' = x then 1 else 0 := by
  by_cases hxx : x' = x
  · subst hxx
    rw [ite_eq_left rfl]
    have hout : outBlock C (C.outNode (pairIdx a x')) x' = true := by
      apply (outBlock_eq_true_iff C _ x').mpr
      refine ⟨a, (reachesOut_eq_true_iff C _ a x').mpr ?_⟩
      rw [pathCount_diag]
      omega
    rw [hout]
    rfl
  · rw [ite_eq_right hxx]
    cases h : outBlock C (C.outNode (pairIdx a x)) x' with
    | false => rfl
    | true =>
        exfalso
        rcases (outBlock_eq_true_iff C _ x').mp h with ⟨a', ha'⟩
        have hpos : 0 < pathCount C (C.outNode (pairIdx a x)) (C.outNode (pairIdx a' x')) :=
          (reachesOut_eq_true_iff C _ a' x').mp ha'
        rw [pathCount_out_sink] at hpos
        by_cases heq : C.outNode (pairIdx a x) = C.outNode (pairIdx a' x')
        · unfold SumCircuit.outNode at heq
          have hval : (pairIdx a x).val = (pairIdx a' x').val := by omega
          have hfin : pairIdx a x = pairIdx a' x' := Fin.ext hval
          have hsnd := congrArg sndIdx hfin
          rw [sndIdx_pairIdx, sndIdx_pairIdx] at hsnd
          exact hxx hsnd.symm
        · rw [ite_eq_right heq] at hpos
          omega

theorem outNode_card_eq_one {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (a : Fin m) (x : Fin N) :
    outCard C (C.outNode (pairIdx a x)) = 1 := by
  unfold outCard
  have hcongr : sumFin (fun x' : Fin N => b2n (outBlock C (C.outNode (pairIdx a x)) x')) =
      sumFin (fun x' : Fin N => if x' = x then 1 else 0) :=
    sumFin_congr _ _ (fun x' => outNode_outBlock_eq C a x x')
  rw [hcongr, sumFin_delta]

theorem inNode_high_of_B {m n N : Nat} {B : Mat m n} {H : Mat N N}
    {C : SumCircuit (m * N) (n * N)} (hC : ComputesSum C (kron B H))
    (hCol : ∀ j : Fin N, 2 ≤ sumFin (fun i => b2n (H i j)))
    {a : Fin m} {c : Fin n} {y : Fin N} (hB : B a c = true) :
    2 ≤ outCard C (C.inNode (pairIdx c y)) := by
  have hle : sumFin (fun x : Fin N => b2n (H x y)) ≤ outCard C (C.inNode (pairIdx c y)) := by
    unfold outCard
    apply sumFin_le
    intro x
    cases hH : H x y with
    | false => exact Nat.zero_le _
    | true =>
        have hout : outBlock C (C.inNode (pairIdx c y)) x = true := by
          apply (outBlock_eq_true_iff C _ x).mpr
          refine ⟨a, (reachesOut_eq_true_iff C _ a x).mpr ?_⟩
          have hpc := hC (pairIdx a x) (pairIdx c y)
          rw [kron_pairIdx, hB, hH] at hpc
          rw [hpc]
          decide
        rw [hout]
        exact Nat.le_refl 1
  exact Nat.le_trans (hCol y) hle

theorem pathCount_cut_decomp_aux {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (a : Fin m) (x : Fin N) :
    ∀ (k u : Nat), C.totalNodes - u ≤ k → 2 ≤ outCard C u →
      pathCount C u (C.outNode (pairIdx a x)) =
        listSum (C.edges.map fun e =>
          if 2 ≤ outCard C e.1 ∧ outCard C e.2 = 1 then
            pathCount C u e.1 * pathCount C e.2 (C.outNode (pairIdx a x))
          else 0) := by
  intro k
  induction k with
  | zero =>
      intro u hu hcard
      have hu0 : C.totalNodes - u = 0 := Nat.eq_zero_of_le_zero hu
      have hTu : C.totalNodes ≤ u := Nat.le_of_sub_eq_zero hu0
      have hno : n * N + C.numInternal ≤ u := by
        unfold SumCircuit.totalNodes at hTu
        omega
      have hout_ne : u ≠ C.outNode (pairIdx a x) := by
        intro heq
        subst heq
        have h1 := outNode_card_eq_one C a x
        omega
      have hlhs : pathCount C u (C.outNode (pairIdx a x)) = 0 := by
        unfold pathCount
        rw [pathCountAux_eq_delta_of_source_ge C _ _ _ hno, ite_eq_right hout_ne]
      rw [hlhs]
      symm
      apply listSum_map_eq_zero_of_forall
      intro e he
      have helt : e.1 < n * N + C.numInternal := (C.valid e he).2.2.2
      by_cases hcut : 2 ≤ outCard C e.1 ∧ outCard C e.2 = 1
      · rw [ite_eq_left hcut]
        have hne : u ≠ e.1 := by omega
        have hpc : pathCount C u e.1 = 0 := by
          unfold pathCount
          rw [pathCountAux_eq_delta_of_source_ge C _ _ _ hno, ite_eq_right hne]
        rw [hpc, Nat.zero_mul]
      · rw [ite_eq_right hcut]
  | succ k ih =>
      intro u hu hcard
      let t := C.outNode (pairIdx a x)
      have hut : u ≠ t := by
        intro heq
        have h1 : outCard C t = 1 := outNode_card_eq_one C a x
        rw [heq] at hcard
        omega
      have h_rhs_unfold :
          listSum (C.edges.map fun e' =>
            if 2 ≤ outCard C e'.1 ∧ outCard C e'.2 = 1 then
              pathCount C u e'.1 * pathCount C e'.2 t
            else 0) =
          listSum (C.edges.map fun e' =>
            (if e'.1 = u ∧ outCard C e'.2 = 1 then pathCount C e'.2 t else 0) +
            listSum (C.edges.map fun e =>
              if e.1 = u ∧ 2 ≤ outCard C e.2 then
                (if 2 ≤ outCard C e'.1 ∧ outCard C e'.2 = 1 then
                  pathCount C e.2 e'.1 * pathCount C e'.2 t
                else 0)
              else 0)) := by
        apply listSum_map_congr
        intro e' _
        by_cases hcut : 2 ≤ outCard C e'.1 ∧ outCard C e'.2 = 1
        · rw [ite_eq_left hcut]
          rw [pathCount_unfold C u e'.1, Nat.add_mul]
          have hfirst : (if u = e'.1 then 1 else 0) * pathCount C e'.2 t =
              if e'.1 = u ∧ outCard C e'.2 = 1 then pathCount C e'.2 t else 0 := by
            by_cases heq : e'.1 = u
            · have hrev : u = e'.1 := heq.symm
              rw [ite_eq_left hrev, Nat.one_mul, ite_eq_left ⟨heq, hcut.2⟩]
            · have hrev : u ≠ e'.1 := fun h => heq h.symm
              have hnot : ¬ (e'.1 = u ∧ outCard C e'.2 = 1) := fun h => heq h.1
              rw [ite_eq_right hrev, Nat.zero_mul, ite_eq_right hnot]
          rw [hfirst, listSum_map_mul_right]
          have hsecond :
              listSum (C.edges.map fun e => (if e.1 = u then pathCount C e.2 e'.1 else 0) * pathCount C e'.2 t) =
              listSum (C.edges.map fun e =>
                if e.1 = u ∧ 2 ≤ outCard C e.2 then
                  (if 2 ≤ outCard C e'.1 ∧ outCard C e'.2 = 1 then
                    pathCount C e.2 e'.1 * pathCount C e'.2 t
                  else 0)
                else 0) := by
            apply listSum_map_congr
            intro e _
            by_cases hsrc : e.1 = u
            · rw [ite_eq_left hsrc]
              by_cases hhi : 2 ≤ outCard C e.2
              · rw [ite_eq_left ⟨hsrc, hhi⟩, ite_eq_left hcut]
              · have hnot : ¬ (e.1 = u ∧ 2 ≤ outCard C e.2) := fun h => hhi h.2
                rw [ite_eq_right hnot]
                have hlt : outCard C e.2 < outCard C e'.1 := by omega
                rw [pathCount_eq_zero_of_outCard_lt C hlt, Nat.zero_mul]
            · have hnot : ¬ (e.1 = u ∧ 2 ≤ outCard C e.2) := fun h => hsrc h.1
              rw [ite_eq_right hsrc, Nat.zero_mul, ite_eq_right hnot]
          rw [hsecond]
        · rw [ite_eq_right hcut]
          have hfirst : (if e'.1 = u ∧ outCard C e'.2 = 1 then pathCount C e'.2 t else 0) = 0 := by
            have hnot : ¬ (e'.1 = u ∧ outCard C e'.2 = 1) := by
              intro h
              have hc1 : 2 ≤ outCard C e'.1 := by rw [h.1]; exact hcard
              exact hcut ⟨hc1, h.2⟩
            rw [ite_eq_right hnot]
          have hsecond :
              listSum (C.edges.map fun e =>
                if e.1 = u ∧ 2 ≤ outCard C e.2 then
                  (if 2 ≤ outCard C e'.1 ∧ outCard C e'.2 = 1 then
                    pathCount C e.2 e'.1 * pathCount C e'.2 t
                  else 0)
                else 0) = 0 := by
            apply listSum_map_eq_zero_of_forall
            intro e _
            by_cases hcond : e.1 = u ∧ 2 ≤ outCard C e.2
            · rw [ite_eq_left hcond, ite_eq_right hcut]
            · rw [ite_eq_right hcond]
          rw [hfirst, hsecond]
      rw [h_rhs_unfold, listSum_map_add, listSum_map_comm]
      have hhi_sum :
          listSum (C.edges.map fun e =>
            listSum (C.edges.map fun e' =>
              if e.1 = u ∧ 2 ≤ outCard C e.2 then
                (if 2 ≤ outCard C e'.1 ∧ outCard C e'.2 = 1 then
                  pathCount C e.2 e'.1 * pathCount C e'.2 t
                else 0)
              else 0)) =
          listSum (C.edges.map fun e =>
            if e.1 = u ∧ 2 ≤ outCard C e.2 then pathCount C e.2 t else 0) := by
        apply listSum_map_congr
        intro e he
        by_cases hcond : e.1 = u ∧ 2 ≤ outCard C e.2
        · rw [ite_eq_left hcond]
          have hinner :
              listSum (C.edges.map fun e' =>
                if e.1 = u ∧ 2 ≤ outCard C e.2 then
                  (if 2 ≤ outCard C e'.1 ∧ outCard C e'.2 = 1 then
                    pathCount C e.2 e'.1 * pathCount C e'.2 t
                  else 0)
                else 0) =
              listSum (C.edges.map fun e' =>
                if 2 ≤ outCard C e'.1 ∧ outCard C e'.2 = 1 then
                  pathCount C e.2 e'.1 * pathCount C e'.2 t
                else 0) := by
            apply listSum_map_congr
            intro e' _
            rw [ite_eq_left hcond]
          rw [hinner]
          symm
          apply ih e.2
          · have helt : e.1 < e.2 := edge_source_lt_target C he
            have htot : e.2 < C.totalNodes := edge_target_lt_total C he
            omega
          · exact hcond.2
        · rw [ite_eq_right hcond]
          apply listSum_map_eq_zero_of_forall
          intro e' _
          rw [ite_eq_right hcond]
      rw [hhi_sum, ← listSum_map_add]
      rw [pathCount_unfold C u t, ite_eq_right hut, Nat.zero_add]
      apply listSum_map_congr
      intro e _
      by_cases hsrc : e.1 = u
      · rw [ite_eq_left hsrc]
        by_cases h1 : outCard C e.2 = 1
        · have hnot2 : ¬ (e.1 = u ∧ 2 ≤ outCard C e.2) := by omega
          rw [ite_eq_left ⟨hsrc, h1⟩, ite_eq_right hnot2, Nat.add_zero]
        · by_cases h2 : 2 ≤ outCard C e.2
          · have hnot1 : ¬ (e.1 = u ∧ outCard C e.2 = 1) := by omega
            rw [ite_eq_right hnot1, ite_eq_left ⟨hsrc, h2⟩, Nat.zero_add]
          · have h0 : outCard C e.2 = 0 := by omega
            have hnot1 : ¬ (e.1 = u ∧ outCard C e.2 = 1) := by omega
            have hnot2 : ¬ (e.1 = u ∧ 2 ≤ outCard C e.2) := by omega
            rw [ite_eq_right hnot1, ite_eq_right hnot2, Nat.add_zero]
            exact pathCount_to_out_eq_zero_of_outCard_zero C h0 a x
      · have hnot1 : ¬ (e.1 = u ∧ outCard C e.2 = 1) := fun h => hsrc h.1
        have hnot2 : ¬ (e.1 = u ∧ 2 ≤ outCard C e.2) := fun h => hsrc h.1
        rw [ite_eq_right hsrc, ite_eq_right hnot1, ite_eq_right hnot2]

def isCutEdge {m n N : Nat} (C : SumCircuit (m * N) (n * N)) (e : Nat × Nat) : Bool :=
  decide (2 ≤ outCard C e.1 ∧ outCard C e.2 = 1 ∧ inCard C e.1 = 1)

def isCutEdgeFor {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (x y : Fin N) (e : Nat × Nat) : Bool :=
  isCutEdge C e && outBlock C e.2 x && inBlock C e.1 y

theorem cut_edges_give_rect_partition {m n N : Nat} {B : Mat m n} {H : Mat N N}
    {C : SumCircuit (m * N) (n * N)} (hC : ComputesSum C (kron B H))
    (hK22 : IsK22Free H) (hCol : ∀ j : Fin N, 2 ≤ sumFin (fun i => b2n (H i j)))
    {x y : Fin N} (hH : H x y = true) :
    HasSumRankLe B (C.edges.filter (isCutEdgeFor C x y)).length := by
  let L := C.edges.filter (isCutEdgeFor C x y)
  let rects : Fin L.length → Rect m n := fun i =>
    (fun a => reachesOut C (L.get i).2 a x, fun c => reachedFromIn C (L.get i).1 c y)
  refine ⟨rects, ?_⟩
  intro a c
  have hsum_eq :
      sumFin (fun i : Fin L.length => b2n ((rects i).1 a && (rects i).2 c)) =
      listSum (C.edges.map fun e =>
        if isCutEdgeFor C x y e = true then
          b2n (reachesOut C e.2 a x && reachedFromIn C e.1 c y)
        else 0) := by
    have h1 := sumFin_list_get L (fun e => b2n (reachesOut C e.2 a x && reachedFromIn C e.1 c y))
    change sumFin (fun i : Fin L.length =>
      b2n (reachesOut C (L.get i).2 a x && reachedFromIn C (L.get i).1 c y)) = _
    rw [h1, listSum_map_filter]
  rw [hsum_eq]
  cases hBac : B a c with
  | false =>
      change _ = 0
      apply listSum_map_eq_zero_of_forall
      intro e he
      by_cases hcut : isCutEdgeFor C x y e = true
      · rw [ite_eq_left hcut]
        cases hout : reachesOut C e.2 a x with
        | false => rfl
        | true =>
            cases hin : reachedFromIn C e.1 c y with
            | false => rfl
            | true =>
                exfalso
                have h1 : 0 < pathCount C (C.inNode (pairIdx c y)) e.1 :=
                  (reachedFromIn_eq_true_iff C e.1 c y).mp hin
                have h2 : 0 < pathCount C e.2 (C.outNode (pairIdx a x)) :=
                  (reachesOut_eq_true_iff C e.2 a x).mp hout
                have hmul : 0 < pathCount C (C.inNode (pairIdx c y)) e.1 *
                    pathCount C e.2 (C.outNode (pairIdx a x)) := Nat.mul_pos h1 h2
                have hle := (pathCount_ge_edge C he).2 (C.inNode (pairIdx c y)) (C.outNode (pairIdx a x))
                have hpc := hC (pairIdx a x) (pairIdx c y)
                rw [kron_pairIdx, hBac] at hpc
                change pathCount C (C.inNode (pairIdx c y)) (C.outNode (pairIdx a x)) = 0 at hpc
                omega
      · rw [ite_eq_right hcut]
  | true =>
      have hhigh : 2 ≤ outCard C (C.inNode (pairIdx c y)) := inNode_high_of_B hC hCol hBac
      have hpc_eq : pathCount C (C.inNode (pairIdx c y)) (C.outNode (pairIdx a x)) = 1 := by
        have hpc := hC (pairIdx a x) (pairIdx c y)
        rw [kron_pairIdx, hBac, hH] at hpc
        exact hpc
      have hdecomp := pathCount_cut_decomp_aux C a x (C.totalNodes - C.inNode (pairIdx c y))
        (C.inNode (pairIdx c y)) (Nat.le_refl _) hhigh
      rw [hpc_eq] at hdecomp
      change _ = 1
      rw [hdecomp]
      symm
      apply listSum_map_congr
      intro e he
      have hprod_le : pathCount C (C.inNode (pairIdx c y)) e.1 *
          pathCount C e.2 (C.outNode (pairIdx a x)) ≤ 1 := by
        have hle := (pathCount_ge_edge C he).2 (C.inNode (pairIdx c y)) (C.outNode (pairIdx a x))
        omega
      by_cases hcond : 2 ≤ outCard C e.1 ∧ outCard C e.2 = 1
      · rw [ite_eq_left hcond]
        cases hprod : pathCount C (C.inNode (pairIdx c y)) e.1 *
            pathCount C e.2 (C.outNode (pairIdx a x)) with
        | zero =>
            have hzero : pathCount C (C.inNode (pairIdx c y)) e.1 = 0 ∨
                pathCount C e.2 (C.outNode (pairIdx a x)) = 0 := Nat.mul_eq_zero.mp hprod
            have hbf : (reachesOut C e.2 a x && reachedFromIn C e.1 c y) = false := by
              cases hzero with
              | inl hz =>
                  have hrf : reachedFromIn C e.1 c y = false := by
                    cases hr : reachedFromIn C e.1 c y with
                    | false => rfl
                    | true =>
                        have hpos := (reachedFromIn_eq_true_iff C e.1 c y).mp hr
                        omega
                  rw [hrf, Bool.and_false]
              | inr hz =>
                  have hrf : reachesOut C e.2 a x = false := by
                    cases hr : reachesOut C e.2 a x with
                    | false => rfl
                    | true =>
                        have hpos := (reachesOut_eq_true_iff C e.2 a x).mp hr
                        omega
                  rw [hrf, Bool.false_and]
            by_cases hcf : isCutEdgeFor C x y e = true
            · rw [ite_eq_left hcf, hbf]; rfl
            · rw [ite_eq_right hcf]
        | succ k =>
            have hk0 : k = 0 := by omega
            subst hk0
            have h1 : 0 < pathCount C (C.inNode (pairIdx c y)) e.1 := by
              cases h : pathCount C (C.inNode (pairIdx c y)) e.1 with
              | zero => rw [h, Nat.zero_mul] at hprod; omega
              | succ _ => omega
            have h2 : 0 < pathCount C e.2 (C.outNode (pairIdx a x)) := by
              cases h : pathCount C e.2 (C.outNode (pairIdx a x)) with
              | zero => rw [h, Nat.mul_zero] at hprod; omega
              | succ _ => omega
            have hrin : reachedFromIn C e.1 c y = true :=
              (reachedFromIn_eq_true_iff C e.1 c y).mpr h1
            have hrout : reachesOut C e.2 a x = true :=
              (reachesOut_eq_true_iff C e.2 a x).mpr h2
            have hinb : inBlock C e.1 y = true :=
              (inBlock_eq_true_iff C e.1 y).mpr ⟨c, hrin⟩
            have houtb : outBlock C e.2 x = true :=
              (outBlock_eq_true_iff C e.2 x).mpr ⟨a, hrout⟩
            have hincard_ge : 1 ≤ inCard C e.1 := by
              unfold inCard
              have hpos : 0 < sumFin (fun y' : Fin N => b2n (inBlock C e.1 y')) := by
                apply sumFin_pos_of_mem _ y
                rw [hinb]; decide
              omega
            have hincard_le : inCard C e.1 ≤ 1 := k22_dichotomy hC hK22 hcond.1
            have hincard_eq : inCard C e.1 = 1 := by omega
            have hce : isCutEdge C e = true := by
              unfold isCutEdge
              exact decide_eq_true_iff.mpr ⟨hcond.1, hcond.2, hincard_eq⟩
            have hcf : isCutEdgeFor C x y e = true := by
              unfold isCutEdgeFor
              rw [hce, houtb, hinb]
              rfl
            rw [ite_eq_left hcf, hrout, hrin]
            rfl
      · rw [ite_eq_right hcond]
        have hcf_false : isCutEdgeFor C x y e ≠ true := by
          intro hcf
          unfold isCutEdgeFor at hcf
          cases hce : isCutEdge C e with
          | false => rw [hce] at hcf; simp at hcf
          | true =>
              unfold isCutEdge at hce
              have hp := decide_eq_true_iff.mp hce
              exact hcond ⟨hp.1, hp.2.1⟩
        rw [ite_eq_right hcf_false]

theorem cut_edge_bucket_sum_le_one {m n N : Nat} (C : SumCircuit (m * N) (n * N))
    (e : Nat × Nat) :
    sumFin (fun x : Fin N => sumFin (fun y : Fin N => b2n (isCutEdgeFor C x y e))) ≤ 1 := by
  cases hce : isCutEdge C e with
  | false =>
      have hz : sumFin (fun x : Fin N => sumFin (fun y : Fin N => b2n (isCutEdgeFor C x y e))) = 0 := by
        apply (sumFin_eq_zero_iff _).mpr
        intro x
        apply (sumFin_eq_zero_iff _).mpr
        intro y
        unfold isCutEdgeFor
        rw [hce]
        rfl
      omega
  | true =>
      have hp := decide_eq_true_iff.mp hce
      have hfactor :
          sumFin (fun x : Fin N => sumFin (fun y : Fin N => b2n (isCutEdgeFor C x y e))) =
          outCard C e.2 * inCard C e.1 := by
        have hinner : ∀ x : Fin N,
            sumFin (fun y : Fin N => b2n (isCutEdgeFor C x y e)) =
            b2n (outBlock C e.2 x) * inCard C e.1 := by
          intro x
          unfold inCard
          rw [← sumFin_mul_left]
          apply sumFin_congr
          intro y
          unfold isCutEdgeFor
          rw [hce, Bool.true_and, b2n_and]
        rw [sumFin_congr _ _ hinner, ← sumFin_mul_right]
        rfl
      rw [hfactor, hp.2.1, hp.2.2]
      exact Nat.le_refl 1

theorem cylinder_cut_lower_bound {m n N r : Nat}
    (B : Mat m n) (H : Mat N N)
    (hB : ∀ k < r, ¬ HasSumRankLe B k)
    (hK22 : IsK22Free H)
    (hCol : ∀ j : Fin N, 2 ≤ sumFin (fun i => b2n (H i j)))
    (C : SumCircuit (m * N) (n * N))
    (hC : ComputesSum C (kron B H)) :
    r * matWeight H ≤ C.wires := by
  have h1 : r * matWeight H =
      sumFin (fun x : Fin N => sumFin (fun y : Fin N => r * b2n (H x y))) := by
    unfold matWeight
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro x
    exact (sumFin_mul_left r (fun y : Fin N => b2n (H x y))).symm
  have h2 : sumFin (fun x : Fin N => sumFin (fun y : Fin N => r * b2n (H x y))) ≤
      sumFin (fun x : Fin N => sumFin (fun y : Fin N => (C.edges.filter (isCutEdgeFor C x y)).length)) := by
    apply sumFin_le
    intro x
    apply sumFin_le
    intro y
    cases hH : H x y with
    | false =>
        change r * 0 ≤ _
        rw [Nat.mul_zero]
        exact Nat.zero_le _
    | true =>
        change r * 1 ≤ _
        rw [Nat.mul_one]
        have hrank := cut_edges_give_rect_partition hC hK22 hCol hH
        by_cases hlt : (C.edges.filter (isCutEdgeFor C x y)).length < r
        · exact absurd hrank (hB _ hlt)
        · omega
  have h3 : sumFin (fun x : Fin N => sumFin (fun y : Fin N => (C.edges.filter (isCutEdgeFor C x y)).length)) =
      listSum (C.edges.map fun e =>
        sumFin (fun x : Fin N => sumFin (fun y : Fin N => b2n (isCutEdgeFor C x y e)))) := by
    have hlen : sumFin (fun x : Fin N => sumFin (fun y : Fin N => (C.edges.filter (isCutEdgeFor C x y)).length)) =
        sumFin (fun x : Fin N => sumFin (fun y : Fin N => listSum (C.edges.map fun e => b2n (isCutEdgeFor C x y e)))) := by
      apply sumFin_congr
      intro x
      apply sumFin_congr
      intro y
      exact filter_length_eq_listSum_b2n C.edges (isCutEdgeFor C x y)
    rw [hlen]
    have hswap1 :
        sumFin (fun x : Fin N => sumFin (fun y : Fin N => listSum (C.edges.map fun e => b2n (isCutEdgeFor C x y e)))) =
        sumFin (fun x : Fin N => listSum (C.edges.map fun e => sumFin (fun y : Fin N => b2n (isCutEdgeFor C x y e)))) := by
      apply sumFin_congr
      intro x
      exact sumFin_listSum_map C.edges (fun y e => b2n (isCutEdgeFor C x y e))
    rw [hswap1]
    exact sumFin_listSum_map C.edges (fun x e => sumFin (fun y : Fin N => b2n (isCutEdgeFor C x y e)))
  have h4 : listSum (C.edges.map fun e =>
        sumFin (fun x : Fin N => sumFin (fun y : Fin N => b2n (isCutEdgeFor C x y e)))) ≤ C.wires := by
    have hle := listSum_map_le_of_le C.edges
      (fun e => sumFin (fun x : Fin N => sumFin (fun y : Fin N => b2n (isCutEdgeFor C x y e))))
      (fun _ => 1)
      (fun e _ => cut_edge_bucket_sum_le_one C e)
    rw [listSum_map_const, Nat.mul_one] at hle
    exact hle
  omega

-- ============================================================================
-- Section 5.3: Constructive 3-Layer DAG, Reindexing, and Block-Diagonal Lift
-- ============================================================================

def flatMapFin : {k : Nat} → (Fin k → List α) → List α
  | 0, _ => []
  | _ + 1, f => f 0 ++ flatMapFin (fun i => f i.succ)

theorem flatMapFin_length :
    ∀ {k : Nat} (f : Fin k → List α), (flatMapFin f).length = sumFin (fun i => (f i).length)
  | 0, _ => rfl
  | _ + 1, f => by
      change (f 0 ++ flatMapFin (fun i => f i.succ)).length = _
      rw [List.length_append, sumFin_succ, flatMapFin_length]

theorem mem_flatMapFin :
    ∀ {k : Nat} {f : Fin k → List α} {x : α}, x ∈ flatMapFin f ↔ ∃ i : Fin k, x ∈ f i
  | 0, _, _ => by
      constructor
      · intro h; cases h
      · rintro ⟨i, _⟩; exact Fin.elim0 i
  | _ + 1, f, x => by
      change x ∈ f 0 ++ flatMapFin (fun i => f i.succ) ↔ _
      rw [List.mem_append, mem_flatMapFin]
      constructor
      · rintro (h0 | ⟨i, hi⟩)
        · exact ⟨0, h0⟩
        · exact ⟨i.succ, hi⟩
      · rintro ⟨i, hi⟩
        cases i using Fin.cases with
        | zero => exact Or.inl hi
        | succ j => exact Or.inr ⟨j, hi⟩

theorem listSum_map_flatMapFin :
    ∀ {k : Nat} (f : Fin k → List α) (g : α → Nat),
      listSum ((flatMapFin f).map g) = sumFin (fun i => listSum ((f i).map g))
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      change listSum ((f 0 ++ flatMapFin (fun i => f i.succ)).map g) = _
      unfold listSum
      rw [List.map_append, List.sum_append, sumFin_succ]
      exact congrArg (List.sum (List.map g (f 0)) + ·) (listSum_map_flatMapFin (fun i => f i.succ) g)

def optEdge (b : Bool) (e : Nat × Nat) : List (Nat × Nat) :=
  if b then [e] else []

theorem optEdge_length (b : Bool) (e : Nat × Nat) : (optEdge b e).length = b2n b := by
  cases b <;> rfl

theorem mem_optEdge (b : Bool) (e x : Nat × Nat) :
    x ∈ optEdge b e ↔ b = true ∧ x = e := by
  cases b <;> simp [optEdge]

theorem listSum_map_optEdge (b : Bool) (e : Nat × Nat) (g : Nat × Nat → Nat) :
    listSum ((optEdge b e).map g) = if b = true then g e else 0 := by
  cases b <;> simp [optEdge]

theorem pairIdx_val_inj {a b : Nat} {i1 i2 : Fin a} {j1 j2 : Fin b}
    (h : (pairIdx i1 j1).val = (pairIdx i2 j2).val) : i1 = i2 ∧ j1 = j2 := by
  have hfin : pairIdx i1 j1 = pairIdx i2 j2 := Fin.ext h
  have h1 := congrArg fstIdx hfin
  have h2 := congrArg sndIdx hfin
  rw [fstIdx_pairIdx, fstIdx_pairIdx] at h1
  rw [sndIdx_pairIdx, sndIdx_pairIdx] at h2
  exact ⟨h1, h2⟩

def threeLayerL1 (nA N : Nat) {r : Nat} (k : Fin r) (y : Fin N) : Nat :=
  nA * N + (pairIdx k y).val

def threeLayerL2 (nA r N : Nat) (k : Fin r) (x : Fin N) : Nat :=
  nA * N + r * N + (pairIdx k x).val

def threeLayerOut (nA r N : Nat) {mA : Nat} (a : Fin mA) (x : Fin N) : Nat :=
  nA * N + (r * N + r * N) + (pairIdx a x).val

def threeLayerEdges1 {mA nA r : Nat} (N : Nat) (rects : Fin r → Rect mA nA) : List (Nat × Nat) :=
  flatMapFin fun k : Fin r =>
    flatMapFin fun y : Fin N =>
      flatMapFin fun c : Fin nA =>
        optEdge ((rects k).2 c) ((pairIdx c y).val, threeLayerL1 nA N k y)

def threeLayerEdges2 {N : Nat} (nA r : Nat) (H : Mat N N) : List (Nat × Nat) :=
  flatMapFin fun k : Fin r =>
    flatMapFin fun x : Fin N =>
      flatMapFin fun y : Fin N =>
        optEdge (H x y) (threeLayerL1 nA N k y, threeLayerL2 nA r N k x)

def threeLayerEdges3 {mA nA r : Nat} (N : Nat) (rects : Fin r → Rect mA nA) : List (Nat × Nat) :=
  flatMapFin fun k : Fin r =>
    flatMapFin fun x : Fin N =>
      flatMapFin fun a : Fin mA =>
        optEdge ((rects k).1 a) (threeLayerL2 nA r N k x, threeLayerOut nA r N a x)

def threeLayerDAG {mA nA r N : Nat} (rects : Fin r → Rect mA nA) (H : Mat N N) :
    SumCircuit (mA * N) (nA * N) where
  numInternal := r * N + r * N
  edges := threeLayerEdges1 N rects ++ threeLayerEdges2 nA r H ++ threeLayerEdges3 N rects
  valid := by
    intro e he
    rw [List.mem_append, List.mem_append] at he
    rcases he with (h1 | h2) | h3
    · rcases mem_flatMapFin.mp h1 with ⟨k, hk⟩
      rcases mem_flatMapFin.mp hk with ⟨y, hy⟩
      rcases mem_flatMapFin.mp hy with ⟨c, hc⟩
      rcases (mem_optEdge _ _ _).mp hc with ⟨_, rfl⟩
      have hcy := (pairIdx c y).isLt
      have hky := (pairIdx k y).isLt
      unfold threeLayerL1
      exact ⟨by omega, by omega, by omega, by omega⟩
    · rcases mem_flatMapFin.mp h2 with ⟨k, hk⟩
      rcases mem_flatMapFin.mp hk with ⟨x, hx⟩
      rcases mem_flatMapFin.mp hx with ⟨y, hy⟩
      rcases (mem_optEdge _ _ _).mp hy with ⟨_, rfl⟩
      have hky := (pairIdx k y).isLt
      have hkx := (pairIdx k x).isLt
      unfold threeLayerL1 threeLayerL2
      exact ⟨by omega, by omega, by omega, by omega⟩
    · rcases mem_flatMapFin.mp h3 with ⟨k, hk⟩
      rcases mem_flatMapFin.mp hk with ⟨x, hx⟩
      rcases mem_flatMapFin.mp hx with ⟨a, ha⟩
      rcases (mem_optEdge _ _ _).mp ha with ⟨_, rfl⟩
      have hkx := (pairIdx k x).isLt
      have hax := (pairIdx a x).isLt
      unfold threeLayerL2 threeLayerOut
      exact ⟨by omega, by omega, by omega, by omega⟩

theorem threeLayerEdges1_length {mA nA r : Nat} (N : Nat) (rects : Fin r → Rect mA nA) :
    (threeLayerEdges1 N rects).length = rectQWeight rects * N := by
  unfold threeLayerEdges1 rectQWeight
  rw [flatMapFin_length]
  have h1 : sumFin (fun k : Fin r =>
      (flatMapFin fun y : Fin N =>
        flatMapFin fun c : Fin nA =>
          optEdge ((rects k).2 c) ((pairIdx c y).val, threeLayerL1 nA N k y)).length) =
      sumFin (fun k : Fin r => N * sumFin (fun c : Fin nA => b2n ((rects k).2 c))) := by
    apply sumFin_congr
    intro k
    rw [flatMapFin_length]
    have h2 : sumFin (fun y : Fin N =>
        (flatMapFin fun c : Fin nA =>
          optEdge ((rects k).2 c) ((pairIdx c y).val, threeLayerL1 nA N k y)).length) =
        sumFin (fun _ : Fin N => sumFin (fun c : Fin nA => b2n ((rects k).2 c))) := by
      apply sumFin_congr
      intro y
      rw [flatMapFin_length]
      apply sumFin_congr
      intro c
      exact optEdge_length _ _
    rw [h2, sumFin_const]
  rw [h1, sumFin_mul_left, Nat.mul_comm]

theorem threeLayerEdges2_length {N : Nat} (nA r : Nat) (H : Mat N N) :
    (threeLayerEdges2 nA r H).length = r * matWeight H := by
  unfold threeLayerEdges2 matWeight
  rw [flatMapFin_length]
  have h1 : sumFin (fun k : Fin r =>
      (flatMapFin fun x : Fin N =>
        flatMapFin fun y : Fin N =>
          optEdge (H x y) (threeLayerL1 nA N k y, threeLayerL2 nA r N k x)).length) =
      sumFin (fun _ : Fin r => sumFin (fun x : Fin N => sumFin (fun y : Fin N => b2n (H x y)))) := by
    apply sumFin_congr
    intro k
    rw [flatMapFin_length]
    apply sumFin_congr
    intro x
    rw [flatMapFin_length]
    apply sumFin_congr
    intro y
    exact optEdge_length _ _
  rw [h1, sumFin_const]

theorem threeLayerEdges3_length {mA nA r : Nat} (N : Nat) (rects : Fin r → Rect mA nA) :
    (threeLayerEdges3 N rects).length = rectPWeight rects * N := by
  unfold threeLayerEdges3 rectPWeight
  rw [flatMapFin_length]
  have h1 : sumFin (fun k : Fin r =>
      (flatMapFin fun x : Fin N =>
        flatMapFin fun a : Fin mA =>
          optEdge ((rects k).1 a) (threeLayerL2 nA r N k x, threeLayerOut nA r N a x)).length) =
      sumFin (fun k : Fin r => N * sumFin (fun a : Fin mA => b2n ((rects k).1 a))) := by
    apply sumFin_congr
    intro k
    rw [flatMapFin_length]
    have h2 : sumFin (fun x : Fin N =>
        (flatMapFin fun a : Fin mA =>
          optEdge ((rects k).1 a) (threeLayerL2 nA r N k x, threeLayerOut nA r N a x)).length) =
        sumFin (fun _ : Fin N => sumFin (fun a : Fin mA => b2n ((rects k).1 a))) := by
      apply sumFin_congr
      intro x
      rw [flatMapFin_length]
      apply sumFin_congr
      intro a
      exact optEdge_length _ _
    rw [h2, sumFin_const]
  rw [h1, sumFin_mul_left, Nat.mul_comm]

theorem threeLayerDAG_wires {mA nA r N : Nat} (rects : Fin r → Rect mA nA) (H : Mat N N) :
    (threeLayerDAG rects H).wires =
      r * matWeight H + (rectPWeight rects + rectQWeight rects) * N := by
  unfold SumCircuit.wires threeLayerDAG
  rw [List.length_append, List.length_append,
    threeLayerEdges1_length, threeLayerEdges2_length, threeLayerEdges3_length, Nat.add_mul]
  omega

theorem threeLayerDAG_l2_path {mA nA r N : Nat} (rects : Fin r → Rect mA nA) (H : Mat N N)
    (k : Fin r) (x : Fin N) (a : Fin mA) (x' : Fin N) :
    pathCount (threeLayerDAG rects H) (threeLayerL2 nA r N k x)
      ((threeLayerDAG rects H).outNode (pairIdx a x')) =
      if x = x' then b2n ((rects k).1 a) else 0 := by
  let C := threeLayerDAG rects H
  let u := threeLayerL2 nA r N k x
  let t := C.outNode (pairIdx a x')
  have hut : u ≠ t := by
    have hkx := (pairIdx k x).isLt
    change threeLayerL2 nA r N k x ≠ nA * N + (r * N + r * N) + (pairIdx a x').val
    unfold threeLayerL2
    omega
  rw [pathCount_unfold C u t, ite_eq_right hut, Nat.zero_add]
  change listSum (((threeLayerEdges1 N rects ++ threeLayerEdges2 nA r H) ++ threeLayerEdges3 N rects).map
    fun e => if e.1 = u then pathCount C e.2 t else 0) = _
  unfold listSum
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
  have hz1 : listSum ((threeLayerEdges1 N rects).map fun e => if e.1 = u then pathCount C e.2 t else 0) = 0 := by
    apply listSum_map_eq_zero_of_forall
    intro e he
    rcases mem_flatMapFin.mp he with ⟨k', hk'⟩
    rcases mem_flatMapFin.mp hk' with ⟨y', hy'⟩
    rcases mem_flatMapFin.mp hy' with ⟨c', hc'⟩
    rcases (mem_optEdge _ _ _).mp hc' with ⟨_, rfl⟩
    have hcy := (pairIdx c' y').isLt
    have hne : (pairIdx c' y').val ≠ u := by unfold u threeLayerL2; omega
    rw [ite_eq_right hne]
  have hz2 : listSum ((threeLayerEdges2 nA r H).map fun e => if e.1 = u then pathCount C e.2 t else 0) = 0 := by
    apply listSum_map_eq_zero_of_forall
    intro e he
    rcases mem_flatMapFin.mp he with ⟨k', hk'⟩
    rcases mem_flatMapFin.mp hk' with ⟨x1, hx1⟩
    rcases mem_flatMapFin.mp hx1 with ⟨y1, hy1⟩
    rcases (mem_optEdge _ _ _).mp hy1 with ⟨_, rfl⟩
    have hky := (pairIdx k' y1).isLt
    have hne : threeLayerL1 nA N k' y1 ≠ u := by unfold u threeLayerL1 threeLayerL2; omega
    rw [ite_eq_right hne]
  change listSum ((threeLayerEdges1 N rects).map _) + listSum ((threeLayerEdges2 nA r H).map _) +
      listSum ((threeLayerEdges3 N rects).map _) = _
  rw [hz1, hz2, Nat.zero_add]
  unfold threeLayerEdges3
  rw [listSum_map_flatMapFin]
  have hk_single :
      sumFin (fun k' : Fin r =>
        listSum ((flatMapFin fun x1 : Fin N =>
          flatMapFin fun a1 : Fin mA =>
            optEdge ((rects k').1 a1) (threeLayerL2 nA r N k' x1, threeLayerOut nA r N a1 x1)).map
          fun e => if e.1 = u then pathCount C e.2 t else 0)) =
      if x = x' then b2n ((rects k).1 a) else 0 := by
    rw [sumFin_eq_single k]
    · rw [listSum_map_flatMapFin]
      rw [sumFin_eq_single x]
      · rw [listSum_map_flatMapFin]
        rw [sumFin_eq_single a]
        · rw [listSum_map_optEdge]
          cases hrect : (rects k).1 a with
          | false =>
              by_cases hxx : x = x'
              · rw [ite_eq_left hxx]; rfl
              · rw [ite_eq_right hxx]; rfl
          | true =>
              rw [ite_eq_left rfl, ite_eq_left rfl]
              have hout_eq : threeLayerOut nA r N a x = C.outNode (pairIdx a x) := rfl
              rw [hout_eq, pathCount_out_sink]
              by_cases hxx : x = x'
              · subst hxx
                rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
              · have hne : C.outNode (pairIdx a x) ≠ t := by
                  intro heq
                  have hval : (pairIdx a x).val = (pairIdx a x').val := by
                    change nA * N + (r * N + r * N) + (pairIdx a x).val =
                      nA * N + (r * N + r * N) + (pairIdx a x').val at heq
                    omega
                  exact hxx (pairIdx_val_inj hval).2
                rw [ite_eq_right hne, ite_eq_right hxx]
        · intro a1 ha1
          rw [listSum_map_optEdge]
          cases (rects k).1 a1 with
          | false => rfl
          | true =>
              rw [ite_eq_left rfl, ite_eq_left rfl]
              have hout_eq : threeLayerOut nA r N a1 x = C.outNode (pairIdx a1 x) := rfl
              rw [hout_eq, pathCount_out_sink]
              have hne : C.outNode (pairIdx a1 x) ≠ t := by
                intro heq
                have hval : (pairIdx a1 x).val = (pairIdx a x').val := by
                  change nA * N + (r * N + r * N) + (pairIdx a1 x).val =
                    nA * N + (r * N + r * N) + (pairIdx a x').val at heq
                  omega
                exact ha1 (pairIdx_val_inj hval).1
              rw [ite_eq_right hne]
      · intro x1 hx1
        rw [listSum_map_flatMapFin]
        apply (sumFin_eq_zero_iff _).mpr
        intro a1
        rw [listSum_map_optEdge]
        cases (rects k).1 a1 with
        | false => rfl
        | true =>
            have hne : threeLayerL2 nA r N k x1 ≠ u := by
              intro heq
              unfold u threeLayerL2 at heq
              have hval : (pairIdx k x1).val = (pairIdx k x).val := by omega
              exact hx1 (pairIdx_val_inj hval).2
            rw [ite_eq_left rfl, ite_eq_right hne]
    · intro k' hk'
      rw [listSum_map_flatMapFin]
      apply (sumFin_eq_zero_iff _).mpr
      intro x1
      rw [listSum_map_flatMapFin]
      apply (sumFin_eq_zero_iff _).mpr
      intro a1
      rw [listSum_map_optEdge]
      cases (rects k').1 a1 with
      | false => rfl
      | true =>
          have hne : threeLayerL2 nA r N k' x1 ≠ u := by
            intro heq
            unfold u threeLayerL2 at heq
            have hval : (pairIdx k' x1).val = (pairIdx k x).val := by omega
            exact hk' (pairIdx_val_inj hval).1
          rw [ite_eq_left rfl, ite_eq_right hne]
  exact hk_single

theorem threeLayerDAG_l1_path {mA nA r N : Nat} (rects : Fin r → Rect mA nA) (H : Mat N N)
    (k : Fin r) (y : Fin N) (a : Fin mA) (x' : Fin N) :
    pathCount (threeLayerDAG rects H) (threeLayerL1 nA N k y)
      ((threeLayerDAG rects H).outNode (pairIdx a x')) =
      b2n ((rects k).1 a) * b2n (H x' y) := by
  let C := threeLayerDAG rects H
  let u := threeLayerL1 nA N k y
  let t := C.outNode (pairIdx a x')
  have hut : u ≠ t := by
    have hky := (pairIdx k y).isLt
    change threeLayerL1 nA N k y ≠ nA * N + (r * N + r * N) + (pairIdx a x').val
    unfold threeLayerL1
    omega
  rw [pathCount_unfold C u t, ite_eq_right hut, Nat.zero_add]
  change listSum (((threeLayerEdges1 N rects ++ threeLayerEdges2 nA r H) ++ threeLayerEdges3 N rects).map
    fun e => if e.1 = u then pathCount C e.2 t else 0) = _
  unfold listSum
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
  have hz1 : listSum ((threeLayerEdges1 N rects).map fun e => if e.1 = u then pathCount C e.2 t else 0) = 0 := by
    apply listSum_map_eq_zero_of_forall
    intro e he
    rcases mem_flatMapFin.mp he with ⟨k', hk'⟩
    rcases mem_flatMapFin.mp hk' with ⟨y', hy'⟩
    rcases mem_flatMapFin.mp hy' with ⟨c', hc'⟩
    rcases (mem_optEdge _ _ _).mp hc' with ⟨_, rfl⟩
    have hcy := (pairIdx c' y').isLt
    have hne : (pairIdx c' y').val ≠ u := by unfold u threeLayerL1; omega
    rw [ite_eq_right hne]
  have hz3 : listSum ((threeLayerEdges3 N rects).map fun e => if e.1 = u then pathCount C e.2 t else 0) = 0 := by
    apply listSum_map_eq_zero_of_forall
    intro e he
    rcases mem_flatMapFin.mp he with ⟨k', hk'⟩
    rcases mem_flatMapFin.mp hk' with ⟨x1, hx1⟩
    rcases mem_flatMapFin.mp hx1 with ⟨a1, ha1⟩
    rcases (mem_optEdge _ _ _).mp ha1 with ⟨_, rfl⟩
    have hky := (pairIdx k y).isLt
    have hne : threeLayerL2 nA r N k' x1 ≠ u := by unfold u threeLayerL1 threeLayerL2; omega
    rw [ite_eq_right hne]
  change listSum ((threeLayerEdges1 N rects).map _) + listSum ((threeLayerEdges2 nA r H).map _) +
      listSum ((threeLayerEdges3 N rects).map _) = _
  rw [hz1, hz3, Nat.zero_add, Nat.add_zero]
  unfold threeLayerEdges2
  rw [listSum_map_flatMapFin]
  rw [sumFin_eq_single k]
  · rw [listSum_map_flatMapFin]
    rw [sumFin_eq_single x']
    · rw [listSum_map_flatMapFin]
      rw [sumFin_eq_single y]
      · rw [listSum_map_optEdge]
        cases hH : H x' y with
        | false =>
            change 0 = b2n ((rects k).1 a) * 0
            rw [Nat.mul_zero]
        | true =>
            rw [ite_eq_left rfl, ite_eq_left rfl]
            rw [threeLayerDAG_l2_path, ite_eq_left rfl]
            change b2n ((rects k).1 a) = b2n ((rects k).1 a) * 1
            rw [Nat.mul_one]
      · intro y1 hy1
        rw [listSum_map_optEdge]
        cases H x' y1 with
        | false => rfl
        | true =>
            have hne : threeLayerL1 nA N k y1 ≠ u := by
              intro heq
              unfold u threeLayerL1 at heq
              have hval : (pairIdx k y1).val = (pairIdx k y).val := by omega
              exact hy1 (pairIdx_val_inj hval).2
            rw [ite_eq_left rfl, ite_eq_right hne]
    · intro x1 hx1
      rw [listSum_map_flatMapFin]
      apply (sumFin_eq_zero_iff _).mpr
      intro y1
      rw [listSum_map_optEdge]
      cases H x1 y1 with
      | false => rfl
      | true =>
          by_cases hsrc : threeLayerL1 nA N k y1 = u
          · rw [ite_eq_left rfl, ite_eq_left hsrc, threeLayerDAG_l2_path, ite_eq_right hx1]
          · rw [ite_eq_left rfl, ite_eq_right hsrc]
  · intro k' hk'
    rw [listSum_map_flatMapFin]
    apply (sumFin_eq_zero_iff _).mpr
    intro x1
    rw [listSum_map_flatMapFin]
    apply (sumFin_eq_zero_iff _).mpr
    intro y1
    rw [listSum_map_optEdge]
    cases H x1 y1 with
    | false => rfl
    | true =>
        have hne : threeLayerL1 nA N k' y1 ≠ u := by
          intro heq
          unfold u threeLayerL1 at heq
          have hval : (pairIdx k' y1).val = (pairIdx k y).val := by omega
          exact hk' (pairIdx_val_inj hval).1
        rw [ite_eq_left rfl, ite_eq_right hne]

theorem threeLayerDAG_computes {mA nA r N : Nat} {A : Mat mA nA}
    (rects : Fin r → Rect mA nA) (H : Mat N N)
    (hpart : IsRectPartition A r rects) :
    ComputesSum (threeLayerDAG rects H) (kron A H) := by
  intro i j
  rw [← pairIdx_fstIdx_sndIdx i, ← pairIdx_fstIdx_sndIdx j]
  let a := fstIdx i
  let x' := sndIdx i
  let c := fstIdx j
  let y := sndIdx j
  let C := threeLayerDAG rects H
  let u := C.inNode (pairIdx c y)
  let t := C.outNode (pairIdx a x')
  have hut : u ≠ t := by
    have hcy := (pairIdx c y).isLt
    change (pairIdx c y).val ≠ nA * N + (r * N + r * N) + (pairIdx a x').val
    omega
  change pathCount C u t = b2n (kron A H (pairIdx a x') (pairIdx c y))
  rw [pathCount_unfold C u t, ite_eq_right hut, Nat.zero_add]
  change listSum (((threeLayerEdges1 N rects ++ threeLayerEdges2 nA r H) ++ threeLayerEdges3 N rects).map
    fun e => if e.1 = u then pathCount C e.2 t else 0) = _
  unfold listSum
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
  have hz2 : listSum ((threeLayerEdges2 nA r H).map fun e => if e.1 = u then pathCount C e.2 t else 0) = 0 := by
    apply listSum_map_eq_zero_of_forall
    intro e he
    rcases mem_flatMapFin.mp he with ⟨k', hk'⟩
    rcases mem_flatMapFin.mp hk' with ⟨x1, hx1⟩
    rcases mem_flatMapFin.mp hx1 with ⟨y1, hy1⟩
    rcases (mem_optEdge _ _ _).mp hy1 with ⟨_, rfl⟩
    have hcy := (pairIdx c y).isLt
    have hne : threeLayerL1 nA N k' y1 ≠ u := by
      change nA * N + (pairIdx k' y1).val ≠ (pairIdx c y).val; omega
    rw [ite_eq_right hne]
  have hz3 : listSum ((threeLayerEdges3 N rects).map fun e => if e.1 = u then pathCount C e.2 t else 0) = 0 := by
    apply listSum_map_eq_zero_of_forall
    intro e he
    rcases mem_flatMapFin.mp he with ⟨k', hk'⟩
    rcases mem_flatMapFin.mp hk' with ⟨x1, hx1⟩
    rcases mem_flatMapFin.mp hx1 with ⟨a1, ha1⟩
    rcases (mem_optEdge _ _ _).mp ha1 with ⟨_, rfl⟩
    have hcy := (pairIdx c y).isLt
    have hne : threeLayerL2 nA r N k' x1 ≠ u := by
      change nA * N + r * N + (pairIdx k' x1).val ≠ (pairIdx c y).val; omega
    rw [ite_eq_right hne]
  change listSum ((threeLayerEdges1 N rects).map _) + listSum ((threeLayerEdges2 nA r H).map _) +
      listSum ((threeLayerEdges3 N rects).map _) = _
  rw [hz2, hz3, Nat.add_zero]
  unfold threeLayerEdges1
  rw [listSum_map_flatMapFin]
  have hsum_k :
      sumFin (fun k : Fin r =>
        listSum ((flatMapFin fun y1 : Fin N =>
          flatMapFin fun c1 : Fin nA =>
            optEdge ((rects k).2 c1) ((pairIdx c1 y1).val, threeLayerL1 nA N k y1)).map
          fun e => if e.1 = u then pathCount C e.2 t else 0)) =
      sumFin (fun k : Fin r => b2n ((rects k).1 a && (rects k).2 c) * b2n (H x' y)) := by
    apply sumFin_congr
    intro k
    rw [listSum_map_flatMapFin]
    rw [sumFin_eq_single y]
    · rw [listSum_map_flatMapFin]
      rw [sumFin_eq_single c]
      · rw [listSum_map_optEdge]
        cases hq : (rects k).2 c with
        | false =>
            rw [Bool.and_false, ite_eq_right (by decide)]
            exact (Nat.zero_mul _).symm
        | true =>
            rw [ite_eq_left rfl]
            have hsrc : (pairIdx c y).val = u := rfl
            change (if (pairIdx c y).val = u then pathCount C (threeLayerL1 nA N k y) t else 0) = _
            rw [ite_eq_left hsrc, threeLayerDAG_l1_path, Bool.and_true]
      · intro c1 hc1
        rw [listSum_map_optEdge]
        cases (rects k).2 c1 with
        | false => rfl
        | true =>
            have hne : (pairIdx c1 y).val ≠ u := by
              intro heq
              exact hc1 (pairIdx_val_inj heq).1
            rw [ite_eq_left rfl, ite_eq_right hne]
    · intro y1 hy1
      rw [listSum_map_flatMapFin]
      apply (sumFin_eq_zero_iff _).mpr
      intro c1
      rw [listSum_map_optEdge]
      cases (rects k).2 c1 with
      | false => rfl
      | true =>
          have hne : (pairIdx c1 y1).val ≠ u := by
            intro heq
            exact hy1 (pairIdx_val_inj heq).2
          rw [ite_eq_left rfl, ite_eq_right hne]
  rw [hsum_k, ← sumFin_mul_right, hpart a c, ← b2n_and, kron_pairIdx]

-- Reindexing (input/output bijection preserving wire count and ComputesSum)

def reindexNode {m n m' n' : Nat} (numInternal : Nat)
    (fIn : Fin n → Fin n') (fOut : Fin m → Fin m') (u : Nat) : Nat :=
  if h1 : u < n then
    (fIn ⟨u, h1⟩).val
  else if h2 : u < n + numInternal then
    u
  else if h3 : u < n + numInternal + m then
    n' + numInternal + (fOut ⟨u - (n + numInternal), by omega⟩).val
  else
    u

theorem reindexNode_in {m n m' n' : Nat} (numInternal : Nat)
    (fIn : Fin n → Fin n') (fOut : Fin m → Fin m') (j : Fin n) :
    reindexNode numInternal fIn fOut j.val = (fIn j).val := by
  unfold reindexNode
  rw [dite_eq_left j.isLt]

theorem reindexNode_out {m n m' n' : Nat} (numInternal : Nat)
    (fIn : Fin n → Fin n') (fOut : Fin m → Fin m') (i : Fin m) :
    reindexNode numInternal fIn fOut (n + numInternal + i.val) =
      n' + numInternal + (fOut i).val := by
  unfold reindexNode
  have h1 : ¬ (n + numInternal + i.val < n) := by omega
  have h2 : ¬ (n + numInternal + i.val < n + numInternal) := by omega
  have h3 : n + numInternal + i.val < n + numInternal + m := by omega
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
  have hsub : (⟨n + numInternal + i.val - (n + numInternal), by omega⟩ : Fin m) = i := by
    apply Fin.ext; dsimp; omega
  rw [hsub]

theorem reindexNode_inv {m n m' n' : Nat} (numInternal : Nat)
    (hm : m = m') (hn : n = n')
    (fIn : Fin n → Fin n') (gIn : Fin n' → Fin n)
    (fOut : Fin m → Fin m') (gOut : Fin m' → Fin m)
    (hInL : ∀ j, gIn (fIn j) = j) (hOutL : ∀ i, gOut (fOut i) = i)
    (u : Nat) :
    reindexNode numInternal gIn gOut (reindexNode numInternal fIn fOut u) = u := by
  unfold reindexNode
  by_cases h1 : u < n
  · rw [dite_eq_left h1]
    have h1' : (fIn ⟨u, h1⟩).val < n' := (fIn ⟨u, h1⟩).isLt
    rw [dite_eq_left h1']
    have hfin : (⟨(fIn ⟨u, h1⟩).val, h1'⟩ : Fin n') = fIn ⟨u, h1⟩ := Fin.ext rfl
    rw [hfin, hInL]
  · rw [dite_eq_right h1]
    by_cases h2 : u < n + numInternal
    · rw [dite_eq_left h2]
      have h1' : ¬ u < n' := by omega
      have h2' : u < n' + numInternal := by omega
      rw [dite_eq_right h1', dite_eq_left h2']
    · rw [dite_eq_right h2]
      by_cases h3 : u < n + numInternal + m
      · rw [dite_eq_left h3]
        let idx : Fin m := ⟨u - (n + numInternal), by omega⟩
        have h1' : ¬ n' + numInternal + (fOut idx).val < n' := by omega
        have h2' : ¬ n' + numInternal + (fOut idx).val < n' + numInternal := by omega
        have h3' : n' + numInternal + (fOut idx).val < n' + numInternal + m' := by
          have := (fOut idx).isLt; omega
        rw [dite_eq_right h1', dite_eq_right h2', dite_eq_left h3']
        have hfin : (⟨n' + numInternal + (fOut idx).val - (n' + numInternal), by omega⟩ : Fin m') = fOut idx := by
          apply Fin.ext; dsimp; omega
        rw [hfin, hOutL]
        change n + numInternal + (u - (n + numInternal)) = u
        omega
      · rw [dite_eq_right h3]
        have h1' : ¬ u < n' := by omega
        have h2' : ¬ u < n' + numInternal := by omega
        have h3' : ¬ u < n' + numInternal + m' := by omega
        rw [dite_eq_right h1', dite_eq_right h2', dite_eq_right h3']

theorem reindexNode_inj {m n m' n' : Nat} (numInternal : Nat)
    (hm : m = m') (hn : n = n')
    (fIn : Fin n → Fin n') (gIn : Fin n' → Fin n)
    (fOut : Fin m → Fin m') (gOut : Fin m' → Fin m)
    (hInL : ∀ j, gIn (fIn j) = j) (hOutL : ∀ i, gOut (fOut i) = i)
    {u v : Nat}
    (h : reindexNode numInternal fIn fOut u = reindexNode numInternal fIn fOut v) : u = v := by
  have h1 := congrArg (reindexNode numInternal gIn gOut) h
  rw [reindexNode_inv numInternal hm hn fIn gIn fOut gOut hInL hOutL u,
      reindexNode_inv numInternal hm hn fIn gIn fOut gOut hInL hOutL v] at h1
  exact h1

def reindexCircuit {m n m' n' : Nat} (C : SumCircuit m n)
    (hm : m = m') (hn : n = n')
    (fIn : Fin n → Fin n') (fOut : Fin m → Fin m') : SumCircuit m' n' where
  numInternal := C.numInternal
  edges := C.edges.map fun e =>
    (reindexNode C.numInternal fIn fOut e.1, reindexNode C.numInternal fIn fOut e.2)
  valid := by
    intro e' he'
    rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
    have hv := C.valid e he
    have he1_lt : e.1 < n + C.numInternal := hv.2.2.2
    have he2_ge : n ≤ e.2 := hv.2.2.1
    have he2_lt : e.2 < n + C.numInternal + m := hv.2.1
    have h2_ge : n' ≤ reindexNode C.numInternal fIn fOut e.2 := by
      unfold reindexNode
      have h1 : ¬ e.2 < n := by omega
      rw [dite_eq_right h1]
      by_cases h2 : e.2 < n + C.numInternal
      · rw [dite_eq_left h2]; omega
      · rw [dite_eq_right h2, dite_eq_left he2_lt]; omega
    have h2_lt : reindexNode C.numInternal fIn fOut e.2 < n' + C.numInternal + m' := by
      unfold reindexNode
      have h1 : ¬ e.2 < n := by omega
      rw [dite_eq_right h1]
      by_cases h2 : e.2 < n + C.numInternal
      · rw [dite_eq_left h2]; omega
      · rw [dite_eq_right h2, dite_eq_left he2_lt]
        have := (fOut ⟨e.2 - (n + C.numInternal), by omega⟩).isLt
        omega
    have h1_lt : reindexNode C.numInternal fIn fOut e.1 < n' + C.numInternal := by
      unfold reindexNode
      by_cases h1 : e.1 < n
      · rw [dite_eq_left h1]
        have := (fIn ⟨e.1, h1⟩).isLt
        omega
      · rw [dite_eq_right h1, dite_eq_left he1_lt]
        omega
    have hlt : reindexNode C.numInternal fIn fOut e.1 < reindexNode C.numInternal fIn fOut e.2 := by
      unfold reindexNode
      by_cases h1 : e.1 < n
      · rw [dite_eq_left h1]
        have hf := (fIn ⟨e.1, h1⟩).isLt
        have hn2 : ¬ e.2 < n := by omega
        rw [dite_eq_right hn2]
        by_cases h2 : e.2 < n + C.numInternal
        · rw [dite_eq_left h2]; omega
        · rw [dite_eq_right h2, dite_eq_left he2_lt]; omega
      · rw [dite_eq_right h1, dite_eq_left he1_lt]
        have hn2 : ¬ e.2 < n := by omega
        rw [dite_eq_right hn2]
        by_cases h2 : e.2 < n + C.numInternal
        · rw [dite_eq_left h2]; omega
        · rw [dite_eq_right h2, dite_eq_left he2_lt]; omega
    exact ⟨hlt, h2_lt, h2_ge, h1_lt⟩

theorem reindexCircuit_wires {m n m' n' : Nat} (C : SumCircuit m n)
    (hm : m = m') (hn : n = n')
    (fIn : Fin n → Fin n') (fOut : Fin m → Fin m') :
    (reindexCircuit C hm hn fIn fOut).wires = C.wires := by
  unfold SumCircuit.wires reindexCircuit
  exact List.length_map _

theorem pathCountAux_reindex {m n m' n' : Nat} (C : SumCircuit m n)
    (hm : m = m') (hn : n = n')
    (fIn : Fin n → Fin n') (gIn : Fin n' → Fin n)
    (fOut : Fin m → Fin m') (gOut : Fin m' → Fin m)
    (hInL : ∀ j, gIn (fIn j) = j) (hOutL : ∀ i, gOut (fOut i) = i) :
    ∀ (f u v : Nat),
      pathCountAux (reindexCircuit C hm hn fIn fOut).edges f
        (reindexNode C.numInternal fIn fOut u) (reindexNode C.numInternal fIn fOut v) =
      pathCountAux C.edges f u v := by
  intro f
  let mp := reindexNode C.numInternal fIn fOut
  have hinj : ∀ {x y : Nat}, mp x = mp y → x = y := fun h =>
    reindexNode_inj C.numInternal hm hn fIn gIn fOut gOut hInL hOutL h
  induction f with
  | zero =>
      intro u v
      change (if mp u = mp v then 1 else 0) = if u = v then 1 else 0
      by_cases huv : u = v
      · subst huv; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hne : mp u ≠ mp v := fun h => huv (hinj h)
        rw [ite_eq_right hne, ite_eq_right huv]
  | succ f ih =>
      intro u v
      change (if mp u = mp v then 1 else 0) +
          listSum (((C.edges.map fun e => (mp e.1, mp e.2))).map fun e' =>
            if e'.1 = mp u then pathCountAux (reindexCircuit C hm hn fIn fOut).edges f e'.2 (mp v) else 0) =
        (if u = v then 1 else 0) +
          listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges f e.2 v else 0)
      have hhead : (if mp u = mp v then 1 else 0) = if u = v then 1 else 0 := by
        by_cases huv : u = v
        · subst huv; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hne : mp u ≠ mp v := fun h => huv (hinj h)
          rw [ite_eq_right hne, ite_eq_right huv]
      rw [hhead, List.map_map]
      have hsum :
          listSum (C.edges.map fun e =>
            if mp e.1 = mp u then pathCountAux (reindexCircuit C hm hn fIn fOut).edges f (mp e.2) (mp v) else 0) =
          listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges f e.2 v else 0) := by
        apply listSum_map_congr
        intro e _
        by_cases hsrc : e.1 = u
        · have hmp : mp e.1 = mp u := congrArg mp hsrc
          rw [ite_eq_left hmp, ite_eq_left hsrc, ih]
        · have hmp : mp e.1 ≠ mp u := fun h => hsrc (hinj h)
          rw [ite_eq_right hmp, ite_eq_right hsrc]
      change (if u = v then 1 else 0) +
          listSum (C.edges.map fun e =>
            if mp e.1 = mp u then pathCountAux (reindexCircuit C hm hn fIn fOut).edges f (mp e.2) (mp v) else 0) = _
      rw [hsum]

theorem reindexCircuit_computes {m n m' n' : Nat} {M : Mat m n}
    (C : SumCircuit m n) (hC : ComputesSum C M)
    (hm : m = m') (hn : n = n')
    (fIn : Fin n → Fin n') (gIn : Fin n' → Fin n)
    (fOut : Fin m → Fin m') (gOut : Fin m' → Fin m)
    (hInL : ∀ j, gIn (fIn j) = j) (hInR : ∀ j', fIn (gIn j') = j')
    (hOutL : ∀ i, gOut (fOut i) = i) (hOutR : ∀ i', fOut (gOut i') = i') :
    ComputesSum (reindexCircuit C hm hn fIn fOut) (fun i' j' => M (gOut i') (gIn j')) := by
  intro i' j'
  let C' := reindexCircuit C hm hn fIn fOut
  let F := C'.totalNodes + C.totalNodes
  have h1 : pathCount C' (C'.inNode j') (C'.outNode i') =
      pathCountAux C'.edges F (C'.inNode j') (C'.outNode i') :=
    pathCountAux_eq_of_fuel_ge C' (C'.totalNodes - C'.inNode j') _ _ _ _
      (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have h2 : pathCount C (C.inNode (gIn j')) (C.outNode (gOut i')) =
      pathCountAux C.edges F (C.inNode (gIn j')) (C.outNode (gOut i')) :=
    pathCountAux_eq_of_fuel_ge C (C.totalNodes - C.inNode (gIn j')) _ _ _ _
      (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have hin : C'.inNode j' = reindexNode C.numInternal fIn fOut (C.inNode (gIn j')) := by
    change j'.val = reindexNode C.numInternal fIn fOut (gIn j').val
    rw [reindexNode_in, hInR]
  have hout : C'.outNode i' = reindexNode C.numInternal fIn fOut (C.outNode (gOut i')) := by
    change n' + C.numInternal + i'.val = reindexNode C.numInternal fIn fOut (n + C.numInternal + (gOut i').val)
    rw [reindexNode_out, hOutR]
  rw [h1, hin, hout, pathCountAux_reindex C hm hn fIn gIn fOut gOut hInL hOutL, ← h2]
  exact hC (gOut i') (gIn j')

-- Associativity reindexing for (A ⊗ B) ⊗ D -> A ⊗ (B ⊗ D)

def assocFwd {a b c : Nat} (x : Fin ((a * b) * c)) : Fin (a * (b * c)) :=
  pairIdx (fstIdx (fstIdx x)) (pairIdx (sndIdx (fstIdx x)) (sndIdx x))

def assocBwd {a b c : Nat} (y : Fin (a * (b * c))) : Fin ((a * b) * c) :=
  pairIdx (pairIdx (fstIdx y) (fstIdx (sndIdx y))) (sndIdx (sndIdx y))

theorem assocBwd_assocFwd {a b c : Nat} (x : Fin ((a * b) * c)) :
    assocBwd (assocFwd x) = x := by
  unfold assocBwd assocFwd
  rw [fstIdx_pairIdx, sndIdx_pairIdx, fstIdx_pairIdx, sndIdx_pairIdx,
      pairIdx_fstIdx_sndIdx, pairIdx_fstIdx_sndIdx]

theorem assocFwd_assocBwd {a b c : Nat} (y : Fin (a * (b * c))) :
    assocFwd (assocBwd y) = y := by
  unfold assocFwd assocBwd
  rw [fstIdx_pairIdx, sndIdx_pairIdx, fstIdx_pairIdx, sndIdx_pairIdx,
      pairIdx_fstIdx_sndIdx, pairIdx_fstIdx_sndIdx]

theorem kron_assoc_circuit {m1 n1 m2 n2 m3 n3 : Nat}
    {A : Mat m1 n1} {B : Mat m2 n2} {D : Mat m3 n3}
    (C : SumCircuit ((m1 * m2) * m3) ((n1 * n2) * n3))
    (hC : ComputesSum C (kron (kron A B) D)) :
    ∃ C' : SumCircuit (m1 * (m2 * m3)) (n1 * (n2 * n3)),
      ComputesSum C' (kron A (kron B D)) ∧ C'.wires = C.wires := by
  let C' := reindexCircuit C (Nat.mul_assoc m1 m2 m3) (Nat.mul_assoc n1 n2 n3)
    assocFwd assocFwd
  refine ⟨C', ?_, reindexCircuit_wires C _ _ _ _⟩
  have hcomp := reindexCircuit_computes C hC (Nat.mul_assoc m1 m2 m3) (Nat.mul_assoc n1 n2 n3)
    assocFwd assocBwd assocFwd assocBwd
    assocBwd_assocFwd assocFwd_assocBwd assocBwd_assocFwd assocFwd_assocBwd
  intro i' j'
  rw [hcomp i' j']
  dsimp only [assocBwd]
  rw [kron_pairIdx, kron_pairIdx]
  change b2n ((A (fstIdx i') (fstIdx j') && B (fstIdx (sndIdx i')) (fstIdx (sndIdx j'))) &&
      D (sndIdx (sndIdx i')) (sndIdx (sndIdx j'))) =
    b2n (kron A (kron B D) i' j')
  rw [Bool.and_assoc]
  rfl

-- Block-diagonal lift: N disjoint copies of C compute (I_N ⊗ M)

def blockNode {m n : Nat} (N : Nat) (C : SumCircuit m n) (b : Fin N) (u : Nat) : Nat :=
  if u < n then
    b.val * n + u
  else if u < n + C.numInternal then
    N * n + b.val * C.numInternal + (u - n)
  else if u < n + C.numInternal + m then
    N * n + N * C.numInternal + b.val * m + (u - (n + C.numInternal))
  else
    u

theorem blockNode_in {m n : Nat} (N : Nat) (C : SumCircuit m n) (b : Fin N) (j : Fin n) :
    blockNode N C b (C.inNode j) = (pairIdx b j).val := by
  unfold blockNode SumCircuit.inNode pairIdx
  rw [ite_eq_left j.isLt]

theorem blockNode_out {m n : Nat} (N : Nat) (C : SumCircuit m n) (b : Fin N) (i : Fin m) :
    blockNode N C b (C.outNode i) = N * n + N * C.numInternal + (pairIdx b i).val := by
  unfold blockNode SumCircuit.outNode pairIdx
  have h1 : ¬ (n + C.numInternal + i.val < n) := by omega
  have h2 : ¬ (n + C.numInternal + i.val < n + C.numInternal) := by omega
  have h3 : n + C.numInternal + i.val < n + C.numInternal + m := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  dsimp
  omega

theorem mul_add_inj {S : Nat} {b1 b2 r1 r2 : Nat}
    (hr1 : r1 < S) (hr2 : r2 < S) (heq : b1 * S + r1 = b2 * S + r2) :
    b1 = b2 ∧ r1 = r2 := by
  have heq' : S * b1 + r1 = S * b2 + r2 := by
    rw [Nat.mul_comm S b1, Nat.mul_comm S b2]; exact heq
  have hq : (S * b1 + r1) / S = (S * b2 + r2) / S := congrArg (· / S) heq'
  have hm : (S * b1 + r1) % S = (S * b2 + r2) % S := congrArg (· % S) heq'
  have hS : 0 < S := by omega
  rw [Nat.mul_add_div hS, Nat.div_eq_of_lt hr1, Nat.add_zero,
      Nat.mul_add_div hS, Nat.div_eq_of_lt hr2, Nat.add_zero] at hq
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr1,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr2] at hm
  exact ⟨hq, hm⟩

theorem blockNode_inj {m n : Nat} (N : Nat) (C : SumCircuit m n)
    {b1 b2 : Fin N} {u1 u2 : Nat}
    (hu1 : u1 < C.totalNodes) (hu2 : u2 < C.totalNodes)
    (heq : blockNode N C b1 u1 = blockNode N C b2 u2) :
    b1 = b2 ∧ u1 = u2 := by
  unfold SumCircuit.totalNodes at hu1 hu2
  unfold blockNode at heq
  by_cases h1 : u1 < n
  · rw [ite_eq_left h1] at heq
    have hlt1 : b1.val * n + u1 < N * n := by
      have : (b1.val + 1) * n ≤ N * n := Nat.mul_le_mul_right n b1.isLt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    by_cases h2 : u2 < n
    · rw [ite_eq_left h2] at heq
      rcases mul_add_inj h1 h2 heq with ⟨hb, hu⟩
      exact ⟨Fin.ext hb, hu⟩
    · rw [ite_eq_right h2] at heq
      by_cases h2' : u2 < n + C.numInternal
      · rw [ite_eq_left h2'] at heq; exact False.elim (by omega)
      · rw [ite_eq_right h2', ite_eq_left hu2] at heq; exact False.elim (by omega)
  · rw [ite_eq_right h1] at heq
    by_cases h1' : u1 < n + C.numInternal
    · rw [ite_eq_left h1'] at heq
      have hlt1 : b1.val * C.numInternal + (u1 - n) < N * C.numInternal := by
        have : (b1.val + 1) * C.numInternal ≤ N * C.numInternal :=
          Nat.mul_le_mul_right C.numInternal b1.isLt
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      by_cases h2 : u2 < n
      · rw [ite_eq_left h2] at heq
        have hlt2 : b2.val * n + u2 < N * n := by
          have : (b2.val + 1) * n ≤ N * n := Nat.mul_le_mul_right n b2.isLt
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        exact False.elim (by omega)
      · rw [ite_eq_right h2] at heq
        by_cases h2' : u2 < n + C.numInternal
        · rw [ite_eq_left h2'] at heq
          have heq' : b1.val * C.numInternal + (u1 - n) = b2.val * C.numInternal + (u2 - n) := by omega
          rcases mul_add_inj (by omega : u1 - n < C.numInternal) (by omega : u2 - n < C.numInternal) heq' with ⟨hb, hr⟩
          exact ⟨Fin.ext hb, by omega⟩
        · rw [ite_eq_right h2', ite_eq_left hu2] at heq; exact False.elim (by omega)
    · rw [ite_eq_right h1', ite_eq_left hu1] at heq
      by_cases h2 : u2 < n
      · rw [ite_eq_left h2] at heq
        have hlt2 : b2.val * n + u2 < N * n := by
          have : (b2.val + 1) * n ≤ N * n := Nat.mul_le_mul_right n b2.isLt
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        exact False.elim (by omega)
      · rw [ite_eq_right h2] at heq
        by_cases h2' : u2 < n + C.numInternal
        · rw [ite_eq_left h2'] at heq
          have hlt2 : b2.val * C.numInternal + (u2 - n) < N * C.numInternal := by
            have : (b2.val + 1) * C.numInternal ≤ N * C.numInternal :=
              Nat.mul_le_mul_right C.numInternal b2.isLt
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          exact False.elim (by omega)
        · rw [ite_eq_right h2', ite_eq_left hu2] at heq
          have heq' : b1.val * m + (u1 - (n + C.numInternal)) =
              b2.val * m + (u2 - (n + C.numInternal)) := by omega
          rcases mul_add_inj (by omega : u1 - (n + C.numInternal) < m)
            (by omega : u2 - (n + C.numInternal) < m) heq' with ⟨hb, hr⟩
          exact ⟨Fin.ext hb, by omega⟩

def blockDiagCircuit {m n : Nat} (N : Nat) (C : SumCircuit m n) : SumCircuit (N * m) (N * n) where
  numInternal := N * C.numInternal
  edges := flatMapFin fun b : Fin N =>
    C.edges.map fun e => (blockNode N C b e.1, blockNode N C b e.2)
  valid := by
    intro e' he'
    rcases mem_flatMapFin.mp he' with ⟨b, hb⟩
    rcases List.mem_map.mp hb with ⟨e, he, rfl⟩
    have hv := C.valid e he
    have he1_lt : e.1 < n + C.numInternal := hv.2.2.2
    have he2_ge : n ≤ e.2 := hv.2.2.1
    have he2_lt : e.2 < n + C.numInternal + m := hv.2.1
    have hb_n : (b.val + 1) * n ≤ N * n := Nat.mul_le_mul_right n b.isLt
    have hb_i : (b.val + 1) * C.numInternal ≤ N * C.numInternal :=
      Nat.mul_le_mul_right C.numInternal b.isLt
    have hb_m : (b.val + 1) * m ≤ N * m := Nat.mul_le_mul_right m b.isLt
    rw [Nat.add_mul, Nat.one_mul] at hb_n hb_i hb_m
    have h2_ge : N * n ≤ blockNode N C b e.2 := by
      unfold blockNode
      have h1 : ¬ e.2 < n := by omega
      rw [ite_eq_right h1]
      by_cases h2 : e.2 < n + C.numInternal
      · rw [ite_eq_left h2]; omega
      · rw [ite_eq_right h2, ite_eq_left he2_lt]; omega
    have h2_lt : blockNode N C b e.2 < N * n + N * C.numInternal + N * m := by
      unfold blockNode
      have h1 : ¬ e.2 < n := by omega
      rw [ite_eq_right h1]
      by_cases h2 : e.2 < n + C.numInternal
      · rw [ite_eq_left h2]; omega
      · rw [ite_eq_right h2, ite_eq_left he2_lt]; omega
    have h1_lt : blockNode N C b e.1 < N * n + N * C.numInternal := by
      unfold blockNode
      by_cases h1 : e.1 < n
      · rw [ite_eq_left h1]; omega
      · rw [ite_eq_right h1, ite_eq_left he1_lt]; omega
    have hlt : blockNode N C b e.1 < blockNode N C b e.2 := by
      unfold blockNode
      by_cases h1 : e.1 < n
      · rw [ite_eq_left h1]
        have hn2 : ¬ e.2 < n := by omega
        rw [ite_eq_right hn2]
        by_cases h2 : e.2 < n + C.numInternal
        · rw [ite_eq_left h2]; omega
        · rw [ite_eq_right h2, ite_eq_left he2_lt]; omega
      · rw [ite_eq_right h1, ite_eq_left he1_lt]
        have hn2 : ¬ e.2 < n := by omega
        rw [ite_eq_right hn2]
        by_cases h2 : e.2 < n + C.numInternal
        · rw [ite_eq_left h2]; omega
        · rw [ite_eq_right h2, ite_eq_left he2_lt]; omega
    exact ⟨hlt, h2_lt, h2_ge, h1_lt⟩

theorem blockDiagCircuit_wires {m n : Nat} (N : Nat) (C : SumCircuit m n) :
    (blockDiagCircuit N C).wires = N * C.wires := by
  unfold SumCircuit.wires blockDiagCircuit
  rw [flatMapFin_length]
  have h : sumFin (fun b : Fin N => (C.edges.map fun e => (blockNode N C b e.1, blockNode N C b e.2)).length) =
      sumFin (fun _ : Fin N => C.edges.length) := by
    apply sumFin_congr
    intro b
    exact List.length_map _
  rw [h, sumFin_const]

theorem pathCountAux_blockDiag {m n : Nat} (N : Nat) (C : SumCircuit m n) :
    ∀ (f : Nat) (b b' : Fin N) (u v : Nat),
      u < C.totalNodes → v < C.totalNodes →
      pathCountAux (blockDiagCircuit N C).edges f (blockNode N C b u) (blockNode N C b' v) =
        if b = b' then pathCountAux C.edges f u v else 0 := by
  intro f
  induction f with
  | zero =>
      intro b b' u v hu hv
      change (if blockNode N C b u = blockNode N C b' v then 1 else 0) =
        if b = b' then (if u = v then 1 else 0) else 0
      by_cases hbb : b = b'
      · subst hbb
        rw [ite_eq_left rfl]
        by_cases huv : u = v
        · subst huv; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hne : blockNode N C b u ≠ blockNode N C b v := fun h =>
            huv (blockNode_inj N C hu hv h).2
          rw [ite_eq_right hne, ite_eq_right huv]
      · have hne : blockNode N C b u ≠ blockNode N C b' v := fun h =>
          hbb (blockNode_inj N C hu hv h).1
        rw [ite_eq_right hne, ite_eq_right hbb]
  | succ f ih =>
      intro b b' u v hu hv
      let D := blockDiagCircuit N C
      change (if blockNode N C b u = blockNode N C b' v then 1 else 0) +
          listSum ((flatMapFin fun b1 : Fin N =>
            C.edges.map fun e => (blockNode N C b1 e.1, blockNode N C b1 e.2)).map
            fun e' => if e'.1 = blockNode N C b u then pathCountAux D.edges f e'.2 (blockNode N C b' v) else 0) =
        if b = b' then
          (if u = v then 1 else 0) + listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges f e.2 v else 0)
        else 0
      rw [listSum_map_flatMapFin]
      rw [sumFin_eq_single b]
      · rw [List.map_map]
        by_cases hbb : b = b'
        · subst hbb
          rw [ite_eq_left rfl]
          have hhead : (if blockNode N C b u = blockNode N C b v then 1 else 0) =
              if u = v then 1 else 0 := by
            by_cases huv : u = v
            · subst huv; rw [ite_eq_left rfl, ite_eq_left rfl]
            · have hne : blockNode N C b u ≠ blockNode N C b v := fun h =>
                huv (blockNode_inj N C hu hv h).2
              rw [ite_eq_right hne, ite_eq_right huv]
          rw [hhead]
          have hsum :
              listSum (C.edges.map fun e =>
                if blockNode N C b e.1 = blockNode N C b u then
                  pathCountAux D.edges f (blockNode N C b e.2) (blockNode N C b v)
                else 0) =
              listSum (C.edges.map fun e => if e.1 = u then pathCountAux C.edges f e.2 v else 0) := by
            apply listSum_map_congr
            intro e he
            have he1 := edge_source_lt_total C he
            have he2 := edge_target_lt_total C he
            by_cases hsrc : e.1 = u
            · have hmp : blockNode N C b e.1 = blockNode N C b u := congrArg (blockNode N C b) hsrc
              rw [ite_eq_left hmp, ite_eq_left hsrc, ih b b e.2 v he2 hv, ite_eq_left rfl]
            · have hmp : blockNode N C b e.1 ≠ blockNode N C b u := fun h =>
                hsrc (blockNode_inj N C he1 hu h).2
              rw [ite_eq_right hmp, ite_eq_right hsrc]
          change (if u = v then 1 else 0) +
              listSum (C.edges.map fun e =>
                if blockNode N C b e.1 = blockNode N C b u then
                  pathCountAux D.edges f (blockNode N C b e.2) (blockNode N C b v)
                else 0) = _
          rw [hsum]
        · rw [ite_eq_right hbb]
          have hne : blockNode N C b u ≠ blockNode N C b' v := fun h =>
            hbb (blockNode_inj N C hu hv h).1
          rw [ite_eq_right hne, Nat.zero_add]
          change listSum (C.edges.map fun e =>
            if blockNode N C b e.1 = blockNode N C b u then
              pathCountAux D.edges f (blockNode N C b e.2) (blockNode N C b' v)
            else 0) = 0
          apply listSum_map_eq_zero_of_forall
          intro e he
          have he2 := edge_target_lt_total C he
          by_cases hsrc : blockNode N C b e.1 = blockNode N C b u
          · rw [ite_eq_left hsrc, ih b b' e.2 v he2 hv, ite_eq_right hbb]
          · rw [ite_eq_right hsrc]
      · intro b1 hb1
        rw [List.map_map]
        change listSum (C.edges.map fun e =>
          if blockNode N C b1 e.1 = blockNode N C b u then
            pathCountAux D.edges f (blockNode N C b1 e.2) (blockNode N C b' v)
          else 0) = 0
        apply listSum_map_eq_zero_of_forall
        intro e he
        have he1 := edge_source_lt_total C he
        have hne : blockNode N C b1 e.1 ≠ blockNode N C b u := fun h =>
          hb1 (blockNode_inj N C he1 hu h).1
        rw [ite_eq_right hne]

theorem blockDiagCircuit_computes {m n : Nat} {M : Mat m n} (N : Nat)
    (C : SumCircuit m n) (hC : ComputesSum C M) :
    ComputesSum (blockDiagCircuit N C) (kron (idMat N) M) := by
  intro i j
  rw [← pairIdx_fstIdx_sndIdx i, ← pairIdx_fstIdx_sndIdx j]
  let b' := fstIdx i
  let r := sndIdx i
  let b := fstIdx j
  let c := sndIdx j
  let D := blockDiagCircuit N C
  let F := D.totalNodes + C.totalNodes
  have h1 : pathCount D (D.inNode (pairIdx b c)) (D.outNode (pairIdx b' r)) =
      pathCountAux D.edges F (D.inNode (pairIdx b c)) (D.outNode (pairIdx b' r)) :=
    pathCountAux_eq_of_fuel_ge D (D.totalNodes - D.inNode (pairIdx b c)) _ _ _ _
      (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have h2 : pathCount C (C.inNode c) (C.outNode r) =
      pathCountAux C.edges F (C.inNode c) (C.outNode r) :=
    pathCountAux_eq_of_fuel_ge C (C.totalNodes - C.inNode c) _ _ _ _
      (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have hin : D.inNode (pairIdx b c) = blockNode N C b (C.inNode c) := by
    rw [blockNode_in]; rfl
  have hout : D.outNode (pairIdx b' r) = blockNode N C b' (C.outNode r) := by
    rw [blockNode_out]; rfl
  have hu : C.inNode c < C.totalNodes := by
    unfold SumCircuit.inNode SumCircuit.totalNodes; have := c.isLt; omega
  have hv : C.outNode r < C.totalNodes := by
    unfold SumCircuit.outNode SumCircuit.totalNodes; have := r.isLt; omega
  change pathCount D (D.inNode (pairIdx b c)) (D.outNode (pairIdx b' r)) = _
  rw [h1, hin, hout, pathCountAux_blockDiag N C F b b' (C.inNode c) (C.outNode r) hu hv]
  rw [kron_pairIdx]
  by_cases hbb : b = b'
  · rw [ite_eq_left hbb, ← h2, hC r c]
    unfold idMat
    have hbval : b'.val = b.val := congrArg Fin.val hbb.symm
    change b2n (M r c) = b2n (natEqb b'.val b.val && M r c)
    rw [hbval, natEqb_self, Bool.true_and]
  · rw [ite_eq_right hbb]
    have hne : b'.val ≠ b.val := fun hv => hbb (Fin.ext hv.symm)
    unfold idMat
    change 0 = b2n (natEqb b'.val b.val && M r c)
    rw [natEqb_false_of_ne hne, Bool.false_and]
    rfl

-- Associativity reindexing for I_N ⊗ ((A ⊗ B) ⊗ D) -> (I_N ⊗ A) ⊗ (B ⊗ D)

def idAssocFwd {N a b c : Nat} (x : Fin (N * ((a * b) * c))) : Fin ((N * a) * (b * c)) :=
  pairIdx (pairIdx (fstIdx x) (fstIdx (fstIdx (sndIdx x))))
    (pairIdx (sndIdx (fstIdx (sndIdx x))) (sndIdx (sndIdx x)))

def idAssocBwd {N a b c : Nat} (y : Fin ((N * a) * (b * c))) : Fin (N * ((a * b) * c)) :=
  pairIdx (fstIdx (fstIdx y))
    (pairIdx (pairIdx (sndIdx (fstIdx y)) (fstIdx (sndIdx y))) (sndIdx (sndIdx y)))

theorem idAssocBwd_idAssocFwd {N a b c : Nat} (x : Fin (N * ((a * b) * c))) :
    idAssocBwd (idAssocFwd x) = x := by
  unfold idAssocBwd idAssocFwd
  rw [fstIdx_pairIdx, sndIdx_pairIdx, fstIdx_pairIdx, sndIdx_pairIdx,
      fstIdx_pairIdx, sndIdx_pairIdx,
      pairIdx_fstIdx_sndIdx, pairIdx_fstIdx_sndIdx, pairIdx_fstIdx_sndIdx]

theorem idAssocFwd_idAssocBwd {N a b c : Nat} (y : Fin ((N * a) * (b * c))) :
    idAssocFwd (idAssocBwd y) = y := by
  unfold idAssocFwd idAssocBwd
  rw [fstIdx_pairIdx, sndIdx_pairIdx, fstIdx_pairIdx, sndIdx_pairIdx,
      fstIdx_pairIdx, sndIdx_pairIdx,
      pairIdx_fstIdx_sndIdx, pairIdx_fstIdx_sndIdx, pairIdx_fstIdx_sndIdx]

theorem mul_id_assoc_eq (N a b c : Nat) : N * ((a * b) * c) = (N * a) * (b * c) := by
  rw [Nat.mul_assoc a b c, ← Nat.mul_assoc N a (b * c)]

theorem kron_id_assoc_circuit {N m1 n1 m2 n2 m3 n3 : Nat}
    {A : Mat m1 n1} {B : Mat m2 n2} {D : Mat m3 n3}
    (C : SumCircuit (N * ((m1 * m2) * m3)) (N * ((n1 * n2) * n3)))
    (hC : ComputesSum C (kron (idMat N) (kron (kron A B) D))) :
    ∃ C' : SumCircuit ((N * m1) * (m2 * m3)) ((N * n1) * (n2 * n3)),
      ComputesSum C' (kron (kron (idMat N) A) (kron B D)) ∧ C'.wires = C.wires := by
  let C' := reindexCircuit C (mul_id_assoc_eq N m1 m2 m3) (mul_id_assoc_eq N n1 n2 n3)
    idAssocFwd idAssocFwd
  refine ⟨C', ?_, reindexCircuit_wires C _ _ _ _⟩
  have hcomp := reindexCircuit_computes C hC
    (mul_id_assoc_eq N m1 m2 m3) (mul_id_assoc_eq N n1 n2 n3)
    idAssocFwd idAssocBwd idAssocFwd idAssocBwd
    idAssocBwd_idAssocFwd idAssocFwd_idAssocBwd idAssocBwd_idAssocFwd idAssocFwd_idAssocBwd
  intro i' j'
  rw [hcomp i' j']
  dsimp only [idAssocBwd]
  rw [kron_pairIdx, kron_pairIdx, kron_pairIdx]
  change b2n (idMat N (fstIdx (fstIdx i')) (fstIdx (fstIdx j')) &&
      ((A (sndIdx (fstIdx i')) (sndIdx (fstIdx j')) &&
        B (fstIdx (sndIdx i')) (fstIdx (sndIdx j'))) &&
       D (sndIdx (sndIdx i')) (sndIdx (sndIdx j')))) =
    b2n (kron (kron (idMat N) A) (kron B D) i' j')
  rw [Bool.and_assoc, ← Bool.and_assoc (idMat N _ _)]
  rfl

-- ============================================================================
-- Section 5.4: Main Disproof Theorems of Find et al. (arXiv:1304.0513) Q1
-- ============================================================================

theorem pg2Size_pos (q : Nat) : 1 ≤ pg2Size q := by
  unfold pg2Size; omega

theorem find_q1_unequal_lower_bound (q : Nat) (hq : NatPrime q)
    (C_A : SumCircuit (5 * pg2Size q) (5 * pg2Size q))
    (hCA : ComputesSum C_A (kron watsonB (pg2Mat q))) :
    25 * (q + 1) * pg2Size q ≤ 5 * C_A.wires := by
  have hcol : ∀ j : Fin (pg2Size q), 2 ≤ sumFin (fun i => b2n (pg2Mat q i j)) := by
    intro j
    rw [pg2Mat_col_weight hq j]
    have hq2 := hq.1
    omega
  have hlb : 5 * matWeight (pg2Mat q) ≤ C_A.wires :=
    cylinder_cut_lower_bound watsonB (pg2Mat q) watsonB_rank_sum_ge_5 (pg2Mat_k22_free hq) hcol C_A hCA
  rw [pg2Mat_weight hq] at hlb
  have h5 : 5 * (5 * ((q + 1) * pg2Size q)) ≤ 5 * C_A.wires := Nat.mul_le_mul_left 5 hlb
  have heq : 25 * (q + 1) * pg2Size q = 5 * (5 * ((q + 1) * pg2Size q)) := by
    rw [← Nat.mul_assoc 5 5, ← Nat.mul_assoc]
  rw [heq]
  exact h5

theorem find_q1_unequal_disproof (q : Nat) (hq : NatPrime q) (hq154 : 154 ≤ q) :
    ∃ C_BA : SumCircuit (5 * (5 * pg2Size q)) (5 * (5 * pg2Size q)),
      ComputesSum C_BA (kron watsonB (kron watsonB (pg2Mat q))) ∧
      C_BA.wires = (24 * (q + 1) + 154) * pg2Size q ∧
      ∀ C_A : SumCircuit (5 * pg2Size q) (5 * pg2Size q),
        ComputesSum C_A (kron watsonB (pg2Mat q)) →
          C_BA.wires + (q - 153) * pg2Size q ≤ 5 * C_A.wires ∧
          C_BA.wires < 5 * C_A.wires := by
  let C0 : SumCircuit ((5 * 5) * pg2Size q) ((5 * 5) * pg2Size q) :=
    threeLayerDAG watsonBB_rects24 (pg2Mat q)
  have hC0_comp : ComputesSum C0 (kron (kron watsonB watsonB) (pg2Mat q)) :=
    threeLayerDAG_computes watsonBB_rects24 (pg2Mat q) watsonBB_partition24
  have hC0_wires : C0.wires = (24 * (q + 1) + 154) * pg2Size q := by
    unfold C0
    rw [threeLayerDAG_wires, watsonBB_PQ_sum, pg2Mat_weight hq, ← Nat.mul_assoc 24 (q + 1), ← Nat.add_mul]
  rcases kron_assoc_circuit C0 hC0_comp with ⟨C_BA, hBA_comp, hBA_wires⟩
  rw [hC0_wires] at hBA_wires
  refine ⟨C_BA, hBA_comp, hBA_wires, ?_⟩
  intro C_A hCA
  have hlb := find_q1_unequal_lower_bound q hq C_A hCA
  have hgap : (24 * (q + 1) + 154) * pg2Size q + (q - 153) * pg2Size q =
      25 * (q + 1) * pg2Size q := by
    rw [← Nat.add_mul]
    have hcoeff : 24 * (q + 1) + 154 + (q - 153) = 25 * (q + 1) := by omega
    rw [hcoeff]
  have hpos : 0 < (q - 153) * pg2Size q := Nat.mul_pos (by omega) (pg2Size_pos q)
  rw [hBA_wires]
  exact ⟨by omega, by omega⟩

theorem find_q1_equal_size_disproof (q : Nat) (hq : NatPrime q) (hq154 : 154 ≤ q) :
    (∀ k < 5 * pg2Size q, ¬ HasSumRankLe (kron (idMat (pg2Size q)) watsonB) k) ∧
    HasSumRankLe (kron (idMat (pg2Size q)) watsonB) (5 * pg2Size q) ∧
    ∃ C_eq : SumCircuit ((pg2Size q * 5) * (5 * pg2Size q)) ((pg2Size q * 5) * (5 * pg2Size q)),
      ComputesSum C_eq (kron (kron (idMat (pg2Size q)) watsonB) (kron watsonB (pg2Mat q))) ∧
      C_eq.wires = (24 * (q + 1) + 154) * pg2Size q * pg2Size q ∧
      ∀ C_A : SumCircuit (5 * pg2Size q) (5 * pg2Size q),
        ComputesSum C_A (kron watsonB (pg2Mat q)) →
          C_eq.wires + (q - 153) * pg2Size q * pg2Size q ≤ (5 * pg2Size q) * C_A.wires ∧
          C_eq.wires < (5 * pg2Size q) * C_A.wires := by
  have hrank_lb : ∀ k < 5 * pg2Size q, ¬ HasSumRankLe (kron (idMat (pg2Size q)) watsonB) k := by
    intro k hk
    have hk' : k < pg2Size q * 5 := by rw [Nat.mul_comm]; exact hk
    exact rank_sum_id_kron_lower watsonB watsonB_rank_sum_ge_5 k hk'
  have hrank_ub : HasSumRankLe (kron (idMat (pg2Size q)) watsonB) (5 * pg2Size q) :=
    hasSumRankLe_mono (Nat.le_of_eq (Nat.mul_comm (pg2Size q) 5))
      (rank_sum_id_kron_upper watsonB watsonB_rank_sum_le_5)
  let C0 : SumCircuit ((5 * 5) * pg2Size q) ((5 * 5) * pg2Size q) :=
    threeLayerDAG watsonBB_rects24 (pg2Mat q)
  have hC0_comp : ComputesSum C0 (kron (kron watsonB watsonB) (pg2Mat q)) :=
    threeLayerDAG_computes watsonBB_rects24 (pg2Mat q) watsonBB_partition24
  have hC0_wires : C0.wires = (24 * (q + 1) + 154) * pg2Size q := by
    unfold C0
    rw [threeLayerDAG_wires, watsonBB_PQ_sum, pg2Mat_weight hq, ← Nat.mul_assoc 24 (q + 1), ← Nat.add_mul]
  let D := blockDiagCircuit (pg2Size q) C0
  have hD_comp : ComputesSum D (kron (idMat (pg2Size q)) (kron (kron watsonB watsonB) (pg2Mat q))) :=
    blockDiagCircuit_computes (pg2Size q) C0 hC0_comp
  have hD_wires : D.wires = (24 * (q + 1) + 154) * pg2Size q * pg2Size q := by
    unfold D
    rw [blockDiagCircuit_wires, hC0_wires, Nat.mul_comm (pg2Size q) ((24 * (q + 1) + 154) * pg2Size q)]
  rcases kron_id_assoc_circuit D hD_comp with ⟨C_eq, hEq_comp, hEq_wires⟩
  rw [hD_wires] at hEq_wires
  refine ⟨hrank_lb, hrank_ub, C_eq, hEq_comp, hEq_wires, ?_⟩
  intro C_A hCA
  have hlb := find_q1_unequal_lower_bound q hq C_A hCA
  have hlbN : 25 * (q + 1) * pg2Size q * pg2Size q ≤ (5 * pg2Size q) * C_A.wires := by
    have hmul := Nat.mul_le_mul_right (pg2Size q) hlb
    have hrhs : 5 * C_A.wires * pg2Size q = (5 * pg2Size q) * C_A.wires := by
      rw [Nat.mul_assoc 5 C_A.wires (pg2Size q), Nat.mul_comm C_A.wires (pg2Size q), ← Nat.mul_assoc]
    rw [hrhs] at hmul
    exact hmul
  have hgap : (24 * (q + 1) + 154) * pg2Size q * pg2Size q + (q - 153) * pg2Size q * pg2Size q =
      25 * (q + 1) * pg2Size q * pg2Size q := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    have hcoeff : 24 * (q + 1) + 154 + (q - 153) = 25 * (q + 1) := by omega
    rw [hcoeff]
  have hpos : 0 < (q - 153) * pg2Size q * pg2Size q :=
    Nat.mul_pos (Nat.mul_pos (by omega) (pg2Size_pos q)) (pg2Size_pos q)
  rw [hEq_wires]
  exact ⟨by omega, by omega⟩

theorem find_q1_q157_unequal_certified :
    ∃ C_BA : SumCircuit (5 * (5 * pg2Size 157)) (5 * (5 * pg2Size 157)),
      ComputesSum C_BA (kron watsonB (kron watsonB (pg2Mat 157))) ∧
      C_BA.wires = 97888422 ∧
      C_BA.wires < 97962843 ∧
      ∀ C_A : SumCircuit (5 * pg2Size 157) (5 * pg2Size 157),
        ComputesSum C_A (kron watsonB (pg2Mat 157)) →
          97987650 ≤ 5 * C_A.wires ∧
          C_BA.wires + 99228 ≤ 5 * C_A.wires ∧
          C_BA.wires + 24807 < 5 * C_A.wires := by
  rcases find_q1_unequal_disproof 157 prime_157 (by omega) with ⟨C_BA, hcomp, hwires, hbound⟩
  have hw_eval : C_BA.wires = 97888422 := hwires.trans rfl
  refine ⟨C_BA, hcomp, hw_eval, by omega, ?_⟩
  intro C_A hCA
  have h := (hbound C_A hCA).1
  have hgap_eval : (157 - 153) * pg2Size 157 = 99228 := rfl
  rw [hw_eval, hgap_eval] at h
  exact ⟨by omega, by omega, by omega⟩

theorem find_q1_q157_equal_certified :
    (∀ k < 124035, ¬ HasSumRankLe (kron (idMat (pg2Size 157)) watsonB) k) ∧
    HasSumRankLe (kron (idMat (pg2Size 157)) watsonB) 124035 ∧
    ∃ C_eq : SumCircuit ((pg2Size 157 * 5) * (5 * pg2Size 157)) ((pg2Size 157 * 5) * (5 * pg2Size 157)),
      ComputesSum C_eq (kron (kron (idMat (pg2Size 157)) watsonB) (kron watsonB (pg2Mat 157))) ∧
      C_eq.wires = 2428318084554 ∧
      C_eq.wires < 2430164246301 ∧
      ∀ C_A : SumCircuit (5 * pg2Size 157) (5 * pg2Size 157),
        ComputesSum C_A (kron watsonB (pg2Mat 157)) →
          2430779633550 ≤ 124035 * C_A.wires ∧
          C_eq.wires + 2461548996 ≤ 124035 * C_A.wires ∧
          C_eq.wires + 615387249 < 124035 * C_A.wires := by
  rcases find_q1_equal_size_disproof 157 prime_157 (by omega) with
    ⟨hrank_lb, hrank_ub, C_eq, hcomp, hwires, hbound⟩
  have hrank_lb' : ∀ k < 124035, ¬ HasSumRankLe (kron (idMat (pg2Size 157)) watsonB) k := hrank_lb
  have hrank_ub' : HasSumRankLe (kron (idMat (pg2Size 157)) watsonB) 124035 := hrank_ub
  have hw_eval : C_eq.wires = 2428318084554 := hwires.trans rfl
  refine ⟨hrank_lb', hrank_ub', C_eq, hcomp, hw_eval, by omega, ?_⟩
  intro C_A hCA
  have h : C_eq.wires + 2461548996 ≤ 124035 * C_A.wires := (hbound C_A hCA).1
  rw [hw_eval] at h
  exact ⟨by omega, by omega, by omega⟩

theorem crossover_sharp_154 :
    (24 * (153 + 1) + 154 = 25 * (153 + 1)) ∧ (24 * (154 + 1) + 154 < 25 * (154 + 1)) :=
  ⟨rfl, by decide⟩

theorem crossover_sharp_157 :
    (24 * (156 + 1) + 157 = 25 * (156 + 1)) ∧ (24 * (157 + 1) + 157 < 25 * (157 + 1)) :=
  ⟨rfl, by decide⟩

theorem asymptotic_squeeze_24_25 (q : Nat) :
    25 * (24 * (q + 1) + 154) = 24 * (25 * (q + 1)) + 3850 := by
  omega

end SumOrGap
