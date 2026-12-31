import TaletskiiFugacity.Branches
import TaletskiiFugacity.Induction

/-!
# The fugacity phase boundary for demands at most three
-/

namespace Taletskii

universe u

open CommRing OrderedField

variable {K : Type u} [OrderedField K] {n : Nat} {lam t : K}

/-! ### Demands -/

/-- Degree in the whole graph. -/
def degFull (G : SimpleGraph n) (v : Fin n) : Nat := degIn G (List.finRange n) v

/-- The integer cap `c_v = d_v - r_v`. -/
def demandCap (G : SimpleGraph n) (r : Fin n → Fin 4) (v : Fin n) : Int :=
  (degFull G v : Int) - (r v).val

/-- `P`, the sum of the positive caps. -/
def posCapSum (G : SimpleGraph n) (r : Fin n → Fin 4) : Nat :=
  capSum (fun v => (demandCap G r v).toNat) (List.finRange n)

/-- `N`, minus the sum of the negative caps. The signed sum is `S = P - N`. -/
def negCapSum (G : SimpleGraph n) (r : Fin n → Fin 4) : Nat :=
  capSum (fun v => (-demandCap G r v).toNat) (List.finRange n)

/-- Every `v ∈ A` has at most `d_v - r_v` neighbours in `A`; equivalently, at least `r_v`
neighbours in the complement. -/
def demandOK (G : SimpleGraph n) (r : Fin n → Fin 4) (A : List (Fin n)) : Bool :=
  A.all fun v => decide ((degIn G A v : Int) ≤ demandCap G r v)

/-- `F_lam`: the sum of `lam ^ |A|` over the sets `A` meeting the demand condition. -/
def DemandAdmissPoly (G : SimpleGraph n) (r : Fin n → Fin 4) (lam : K) : K :=
  wsum (demandOK G r) lam (List.finRange n)

/-- `I_lam`: the independence polynomial of the whole graph. -/
def IndepPolyFull (G : SimpleGraph n) (lam : K) : K := indepPoly G (List.finRange n) lam

theorem demandOK_iff {G : SimpleGraph n} {r : Fin n → Fin 4} {A : List (Fin n)} :
    demandOK G r A = true ↔ ∀ v, v ∈ A → (degIn G A v : Int) ≤ demandCap G r v := by
  simp only [demandOK, List.all_eq_true, decide_eq_true_eq]

/-- The caps add up to `S = P - N`. -/
theorem capSum_signed (G : SimpleGraph n) (r : Fin n → Fin 4) :
    (posCapSum G r : Int) - negCapSum G r = ((List.finRange n).map (demandCap G r)).sum := by
  unfold posCapSum negCapSum
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [capSum_cons, capSum_cons, List.map_cons, List.sum_cons, ← ih]
    omega

/-! ### Reduction to positive caps -/

/-- The fixed-cap bound with caps allowed to vanish. -/
theorem nonneg_cap_bound (S : LocalScalars lam t) (G : SimpleGraph n) (cap : Fin n → Nat)
    (vs : List (Fin n)) (hnd : vs.Nodup) (hinv : ∀ v, v ∈ vs → degIn G vs v ≤ cap v + 3) :
    admissPoly G cap vs lam ≤ t ^ capSum cap vs * indepPoly G vs lam := by
  suffices h : ∀ m : Nat, ∀ us : List (Fin n), us.length ≤ m → us.Nodup →
      (∀ v, v ∈ us → degIn G us v ≤ cap v + 3) → Bound G cap lam t us from
    h vs.length vs (Nat.le_refl _) hnd hinv
  intro m
  induction m with
  | zero =>
    intro us hl hn _
    refine fixed_cap_bound S G cap us hn fun v hv => ?_
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)] at hv; cases hv
  | succ m ih =>
    intro us hl hn hi
    cases hz : us.any fun v => decide (cap v = 0) with
    | false =>
      refine fixed_cap_bound S G cap us hn fun v hv => ⟨?_, hi v hv⟩
      have := List.any_eq_false.1 hz v hv
      simp only [decide_eq_true_eq] at this
      omega
    | true =>
      obtain ⟨v, hv, h0⟩ := List.any_eq_true.1 hz
      have h0 : cap v = 0 := of_decide_eq_true h0
      obtain ⟨W, hW⟩ := exists_perm_cons hv
      have hsub : ∀ ws : List (Fin n), ws.Sublist W → Bound G cap lam t ws := by
        intro ws hws
        have hws' : ws.Sublist (v :: W) := hws.cons v
        refine ih ws ?_ ((hW.nodup_iff.1 hn).sublist hws') fun u hu => ?_
        · have := hW.length_eq; have := hws.length_le
          rw [List.length_cons] at *; omega
        · have h1 := hi u (hW.mem_iff.2 (hws'.subset hu))
          have h2 := degIn_mono (G := G) hws' u
          rw [degIn_perm hW] at h1; omega
      have hl0 := S.lam_nonneg
      refine bound_perm hW ?_
      have h1 := hsub W (List.Sublist.refl W)
      have h2 := hsub _ (resid_sublist (G := G) [v] W)
      have h3 := cap_zero_conditioning (G := G) (cap := cap) hl0 h0 W
      have h4 := mul_le_right (indepPoly_nonneg (G := G) hl0 (resid G [v] W))
        (pow_mono S.one_le (capSum_mono (cap := cap) (resid_sublist (G := G) [v] W)))
      unfold Bound at *
      rw [indepPoly_cons, capSum_cons, h0, Nat.zero_add]
      generalize t ^ capSum cap W = T at *
      exact le_cert (add_le_add h3 (add_le_add h1 (mul_le_left hl0 (le_tr h2 h4))))
        (by ring_in [admissPoly G cap (v :: W) lam, admissPoly G cap W lam, indepPoly G W lam,
          admissPoly G cap (resid G [v] W) lam, indepPoly G (resid G [v] W) lam, T, lam])

/-- One restored vertex of original degree `d ≤ 2` gains at least `t ^ (3 - d)`. -/
theorem restore_one (Rs : RestoreScalars lam t) (hl : 0 < lam) (ht : 1 ≤ t) {G : SimpleGraph n}
    {v : Fin n} {Y : List (Fin n)} {d k : Nat} (hd : degIn G Y v ≤ d) (hd2 : d ≤ 2)
    (hk : d + k ≤ 3) : t ^ k * indepPoly G Y lam ≤ indepPoly G (v :: Y) lam := by
  have hm0 : (0 : K) < 1 + lam := add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt hl)
  have h1 := restoration (G := G) (le_of_lt hl) v Y hd
  have hY := indepPoly_nonneg (G := G) (le_of_lt hl) Y
  have h2 : (1 + lam) ^ d * t ^ (3 - d) ≤ (1 + lam) ^ d + lam := by
    match d, hd2 with
    | 0, _ => exact le_cert Rs.zero (by show 1 + lam - 1 * _ = _; ring_in [t, lam])
    | 1, _ => exact le_cert Rs.one (by
        show (1 + lam) ^ 1 + lam - (1 + lam) ^ 1 * t ^ 2 = _; ring_in [t, lam])
    | 2, _ => exact le_cert Rs.two (by
        show (1 + lam) ^ 2 + lam - (1 + lam) ^ 2 * t ^ 1 = _; ring_in [t, lam])
  have h3 : t ^ k ≤ t ^ (3 - d) := pow_mono ht (by omega)
  have hD := pow_pos hm0 d
  refine le_of_mul_le_mul_left hD ?_
  generalize (1 + lam) ^ d = D at *
  generalize t ^ (3 - d) = A at *
  generalize t ^ k = B at *
  exact le_cert (add_le_add h1 (add_le_add (mul_le_right hY h2)
    (mul_le_left (mul_nn (le_of_lt hD) hY) h3)))
    (by ring_in [D, A, B, lam, indepPoly G Y lam, indepPoly G (v :: Y) lam])

/-- **Reduction to fixed caps.** The local inequalities and the three restoration inequalities
give `F * t ^ N ≤ t ^ P * I` for every graph and all demands at most three. -/
theorem reduction_to_fixed_caps (S : LocalScalars lam t) (Rs : RestoreScalars lam t)
    (G : SimpleGraph n) (r : Fin n → Fin 4) :
    DemandAdmissPoly G r lam * t ^ negCapSum G r ≤ t ^ posCapSum G r * IndepPolyFull G lam := by
  have hl0 := S.lam_nonneg
  let nn : Fin n → Bool := fun v => decide (0 ≤ demandCap G r v)
  have hX : (((List.finRange n).filter fun v => !nn v) ++ (List.finRange n).filter nn).Perm
      (List.finRange n) := List.perm_append_comm.trans (List.filter_append_perm nn _)
  have hF : DemandAdmissPoly G r lam =
      admissPoly G (fun v => (demandCap G r v).toNat) ((List.finRange n).filter nn) lam := by
    rw [DemandAdmissPoly, wsum_eq, admissPoly_eq, ssum_filter nn]
    · refine ssum_congr fun A hA => ?_
      have e : demandOK G r A = admiss G (fun v => (demandCap G r v).toNat) A := by
        apply Bool.eq_iff_iff.2
        rw [demandOK_iff, admiss_iff]
        constructor
        · intro h v hv; have := h v hv; omega
        · intro h v hv
          have h1 := h v hv
          have h2 : 0 ≤ demandCap G r v :=
            of_decide_eq_true (List.mem_filter.1 (hA.subset hv)).2
          omega
      simp only [wt, e]
    · rintro A _ ⟨v, hv, hneg⟩
      refine wt_false fun q => ?_
      have h1 := demandOK_iff.1 q v hv
      have h2 : ¬ 0 ≤ demandCap G r v := of_decide_eq_false hneg
      omega
  have hcaps : ∀ v, (demandCap G r v) = (degFull G v : Int) - (r v).val := fun _ => rfl
  have hr : ∀ v, (r v).val ≤ 3 := fun v => Nat.le_of_lt_succ (r v).isLt
  have h1 : admissPoly G (fun v => (demandCap G r v).toNat) ((List.finRange n).filter nn) lam ≤
      t ^ capSum (fun v => (demandCap G r v).toNat) ((List.finRange n).filter nn) *
        indepPoly G ((List.finRange n).filter nn) lam := by
    refine nonneg_cap_bound S G _ _ ((List.nodup_finRange n).sublist List.filter_sublist) ?_
    intro v hv
    have h2 : 0 ≤ demandCap G r v := of_decide_eq_true (List.mem_filter.1 hv).2
    have h3 : degIn G ((List.finRange n).filter nn) v ≤ degFull G v :=
      degIn_mono List.filter_sublist v
    have := hcaps v; have := hr v
    show _ ≤ (demandCap G r v).toNat + 3
    omega
  have h2 : t ^ capSum (fun v => (demandCap G r v).toNat) ((List.finRange n).filter nn) ≤
      t ^ posCapSum G r := pow_mono S.one_le (capSum_mono List.filter_sublist)
  -- negative-cap vertices are restored one at a time
  have h3 : ∀ M : List (Fin n), (∀ v, v ∈ M → demandCap G r v < 0) →
      (∀ v, v ∈ M → degIn G (M ++ (List.finRange n).filter nn) v ≤ degFull G v) →
      t ^ capSum (fun v => (-demandCap G r v).toNat) M *
        indepPoly G ((List.finRange n).filter nn) lam ≤
        indepPoly G (M ++ (List.finRange n).filter nn) lam := by
    intro M
    induction M with
    | nil => intro _ _; exact le_of_eq (one_mul _)
    | cons v M ih =>
      intro hM hdg
      have ih' := ih (fun u hu => hM u (List.mem_cons_of_mem v hu)) fun u hu =>
        Nat.le_trans (degIn_mono (List.sublist_cons_self v _) u) (hdg u (List.mem_cons_of_mem v hu))
      have hv := hM v List.mem_cons_self
      have hd := Nat.le_trans (degIn_mono (List.sublist_cons_self v _) v)
        (hdg v List.mem_cons_self)
      have := hcaps v; have := hr v
      have h4 := restore_one Rs S.lam_pos S.one_le (k := (-demandCap G r v).toNat) hd
        (by omega) (by omega)
      rw [capSum_cons, pow_add]
      have hB := pow_nonneg S.t_nonneg (-demandCap G r v).toNat
      rw [mul_assoc]
      exact le_tr (mul_le_left hB ih') h4
  have h4 := h3 ((List.finRange n).filter fun v => !nn v)
    (fun v hv => by
      have h5 := (List.mem_filter.1 hv).2
      have h6 : ¬ 0 ≤ demandCap G r v := fun q => by
        have h7 : nn v = true := decide_eq_true q
        rw [h7] at h5; cases h5
      omega)
    (fun v _ => by rw [degIn_perm hX]; exact Nat.le_refl _)
  have h5 : negCapSum G r = capSum (fun v => (-demandCap G r v).toNat)
      ((List.finRange n).filter fun v => !nn v) := by
    rw [negCapSum, ← capSum_perm hX, capSum_append]
    have : ∀ X : List (Fin n), (∀ v, v ∈ X → 0 ≤ demandCap G r v) →
        capSum (fun v => (-demandCap G r v).toNat) X = 0 := by
      intro X
      induction X with
      | nil => exact fun _ => rfl
      | cons a X ih =>
        intro h
        have := h a List.mem_cons_self
        rw [capSum_cons, ih fun v hv => h v (List.mem_cons_of_mem a hv)]
        omega
    rw [this _ fun v hv => of_decide_eq_true (List.mem_filter.1 hv).2, Nat.add_zero]
  rw [indepPoly_perm hX, ← h5] at h4
  rw [hF, IndepPolyFull]
  have hP := pow_nonneg S.t_nonneg (posCapSum G r)
  have hN := pow_nonneg S.t_nonneg (negCapSum G r)
  have hI := indepPoly_nonneg (G := G) hl0 ((List.finRange n).filter nn)
  generalize t ^ posCapSum G r = Pp at *
  generalize t ^ negCapSum G r = Nn at *
  generalize t ^ capSum _ _ = C at *
  generalize indepPoly G ((List.finRange n).filter nn) lam = I at *
  generalize admissPoly G _ _ lam = F at *
  exact le_cert (add_le_add (mul_le_left hN (le_tr h1 (mul_le_right hI h2))) (mul_le_left hP h4))
    (by ring_in [Pp, Nn, I, F, indepPoly G (List.finRange n) lam])

/-! ### Universal potentials -/

/-- **Square-root branch.** `t ^ 2 = (1 + 2 lam) / (1 + lam)`, up to the critical cubic. -/
theorem universal_potential_sqrt (hl : 0 < lam) (ht : 0 < t)
    (h : t ^ 2 * (1 + lam) = 1 + 2 * lam) (h3 : t ^ 3 ≤ 1 + lam)
    (hc : 6 * lam ^ 3 ≤ 5 * lam + 2) (G : SimpleGraph n) (r : Fin n → Fin 4) :
    DemandAdmissPoly G r lam * t ^ negCapSum G r ≤ t ^ posCapSum G r * IndepPolyFull G lam :=
  reduction_to_fixed_caps (localScalars_sqrt hl ht h hc) (restoreScalars_sqrt hl ht h h3 hc) G r

/-- **Cube-root branch.** `t ^ 3 = 1 + lam`; the critical cubic holds here automatically. -/
theorem universal_potential_cube (hl : 0 < lam) (ht : 0 < t) (h : t ^ 3 = 1 + lam)
    (h2 : t ^ 2 * (1 + lam) ≤ 1 + 2 * lam) (G : SimpleGraph n) (r : Fin n → Fin 4) :
    DemandAdmissPoly G r lam * t ^ negCapSum G r ≤ t ^ posCapSum G r * IndepPolyFull G lam :=
  reduction_to_fixed_caps (localScalars_cube hl ht h h2) (restoreScalars_cube hl ht h h2) G r

/-- `t = min ((1 + lam) ^ (1/3)) (((1 + 2 lam) / (1 + lam)) ^ (1/2))`, stated without roots. -/
def IsMinRate (lam t : K) : Prop :=
  (t ^ 3 = 1 + lam ∧ t ^ 2 * (1 + lam) ≤ 1 + 2 * lam) ∨
  (t ^ 2 * (1 + lam) = 1 + 2 * lam ∧ t ^ 3 ≤ 1 + lam)

theorem universal_potential (hl : 0 < lam) (ht : 0 < t) (hm : IsMinRate lam t)
    (hc : 6 * lam ^ 3 ≤ 5 * lam + 2) (G : SimpleGraph n) (r : Fin n → Fin 4) :
    DemandAdmissPoly G r lam * t ^ negCapSum G r ≤ t ^ posCapSum G r * IndepPolyFull G lam := by
  rcases hm with ⟨h, h2⟩ | ⟨h, h3⟩
  · exact universal_potential_cube hl ht h h2 G r
  · exact universal_potential_sqrt hl ht h h3 hc G r

/-! ### Explicit witnesses -/

/-- Counting polynomial of the subsets satisfying `p`. -/
def countPoly {α : Type} : List α → (List α → Bool) → List Int
  | [], p => if p [] then [1] else []
  | a :: l, p => padd (countPoly l p) (0 :: countPoly l fun A => p (a :: A))

theorem ssum_countPoly {α : Type} (l : List α) (p : List α → Bool) (lam : K) :
    ssum l (wt p lam) = evalPoly (countPoly l p) lam := by
  induction l generalizing p with
  | nil =>
    show wt p lam [] = evalPoly (if p [] then [1] else []) lam
    unfold wt; split
    · exact (eval_one lam).symm
    · rfl
  | cons a l ih =>
    rw [countPoly, eval_padd]
    show _ + ssum l (fun A => wt p lam (a :: A)) = _ + (ofInt 0 + lam * _)
    rw [ih p, ← ih fun A => p (a :: A), ← ssum_mul]
    show _ = _ + (0 + _)
    rw [zero_add]
    congr 1
    refine ssum_congr fun A _ => ?_
    unfold wt; split
    · exact mul_comm _ _
    · exact (mul_zero _).symm

theorem demandPoly_of_count {G : SimpleGraph n} {r : Fin n → Fin 4} {l : List Int}
    (h : countPoly (List.finRange n) (demandOK G r) = l) (lam : K) :
    DemandAdmissPoly G r lam = evalPoly l lam := by
  rw [DemandAdmissPoly, wsum_eq, ssum_countPoly, h]

theorem indepFull_of_count {G : SimpleGraph n} {l : List Int}
    (h : countPoly (List.finRange n) (indep G) = l) (lam : K) :
    IndepPolyFull G lam = evalPoly l lam := by
  rw [IndepPolyFull, indepPoly_eq, ssum_countPoly, h]

/-- The complete graph. -/
def completeGraph (n : Nat) : SimpleGraph n where
  adj u v := !decide (u = v)
  symm u v := by
    by_cases h : u = v
    · rw [h]
    · rw [decide_eq_false h, decide_eq_false fun e => h e.symm]
  loopless v := by rw [decide_eq_true rfl]; rfl

/-- `K_4` on `0..3` together with the edges `{4,5}` and `{6,7}`. -/
def G8 : SimpleGraph 8 where
  adj u v := !decide (u = v) &&
    (decide (u.val < 4 ∧ v.val < 4) || decide (4 ≤ u.val ∧ 4 ≤ v.val ∧ u.val / 2 = v.val / 2))
  symm := by decide
  loopless := by decide

/-- Demands `(2,2,2,2)` on the clique and `(1,3)` on each edge. -/
def r8 (v : Fin 8) : Fin 4 := if v.val < 4 then 2 else if v.val % 2 = 0 then 1 else 3

theorem G8_caps : posCapSum G8 r8 = 4 ∧ negCapSum G8 r8 = 4 := by decide +kernel

theorem G8_demand (lam : K) :
    DemandAdmissPoly G8 r8 lam = 1 + 6 * lam + 15 * lam ^ 2 + 16 * lam ^ 3 + 6 * lam ^ 4 := by
  rw [demandPoly_of_count (l := [1, 6, 15, 16, 6, 0, 0, 0]) (by decide +kernel)]
  show ofInt 1 + lam * (ofInt 6 + lam * (ofInt 15 + lam * (ofInt 16 + lam * (ofInt 6 + lam *
    (ofInt 0 + lam * (ofInt 0 + lam * (ofInt 0 + lam * 0))))))) = _
  ring_in [lam]

theorem G8_indep (lam : K) :
    IndepPolyFull G8 lam = 1 + 8 * lam + 20 * lam ^ 2 + 16 * lam ^ 3 := by
  rw [indepFull_of_count (l := [1, 8, 20, 16, 0, 0, 0, 0]) (by decide +kernel)]
  show ofInt 1 + lam * (ofInt 8 + lam * (ofInt 20 + lam * (ofInt 16 + lam * (ofInt 0 + lam *
    (ofInt 0 + lam * (ofInt 0 + lam * (ofInt 0 + lam * 0))))))) = _
  ring_in [lam]

/-- **The obstruction** `K_4(2,2,2,2) ⊎ 2 K_2(1,3)`: `S = 0` and `F - I` is the critical cubic. -/
theorem necessity_obstruction_K4_2K2 (lam : K) :
    posCapSum G8 r8 = 4 ∧ negCapSum G8 r8 = 4 ∧
    DemandAdmissPoly G8 r8 lam - IndepPolyFull G8 lam = lam * (6 * lam ^ 3 - 5 * lam - 2) := by
  refine ⟨G8_caps.1, G8_caps.2, ?_⟩
  rw [G8_demand, G8_indep]; ring_in [lam]

/-- If `S ≤ 0` always forces `F ≤ I`, then the critical cubic holds. No root is assumed. -/
theorem necessity_of_universal (hl : 0 < lam)
    (h : ∀ (n : Nat) (G : SimpleGraph n) (r : Fin n → Fin 4), posCapSum G r ≤ negCapSum G r →
      DemandAdmissPoly G r lam ≤ IndepPolyFull G lam) : 6 * lam ^ 3 ≤ 5 * lam + 2 := by
  obtain ⟨hp, hn, e⟩ := necessity_obstruction_K4_2K2 lam
  have h1 := h 8 G8 r8 (by rw [hp, hn]; exact Nat.le_refl 4)
  refine le_of_mul_le_mul_left hl (le_cert h1 ?_)
  have e2 : IndepPolyFull G8 lam - DemandAdmissPoly G8 r8 lam =
      -(DemandAdmissPoly G8 r8 lam - IndepPolyFull G8 lam) := by
    ring_in [IndepPolyFull G8 lam, DemandAdmissPoly G8 r8 lam]
  rw [e2, e]; ring_in [lam]

/-- **The exact fugacity phase boundary**, in every ordered field containing the rate `t`. -/
theorem fugacity_phase_boundary_iff (hl : 0 < lam) (ht : 0 < t) (hm : IsMinRate lam t) :
    (∀ (n : Nat) (G : SimpleGraph n) (r : Fin n → Fin 4), posCapSum G r ≤ negCapSum G r →
      DemandAdmissPoly G r lam ≤ IndepPolyFull G lam) ↔ 6 * lam ^ 3 ≤ 5 * lam + 2 := by
  refine ⟨necessity_of_universal hl, fun hc n G r hS => ?_⟩
  have h1 := universal_potential hl ht hm hc G r
  have hge : 1 ≤ t := by
    rcases hm with ⟨h, h2⟩ | ⟨h, h3⟩
    · exact (localScalars_cube hl ht h h2).one_le
    · exact (localScalars_sqrt hl ht h hc).one_le
  have hI : 0 ≤ IndepPolyFull G lam := indepPoly_nonneg (le_of_lt hl) _
  refine le_of_mul_le_mul_left (pow_pos ht (negCapSum G r)) ?_
  rw [mul_comm]
  exact le_tr h1 (mul_le_right hI (pow_mono hge hS))

/-! ### Rational bracket of the critical fugacity -/

/-- `q ^ 4 * F(G8)` at `lam = p / q`. -/
def allowed (p q : Nat) : Nat := (q ^ 2 + 4 * p * q + 6 * p ^ 2) * (q + p) ^ 2
/-- `q ^ 4 * I(G8)` at `lam = p / q`. -/
def independent (p q : Nat) : Nat := q * (q + 4 * p) * (q + 2 * p) ^ 2

/-- The critical fugacity lies strictly between `1.069983` and `1.069984`. -/
theorem critical_fugacity_bracket :
    allowed 1069983 1000000 < independent 1069983 1000000 ∧
    independent 1069984 1000000 < allowed 1069984 1000000 := by decide +kernel

/-- The integers in the bracket are the cleared polynomials of `G8`. -/
theorem bracket_meaning {p q : Nat} (h : ofNat q * lam = ofNat p) :
    (ofNat (allowed p q) : K) = ofNat q ^ 4 * DemandAdmissPoly G8 r8 lam ∧
    (ofNat (independent p q) : K) = ofNat q ^ 4 * IndepPolyFull G8 lam := by
  have hsq : ∀ m : Nat, (ofNat (m ^ 2) : K) = ofNat m * ofNat m := fun m => by
    rw [Nat.pow_two, ofNat_mul]
  rw [G8_demand, G8_indep, allowed, independent]
  simp only [ofNat_mul, ofNat_add, hsq, ← h]
  exact ⟨by ring_in [(ofNat q : K), lam], by ring_in [(ofNat q : K), lam]⟩

/-! ### Both branches are needed -/

theorem K1_caps : posCapSum (completeGraph 1) (fun _ => 3) = 0 ∧
    negCapSum (completeGraph 1) (fun _ => 3) = 3 := by decide +kernel

/-- At `lam = 1/2` the square-root rate fails on a single vertex of demand three. -/
theorem two_branch_necessity_half (ht : 0 < t)
    (h : t ^ 2 * (1 + 1 / 2) = 1 + 2 * (1 / 2)) :
    ((3 : K) / 2) ^ 2 < (4 / 3) ^ 3 ∧
    ¬ DemandAdmissPoly (completeGraph 1) (fun _ => 3) (1 / 2 : K) *
        t ^ negCapSum (completeGraph 1) (fun _ => 3) ≤
      t ^ posCapSum (completeGraph 1) (fun _ => 3) * IndepPolyFull (completeGraph 1) (1 / 2) := by
  have two : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel _ (ne_of_gt (ofNat_pos (n := 2) (by decide)))
  have three : (3 : K) * 3⁻¹ = 1 := mul_inv_cancel _ (ne_of_gt (ofNat_pos (n := 3) (by decide)))
  simp only [div_def] at *
  constructor
  · refine lt_of_not_le fun q => ?_
    have h1 := mul_le_left (ofNat_nonneg (K := K) 108) q
    have e1 : (ofNat 108 : K) * (4 * 3⁻¹) ^ 3 = 256 * (3 * 3⁻¹) ^ 3 := by ring_in [(3 : K)⁻¹]
    have e2 : (ofNat 108 : K) * (3 * 2⁻¹) ^ 2 = 243 * (2 * 2⁻¹) ^ 2 := by ring_in [(2 : K)⁻¹]
    rw [e1, e2, two, three] at h1
    exact not_le_of_lt (ofNat_lt (K := K) (m := 243) (n := 256) (by decide))
      (le_cert h1 (by ring_in []))
  · intro q
    rw [K1_caps.1, K1_caps.2, demandPoly_of_count (l := [1]) (by decide +kernel),
      indepFull_of_count (l := [1, 1]) (by decide +kernel)] at q
    have q : (ofInt 1 + 1 * 2⁻¹ * 0) * t ^ 3 ≤
      1 * (ofInt 1 + 1 * 2⁻¹ * (ofInt 1 + 1 * 2⁻¹ * 0)) := q
    generalize (2 : K)⁻¹ = a at *
    have ha : a = 1 - a := by
      apply eq_of_sub_eq_zero
      have e : a - (1 - a) = 2 * a - 1 := by ring_in [a]
      rw [e, two, sub_self]
    have h2 : 2 * t ^ 3 ≤ 3 := by
      refine le_cert (mul_le_left (ofNat_nonneg (K := K) 2) q) ?_
      have e : ofNat 2 * (1 * (ofInt 1 + 1 * a * (ofInt 1 + 1 * a * 0))) -
          ofNat 2 * ((ofInt 1 + 1 * a * 0) * t ^ 3) =
          2 + 2 * a - 2 * t ^ 3 := by ring_in [a, t]
      rw [e, two]; ring_in [t]
    have h3 : 3 * t ^ 2 = 4 := by
      have e1 : 2 * (t ^ 2 * (1 + 1 * a)) = 2 * t ^ 2 + (2 * a) * t ^ 2 := by ring_in [a, t]
      have e2 : 2 * (1 + 2 * (1 * a)) = 2 + 2 * (2 * a) := by ring_in [a]
      rw [← h] at e2
      rw [e2, two] at e1
      have e3 : 3 * t ^ 2 - 4 = (2 * t ^ 2 + 1 * t ^ 2) - (2 + 2 * 1) := by ring_in [t]
      apply eq_of_sub_eq_zero
      rw [e3, ← e1, sub_self]
    have h4 := mul_le_mul h2 h2 (mul_nn (ofNat_nonneg 2) (pow_nonneg (le_of_lt ht) 3))
      (ofNat_nonneg 3)
    have h5 := mul_le_left (ofNat_nonneg (K := K) 27) h4
    have e4 : (ofNat 27 : K) * (2 * t ^ 3 * (2 * t ^ 3)) = 4 * (3 * t ^ 2) ^ 3 := by ring_in [t]
    rw [e4, h3] at h5
    exact not_le_of_lt (ofNat_lt (K := K) (m := 243) (n := 256) (by decide))
      (le_cert h5 (by ring_in []))

/-! ### The exact interval of bases at unit weight -/

theorem K4_caps : posCapSum (completeGraph 4) (fun _ => 2) = 4 ∧
    negCapSum (completeGraph 4) (fun _ => 2) = 0 := by decide +kernel

/-- Demands `(1, 3)` on an edge. -/
def r2 (v : Fin 2) : Fin 4 := if v.val = 0 then 1 else 3

theorem K2_caps : posCapSum (completeGraph 2) r2 = 0 ∧
    negCapSum (completeGraph 2) r2 = 2 := by decide +kernel

/-- **Exact unit-weight interval.** A positive `t` is a universal base at `lam = 1` if and only if
`5 t ^ 4 ≥ 11` and `2 t ^ 2 ≤ 3`. No root is assumed, so this holds in `ℚ` as well as in `ℝ`. -/
theorem unit_exchange_interval_iff (ht : 0 < t) :
    (∀ (n : Nat) (G : SimpleGraph n) (r : Fin n → Fin 4),
      DemandAdmissPoly G r (1 : K) * t ^ negCapSum G r ≤ t ^ posCapSum G r * IndepPolyFull G 1) ↔
    11 ≤ 5 * t ^ 4 ∧ 2 * t ^ 2 ≤ 3 := by
  constructor
  · intro h
    constructor
    · have h1 := h 4 (completeGraph 4) (fun _ => 2)
      rw [K4_caps.1, K4_caps.2, demandPoly_of_count (l := [1, 4, 6, 0]) (by decide +kernel),
        indepFull_of_count (l := [1, 4, 0, 0]) (by decide +kernel)] at h1
      have h1 : (ofInt 1 + 1 * (ofInt 4 + 1 * (ofInt 6 + 1 * (ofInt 0 + 1 * 0)))) *
          t ^ 0 ≤ t ^ 4 * (ofInt 1 + 1 * (ofInt 4 + 1 * (ofInt 0 + 1 * (ofInt 0 + 1 * 0)))) := h1
      exact le_cert h1 (by ring_in [t])
    · have h1 := h 2 (completeGraph 2) r2
      rw [K2_caps.1, K2_caps.2, demandPoly_of_count (l := [1, 1]) (by decide +kernel),
        indepFull_of_count (l := [1, 2]) (by decide +kernel)] at h1
      have h1 : (ofInt 1 + 1 * (ofInt 1 + 1 * 0)) * t ^ 2 ≤
          t ^ 0 * (ofInt 1 + 1 * (ofInt 2 + 1 * 0)) := h1
      exact le_cert h1 (by ring_in [t])
  · rintro ⟨h1, h2⟩ n G r
    exact reduction_to_fixed_caps (localScalars_unit ht h1 h2) (restoreScalars_unit ht h2) G r

end Taletskii
