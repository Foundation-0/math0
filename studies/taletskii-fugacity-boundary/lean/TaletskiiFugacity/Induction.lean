import TaletskiiFugacity.Graph

/-!
# The fixed-cap lemma

Strong induction on the number of active vertices. The pivot has the largest cap,
and the largest current degree among those. Caps never change under deletion.
-/

namespace Taletskii

universe u

open CommRing OrderedField

variable {K : Type u} [OrderedField K] {n : Nat}

/-- The bound to be proved on an active set. -/
def Bound (G : SimpleGraph n) (cap : Fin n → Nat) (lam t : K) (us : List (Fin n)) : Prop :=
  admissPoly G cap us lam ≤ t ^ capSum cap us * indepPoly G us lam

/-- A pivot `v`, its active neighbours `N`, the remaining vertices `R`, and the induction
hypothesis below the pivot. -/
structure Pivot (G : SimpleGraph n) (cap : Fin n → Nat) (lam t : K) (v : Fin n)
    (N R : List (Fin n)) : Prop where
  scal : LocalScalars lam t
  hN : ∀ s, s ∈ N → G.adj v s = true
  hR : ∀ b, b ∈ R → G.adj v b = false
  ih : ∀ us : List (Fin n), us.Sublist (N ++ R) → Bound G cap lam t us

variable {G : SimpleGraph n} {cap : Fin n → Nat} {lam t : K} {v : Fin n} {N R : List (Fin n)}

theorem bound_perm {A B : List (Fin n)} (h : A.Perm B) (hB : Bound G cap lam t B) :
    Bound G cap lam t A := by
  unfold Bound
  rw [admissPoly_perm h, indepPoly_perm h, capSum_perm h]; exact hB

theorem LocalScalars.lam_nonneg (S : LocalScalars lam t) : 0 ≤ lam := le_of_lt S.lam_pos
theorem LocalScalars.t_pos (S : LocalScalars lam t) : 0 < t := lt_of_lt_of_le zero_lt_one S.one_le
theorem LocalScalars.t_nonneg (S : LocalScalars lam t) : 0 ≤ t := le_of_lt S.t_pos

theorem Yv_nonneg (ht : 1 ≤ t) (c e : Nat) : 0 ≤ Yv t c e :=
  mul_nn (sub_nonneg (one_le_pow ht c)) (pow_nonneg (le_tr zero_le_one ht) e)

namespace Pivot

theorem indep_pivot (P : Pivot G cap lam t v N R) :
    indepPoly G (v :: (N ++ R)) lam = indepPoly G (N ++ R) lam + lam * indepPoly G R lam := by
  rw [indepPoly_cons]
  congr 3
  rw [resid, List.filter_append, filter_eq_nil, List.nil_append]
  · exact List.filter_eq_self.2 fun b hb => by rw [compat_one, P.hR b hb]; rfl
  · intro s hs
    rw [compat_one, P.hN s hs]; rfl

/-- Case `1 + lam ≤ t ^ c`: the deletion bound is enough. -/
theorem bound_del (P : Pivot G cap lam t v N R) (h : 1 + lam ≤ t ^ cap v) :
    Bound G cap lam t (v :: (N ++ R)) := by
  have hl := P.scal.lam_nonneg
  have hW := P.ih _ (List.Sublist.refl _)
  unfold Bound at *
  rw [admissPoly_cons, P.indep_pivot, capSum_cons, pow_add]
  have hT := pow_nonneg P.scal.t_nonneg (capSum cap (N ++ R))
  have h1 := presentPart_le (G := G) (cap := cap) hl v (N ++ R)
  have h0 := indepPoly_nonneg (G := G) hl (N ++ R)
  have hR0 := indepPoly_nonneg (G := G) hl R
  have hc := pow_nonneg P.scal.t_nonneg (cap v)
  generalize admissPoly G cap (N ++ R) lam = F at *
  generalize presentPart G cap lam v (N ++ R) = Fp at *
  generalize indepPoly G (N ++ R) lam = I0 at *
  generalize indepPoly G R lam = I1 at *
  generalize t ^ capSum cap (N ++ R) = T at *
  generalize t ^ cap v = X at *
  exact le_cert (add_le_add (add_le_add h1 (mul_le_left (one_add_nonneg hl) hW))
    (add_le_add (mul_le_right (mul_nn hT h0) h) (mul_nn (mul_nn hc hT) (mul_nn hl hR0))))
    (by ring_in [F, Fp, I0, I1, T, X, lam])

/-- Reduction of the induction step to inequality (1), cleared by `lam`. -/
theorem bound_of_present (P : Pivot G cap lam t v N R) {e : Nat} (he : e ≤ capSum cap N)
    (h : presentPart G cap lam v (N ++ R) ≤ t ^ capSum cap R *
      (lam * t ^ (cap v + e) * indepPoly G R lam + Yv t (cap v) e * indepPoly G (N ++ R) lam)) :
    Bound G cap lam t (v :: (N ++ R)) := by
  have hl := P.scal.lam_nonneg
  have hW := P.ih _ (List.Sublist.refl _)
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le he
  unfold Bound at *
  rw [admissPoly_cons, P.indep_pivot, capSum_cons, capSum_append, hg, pow_add, pow_add, pow_add]
  rw [capSum_append, hg, pow_add, pow_add] at hW
  rw [Yv, pow_add] at h
  have hE := one_le_pow P.scal.one_le g
  have hT := pow_nonneg P.scal.t_nonneg (capSum cap R)
  have hD := pow_nonneg P.scal.t_nonneg e
  have hc := one_le_pow P.scal.one_le (cap v)
  have h0 := indepPoly_nonneg (G := G) hl (N ++ R)
  have hR0 := indepPoly_nonneg (G := G) hl R
  generalize admissPoly G cap (N ++ R) lam = F at *
  generalize presentPart G cap lam v (N ++ R) = Fp at *
  generalize indepPoly G (N ++ R) lam = I0 at *
  generalize indepPoly G R lam = I1 at *
  generalize t ^ capSum cap R = T at *
  generalize t ^ cap v = X at *
  generalize t ^ e = D at *
  generalize t ^ g = E at *
  have hA : 0 ≤ T * (lam * (X * D) * I1 + (X - 1) * D * I0) :=
    mul_nn hT (add_nn (mul_nn (mul_nn hl (mul_nn (le_tr zero_le_one hc) hD)) hR0)
      (mul_nn (mul_nn (sub_nonneg hc) hD) h0))
  exact le_cert (add_le_add hW (add_le_add h (mul_nn hA (sub_nonneg hE))))
    (by ring_in [F, Fp, I0, I1, T, X, D, E, lam])

theorem ihR (P : Pivot G cap lam t v N R) {us : List (Fin n)} (h : us.Sublist R) :
    Bound G cap lam t us := P.ih us (h.trans (List.sublist_append_right N R))

/-- The induction hypothesis on a residual set, with the cap sum rounded up to that of `R`. -/
theorem resid_bound (P : Pivot G cap lam t v N R) (T : List (Fin n)) :
    admissPoly G cap (resid G T R) lam ≤ t ^ capSum cap R * indepPoly G (resid G T R) lam :=
  le_tr (P.ihR (resid_sublist T R)) (mul_le_right (indepPoly_nonneg P.scal.lam_nonneg _)
    (pow_mono P.scal.one_le (capSum_mono (resid_sublist T R))))

/-- `phi` for a set whose light part contains `T`. -/
theorem phi_bound (P : Pivot G cap lam t v N R) {S T : List (Fin n)} (hS : S.Sublist N)
    (hT : ∀ s, s ∈ T → s ∈ S ∧ cap s = 1) :
    phi G cap lam v R S ≤
      lam ^ (S.length + 1) * (t ^ capSum cap R * indepPoly G (resid G T R) lam) :=
  le_tr (phi_le P.scal.lam_nonneg (fun s hs => P.hN s (hS.subset hs)) hT)
    (mul_le_left (pow_nonneg P.scal.lam_nonneg _) (P.resid_bound T))

/-- The coarse neighbourhood bound `F_+ ≤ lam * W(d, c) * t ^ C(R) * I_1`. -/
theorem coarse_bound (P : Pivot G cap lam t v N R) :
    presentPart G cap lam v (N ++ R) ≤
      lam * (t ^ capSum cap R * indepPoly G R lam) * esum lam N.length (ind (cap v)) := by
  rw [presentPart_append, ← ssum_card, ← ssum_mul]
  refine ssum_le fun S hS => ?_
  by_cases hc : S.length ≤ cap v
  · have h := P.phi_bound hS (T := []) (by intro s hs; cases hs)
    rw [resid_nil] at h
    refine le_cert h ?_
    rw [ind, ite_eq_left hc, pow_succ]
    generalize t ^ capSum cap R = T
    generalize lam ^ S.length = X
    ring_in [phi G cap lam v R S, indepPoly G R lam, T, X, lam]
  · rw [phi_zero (fun s hs => P.hN s (hS.subset hs)) (Or.inl (Nat.lt_of_not_le hc)), ind,
      ite_eq_right hc, mul_zero, mul_zero]
    exact le_rfl

/-- The repaired inequality (2') closes the step. -/
theorem bound_coarse (P : Pivot G cap lam t v N R) {e : Nat} (he : e ≤ capSum cap N)
    (h : (1 + lam - t ^ cap v) * esum lam N.length (ind (cap v)) ≤ lam * t ^ (cap v + e)) :
    Bound G cap lam t (v :: (N ++ R)) := by
  cases le_total (1 + lam) (t ^ cap v) with
  | inl q => exact P.bound_del q
  | inr q =>
    refine P.bound_of_present (Nat.le_refl _) ?_
    have hl := P.scal.lam_nonneg
    have hW := P.ih _ (List.Sublist.refl _)
    have h1 := presentPart_le (G := G) (cap := cap) hl v (N ++ R)
    have h2 := P.coarse_bound
    have h3 : lam * t ^ (cap v + e) ≤ lam * t ^ (cap v + capSum cap N) :=
      mul_le_left hl (pow_mono P.scal.one_le (Nat.add_le_add_left he _))
    have h4 := le_tr h h3
    unfold Bound at hW
    rw [capSum_append, pow_add] at hW
    rw [Yv]
    have hT := pow_nonneg P.scal.t_nonneg (capSum cap R)
    have hc := one_le_pow P.scal.one_le (cap v)
    have hR0 := indepPoly_nonneg (G := G) hl R
    generalize admissPoly G cap (N ++ R) lam = F at *
    generalize presentPart G cap lam v (N ++ R) = Fp at *
    generalize indepPoly G (N ++ R) lam = I0 at *
    generalize indepPoly G R lam = I1 at *
    generalize t ^ capSum cap R = T at *
    generalize esum lam N.length (ind (cap v)) = W at *
    generalize t ^ (cap v + capSum cap N) = XD at *
    generalize t ^ cap v = X at *
    generalize t ^ capSum cap N = D at *
    have h5 := le_tr h1 (mul_le_left hl hW)
    refine le_of_mul_le_mul_left P.scal.lam_pos ?_
    exact le_cert (add_le_add (add_le_add (mul_le_left (sub_nonneg hc) h5)
      (mul_le_left (sub_nonneg q) h2)) (mul_le_left (mul_nn hl (mul_nn hT hR0)) h4))
      (by ring_in [F, Fp, I0, I1, T, W, XD, X, D, lam])

/-! ### The refined inequality (3) -/

/-- Net contribution of a chosen neighbour set. -/
def net (G : SimpleGraph n) (cap : Fin n → Nat) (lam t : K) (v : Fin n) (R : List (Fin n)) (Y : K)
    (S : List (Fin n)) : K :=
  phi G cap lam v R S + -(Y * t ^ capSum cap R) * psi G R lam S

theorem net_nonpos (P : Pivot G cap lam t v N R) {Y : K} (hY : 0 ≤ Y) {S : List (Fin n)}
    (hS : S.Sublist N)
    (h : cap v < S.length ∨ ∃ s s', s ∈ S ∧ s' ∈ S ∧ cap s = 1 ∧ G.adj s s' = true) :
    net G cap lam t v R Y S ≤ 0 := by
  rw [net, phi_zero (fun s hs => P.hN s (hS.subset hs)) h]
  have h1 := mul_nn (mul_nn hY (pow_nonneg P.scal.t_nonneg (capSum cap R)))
    (psi_nonneg (G := G) P.scal.lam_nonneg R S)
  generalize t ^ capSum cap R = T at *
  exact le_cert h1 (by ring_in [Y, T, psi G R lam S])

theorem present_eq_net (Y : K) :
    presentPart G cap lam v (N ++ R) =
      ssum N (net G cap lam t v R Y) + Y * t ^ capSum cap R * indepPoly G (N ++ R) lam := by
  unfold net
  rw [ssum_lin, ← presentPart_append, ← indepPoly_append]
  generalize t ^ capSum cap R = T
  ring_in [presentPart G cap lam v (N ++ R), Y, T, indepPoly G (N ++ R) lam]

theorem exists_adj_of_not_indep {T : List (Fin n)} (h : ¬ indep G T = true) :
    ∃ s s', s ∈ T ∧ s' ∈ T ∧ G.adj s s' = true := by
  have h1 : (T.any fun s => T.any fun s' => G.adj s s') = true := by
    cases e : (T.any fun s => T.any fun s' => G.adj s s') with
    | true => rfl
    | false =>
      exfalso; apply h; rw [indep_iff]; intro u hu w hw
      have h2 := List.any_eq_false.1 e u hu
      have h3 := List.any_eq_false.1 (Bool.eq_false_iff.2 h2) w hw
      exact Bool.eq_false_iff.2 h3
  obtain ⟨s, hs, h2⟩ := List.any_eq_true.1 h1
  obtain ⟨s', hs', h3⟩ := List.any_eq_true.1 h2
  exact ⟨s, s', hs, hs', h3⟩

/-- Pointwise bound behind (3). -/
theorem net_le {Lt H : List (Fin n)} (P : Pivot G cap lam t v (Lt ++ H) R) {Y kap : K}
    (hY : 0 ≤ Y) (hLt : ∀ s, s ∈ Lt → cap s = 1) (hYk : Y * kap ≤ lam) (hk0 : 0 ≤ kap) {D : Nat}
    (hk : kap = 0 ∨ (kap * (1 + lam) ^ D ≤ 1 ∧ ∀ w, w ∈ H → degIn G R w ≤ D))
    {T U : List (Fin n)} (hT : T.Sublist Lt) (hU : U.Sublist H) (hi : indep G T = true) :
    net G cap lam t v R Y (T ++ U) ≤
      lam ^ T.length * (t ^ capSum cap R * indepPoly G (resid G T R) lam) *
        (lam ^ U.length * mu lam Y kap (cap v) T.length U.length) := by
  have hl := P.scal.lam_nonneg
  have hTU : (T ++ U).Sublist (Lt ++ H) := hT.append hU
  have hTp := pow_nonneg P.scal.t_nonneg (capSum cap R)
  have hJ := indepPoly_nonneg (G := G) hl (resid G T R)
  have hlT := pow_nonneg hl T.length
  unfold mu
  by_cases hc : T.length + U.length ≤ cap v
  · rw [ite_eq_left hc]
    have h1 := P.phi_bound (T := T) hTU
      fun s hs => ⟨List.mem_append_left U hs, hLt s (hT.subset hs)⟩
    match U, hU, hTU, hc, h1 with
    | [], _, _, _, h1 =>
      rw [List.append_nil] at h1 ⊢
      rw [ite_eq_left (show ([] : List (Fin n)).length = 0 from rfl), net, psi, ite_eq_left hi]
      rw [pow_succ] at h1
      show _ ≤ _ * (1 * _)
      generalize t ^ capSum cap R = Tp at *
      generalize indepPoly G (resid G T R) lam = J at *
      generalize lam ^ T.length = X at *
      exact le_cert h1 (by ring_in [phi G cap lam v R T, Y, Tp, J, X, lam])
    | [w], hU, hTU, _, h1 =>
      have hwH : w ∈ H := hU.subset List.mem_cons_self
      rw [ite_eq_right (show ¬ [w].length = 0 from Nat.one_ne_zero),
        ite_eq_left (show [w].length = 1 from rfl)]
      rw [List.length_append, show T.length + [w].length + 1 = T.length + 1 + 1 from rfl,
        pow_succ, pow_succ] at h1
      by_cases hw : indep G (T ++ [w]) = true
      · -- a compatible heavy singleton earns its credit
        have h2 : kap * indepPoly G (resid G T R) lam ≤
            indepPoly G (resid G (T ++ [w]) R) lam := by
          rcases hk with hk | ⟨hk, hd⟩
          · rw [hk, zero_mul]; exact indepPoly_nonneg hl _
          · rw [resid_append]
            have h3 := indepPoly_le_resid (G := G) hl w (resid G T R) (d := D)
              (Nat.le_trans (degIn_mono (resid_sublist T R) w) (hd w hwH))
            have hJ2 := indepPoly_nonneg (G := G) hl (resid G [w] (resid G T R))
            generalize indepPoly G (resid G T R) lam = J at *
            generalize indepPoly G (resid G [w] (resid G T R)) lam = J2 at *
            generalize (1 + lam) ^ D = M at *
            exact le_cert (add_le_add (mul_le_left hk0 h3) (mul_le_right hJ2 hk))
              (by ring_in [kap, J, J2, M])
        rw [net, psi, ite_eq_left hw, List.length_append,
          show T.length + [w].length = T.length + 1 from rfl, pow_succ]
        show _ ≤ _ * (1 * lam * _)
        generalize t ^ capSum cap R = Tp at *
        generalize indepPoly G (resid G T R) lam = J at *
        generalize indepPoly G (resid G (T ++ [w]) R) lam = J2 at *
        generalize lam ^ T.length = X at *
        exact le_cert (add_le_add h1 (mul_le_left (mul_nn (mul_nn hY hTp) (mul_nn hlT hl)) h2))
          (by ring_in [phi G cap lam v R (T ++ [w]), Y, Tp, J, J2, X, lam, kap])
      · -- an incompatible heavy singleton is worth nothing
        obtain ⟨s, hs, hadj⟩ : ∃ s, s ∈ T ∧ G.adj s w = true := by
          obtain ⟨s, s', hs, hs', ha⟩ := exists_adj_of_not_indep hw
          rcases List.mem_append.1 hs with hs | hs <;> rcases List.mem_append.1 hs' with hs' | hs'
          · rw [indep_iff.1 hi s hs s' hs'] at ha; cases ha
          · rw [List.mem_singleton.1 hs'] at ha; exact ⟨s, hs, ha⟩
          · rw [List.mem_singleton.1 hs, G.symm] at ha; exact ⟨s', hs', ha⟩
          · rw [List.mem_singleton.1 hs, List.mem_singleton.1 hs', G.loopless] at ha; cases ha
        refine le_tr (P.net_nonpos hY hTU (Or.inr ⟨s, w, List.mem_append_left _ hs,
          List.mem_append_right _ List.mem_cons_self, hLt s (hT.subset hs), hadj⟩)) ?_
        exact mul_nn (mul_nn hlT (mul_nn hTp hJ)) (mul_nn (pow_nonneg hl _) (sub_nonneg hYk))
    | w :: w' :: U', _, _, _, h1 =>
      rw [ite_eq_right (show ¬ (w :: w' :: U').length = 0 from Nat.succ_ne_zero _),
        ite_eq_right (show ¬ (w :: w' :: U').length = 1 from fun q => by cases q)]
      have h2 := psi_nonneg (G := G) hl R (T ++ (w :: w' :: U'))
      rw [net]
      rw [List.length_append, pow_succ, pow_add] at h1
      generalize t ^ capSum cap R = Tp at *
      generalize indepPoly G (resid G T R) lam = J at *
      generalize lam ^ T.length = X at *
      generalize lam ^ (w :: w' :: U').length = Z at *
      generalize psi G R lam (T ++ (w :: w' :: U')) = Ps at *
      generalize phi G cap lam v R (T ++ (w :: w' :: U')) = Ph at *
      exact le_cert (add_le_add h1 (mul_nn (mul_nn hY hTp) h2))
        (by ring_in [Ph, Ps, Y, Tp, J, X, Z, lam])
  · rw [ite_eq_right hc, mul_zero, mul_zero]
    exact P.net_nonpos hY hTU (Or.inl (by rw [List.length_append]; omega))

/-- The refined inequality (3) closes the step. -/
theorem bound_refined {Lt H : List (Fin n)} (P : Pivot G cap lam t v (Lt ++ H) R)
    (hLt : ∀ s, s ∈ Lt → cap s = 1) (hcap : (Lt ++ H).length + H.length ≤ capSum cap (Lt ++ H))
    (hH : cap v = 2 → ∀ w, w ∈ H → degIn G R w ≤ (Lt ++ H).length - 1)
    (h : Refined lam t (cap v) (Lt ++ H).length H.length) :
    Bound G cap lam t (v :: (Lt ++ H ++ R)) := by
  obtain ⟨kap, M, hk0, hk, hYk, hM0, hM, hsum⟩ := h
  have hl := P.scal.lam_nonneg
  refine P.bound_of_present hcap ?_
  have hY := Yv_nonneg P.scal.one_le (cap v) ((Lt ++ H).length + H.length)
  rw [← Nat.add_assoc]
  generalize hYd : Yv t (cap v) ((Lt ++ H).length + H.length) = Y at *
  rw [present_eq_net (t := t) Y]
  have hTp := pow_nonneg P.scal.t_nonneg (capSum cap R)
  have hI := indepPoly_nonneg (G := G) hl R
  have hk' : kap = 0 ∨ (kap * (1 + lam) ^ ((Lt ++ H).length - 1) ≤ 1 ∧
      ∀ w, w ∈ H → degIn G R w ≤ (Lt ++ H).length - 1) := by
    rcases hk with ⟨h2, hk⟩ | hk
    · exact Or.inr ⟨hk, hH h2⟩
    · exact Or.inl hk
  have hlen : (Lt ++ H).length - H.length = Lt.length := by rw [List.length_append]; omega
  rw [hlen] at hsum
  have key : ssum (Lt ++ H) (net G cap lam t v R Y) ≤
      t ^ capSum cap R * indepPoly G R lam * esum lam Lt.length M := by
    rw [ssum_append, ← ssum_card, ← ssum_mul]
    refine ssum_le fun T hT => ?_
    by_cases hi : indep G T = true
    · have h1 : ssum H (fun U => net G cap lam t v R Y (T ++ U)) ≤
          lam ^ T.length * (t ^ capSum cap R * indepPoly G (resid G T R) lam) *
            esum lam H.length (mu lam Y kap (cap v) T.length) := by
        rw [← ssum_card, ← ssum_mul]
        exact ssum_le fun U hU => P.net_le hY hLt hYk hk0 hk' hT hU hi
      refine le_tr h1 ?_
      match T with
      | [] =>
        rw [resid_nil]
        show _ * _ * esum lam H.length (mu lam Y kap (cap v) 0) ≤ _ * (_ * M 0)
        rw [hM0]
        generalize esum lam H.length _ = E
        generalize t ^ capSum cap R = Tp
        generalize lam ^ ([] : List (Fin n)).length = X
        refine le_of_eq ?_
        ring_in [X, Tp, E, indepPoly G R lam]
      | s :: T' =>
        obtain ⟨hMn, hMl⟩ := hM T'.length
        have hJ0 := indepPoly_nonneg (G := G) hl (resid G (s :: T') R)
        have hJ1 := indepPoly_mono (G := G) hl (resid_sublist (G := G) (s :: T') R)
        have hX := pow_nonneg hl (s :: T').length
        show _ * _ * esum lam H.length (mu lam Y kap (cap v) (T'.length + 1))
          ≤ _ * (_ * M (T'.length + 1))
        generalize esum lam H.length (mu lam Y kap (cap v) (T'.length + 1)) = E at *
        generalize t ^ capSum cap R = Tp at *
        generalize lam ^ (s :: T').length = X at *
        generalize indepPoly G (resid G (s :: T') R) lam = J at *
        generalize indepPoly G R lam = I1 at *
        generalize M (T'.length + 1) = Ma at *
        exact le_cert (add_le_add (mul_le_left (mul_nn hX (mul_nn hTp hJ0)) hMl)
          (mul_le_left (mul_nn (mul_nn hX hTp) hMn) hJ1)) (by ring_in [X, Tp, J, E, Ma, I1])
    · obtain ⟨s, s', hs, hs', ha⟩ := exists_adj_of_not_indep hi
      have h1 : ssum H (fun U => net G cap lam t v R Y (T ++ U)) ≤ 0 :=
        ssum_nonpos fun U hU => P.net_nonpos hY (hT.append hU) (Or.inr ⟨s, s',
          List.mem_append_left U hs, List.mem_append_left U hs', hLt s (hT.subset hs), ha⟩)
      refine le_tr h1 (mul_nn (mul_nn hTp hI) (mul_nn (pow_nonneg hl _) ?_))
      match T with
      | [] => cases hs
      | _ :: T' => exact (hM T'.length).1
  have h2 := le_tr key (mul_le_left (mul_nn hTp hI) hsum)
  generalize (ssum (Lt ++ H) _ : K) = Z at *
  generalize t ^ (cap v + (Lt ++ H).length + H.length) = X at *
  generalize t ^ capSum cap R = Tp at *
  generalize indepPoly G R lam = I1 at *
  generalize indepPoly G (Lt ++ H ++ R) lam = I0 at *
  exact le_cert h2 (by ring_in [Z, X, Tp, I1, I0, Y, lam])

/-! ### Cap one -/

theorem esum_two (lam x : K) (m : Nat) :
    esum lam m (fun k => if k ≤ 1 then x else 0) = x * (1 + ofNat m * lam) := by
  induction m with
  | zero =>
    show (if 0 ≤ 1 then x else 0) = x * (1 + ofNat 0 * lam)
    rw [ite_eq_left (Nat.zero_le 1)]; ring_in [x, lam]
  | succ m ih =>
    have h1 : esum lam m (fun k => if k + 1 ≤ 1 then x else 0) = x := by
      clear ih
      induction m with
      | zero => exact ite_eq_left (Nat.le_refl 1)
      | succ m ih2 =>
        simp only [esum]
        rw [ih2, esum_congr (g := fun _ => 0) m fun k => ite_eq_right (by omega), esum_zero,
          mul_zero, add_zero]
    simp only [esum]
    rw [ih, h1, ofNat_succ]
    ring_in [x, lam, (ofNat m : K)]

/-- A complete component costs exactly the clique inequality. -/
theorem bound_clique (P : Pivot G cap lam t v N R) (hnd : (v :: N).Nodup)
    (hc : ∀ s, s ∈ v :: N → cap s = 1) (hlen : N.length ≤ 3)
    (hcl : ∀ s, s ∈ N → ∀ s', s' ∈ N → s ≠ s' → G.adj s s' = true)
    (hex : ∀ s, s ∈ N → ∀ b, b ∈ R → G.adj s b = false) :
    Bound G cap lam t (v :: (N ++ R)) := by
  have hl := P.scal.lam_nonneg
  have hcl' : ∀ s, s ∈ v :: N → ∀ s', s' ∈ v :: N → s ≠ s' → G.adj s s' = true := by
    intro s hs s' hs' hne
    rcases List.mem_cons.1 hs with e | hs <;> rcases List.mem_cons.1 hs' with e' | hs'
    · exact absurd (e.trans e'.symm) hne
    · rw [e]; exact P.hN s' hs'
    · rw [e', G.symm]; exact P.hN s hs
    · exact hcl s hs s' hs' hne
  have hno : ∀ m, m ∈ v :: N → ∀ b, b ∈ R → G.adj m b = false := by
    intro m hm b hb
    rcases List.mem_cons.1 hm with e | hm
    · rw [e]; exact P.hR b hb
    · exact hex m hm b hb
  have hF : admissPoly G cap (v :: N) lam ≤ esum lam (v :: N).length (ind 2) := by
    rw [admissPoly_eq, ← ssum_card]
    refine ssum_le fun S hS => ?_
    by_cases h2 : S.length ≤ 2
    · rw [ind, ite_eq_left h2, mul_one]
      unfold wt; split
      · exact le_rfl
      · exact pow_nonneg hl _
    · rw [ind, ite_eq_right h2, mul_zero]
      refine le_of_eq (wt_false fun q => ?_)
      match S, h2, hS with
      | [], h2, _ => exact h2 (Nat.zero_le 2)
      | [_], h2, _ => exact h2 (Nat.succ_le_succ (Nat.zero_le 1))
      | [_, _], h2, _ => exact h2 (Nat.le_refl 2)
      | a :: b :: e :: S, _, hS =>
        have hn := hnd.sublist hS
        have ha : a ∈ v :: N := hS.subset List.mem_cons_self
        have hb : b ∈ v :: N := hS.subset (List.mem_cons_of_mem _ List.mem_cons_self)
        have he : e ∈ v :: N :=
          hS.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hab : a ≠ b := (List.nodup_cons.1 hn).1 ∘ fun q => q ▸ List.mem_cons_self
        have hae : a ≠ e := (List.nodup_cons.1 hn).1 ∘ fun q =>
          q ▸ List.mem_cons_of_mem _ List.mem_cons_self
        have h3 := admiss_iff.1 q a List.mem_cons_self
        rw [degIn_cons, degIn_cons, degIn_cons, ite_eq_left (hcl' a ha b hb hab),
          ite_eq_left (hcl' a ha e he hae), hc a ha] at h3
        omega
  have hI : esum lam (v :: N).length (ind 1) ≤ indepPoly G (v :: N) lam := by
    rw [indepPoly_eq, ← ssum_card]
    refine ssum_le fun S _ => ?_
    match S with
    | [] => rw [wt_true indep_nil]; exact le_of_eq (mul_one _)
    | [a] => rw [wt_true (indep_single a)]; exact le_of_eq (mul_one _)
    | a :: b :: S =>
      rw [ind, ite_eq_right (show ¬ (a :: b :: S).length ≤ 1 from fun q => by cases q; contradiction),
        mul_zero]
      exact wt_nonneg _ hl _
  have hcs : capSum cap (v :: N) = (v :: N).length := by
    have : ∀ X : List (Fin n), (∀ s, s ∈ X → cap s = 1) → capSum cap X = X.length := by
      intro X
      induction X with
      | nil => exact fun _ => rfl
      | cons a X ih =>
        intro h
        rw [capSum_cons, h a List.mem_cons_self, ih fun s hs => h s (List.mem_cons_of_mem a hs),
          List.length_cons, Nat.add_comm]
    exact this _ hc
  have hq := P.scal.clique (v :: N).length (Nat.succ_pos _) (Nat.succ_le_succ hlen)
  have hRb := P.ihR (List.Sublist.refl R)
  unfold Bound at *
  rw [← List.cons_append, admissPoly_component hno, indepPoly_component hno, capSum_append, hcs,
    pow_add]
  have hT := pow_nonneg P.scal.t_nonneg (v :: N).length
  have h1 := le_tr hF (le_tr hq (mul_le_left hT hI))
  have h2 := mul_le_mul h1 hRb (admissPoly_nonneg hl R)
    (mul_nn hT (indepPoly_nonneg (G := G) hl _))
  refine le_cert h2 ?_
  generalize t ^ (v :: N).length = A
  generalize t ^ capSum cap R = B
  ring_in [A, B, indepPoly G (v :: N) lam, indepPoly G R lam, admissPoly G cap (v :: N) lam,
    admissPoly G cap R lam]

/-- Pointwise bounds at cap one, for the empty set. -/
theorem net_nil (P : Pivot G cap lam t v N R) {Y : K} :
    net G cap lam t v R Y [] ≤ (lam - Y) * (t ^ capSum cap R * indepPoly G R lam) := by
  have h1 := P.phi_bound (List.nil_sublist N) (T := []) (by intro s hs; cases hs)
  rw [resid_nil] at h1
  rw [net, psi, ite_eq_left indep_nil, resid_nil]
  refine le_cert h1 ?_
  show _ - (_ + _ * (1 * _)) = 1 * lam * _ - _
  generalize t ^ capSum cap R = T
  ring_in [phi G cap lam v R [], Y, T, lam, indepPoly G R lam]

/-- Pointwise bounds at cap one, for a single neighbour. -/
theorem net_single (P : Pivot G cap lam t v N R) {Y : K} {x : Fin n} (hx : x ∈ N)
    (hcx : cap x = 1) : net G cap lam t v R Y [x] ≤
      lam * ((lam - Y) * (t ^ capSum cap R * indepPoly G (resid G [x] R) lam)) := by
  have h1 := P.phi_bound (List.singleton_sublist.2 hx) (T := [x])
    (by intro s hs; exact ⟨hs, by rw [List.mem_singleton.1 hs]; exact hcx⟩)
  rw [net, psi, ite_eq_left (indep_single x)]
  refine le_cert h1 ?_
  show _ - (_ + _ * (1 * lam * _)) = 1 * lam * lam * _ - _
  generalize t ^ capSum cap R = T
  ring_in [phi G cap lam v R [x], Y, T, lam, indepPoly G (resid G [x] R) lam]

theorem net_two (P : Pivot G cap lam t v N R) (hv : cap v = 1) {Y : K} (hY : 0 ≤ Y) {a b : Fin n}
    {S : List (Fin n)} (hS : (a :: b :: S).Sublist N) : net G cap lam t v R Y (a :: b :: S) ≤ 0 :=
  P.net_nonpos hY hS (Or.inl (by rw [hv]; exact Nat.succ_lt_succ (Nat.succ_pos _)))

/-- Summed bound over a set of unit-cap neighbours, when `Y ≤ lam`. -/
theorem net_sum (P : Pivot G cap lam t v N R) (hv : cap v = 1) (hc : ∀ s, s ∈ N → cap s = 1)
    {Y : K} (hY : 0 ≤ Y) {N' : List (Fin n)} (hN' : N'.Sublist N)
    (hJ : ∀ x, x ∈ N' → (lam - Y) * (t ^ capSum cap R * indepPoly G (resid G [x] R) lam)
      ≤ (lam - Y) * (t ^ capSum cap R * indepPoly G R lam)) :
    ssum N' (net G cap lam t v R Y) ≤
      (lam - Y) * (t ^ capSum cap R * indepPoly G R lam) * (1 + ofNat N'.length * lam) := by
  rw [← esum_two, ← ssum_card]
  refine ssum_le fun S hS => ?_
  match S, hS with
  | [], _ =>
    refine le_tr P.net_nil (le_of_eq ?_)
    rw [ite_eq_left (show ([] : List (Fin n)).length ≤ 1 from Nat.zero_le 1)]
    exact (one_mul _).symm
  | [x], hS =>
    have hx := hS.subset List.mem_cons_self
    refine le_tr (P.net_single (hN'.subset hx) (hc x (hN'.subset hx)))
      (le_tr (mul_le_left P.scal.lam_nonneg (hJ x hx)) (le_of_eq ?_))
    rw [ite_eq_left (show [x].length ≤ 1 from Nat.le_refl 1)]
    show _ = 1 * lam * _
    rw [one_mul]
  | a :: b :: S, hS =>
    rw [ite_eq_right (show ¬ (a :: b :: S).length ≤ 1 from fun q => by cases q; contradiction),
      mul_zero]
    exact P.net_two hv hY (hS.trans hN')

theorem unit_capSum {X : List (Fin n)} (h : ∀ s, s ∈ X → cap s = 1) : capSum cap X = X.length := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    rw [capSum_cons, h a List.mem_cons_self, ih fun s hs => h s (List.mem_cons_of_mem a hs),
      List.length_cons, Nat.add_comm]

/-- Cap one, no edge leaves the closed neighbourhood, and two neighbours are not adjacent. -/
theorem bound_noexit {a b : Fin n} {N' : List (Fin n)}
    (P : Pivot G cap lam t v (a :: b :: N') R) (hv : cap v = 1)
    (hc : ∀ s, s ∈ a :: b :: N' → cap s = 1) (hd : N'.length ≤ 1) (hab : G.adj a b = false)
    (hex : ∀ s, s ∈ a :: b :: N' → ∀ w, w ∈ R → G.adj s w = false) :
    Bound G cap lam t (v :: (a :: b :: N' ++ R)) := by
  have hl := P.scal.lam_nonneg
  refine P.bound_of_present (e := (a :: b :: N').length)
    (Nat.le_of_eq (unit_capSum hc).symm) ?_
  have hsc := P.scal.noexit (a :: b :: N').length (by simp only [List.length_cons]; omega)
  have hY := Yv_nonneg P.scal.one_le 1 (a :: b :: N').length
  rw [hv, Nat.add_comm 1]
  generalize Yv t 1 (a :: b :: N').length = Y at *
  rw [present_eq_net (t := t) Y]
  have hres : ∀ x, x ∈ a :: b :: N' → resid G [x] R = R := fun x hx =>
    resid_eq_self fun s hs w hw => by rw [List.mem_singleton.1 hs]; exact hex x hx w hw
  have hbN : (b :: N').Sublist (a :: b :: N') := List.sublist_cons_self a _
  have h1 := P.net_sum hv hc hY hbN fun x hx => by
    rw [hres x (hbN.subset hx)]; exact le_rfl
  have h2 := P.net_single (Y := Y) (x := a) List.mem_cons_self (hc a List.mem_cons_self)
  rw [hres a List.mem_cons_self] at h2
  have hsubab : [a, b].Sublist (a :: b :: N') :=
    ((List.nil_sublist N').cons_cons b).cons_cons a
  have hi : indep G [a, b] = true := by
    rw [show [a, b] = [a] ++ [b] from rfl]
    refine indep_append.2 ⟨indep_single a, indep_single b, fun s hs w hw => ?_⟩
    rw [List.mem_singleton.1 hs, List.mem_singleton.1 hw]; exact hab
  have h3 : net G cap lam t v R Y [a, b] =
      -(Y * (lam * lam) * (t ^ capSum cap R * indepPoly G R lam)) := by
    rw [net, phi_zero (fun s hs => P.hN s (hsubab.subset hs))
      (Or.inl (by rw [hv]; exact Nat.lt_succ_self 1)), psi, ite_eq_left hi,
      resid_eq_self fun s hs => hex s (hsubab.subset hs)]
    show 0 + _ * (1 * lam * lam * _) = _
    generalize t ^ capSum cap R = T
    ring_in [Y, T, lam, indepPoly G R lam]
  have h4 : ssum N' (fun A => net G cap lam t v R Y (a :: A)) ≤ net G cap lam t v R Y [a] :=
    ssum_le_nil fun A hA hne => by
      match A, hA, hne with
      | [], _, hne => exact absurd rfl hne
      | x :: A, hA, _ => exact P.net_two hv hY ((hA.cons b).cons_cons a)
  have h5 : ssum N' (fun A => net G cap lam t v R Y (a :: b :: A)) ≤ net G cap lam t v R Y [a, b] :=
    ssum_le_nil fun A hA _ => P.net_two hv hY ((hA.cons_cons b).cons_cons a)
  have hTI := mul_nn (pow_nonneg P.scal.t_nonneg (capSum cap R)) (indepPoly_nonneg (G := G) hl R)
  have hsum := add_le_add h1 (add_le_add (le_tr h4 h2) (le_tr h5 (le_of_eq h3)))
  have hs := mul_le_left hTI hsc
  have e1 : ssum (a :: b :: N') (net G cap lam t v R Y) =
      ssum (b :: N') (net G cap lam t v R Y) +
        (ssum N' (fun A => net G cap lam t v R Y (a :: A)) +
         ssum N' (fun A => net G cap lam t v R Y (a :: b :: A))) := rfl
  rw [e1]
  rw [show (ofNat (a :: b :: N').length : K) = ofNat (b :: N').length + 1 from ofNat_succ _] at hs
  generalize (ssum (b :: N') _ : K) = S1 at *
  generalize (ssum N' _ : K) = S2 at *
  generalize (ssum N' _ : K) = S3 at *
  generalize t ^ ((a :: b :: N').length + 1) = X at *
  generalize (ofNat (b :: N').length : K) = M at *
  generalize t ^ capSum cap R = T at *
  generalize indepPoly G R lam = I1 at *
  generalize indepPoly G _ lam = I0 at *
  exact le_cert (add_le_add hsum hs) (by ring_in [S1, S2, S3, X, M, T, I1, I0, Y, lam])

/-- Cap one, and the neighbour `a` has a neighbour `w` outside the closed neighbourhood. -/
theorem bound_exit {a w : Fin n} {N' : List (Fin n)} (P : Pivot G cap lam t v (a :: N') R)
    (hv : cap v = 1) (hc : ∀ s, s ∈ a :: N' → cap s = 1) (hw : w ∈ R) (hcw : 1 ≤ cap w)
    (haw : G.adj a w = true) (hd : N'.length = 1 ∨ N'.length = 2)
    (hdw : degIn G R w ≤ N'.length) : Bound G cap lam t (v :: (a :: N' ++ R)) := by
  have hl := P.scal.lam_nonneg
  refine P.bound_of_present (e := (a :: N').length) (Nat.le_of_eq (unit_capSum hc).symm) ?_
  have hd' : (a :: N').length = 2 ∨ (a :: N').length = 3 := by
    simp only [List.length_cons]; omega
  have hs1 := P.scal.exit_nonneg _ hd'
  have hm0 : 0 < 1 + lam := add_pos_of_pos_of_nonneg zero_lt_one hl
  have hs2 := P.scal.exit_ratio _ hd' _ (inv_pow_mul hm0 _)
  have hkp := le_of_lt (inv_pos (pow_pos hm0 ((a :: N').length - 1)))
  have hkm := inv_pow_mul hm0 ((a :: N').length - 1)
  have hY := Yv_nonneg P.scal.one_le 1 (a :: N').length
  have hslack : exitSlack lam t (a :: N').length = lam * t ^ ((a :: N').length + 1)
    - (lam - Yv t 1 (a :: N').length) * (1 + ofNat N'.length * lam) := rfl
  rw [hv, Nat.add_comm 1]
  generalize Yv t 1 (a :: N').length = Y at *
  rw [present_eq_net (t := t) Y]
  have hT := pow_nonneg P.scal.t_nonneg (capSum cap R)
  have hI := indepPoly_nonneg (G := G) hl R
  have hJa := indepPoly_nonneg (G := G) hl (resid G [a] R)
  have hX := pow_nonneg P.scal.t_nonneg ((a :: N').length + 1)
  have key : ssum (a :: N') (net G cap lam t v R Y) ≤
      lam * t ^ ((a :: N').length + 1) * (t ^ capSum cap R * indepPoly G R lam) := by
    cases le_total lam Y with
    | inl q =>
      have hneg : ∀ J : K, 0 ≤ J → (lam - Y) * (t ^ capSum cap R * J) ≤ 0 := fun J hJ => by
        have := mul_nn (sub_nonneg q) (mul_nn hT hJ)
        generalize t ^ capSum cap R = T at *
        exact le_cert this (by ring_in [lam, Y, T, J])
      refine le_tr (ssum_nonpos fun S hS => ?_) (mul_nn (mul_nn hl hX) (mul_nn hT hI))
      match S, hS with
      | [], _ => exact le_tr P.net_nil (hneg _ hI)
      | [x], hS =>
        have hx := hS.subset List.mem_cons_self
        refine le_tr (P.net_single hx (hc x hx)) ?_
        have := mul_le_left hl (hneg _ (indepPoly_nonneg (G := G) hl (resid G [x] R)))
        rwa [mul_zero] at this
      | x :: y :: S, hS => exact P.net_two hv hY hS
    | inr q =>
      have hsub : N'.Sublist (a :: N') := List.sublist_cons_self a N'
      have h1 := P.net_sum hv hc hY hsub fun x _ => mul_le_left (sub_nonneg q)
        (mul_le_left hT (indepPoly_mono hl (resid_sublist [x] R)))
      have h2 : ssum N' (fun A => net G cap lam t v R Y (a :: A)) ≤ net G cap lam t v R Y [a] :=
        ssum_le_nil fun A hA hne => by
          match A, hA, hne with
          | [], _, hne => exact absurd rfl hne
          | x :: A, hA, _ => exact P.net_two hv hY (hA.cons_cons a)
      -- the exterior neighbour `w` is removed, which saves a factor `t`
      have h3 : t * admissPoly G cap (resid G [a] R) lam ≤
          t ^ capSum cap R * indepPoly G (resid G [a] R) lam := by
        obtain ⟨R', hR'⟩ := exists_perm_cons hw
        have hle : capSum cap (resid G [a] R) + 1 ≤ capSum cap R := by
          have e1 : (resid G [a] R).Perm (resid G [a] R') := by
            have := hR'.filter (compat G [a])
            rwa [List.filter_cons_of_neg] at this
            rw [compat_one, haw]; exact Bool.false_ne_true
          rw [capSum_perm e1, capSum_perm hR', capSum_cons]
          have := capSum_mono (cap := cap) (resid_sublist (G := G) [a] R')
          omega
        have hb := P.ihR (resid_sublist (G := G) [a] R)
        unfold Bound at hb
        have hp := pow_mono P.scal.one_le hle
        rw [pow_succ] at hp
        generalize t ^ capSum cap R = T at *
        generalize t ^ capSum cap (resid G [a] R) = T' at *
        generalize admissPoly G cap (resid G [a] R) lam = F at *
        generalize indepPoly G (resid G [a] R) lam = J at *
        exact le_cert (add_le_add (mul_le_left P.scal.t_nonneg hb) (mul_le_right hJa hp))
          (by ring_in [t, F, T, T', J])
      have ha1 : a ∈ a :: N' := List.mem_cons_self
      have h4 : phi G cap lam v R [a] ≤ lam * lam * admissPoly G cap (resid G [a] R) lam := by
        have := phi_le (G := G) (cap := cap) (R := R) (v := v) (S := [a]) (T := [a]) hl
          (fun s hs => by rw [List.mem_singleton.1 hs]; exact P.hN a ha1)
          (fun s hs => ⟨hs, by rw [List.mem_singleton.1 hs]; exact hc a ha1⟩)
        refine le_tr this (le_of_eq ?_)
        show 1 * lam * lam * _ = _
        rw [one_mul]
      have h5 : t * net G cap lam t v R Y [a] ≤ lam * (lam - t * Y) *
          (t ^ capSum cap R * indepPoly G (resid G [a] R) lam) := by
        rw [net, psi, ite_eq_left (indep_single a)]
        show _ * (_ + _ * (1 * lam * _)) ≤ _
        generalize t ^ capSum cap R = T at *
        generalize admissPoly G cap (resid G [a] R) lam = F at *
        generalize indepPoly G (resid G [a] R) lam = J at *
        exact le_cert (add_le_add (mul_le_left P.scal.t_nonneg h4)
          (mul_le_left (mul_nn hl hl) h3))
          (by ring_in [t, F, T, J, Y, lam, phi G cap lam v R [a]])
      have h6 := exterior_ratio (G := G) hl hw haw hdw
      rw [show N'.length = (a :: N').length - 1 from rfl] at h6
      have h7 : (1 + lam * ((1 + lam) ^ ((a :: N').length - 1))⁻¹) *
          indepPoly G (resid G [a] R) lam ≤ indepPoly G R lam := by
        have := mul_le_left hkp h6
        generalize indepPoly G (resid G [a] R) lam = J at *
        generalize indepPoly G R lam = I1 at *
        generalize ((1 + lam) ^ ((a :: N').length - 1))⁻¹ = k at *
        generalize (1 + lam) ^ ((a :: N').length - 1) = D at *
        have e1 : k * ((D + lam) * J) = (k * D + lam * k) * J := by ring_in [k, D, lam, J]
        have e2 : k * (D * I1) = k * D * I1 := by ring_in [k, D, I1]
        rwa [e1, e2, hkm, one_mul] at this
      -- the last term is absorbed by the slack
      have h8 : net G cap lam t v R Y [a] ≤
          exitSlack lam t (a :: N').length * (t ^ capSum cap R * indepPoly G R lam) := by
        refine le_of_mul_le_mul_left P.scal.t_pos (le_tr h5 ?_)
        generalize ((1 + lam) ^ ((a :: N').length - 1))⁻¹ = k at *
        generalize exitSlack lam t (a :: N').length = E at *
        generalize t ^ capSum cap R = T at *
        generalize indepPoly G (resid G [a] R) lam = J at *
        generalize indepPoly G R lam = I1 at *
        exact le_cert (add_le_add (mul_le_right (mul_nn hT hJa) hs2)
          (mul_le_left (mul_nn (mul_nn hs1 P.scal.t_nonneg) hT) h7))
          (by ring_in [t, E, T, J, I1, k, Y, lam])
      rw [hslack] at h8
      have e1 : ssum (a :: N') (net G cap lam t v R Y) = ssum N' (net G cap lam t v R Y) +
        ssum N' (fun A => net G cap lam t v R Y (a :: A)) := rfl
      rw [e1]
      refine le_cert (add_le_add h1 (le_tr h2 h8)) ?_
      generalize (ssum N' _ : K) = S1
      generalize (ssum N' _ : K) = S2
      generalize t ^ ((a :: N').length + 1) = X
      generalize (ofNat N'.length : K) = M
      generalize t ^ capSum cap R = T
      ring_in [S1, S2, X, M, T, indepPoly G R lam, Y, lam]
  generalize (ssum (a :: N') _ : K) = Z at *
  generalize t ^ ((a :: N').length + 1) = X at *
  generalize t ^ capSum cap R = T at *
  exact le_cert key (by ring_in [Z, X, T, indepPoly G R lam, indepPoly G (a :: N' ++ R) lam, Y, lam])

end Pivot

/-! ### The induction -/

theorem exists_max (f : Fin n → Nat) {l : List (Fin n)} (h : l ≠ []) :
    ∃ v, v ∈ l ∧ ∀ u, u ∈ l → f u ≤ f v := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    by_cases hl : l = []
    · subst hl
      exact ⟨a, List.mem_cons_self, fun u hu => by rw [List.mem_singleton.1 hu]; exact Nat.le_refl _⟩
    · obtain ⟨v, hv, hm⟩ := ih hl
      by_cases hav : f a ≤ f v
      · refine ⟨v, List.mem_cons_of_mem a hv, fun u hu => ?_⟩
        rcases List.mem_cons.1 hu with e | hu
        · rw [e]; exact hav
        · exact hm u hu
      · refine ⟨a, List.mem_cons_self, fun u hu => ?_⟩
        rcases List.mem_cons.1 hu with e | hu
        · rw [e]; exact Nat.le_refl _
        · have := hm u hu; omega

/-- A pivot of largest cap, and of largest degree among those. -/
theorem exists_pivot (G : SimpleGraph n) (cap : Fin n → Nat) {vs : List (Fin n)} (h : vs ≠ []) :
    ∃ v, v ∈ vs ∧ (∀ u, u ∈ vs → cap u ≤ cap v) ∧
      ∀ u, u ∈ vs → cap u = cap v → degIn G vs u ≤ degIn G vs v := by
  obtain ⟨v0, hv0, hm⟩ := exists_max cap h
  have hne : vs.filter (fun u => decide (cap u = cap v0)) ≠ [] := by
    intro q
    have : v0 ∈ vs.filter (fun u => decide (cap u = cap v0)) := List.mem_filter.2 ⟨hv0, decide_eq_true rfl⟩
    rw [q] at this; cases this
  obtain ⟨v, hv, hd⟩ := exists_max (degIn G vs) hne
  obtain ⟨hv1, hv2⟩ := List.mem_filter.1 hv
  have hv2 : cap v = cap v0 := of_decide_eq_true hv2
  refine ⟨v, hv1, fun u hu => by rw [hv2]; exact hm u hu, fun u hu hc => ?_⟩
  exact hd u (List.mem_filter.2 ⟨hu, decide_eq_true (hc.trans hv2)⟩)

theorem Pivot.bound_row {Lt H : List (Fin n)} (P : Pivot G cap lam t v (Lt ++ H) R)
    (hLt : ∀ s, s ∈ Lt → cap s = 1) (hcap : (Lt ++ H).length + H.length ≤ capSum cap (Lt ++ H))
    (hH : cap v = 2 → ∀ w, w ∈ H → degIn G R w ≤ (Lt ++ H).length - 1)
    (h : RowOK lam t (cap v) (Lt ++ H).length H.length) :
    Bound G cap lam t (v :: (Lt ++ H ++ R)) := by
  rcases h with h | h | h
  · exact P.bound_del h
  · exact P.bound_coarse hcap (by rw [← Nat.add_assoc]; exact h)
  · exact P.bound_refined hLt hcap hH h

/-- One induction step. -/
theorem fixed_cap_step (S : LocalScalars lam t) (G : SimpleGraph n) (cap : Fin n → Nat)
    (vs : List (Fin n)) (hne : vs ≠ []) (hnd : vs.Nodup)
    (hinv : ∀ v, v ∈ vs → 1 ≤ cap v ∧ degIn G vs v ≤ cap v + 3)
    (ih : ∀ us : List (Fin n), us.length < vs.length → us.Nodup →
      (∀ v, v ∈ us → 1 ≤ cap v ∧ degIn G us v ≤ cap v + 3) → Bound G cap lam t us) :
    Bound G cap lam t vs := by
  obtain ⟨v, hv, hmax, hdeg⟩ := exists_pivot G cap hne
  -- every presentation of `vs` around `v` is a pivot
  have mk : ∀ N R : List (Fin n), vs.Perm (v :: (N ++ R)) → (∀ s, s ∈ N → G.adj v s = true) →
      (∀ b, b ∈ R → G.adj v b = false) → Pivot G cap lam t v N R := by
    intro N R hp hN hR
    refine ⟨S, hN, hR, fun us hus => ?_⟩
    have hus' : us.Sublist (v :: (N ++ R)) := hus.cons v
    refine ih us ?_ ((hp.nodup_iff.1 hnd).sublist hus') fun u hu => ?_
    · rw [hp.length_eq, List.length_cons]; exact Nat.lt_succ_of_le hus.length_le
    · have h1 := hinv u (hp.mem_iff.2 (hus'.subset hu))
      have h2 := degIn_mono (G := G) hus' u
      rw [degIn_perm hp] at h1
      exact ⟨h1.1, Nat.le_trans h2 h1.2⟩
  have hdv : ∀ N R : List (Fin n), vs.Perm (v :: (N ++ R)) → (∀ s, s ∈ N → G.adj v s = true) →
      (∀ b, b ∈ R → G.adj v b = false) → degIn G vs v = N.length := by
    intro N R hp hN hR
    rw [degIn_perm hp, degIn_cons, degIn_append, degIn_full hN, degIn_none hR, G.loopless,
      ite_eq_right Bool.false_ne_true]
    omega
  obtain ⟨W, hW⟩ := exists_perm_cons hv
  have hp0 : vs.Perm (v :: (W.filter (fun w => G.adj v w) ++ W.filter (fun w => !G.adj v w))) :=
    hW.trans ((List.filter_append_perm _ W).symm.cons v)
  have hN0 : ∀ s, s ∈ W.filter (fun w => G.adj v w) → G.adj v s = true :=
    fun s hs => (List.mem_filter.1 hs).2
  have hR0 : ∀ b, b ∈ W.filter (fun w => !G.adj v w) → G.adj v b = false := fun b hb => by
    have := (List.mem_filter.1 hb).2
    simpa using this
  generalize W.filter (fun w => G.adj v w) = N at *
  generalize W.filter (fun w => !G.adj v w) = R at *
  have hcv := hinv v hv
  by_cases h4 : 4 ≤ cap v
  · exact bound_perm hp0 ((mk N R hp0 hN0 hR0).bound_del
      (le_tr S.big (pow_mono S.one_le h4)))
  by_cases h1 : cap v = 1 ∧ N.length ≤ 3
  · -- unit caps, small degree
    obtain ⟨h1, hN3⟩ := h1
    have hunit : ∀ u, u ∈ vs → cap u = 1 := fun u hu => by
      have := hmax u hu; have := (hinv u hu).1; omega
    have hsub : ∀ N R : List (Fin n), vs.Perm (v :: (N ++ R)) → ∀ s, s ∈ v :: N → s ∈ vs :=
      fun N R hp s hs => hp.mem_iff.2 (by
        rw [← List.cons_append]; exact List.mem_append_left R hs)
    cases hex : N.any fun s => R.any fun b => G.adj s b with
    | true =>
      obtain ⟨a, ha, h2⟩ := List.any_eq_true.1 hex
      obtain ⟨w, hw, haw⟩ := List.any_eq_true.1 h2
      obtain ⟨N', hN'⟩ := exists_perm_cons ha
      have hp1 : vs.Perm (v :: (a :: N' ++ R)) := hp0.trans ((hN'.append_right R).cons v)
      have hN1 : ∀ s, s ∈ a :: N' → G.adj v s = true := fun s hs => hN0 s (hN'.mem_iff.2 hs)
      have hd := hdv _ _ hp1 hN1 hR0
      have hwv : w ∈ vs := hp1.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_append_right _ hw))
      have hav : a ∈ vs := hsub _ _ hp0 a (List.mem_cons_of_mem v ha)
      have hda := hdeg a hav ((hunit a hav).trans h1.symm)
      have hdw := hdeg w hwv ((hunit w hwv).trans h1.symm)
      have e1 : 2 ≤ degIn G vs a := by
        rw [degIn_perm hp1, degIn_cons, degIn_append, G.symm a v, hN1 a List.mem_cons_self,
          ite_eq_left rfl]
        have := degIn_pos hw haw
        omega
      have e2 : degIn G R w + 1 ≤ degIn G vs w := by
        rw [degIn_perm hp1, degIn_cons, degIn_append]
        have : 1 ≤ degIn G (a :: N') w := degIn_pos List.mem_cons_self (by rw [G.symm]; exact haw)
        omega
      have hl := hN'.length_eq
      rw [List.length_cons] at hd hl
      refine bound_perm hp1 ((mk _ _ hp1 hN1 hR0).bound_exit h1
        (fun s hs => hunit s (hsub _ _ hp1 s (List.mem_cons_of_mem v hs))) hw (hinv w hwv).1 haw ?_ ?_)
      · omega
      · omega
    | false =>
      have hex' : ∀ s, s ∈ N → ∀ b, b ∈ R → G.adj s b = false := fun s hs b hb =>
        Bool.eq_false_iff.2 (List.any_eq_false.1
          (Bool.eq_false_iff.2 (List.any_eq_false.1 hex s hs)) b hb)
      cases hcl : N.any fun s => N.any fun s' => !decide (s = s') && !G.adj s s' with
      | false =>
        refine bound_perm hp0 ((mk N R hp0 hN0 hR0).bound_clique ?_
          (fun s hs => hunit s (hsub _ _ hp0 s hs)) hN3 ?_ hex')
        · have := hp0.nodup_iff.1 hnd
          rw [← List.cons_append] at this
          exact this.sublist (List.sublist_append_left _ R)
        · intro s hs s' hs' hne'
          have h3 := List.any_eq_false.1
            (Bool.eq_false_iff.2 (List.any_eq_false.1 hcl s hs)) s' hs'
          cases e : G.adj s s' with
          | true => rfl
          | false => exact absurd (by rw [e, decide_eq_false hne']; rfl) h3
      | true =>
        obtain ⟨a, ha, h2⟩ := List.any_eq_true.1 hcl
        obtain ⟨b, hb, h3⟩ := List.any_eq_true.1 h2
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h3
        obtain ⟨hab, hadj⟩ := h3
        obtain ⟨N1, hN1⟩ := exists_perm_cons ha
        have hb1 : b ∈ N1 := by
          rcases List.mem_cons.1 (hN1.mem_iff.1 hb) with e | h
          · exact absurd e.symm hab
          · exact h
        obtain ⟨N', hN'⟩ := exists_perm_cons hb1
        have hN2 : N.Perm (a :: b :: N') := hN1.trans (hN'.cons a)
        have hp1 : vs.Perm (v :: (a :: b :: N' ++ R)) := hp0.trans ((hN2.append_right R).cons v)
        have hNa : ∀ s, s ∈ a :: b :: N' → G.adj v s = true := fun s hs => hN0 s (hN2.mem_iff.2 hs)
        have hl := hN2.length_eq
        simp only [List.length_cons] at hl
        exact bound_perm hp1 ((mk _ _ hp1 hNa hR0).bound_noexit h1
          (fun s hs => hunit s (hsub _ _ hp1 s (List.mem_cons_of_mem v hs))) (by omega) hadj
          fun s hs => hex' s (hN2.mem_iff.2 hs))
  · -- a row of the table
    have h1' : cap v = 1 → 4 ≤ N.length := fun q => Nat.lt_of_not_le fun q' => h1 ⟨q, q'⟩
    clear h1
    have hp1 : N.Perm (N.filter (fun s => decide (cap s = 1)) ++ N.filter (fun s => !decide (cap s = 1))) :=
      (List.filter_append_perm _ N).symm
    have hLt : ∀ s, s ∈ N.filter (fun s => decide (cap s = 1)) → cap s = 1 := fun s hs => by
      simpa using (List.mem_filter.1 hs).2
    have hHv : ∀ s, s ∈ N.filter (fun s => !decide (cap s = 1)) → ¬ cap s = 1 := fun s hs => by
      simpa using (List.mem_filter.1 hs).2
    generalize N.filter (fun s => decide (cap s = 1)) = Lt at *
    generalize N.filter (fun s => !decide (cap s = 1)) = H at *
    have hp2 : vs.Perm (v :: (Lt ++ H ++ R)) := hp0.trans ((hp1.append_right R).cons v)
    have hN1 : ∀ s, s ∈ Lt ++ H → G.adj v s = true := fun s hs => hN0 s (hp1.mem_iff.2 hs)
    have hmem : ∀ s, s ∈ H → s ∈ vs := fun s hs => hp2.mem_iff.2
      (List.mem_cons_of_mem v (List.mem_append_left R (List.mem_append_right Lt hs)))
    have hd := hdv _ _ hp2 hN1 hR0
    have hH2 : ∀ s, s ∈ H → 2 ≤ cap s := fun s hs => by
      have := hHv s hs; have := (hinv s (hmem s hs)).1; omega
    have hsumH : ∀ X : List (Fin n), (∀ s, s ∈ X → 2 ≤ cap s) → 2 * X.length ≤ capSum cap X := by
      intro X
      induction X with
      | nil => exact fun _ => Nat.le_refl 0
      | cons a X ihX =>
        intro h
        have := ihX fun s hs => h s (List.mem_cons_of_mem a hs)
        have := h a List.mem_cons_self
        rw [capSum_cons, List.length_cons]; omega
    have hcap : (Lt ++ H).length + H.length ≤ capSum cap (Lt ++ H) := by
      have := hsumH H hH2
      rw [capSum_append, Pivot.unit_capSum hLt, List.length_append]; omega
    have hlen := hp1.length_eq
    refine bound_perm hp2 ((mk _ _ hp2 hN1 hR0).bound_row hLt hcap ?_ ?_)
    · intro h2 w hw
      have hwv := hmem w hw
      have e1 : cap w = cap v := by have := hH2 w hw; have := hmax w hwv; omega
      have e2 := hdeg w hwv e1
      rw [hd, degIn_perm hp2, degIn_cons, degIn_append, G.symm w v,
        hN1 w (List.mem_append_right Lt hw), ite_eq_left rfl] at e2
      omega
    · refine S.row _ _ _ hcv.1 (by omega) (by rw [List.length_append]; omega) (by omega) fun e => ?_
      have h5 := h1' e
      clear h1'
      refine ⟨by omega, ?_⟩
      match H, hH2, hmem with
      | [], _, _ => rfl
      | s :: _, hH2, hmem =>
        have := hH2 s List.mem_cons_self
        have := hmax s (hmem s List.mem_cons_self)
        omega

/-- **Fixed-cap lemma.** For fixed positive caps with `d_v ≤ c_v + 3`, the capped polynomial is
at most `t ^ C` times the independence polynomial, in every ordered field in which the local
scalar inequalities hold at `(lam, t)`. -/
theorem fixed_cap_bound (S : LocalScalars lam t) (G : SimpleGraph n) (cap : Fin n → Nat)
    (vs : List (Fin n)) (hnd : vs.Nodup)
    (hinv : ∀ v, v ∈ vs → 1 ≤ cap v ∧ degIn G vs v ≤ cap v + 3) :
    admissPoly G cap vs lam ≤ t ^ capSum cap vs * indepPoly G vs lam := by
  suffices h : ∀ m : Nat, ∀ us : List (Fin n), us.length ≤ m → us.Nodup →
      (∀ v, v ∈ us → 1 ≤ cap v ∧ degIn G us v ≤ cap v + 3) → Bound G cap lam t us from
    h vs.length vs (Nat.le_refl _) hnd hinv
  have hnil : Bound G cap lam t [] := by
    unfold Bound
    rw [admissPoly_eq, indepPoly_eq]
    exact le_of_eq (one_mul _).symm
  intro m
  induction m with
  | zero =>
    intro us hl _ _
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)]; exact hnil
  | succ m ih =>
    intro us hl hn hi
    by_cases hne : us = []
    · rw [hne]; exact hnil
    · exact fixed_cap_step S G cap us hne hn hi fun ws hws => ih ws (by omega)

end Taletskii
