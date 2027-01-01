import Erdos811CertCore
import Erdos811Blowup
import Erdos811EvenTwoLayer
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Units

/-!
# Soundness of Pure-Kernel Certificates & Finite Cases ($q \in \{4, 5, 8, 9\}$)

Bridges the pure-`Init` kernel certificates in `Erdos811CertCore` to `TopEdgeLabeling`
and `HasRainbowProperty`:

1. General soundness of `Erdos811CertCore.checkCert` by structural induction on `fuel`.
2. Explicit balanced $2$-regular colourings for $q = 4$ ($K_{13}$, 6 colours) and
   $q = 5$ ($K_{21}$, 10 colours), proving verbatim `erdos_811_variants_clemen_wagner`,
   `erdos_811_variants_k4`, and `not_hasRainbowProperty_k5`.
3. Symmetry reduction of `twoLayerLab m s1` (layer swap, translation, unit scaling fixing
   `s1`, minimum-orbit-difference canonicalisation) bridging `k8_cert_*_ok` and
   `k9_cert_*_ok` to `not_hasRainbowProperty_k8` ($C_{28, 7}$ on $K_{57}$) and
   `not_hasRainbowProperty_k9` ($C_{36, 9}$ on $K_{73}$).
-/

open SimpleGraph Erdos811CertCore

namespace Erdos811

section BitmaskLemmas

lemma testBit_one_shiftLeft (k w : ℕ) : (1 <<< k).testBit w = decide (k = w) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

lemma le_of_testBit_true {m k : ℕ} (h : m.testBit k = true) : 1 <<< k ≤ m := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at h
  have h1 : m / 2 ^ k % 2 = 1 := by simpa [Nat.and_one_is_mod] using h
  have hne : m / 2 ^ k ≠ 0 := fun h0 => by rw [h0] at h1; norm_num at h1
  exact (Nat.div_pos_iff.mp (Nat.pos_of_ne_zero hne)).2

lemma testBit_sub_one_shiftLeft :
    ∀ (v mask w : ℕ), mask.testBit v = true →
      (mask - (1 <<< v)).testBit w = if w = v then false else mask.testBit w
  | 0, mask, w, hm => by
    have hmod : mask % 2 = 1 := by simpa [Nat.testBit_zero] using hm
    have hsh : (1 : ℕ) <<< 0 = 1 := rfl
    rw [hsh]
    cases w with
    | zero =>
      simp only [↓reduceIte, Nat.testBit_zero]
      have : (mask - 1) % 2 = 0 := by omega
      simp [this]
    | succ w' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.testBit_succ]
      congr 1; omega
  | v' + 1, mask, w, hm => by
    have hm' : (mask / 2).testBit v' = true := by simpa [Nat.testBit_succ] using hm
    have hle : 1 <<< v' ≤ mask / 2 := le_of_testBit_true hm'
    have hsh : (1 : ℕ) <<< (v' + 1) = 2 * (1 <<< v') := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.pow_succ, mul_comm]
    rw [hsh]
    have hsub : mask - 2 * (1 <<< v') = 2 * (mask / 2 - (1 <<< v')) + mask % 2 := by omega
    rw [hsub]
    cases w with
    | zero =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte, Nat.testBit_zero]
      have : (2 * (mask / 2 - (1 <<< v')) + mask % 2) % 2 = mask % 2 := by omega
      rw [this]
    | succ w' =>
      simp only [Nat.add_right_cancel_iff, Nat.testBit_succ]
      have hdiv : (2 * (mask / 2 - (1 <<< v')) + mask % 2) / 2 = mask / 2 - (1 <<< v') := by omega
      rw [hdiv]
      exact testBit_sub_one_shiftLeft v' (mask / 2) w' hm'

lemma testBit_clearBit (mask v w : ℕ) :
    (clearBit mask v).testBit w = if w = v then false else mask.testBit w := by
  unfold clearBit
  cases hv : mask.testBit v with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hw
    · subst hw; exact hv
    · rfl
  | true =>
    simp only [↓reduceIte]
    exact testBit_sub_one_shiftLeft v mask w hv

lemma testBit_fullMask (N w : ℕ) : (((1 : ℕ) <<< N) - 1).testBit w = decide (w < N) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

lemma popcountAux_eq : ∀ (N mask : ℕ),
    popcountAux N mask = ((Finset.range N).filter (fun w => mask.testBit w)).card
  | 0, mask => by simp [popcountAux]
  | n + 1, mask => by
    rw [popcountAux, popcountAux_eq n mask, Finset.range_add_one, Finset.filter_insert]
    cases hb : mask.testBit n with
    | false => simp
    | true =>
      have hnot : n ∉ (Finset.range n).filter (fun w => mask.testBit w) := by simp
      simp [Finset.card_insert_of_notMem hnot, add_comm]

lemma countAAux_eq (m : ℕ) : ∀ (ch : List ℕ),
    countAAux m ch = (ch.filter (fun u => decide (u < m))).length
  | [] => rfl
  | u :: us => by
    simp only [countAAux, List.filter_cons, countAAux_eq m us]
    by_cases h : u < m <;> simp [h, add_comm]

lemma testBit_filterAvailAux (col : ℕ → ℕ → ℕ) (orbOk : ℕ → ℕ → Bool)
    (ch : List ℕ) (um am : ℕ) : ∀ (n w : ℕ),
    (filterAvailAux col orbOk ch um am n).testBit w
      = (decide (w < n) && am.testBit w && compatW col orbOk w ch um)
  | 0, w => by simp [filterAvailAux]
  | n + 1, w => by
    unfold filterAvailAux
    by_cases hcond : (am.testBit n && compatW col orbOk n ch um) = true
    · rw [ite_eq_left hcond, Nat.testBit_or, testBit_filterAvailAux col orbOk ch um am n w,
          testBit_one_shiftLeft]
      by_cases hw : w = n
      · subst hw
        have hlt1 : w < w + 1 := Nat.lt_succ_self w
        simp [hlt1, hcond]
      · have hne : n ≠ w := fun h => hw h.symm
        have hiff : (w < n + 1) ↔ (w < n) := by omega
        simp [hne, hiff]
    · rw [ite_eq_right hcond, testBit_filterAvailAux col orbOk ch um am n w]
      by_cases hw : w = n
      · subst hw
        have hlt1 : w < w + 1 := Nat.lt_succ_self w
        have hcf : (am.testBit w && compatW col orbOk w ch um) = false :=
          Bool.eq_false_iff.mpr hcond
        simp [hlt1, hcf]
      · have hiff : (w < n + 1) ↔ (w < n) := by omega
        simp [hiff]

end BitmaskLemmas

section CertSoundness

/-- Hypothesis bundle for a hypothetical rainbow $K_q$ vertex set `S ⊆ {0, ..., N - 1}`
satisfying the orbital predicate `orbOk` and layer-0 lower bound `minA`. -/
structure ValidSet (q m N minA : ℕ) (col : ℕ → ℕ → ℕ) (orbOk : ℕ → ℕ → Bool)
    (S : Finset ℕ) : Prop where
  card_eq : S.card = q
  lt_N : ∀ v ∈ S, v < N
  orb_ok : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → orbOk u v = true
  minA_le : minA ≤ (S.filter (· < m)).card
  rb : ∀ u1 ∈ S, ∀ v1 ∈ S, ∀ u2 ∈ S, ∀ v2 ∈ S,
    u1 ≠ v1 → u2 ≠ v2 → col u1 v1 = col u2 v2 → (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2)
  surj : ∀ c < m, ∃ u ∈ S, ∃ v ∈ S, u < v ∧ col u v = c

/-- Invariant tying a certificate search state `(ch, chm, um, am)` to a valid rainbow clique `S`. -/
structure Matches (m : ℕ) (col : ℕ → ℕ → ℕ) (S : Finset ℕ)
    (ch : List ℕ) (chm um am : ℕ) : Prop where
  nodup : ch.Nodup
  sub : ∀ u ∈ ch, u ∈ S
  chm_spec : ∀ v : ℕ, chm.testBit v = decide (v ∈ ch)
  um_spec : ∀ c < m, um.testBit c = true ↔ ∃ u ∈ ch, ∃ v ∈ ch, u ≠ v ∧ col u v = c
  am_spec : ∀ v ∈ S, v ∈ ch ∨ am.testBit v = true

lemma matches_root {q m N minA : ℕ} {col : ℕ → ℕ → ℕ} {orbOk : ℕ → ℕ → Bool}
    {S : Finset ℕ} (hS : ValidSet q m N minA col orbOk S) :
    Matches m col S [] 0 0 ((1 <<< N) - 1) := by
  refine ⟨List.nodup_nil, fun _ h => absurd h (List.not_mem_nil), fun _ => by simp,
    fun _ _ => by simp, fun v hv => Or.inr ?_⟩
  rw [testBit_fullMask]
  exact decide_eq_true (hS.lt_N v hv)

lemma compatW_sound {q m N minA : ℕ} {col : ℕ → ℕ → ℕ} {orbOk : ℕ → ℕ → Bool}
    {S : Finset ℕ} (hS : ValidSet q m N minA col orbOk S)
    {w : ℕ} (hwS : w ∈ S) :
    ∀ (ls : List ℕ) (seen : ℕ),
      ls.Nodup → (∀ u ∈ ls, u ∈ S) → w ∉ ls →
      (∀ u ∈ ls, seen.testBit (col u w) = false) →
      compatW col orbOk w ls seen = true
  | [], _, _, _, _, _ => rfl
  | u :: us, seen, hnd, hsub, hnot, hseen => by
    rw [List.nodup_cons] at hnd
    have huS : u ∈ S := hsub u (List.mem_cons_self ..)
    have huw : u ≠ w := fun h => hnot (h ▸ List.mem_cons_self ..)
    have horb : orbOk u w = true := hS.orb_ok u huS w hwS huw
    have hcu : seen.testBit (col u w) = false := hseen u (List.mem_cons_self ..)
    unfold compatW
    simp only [horb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcu]
    apply compatW_sound hS hwS us (seen ||| (1 <<< col u w)) hnd.2
      (fun x hx => hsub x (List.mem_cons_of_mem u hx))
      (fun h => hnot (List.mem_cons_of_mem u h))
    intro x hx
    have hxS : x ∈ S := hsub x (List.mem_cons_of_mem u hx)
    have hxu : x ≠ u := fun h => hnd.1 (h ▸ hx)
    have hxw : x ≠ w := fun h => hnot (List.mem_cons_of_mem u (h ▸ hx))
    have hne_col : col u w ≠ col x w := by
      intro heq
      rcases hS.rb u huS w hwS x hxS w hwS huw hxw heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxu h1.symm
      · exact hxw h2.symm
    rw [Nat.testBit_or, hseen x (List.mem_cons_of_mem u hx), testBit_one_shiftLeft]
    simp [hne_col]

lemma addOne_sound {q m N minA : ℕ} {col : ℕ → ℕ → ℕ} {orbOk : ℕ → ℕ → Bool}
    {S : Finset ℕ} (hS : ValidSet q m N minA col orbOk S)
    {v : ℕ} (hvS : v ∈ S) :
    ∀ (ls : List ℕ) (curUm : ℕ),
      ls.Nodup → (∀ u ∈ ls, u ∈ S) → v ∉ ls →
      (∀ u ∈ ls, curUm.testBit (col u v) = false) →
      ∃ ch' um', addOne col orbOk v ls curUm = some (ch', um') ∧
        ch'.Nodup ∧ (∀ x, x ∈ ch' ↔ x = v ∨ x ∈ ls) ∧
        ch'.length = ls.length + 1 ∧
        (∀ c, um'.testBit c = (curUm.testBit c || decide (∃ u ∈ ls, col u v = c)))
  | [], curUm, _, _, _, _ => by
    refine ⟨[v], curUm, rfl, List.nodup_singleton v, ?_, rfl, ?_⟩
    · intro x; simp
    · intro c; simp
  | u :: us, curUm, hnd, hsub, hnot, hseen => by
    rw [List.nodup_cons] at hnd
    have huS : u ∈ S := hsub u (List.mem_cons_self ..)
    have huv : u ≠ v := fun h => hnot (h ▸ List.mem_cons_self ..)
    have horb : orbOk u v = true := hS.orb_ok u huS v hvS huv
    have hcu : curUm.testBit (col u v) = false := hseen u (List.mem_cons_self ..)
    have hseen' : ∀ x ∈ us, (curUm ||| (1 <<< col u v)).testBit (col x v) = false := by
      intro x hx
      have hxS : x ∈ S := hsub x (List.mem_cons_of_mem u hx)
      have hxu : x ≠ u := fun h => hnd.1 (h ▸ hx)
      have hxv : x ≠ v := fun h => hnot (List.mem_cons_of_mem u (h ▸ hx))
      have hne_col : col u v ≠ col x v := by
        intro heq
        rcases hS.rb u huS v hvS x hxS v hvS huv hxv heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hxu h1.symm
        · exact hxv h2.symm
      rw [Nat.testBit_or, hseen x (List.mem_cons_of_mem u hx), testBit_one_shiftLeft]
      simp [hne_col]
    obtain ⟨ch', um', hadd, hnd', hmem', hlen', hum'⟩ :=
      addOne_sound hS hvS us (curUm ||| (1 <<< col u v)) hnd.2
        (fun x hx => hsub x (List.mem_cons_of_mem u hx))
        (fun h => hnot (List.mem_cons_of_mem u h))
        hseen'
    refine ⟨u :: ch', um', ?_, ?_, ?_, ?_, ?_⟩
    · unfold addOne
      simp only [horb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcu, hadd]
    · rw [List.nodup_cons]
      refine ⟨fun hu_in => ?_, hnd'⟩
      rcases (hmem' u).mp hu_in with rfl | hu_us
      · exact huv rfl
      · exact hnd.1 hu_us
    · intro x
      simp only [List.mem_cons, hmem']
      tauto
    · simp [hlen']
    · intro c
      rw [hum' c, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_assoc]
      congr 1
      by_cases h1 : col u v = c <;> simp [h1]

lemma tryAdd_step_sound {q m N minA : ℕ} {col : ℕ → ℕ → ℕ} {orbOk : ℕ → ℕ → Bool}
    (hcol_sym : ∀ u v, u < N → v < N → u ≠ v → col u v = col v u)
    (hcol_lt : ∀ u v, u < N → v < N → u ≠ v → col u v < m)
    {S : Finset ℕ} (hS : ValidSet q m N minA col orbOk S)
    {u : ℕ} (huS : u ∈ S) {ch : List ℕ} {chm um am : ℕ}
    (hM : Matches m col S ch chm um am) :
    ∃ ch1 chm1 um1,
      (if chm.testBit u then some (ch, chm, um)
       else match addOne col orbOk u ch um with
         | none => none
         | some (ch1, um1) => some (ch1, chm ||| (1 <<< u), um1))
        = some (ch1, chm1, um1) ∧
      Matches m col S ch1 chm1 um1 am ∧ u ∈ ch1 ∧ (∀ x ∈ ch, x ∈ ch1) := by
  by_cases hu : u ∈ ch
  · have hbit : chm.testBit u = true := by rw [hM.chm_spec u]; simp [hu]
    exact ⟨ch, chm, um, by simp [hbit], hM, hu, fun _ hx => hx⟩
  · have hbit : chm.testBit u = false := by rw [hM.chm_spec u]; simp [hu]
    have hseen : ∀ x ∈ ch, um.testBit (col x u) = false := by
      intro x hx
      by_contra hne
      have htrue : um.testBit (col x u) = true := Bool.eq_true_of_not_eq_false hne
      have hxS : x ∈ S := hM.sub x hx
      have hxu : x ≠ u := fun h => hu (h ▸ hx)
      have hlt : col x u < m := hcol_lt x u (hS.lt_N x hxS) (hS.lt_N u huS) hxu
      obtain ⟨a, ha, b, hb, hab, hcol⟩ := (hM.um_spec _ hlt).mp htrue
      rcases hS.rb a (hM.sub a ha) b (hM.sub b hb) x hxS u huS hab hxu hcol with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hu hb
      · exact hu ha
    obtain ⟨ch1, um1, hadd, hnd1, hmem1, _, hum1⟩ :=
      addOne_sound hS huS ch um hM.nodup hM.sub hu hseen
    refine ⟨ch1, chm ||| (1 <<< u), um1, by simp [hbit, hadd], ?_, (hmem1 u).mpr (Or.inl rfl),
      fun x hx => (hmem1 x).mpr (Or.inr hx)⟩
    refine ⟨hnd1, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases (hmem1 x).mp hx with rfl | hxch
      · exact huS
      · exact hM.sub x hxch
    · intro w
      rw [Nat.testBit_or, hM.chm_spec w, testBit_one_shiftLeft]
      by_cases hwu : w = u
      · subst hwu; simp [(hmem1 w).mpr (Or.inl rfl)]
      · have huw : u ≠ w := fun h => hwu h.symm
        simp [huw, hmem1 w, hwu]
    · intro c hc
      rw [hum1 c, Bool.or_eq_true, hM.um_spec c hc, decide_eq_true_iff]
      constructor
      · rintro (⟨a, ha, b, hb, hab, hcol⟩ | ⟨a, ha, hcol⟩)
        · exact ⟨a, (hmem1 a).mpr (Or.inr ha), b, (hmem1 b).mpr (Or.inr hb), hab, hcol⟩
        · exact ⟨a, (hmem1 a).mpr (Or.inr ha), u, (hmem1 u).mpr (Or.inl rfl),
            fun h => hu (h ▸ ha), hcol⟩
      · rintro ⟨a, ha, b, hb, hab, hcol⟩
        rcases (hmem1 a).mp ha with rfl | ha' <;> rcases (hmem1 b).mp hb with rfl | hb'
        · exact absurd rfl hab
        · right
          refine ⟨b, hb', ?_⟩
          rw [hcol_sym b a (hS.lt_N b (hM.sub b hb')) (hS.lt_N a huS) hab.symm, hcol]
        · right; exact ⟨a, ha', hcol⟩
        · left; exact ⟨a, ha', b, hb', hab, hcol⟩
    · intro w hw
      rcases hM.am_spec w hw with hwch | hwam
      · exact Or.inl ((hmem1 w).mpr (Or.inr hwch))
      · exact Or.inr hwam

lemma tryAdd_sound {q m N minA : ℕ} {col : ℕ → ℕ → ℕ} {orbOk : ℕ → ℕ → Bool}
    (hcol_sym : ∀ u v, u < N → v < N → u ≠ v → col u v = col v u)
    (hcol_lt : ∀ u v, u < N → v < N → u ≠ v → col u v < m)
    {S : Finset ℕ} (hS : ValidSet q m N minA col orbOk S)
    {u v : ℕ} (huS : u ∈ S) (hvS : v ∈ S) {ch : List ℕ} {chm um am : ℕ}
    (hM : Matches m col S ch chm um am) :
    ∃ ch' chm' um' am',
      tryAdd q col orbOk u v ch chm um am = some (ch', chm', um', am') ∧
      Matches m col S ch' chm' um' am' := by
  obtain ⟨ch1, chm1, um1, hs1, hM1, hu1, _⟩ := tryAdd_step_sound hcol_sym hcol_lt hS huS hM
  obtain ⟨ch2, chm2, um2, hs2, hM2, hv2, hsub12⟩ := tryAdd_step_sound hcol_sym hcol_lt hS hvS hM1
  have hu2 : u ∈ ch2 := hsub12 u hu1
  have hlen : ch2.length ≤ q := by
    have hcard : ch2.toFinset.card = ch2.length := List.toFinset_card_of_nodup hM2.nodup
    have hsub : ch2.toFinset ⊆ S := fun x hx => hM2.sub x (List.mem_toFinset.mp hx)
    have hle := Finset.card_le_card hsub
    rw [hcard, hS.card_eq] at hle
    exact hle
  have hnotgt : ¬ (ch2.length > q) := by omega
  refine ⟨ch2, chm2, um2, clearBit (clearBit am u) v, ?_, ?_⟩
  · unfold tryAdd
    dsimp only
    erw [hs1]; dsimp only
    erw [hs2]; dsimp only
    rw [ite_eq_right hnotgt]
  · refine ⟨hM2.nodup, hM2.sub, hM2.chm_spec, hM2.um_spec, ?_⟩
    intro w hw
    rcases hM2.am_spec w hw with hw2 | hwam
    · exact Or.inl hw2
    · by_cases hwu : w = u
      · exact Or.inl (hwu ▸ hu2)
      · by_cases hwv : w = v
        · exact Or.inl (hwv ▸ hv2)
        · right
          rw [testBit_clearBit, ite_eq_right hwv, testBit_clearBit, ite_eq_right hwu]
          exact hwam

lemma checkEdges_sound {q m N minA : ℕ} {col : ℕ → ℕ → ℕ} {orbOk : ℕ → ℕ → Bool}
    (hcol_sym : ∀ u v, u < N → v < N → u ≠ v → col u v = col v u)
    (hcol_lt : ∀ u v, u < N → v < N → u ≠ v → col u v < m)
    {S : Finset ℕ} (hS : ValidSet q m N minA col orbOk S)
    {ch : List ℕ} {chm um : ℕ}
    {subCheck : List ℕ → ℕ → ℕ → ℕ → Cert → Bool}
    (hsub : ∀ ch' chm' um' am' sub,
      subCheck ch' chm' um' am' sub = true → Matches m col S ch' chm' um' am' → False) :
    ∀ (es : List (ℕ × ℕ)) (curAm : ℕ) (kids : List Cert),
      checkEdges q col orbOk ch chm um subCheck es curAm kids = true →
      Matches m col S ch chm um curAm →
      (∃ e ∈ es, e.1 ∈ S ∧ e.2 ∈ S) →
      False
  | [], _, _, _, _, ⟨_, hmem, _⟩ => List.not_mem_nil hmem
  | (u, v) :: es, curAm, kids, hchk, hM, ⟨e, he, he1, he2⟩ => by
    unfold checkEdges at hchk
    dsimp only at hchk
    by_cases huvS : u ∈ S ∧ v ∈ S
    · have huOk : (chm.testBit u || curAm.testBit u) = true := by
        rcases hM.am_spec u huvS.1 with hu | hu
        · rw [hM.chm_spec u]; simp [hu]
        · simp [hu]
      have hvOk : (chm.testBit v || curAm.testBit v) = true := by
        rcases hM.am_spec v huvS.2 with hv | hv
        · rw [hM.chm_spec v]; simp [hv]
        · simp [hv]
      have hskip : (!((chm.testBit u || curAm.testBit u)) || !((chm.testBit v || curAm.testBit v))) = false := by
        simp [huOk, hvOk]
      rw [hskip] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      obtain ⟨ch', chm', um', am', htry, hM'⟩ :=
        tryAdd_sound hcol_sym hcol_lt hS huvS.1 huvS.2 hM
      rw [htry] at hchk
      cases kids with
      | nil => simp at hchk
      | cons sub rest =>
        simp only at hchk
        by_cases hsc : subCheck ch' chm' um' am' sub = true
        · exact hsub ch' chm' um' am' sub hsc hM'
        · have hsf : subCheck ch' chm' um' am' sub = false := Bool.eq_false_iff.mpr hsc
          simp [hsf] at hchk
    · have he_tail : e ∈ es := by
        rcases List.mem_cons.mp he with rfl | htail
        · exact absurd ⟨he1, he2⟩ huvS
        · exact htail
      by_cases hskip : (!((chm.testBit u || curAm.testBit u)) || !((chm.testBit v || curAm.testBit v))) = true
      · rw [ite_eq_left hskip] at hchk
        exact checkEdges_sound hcol_sym hcol_lt hS hsub es curAm kids hchk hM ⟨e, he_tail, he1, he2⟩
      · rw [ite_eq_right hskip] at hchk
        cases htry : tryAdd q col orbOk u v ch chm um curAm with
        | none =>
          rw [htry] at hchk
          exact checkEdges_sound hcol_sym hcol_lt hS hsub es curAm kids hchk hM ⟨e, he_tail, he1, he2⟩
        | some st =>
          rcases st with ⟨ch', chm', um', am'⟩
          rw [htry] at hchk
          cases kids with
          | nil => simp at hchk
          | cons sub rest =>
            simp only at hchk
            by_cases hsc : subCheck ch' chm' um' am' sub = true
            · simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
              have hM_next : Matches m col S ch chm um
                  (if chm.testBit u && !chm.testBit v then clearBit curAm v
                   else if chm.testBit v && !chm.testBit u then clearBit curAm u
                   else curAm) := by
                refine ⟨hM.nodup, hM.sub, hM.chm_spec, hM.um_spec, ?_⟩
                intro w hw
                rcases hM.am_spec w hw with hwch | hwam
                · exact Or.inl hwch
                · right
                  split_ifs with h1 h2
                  · have hu_ch : chm.testBit u = true := (Bool.and_eq_true ..).mp h1 |>.1
                    have hu_in : u ∈ ch := by rw [hM.chm_spec u] at hu_ch; exact of_decide_eq_true hu_ch
                    have hv_notS : v ∉ S := fun hvS => huvS ⟨hM.sub u hu_in, hvS⟩
                    have hwv : w ≠ v := fun heq => hv_notS (heq ▸ hw)
                    rw [testBit_clearBit, ite_eq_right hwv]
                    exact hwam
                  · have hv_ch : chm.testBit v = true := (Bool.and_eq_true ..).mp h2 |>.1
                    have hv_in : v ∈ ch := by rw [hM.chm_spec v] at hv_ch; exact of_decide_eq_true hv_ch
                    have hu_notS : u ∉ S := fun huS => huvS ⟨huS, hM.sub v hv_in⟩
                    have hwu : w ≠ u := fun heq => hu_notS (heq ▸ hw)
                    rw [testBit_clearBit, ite_eq_right hwu]
                    exact hwam
                  · exact hwam
              exact checkEdges_sound hcol_sym hcol_lt hS hsub es _ rest hchk hM_next ⟨e, he_tail, he1, he2⟩
            · have hsf : subCheck ch' chm' um' am' sub = false := Bool.eq_false_iff.mpr hsc
              simp [hsf] at hchk

/-- Main soundness theorem for `Erdos811CertCore.checkCert`. -/
theorem checkCert_sound {q m N minA : ℕ} {col : ℕ → ℕ → ℕ} {orbOk : ℕ → ℕ → Bool}
    {edgesOfCol : ℕ → List (ℕ × ℕ)}
    (hcol_sym : ∀ u v, u < N → v < N → u ≠ v → col u v = col v u)
    (hcol_lt : ∀ u v, u < N → v < N → u ≠ v → col u v < m)
    (hedges : ∀ u v, u < v → v < N → (u, v) ∈ edgesOfCol (col u v))
    {S : Finset ℕ} (hS : ValidSet q m N minA col orbOk S) :
    ∀ (fuel : ℕ) (ch : List ℕ) (chm um am : ℕ) (cert : Cert),
      checkCert q m N minA col orbOk edgesOfCol fuel ch chm um am cert = true →
      Matches m col S ch chm um am →
      False
  | 0, _, _, _, _, _, hchk, _ => by simp [checkCert] at hchk
  | fuel + 1, ch, chm, um, am, .ds, hchk, hM => by
    unfold checkCert at hchk
    have hlt : ch.length + popcountAux N (filterAvailAux col orbOk ch um am N) < q :=
      of_decide_eq_true hchk
    rw [popcountAux_eq] at hlt
    -- Every w ∈ S either lies in ch or in the filtered available mask!
    have hS_sub : S ⊆ ch.toFinset ∪
        (Finset.range N).filter (fun w => (filterAvailAux col orbOk ch um am N).testBit w) := by
      intro w hwS
      by_cases hwch : w ∈ ch
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hwch)
      · apply Finset.mem_union_right
        rw [Finset.mem_filter, Finset.mem_range, testBit_filterAvailAux]
        refine ⟨hS.lt_N w hwS, ?_⟩
        have ham : am.testBit w = true := (hM.am_spec w hwS).resolve_left hwch
        have hseen : ∀ u ∈ ch, um.testBit (col u w) = false := by
          intro u hu
          by_contra hne
          have htrue : um.testBit (col u w) = true := Bool.eq_true_of_not_eq_false hne
          have huS : u ∈ S := hM.sub u hu
          have huw : u ≠ w := fun h => hwch (h ▸ hu)
          have hltc : col u w < m := hcol_lt u w (hS.lt_N u huS) (hS.lt_N w hwS) huw
          obtain ⟨a, ha, b, hb, hab, hcol⟩ := (hM.um_spec _ hltc).mp htrue
          rcases hS.rb a (hM.sub a ha) b (hM.sub b hb) u huS w hwS hab huw hcol with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hwch hb
          · exact hwch ha
        have hcomp : compatW col orbOk w ch um = true :=
          compatW_sound hS hwS ch um hM.nodup hM.sub hwch hseen
        simp [hS.lt_N w hwS, ham, hcomp]
    have hcard_le : S.card ≤ ch.length +
        ((Finset.range N).filter (fun w => (filterAvailAux col orbOk ch um am N).testBit w)).card := by
      calc S.card
          ≤ (ch.toFinset ∪
              (Finset.range N).filter (fun w => (filterAvailAux col orbOk ch um am N).testBit w)).card :=
            Finset.card_le_card hS_sub
        _ ≤ ch.toFinset.card +
              ((Finset.range N).filter (fun w => (filterAvailAux col orbOk ch um am N).testBit w)).card :=
            Finset.card_union_le _ _
        _ = ch.length +
              ((Finset.range N).filter (fun w => (filterAvailAux col orbOk ch um am N).testBit w)).card := by
            rw [List.toFinset_card_of_nodup hM.nodup]
    rw [hS.card_eq] at hcard_le
    omega
  | fuel + 1, ch, chm, um, am, .da, hchk, hM => by
    unfold checkCert at hchk
    dsimp only at hchk
    have hlt : countAAux m ch +
        popcountAux N ((filterAvailAux col orbOk ch um am N) &&& ((1 <<< m) - 1)) < minA :=
      of_decide_eq_true hchk
    rw [popcountAux_eq, countAAux_eq] at hlt
    have hSA_sub : S.filter (· < m) ⊆ (ch.filter (fun u => decide (u < m))).toFinset ∪
        (Finset.range N).filter
          (fun w => ((filterAvailAux col orbOk ch um am N) &&& ((1 <<< m) - 1)).testBit w) := by
      intro w hw
      have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
      have hwm : w < m := (Finset.mem_filter.mp hw).2
      by_cases hwch : w ∈ ch
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hwch, decide_eq_true hwm⟩))
      · apply Finset.mem_union_right
        rw [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, testBit_filterAvailAux, testBit_fullMask]
        refine ⟨hS.lt_N w hwS, ?_⟩
        have ham : am.testBit w = true := (hM.am_spec w hwS).resolve_left hwch
        have hseen : ∀ u ∈ ch, um.testBit (col u w) = false := by
          intro u hu
          by_contra hne
          have htrue : um.testBit (col u w) = true := Bool.eq_true_of_not_eq_false hne
          have huS : u ∈ S := hM.sub u hu
          have huw : u ≠ w := fun h => hwch (h ▸ hu)
          have hltc : col u w < m := hcol_lt u w (hS.lt_N u huS) (hS.lt_N w hwS) huw
          obtain ⟨a, ha, b, hb, hab, hcol⟩ := (hM.um_spec _ hltc).mp htrue
          rcases hS.rb a (hM.sub a ha) b (hM.sub b hb) u huS w hwS hab huw hcol with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hwch hb
          · exact hwch ha
        have hcomp : compatW col orbOk w ch um = true :=
          compatW_sound hS hwS ch um hM.nodup hM.sub hwch hseen
        simp [hS.lt_N w hwS, ham, hcomp, hwm]
    have hnd_filt : (ch.filter (fun u => decide (u < m))).Nodup := hM.nodup.filter _
    have hcard_le : (S.filter (· < m)).card ≤ (ch.filter (fun u => decide (u < m))).length +
        ((Finset.range N).filter
          (fun w => ((filterAvailAux col orbOk ch um am N) &&& ((1 <<< m) - 1)).testBit w)).card := by
      calc (S.filter (· < m)).card
          ≤ ((ch.filter (fun u => decide (u < m))).toFinset ∪
              (Finset.range N).filter
                (fun w => ((filterAvailAux col orbOk ch um am N) &&& ((1 <<< m) - 1)).testBit w)).card :=
            Finset.card_le_card hSA_sub
        _ ≤ (ch.filter (fun u => decide (u < m))).toFinset.card +
              ((Finset.range N).filter
                (fun w => ((filterAvailAux col orbOk ch um am N) &&& ((1 <<< m) - 1)).testBit w)).card :=
            Finset.card_union_le _ _
        _ = (ch.filter (fun u => decide (u < m))).length +
              ((Finset.range N).filter
                (fun w => ((filterAvailAux col orbOk ch um am N) &&& ((1 <<< m) - 1)).testBit w)).card := by
            rw [List.toFinset_card_of_nodup hnd_filt]
    have := hS.minA_le
    omega
  | fuel + 1, ch, chm, um, am, .dc c, hchk, hM => by
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hc, _⟩, hedge_ok⟩ := hchk
    obtain ⟨u, huS, v, hvS, huv, hcol⟩ := hS.surj c hc
    have hmem : (u, v) ∈ edgesOfCol c := hcol ▸ hedges u v huv (hS.lt_N v hvS)
    exact checkEdges_sound hcol_sym hcol_lt hS (fun _ _ _ _ _ h => by simp at h)
      (edgesOfCol c) am [] hedge_ok hM ⟨(u, v), hmem, huS, hvS⟩
  | fuel + 1, ch, chm, um, am, .br c kids, hchk, hM => by
    unfold checkCert at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hc, _⟩, hedge_ok⟩ := hchk
    obtain ⟨u, huS, v, hvS, huv, hcol⟩ := hS.surj c hc
    have hmem : (u, v) ∈ edgesOfCol c := hcol ▸ hedges u v huv (hS.lt_N v hvS)
    exact checkEdges_sound hcol_sym hcol_lt hS
      (fun ch' chm' um' am' sub hsc hM' =>
        checkCert_sound hcol_sym hcol_lt hedges hS fuel ch' chm' um' am' sub hsc hM')
      (edgesOfCol c) am kids hedge_ok hM ⟨(u, v), hmem, huS, hvS⟩

end CertSoundness

section ExplicitWitnesses

lemma checkColValid_sound {N m : ℕ} {col : ℕ → ℕ → ℕ}
    (h : checkColValid N m col = true) :
    ∀ u v, u < N → v < N → u ≠ v → col u v = col v u ∧ col u v < m := by
  intro u v hu hv huv
  unfold checkColValid at h
  rw [List.all_eq_true] at h
  have h1 := h u (List.mem_range.mpr hu)
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.mpr hv)
  have hne : (u == v) = false := beq_false_of_ne huv
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  exact h2

lemma checkEdgesComplete_sound {N : ℕ} {col : ℕ → ℕ → ℕ} {edgesOfCol : ℕ → List (ℕ × ℕ)}
    (h : checkEdgesComplete N col edgesOfCol = true) :
    ∀ u v, u < v → v < N → (u, v) ∈ edgesOfCol (col u v) := by
  intro u v huv hv
  unfold checkEdgesComplete allPairsLt at h
  rw [List.all_eq_true] at h
  have h1 := h u (List.mem_range.mpr (Nat.lt_trans huv hv))
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.mpr hv)
  simp only [huv, ↓reduceIte, List.elem_eq_mem, decide_eq_true_eq] at h2
  exact h2

/-- Package a validated `Nat → Nat → Nat` colouring as a `TopEdgeLabeling (Fin N) (Fin m)`. -/
def natColLab (N m : ℕ) (col : ℕ → ℕ → ℕ)
    (hvalid : checkColValid N m col = true) : TopEdgeLabeling (Fin N) (Fin m) :=
  EdgeLabeling.mk
    (fun u v huv => ⟨col u.val v.val,
      (checkColValid_sound hvalid u.val v.val u.isLt v.isLt (Fin.val_ne_of_ne huv)).2⟩)
    (fun u v huv => Fin.ext
      (checkColValid_sound hvalid v.val u.val v.isLt u.isLt (Fin.val_ne_of_ne huv).symm).1)

lemma natColLab_isBalancedDeg {N m deg : ℕ} {col : ℕ → ℕ → ℕ}
    (hvalid : checkColValid N m col = true)
    (hbal : checkBalancedDeg N m deg col = true) :
    IsBalancedDeg (natColLab N m col hvalid) deg := by
  intro c u
  unfold checkBalancedDeg at hbal
  rw [List.all_eq_true] at hbal
  have h1 := hbal u.val (List.mem_range.mpr u.isLt)
  rw [List.all_eq_true] at h1
  have h2 := h1 c.val (List.mem_range.mpr c.isLt)
  rw [beq_iff_eq] at h2
  let L := (List.range N).filter (fun v => v != u.val && col u.val v == c.val)
  have hL_nodup : L.Nodup := List.nodup_range.filter _
  have hset : ((natColLab N m col hvalid).labelGraph c).neighborSet u
      = (Finset.univ.filter (fun v : Fin N => v.val ∈ L) : Set (Fin N)) := by
    ext v
    simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, L, List.mem_filter, List.mem_range,
      v.isLt, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, natColLab, EdgeLabeling.get_mk,
      Fin.ext_iff]
    constructor
    · rintro ⟨huv, hcol⟩
      exact ⟨(Fin.val_ne_of_ne huv).symm, hcol⟩
    · rintro ⟨hvu, hcol⟩
      exact ⟨fun h => hvu (congrArg Fin.val h).symm, hcol⟩
  rw [hset, Set.ncard_coe_finset]
  have hcard_eq : (Finset.univ.filter (fun v : Fin N => v.val ∈ L)).card = L.toFinset.card := by
    apply Finset.card_bij (fun (v : Fin N) _ => v.val)
    · intro v hv; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    · intro v1 _ v2 _ heq; exact Fin.ext heq
    · intro w hw
      have hwL := List.mem_toFinset.mp hw
      have hwN : w < N := List.mem_range.mp (List.mem_filter.mp hwL).1
      exact ⟨⟨w, hwN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwL⟩, rfl⟩
  rw [hcard_eq, List.toFinset_card_of_nodup hL_nodup]
  exact h2

/-- Convert a rainbow copy of `K_q` in `natColLab N m col hvalid` (`q.choose 2 = m`) into
a `ValidSet q m N 0 col (fun _ _ => true)` witness. -/
lemma validSet_of_rainbow_natCol {q m N : ℕ} {col : ℕ → ℕ → ℕ}
    (hvalid : checkColValid N m col = true) (hm : q.choose 2 = m)
    (f : (⊤ : SimpleGraph (Fin q)).Copy ⊤)
    (hf : IsRainbow f.toHom (natColLab N m col hvalid)) :
    ValidSet q m N 0 col (fun _ _ => true) (Finset.univ.image (fun i => (f i).val)) := by
  classical
  let S : Finset ℕ := Finset.univ.image (fun i => (f i).val)
  have hf_val_inj : Function.Injective (fun i : Fin q => (f i).val) :=
    Fin.val_injective.comp f.injective'
  have hScard : S.card = q := by
    rw [Finset.card_image_of_injective _ hf_val_inj, Finset.card_fin]
  have hf_iff := (isRainbow_top_iff (natColLab N m col hvalid) f).mp hf
  let edgeCol : (⊤ : SimpleGraph (Fin q)).edgeSet → Fin m :=
    EdgeLabeling.pullback (natColLab N m col hvalid) f.toHom
  have hedgeBij : Function.Bijective edgeCol := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf, ?_⟩
    have hcard_e : Fintype.card ↑(⊤ : SimpleGraph (Fin q)).edgeSet
        = ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard := by
      rw [Set.ncard_def, Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast, Set.toFinset_card]
    rw [hcard_e, top_fin_edgeSet_ncard, Fintype.card_fin, hm]
  refine ⟨hScard, ?_, fun _ _ _ _ _ => rfl, Nat.zero_le _, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (f i).isLt
  · intro u1 hu1 v1 hv1 u2 hu2 v2 hv2 hne1 hne2 hcol
    obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp hu2
    obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp hv2
    have hij1 : i1 ≠ j1 := fun h => hne1 (congrArg (fun k => (f k).val) h)
    have hij2 : i2 ≠ j2 := fun h => hne2 (congrArg (fun k => (f k).val) h)
    have hget : (natColLab N m col hvalid).get (f i1) (f j1) (f.injective'.ne hij1)
        = (natColLab N m col hvalid).get (f i2) (f j2) (f.injective'.ne hij2) :=
      Fin.ext hcol
    have hsym := hf_iff i1 j1 i2 j2 hij1 hij2 hget
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · intro c hc
    obtain ⟨⟨e, he⟩, hec⟩ := hedgeBij.2 ⟨c, hc⟩
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hij : i ≠ j := he
      have hval_ne : (f i).val ≠ (f j).val := Fin.val_ne_of_ne (f.injective'.ne hij)
      have hcol_ij : col (f i).val (f j).val = c := congrArg Fin.val hec
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact ⟨(f i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i),
          (f j).val, Finset.mem_image_of_mem _ (Finset.mem_univ j), hlt, hcol_ij⟩
      · have hsym := (checkColValid_sound hvalid (f j).val (f i).val (f j).isLt (f i).isLt hval_ne.symm).1
        exact ⟨(f j).val, Finset.mem_image_of_mem _ (Finset.mem_univ j),
          (f i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i), hgt, hsym.trans hcol_ij⟩

/-- Explicit balanced 6-colouring of $K_{13}$ avoiding rainbow $K_4$. -/
theorem k4_base_exists :
    ∃ C : TopEdgeLabeling (Fin 13) (Fin 6),
      IsBalancedDeg C 2 ∧ ∀ f : (⊤ : SimpleGraph (Fin 4)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  refine ⟨natColLab 13 6 colK4 k4_col_valid,
    natColLab_isBalancedDeg k4_col_valid k4_balanced, ?_⟩
  intro f hf
  have hS := validSet_of_rainbow_natCol k4_col_valid (by decide : (4 : ℕ).choose 2 = 6) f hf
  have hM := matches_root hS
  have hsym : ∀ u v, u < 13 → v < 13 → u ≠ v → colK4 u v = colK4 v u :=
    fun u v hu hv hne => (checkColValid_sound k4_col_valid u v hu hv hne).1
  have hlt : ∀ u v, u < 13 → v < 13 → u ≠ v → colK4 u v < 6 :=
    fun u v hu hv hne => (checkColValid_sound k4_col_valid u v hu hv hne).2
  have hedges := checkEdgesComplete_sound k4_edges_complete
  exact checkCert_sound hsym hlt hedges hS 6 [] 0 0 8191 certK4 k4_cert_ok hM

/-- Verbatim statement of `erdos_811.variants.clemen_wagner` (Clemen–Wagner [ClWa23]). -/
theorem erdos_811_variants_clemen_wagner (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : TopEdgeLabeling (Fin (13 ^ k)) (Fin 6), IsBalanced C ∧
      ∀ f : (⊤ : SimpleGraph (Fin 4)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  obtain ⟨C0, hbal0, hno0⟩ := k4_base_exists
  exact lexPower_exists (by omega : 0 < 6) (by omega : 13 = 2 * 6 + 1) C0 hbal0 hno0 k hk

/-- Verbatim statement of `erdos_811.variants.k4` ($K_4$ does not have the rainbow property). -/
theorem erdos_811_variants_k4 :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 4)) := by
  obtain ⟨C0, hbal0, hno0⟩ := k4_base_exists
  exact not_hasRainbowProperty_of_base (by omega) (by omega) (by decide) C0 hbal0 hno0

/-- Explicit balanced 10-colouring of $K_{21}$ avoiding rainbow $K_5$
(an independent public Lean development, github.com/KitaKen1/erdos-811-lean, reports its own ten-colouring of $K_{21}$; no priority claim is made here). -/
theorem k5_base_exists :
    ∃ C : TopEdgeLabeling (Fin 21) (Fin 10),
      IsBalancedDeg C 2 ∧ ∀ f : (⊤ : SimpleGraph (Fin 5)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  refine ⟨natColLab 21 10 colK5 k5_col_valid,
    natColLab_isBalancedDeg k5_col_valid k5_balanced, ?_⟩
  intro f hf
  have hS := validSet_of_rainbow_natCol k5_col_valid (by decide : (5 : ℕ).choose 2 = 10) f hf
  have hM := matches_root hS
  have hsym : ∀ u v, u < 21 → v < 21 → u ≠ v → colK5 u v = colK5 v u :=
    fun u v hu hv hne => (checkColValid_sound k5_col_valid u v hu hv hne).1
  have hlt : ∀ u v, u < 21 → v < 21 → u ≠ v → colK5 u v < 10 :=
    fun u v hu hv hne => (checkColValid_sound k5_col_valid u v hu hv hne).2
  have hedges := checkEdgesComplete_sound k5_edges_complete
  exact checkCert_sound hsym hlt hedges hS 7 [] 0 0 2097151 certK5 k5_cert_ok hM

/-- $K_5$ does not have the rainbow property (resolves the smallest open case of Erdős #811). -/
theorem not_hasRainbowProperty_k5 :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 5)) := by
  obtain ⟨C0, hbal0, hno0⟩ := k5_base_exists
  exact not_hasRainbowProperty_of_base (by omega) (by omega) (by decide) C0 hbal0 hno0

end ExplicitWitnesses

section TwoLayerFiniteCases

/-- Layer-swap automorphism $\tau$ of `twoLayerLab m s1`:
`(x, false) ↦ (x, true)`, `(x, true) ↦ (x + s1, false)`, `none ↦ none`. -/
def twoLayerSwap (m s1 : ℕ) : Option (ZMod m × Bool) ≃ Option (ZMod m × Bool) where
  toFun
    | some (x, false) => some (x, true)
    | some (x, true)  => some (x + (s1 : ZMod m), false)
    | none            => none
  invFun
    | some (x, false) => some (x - (s1 : ZMod m), true)
    | some (x, true)  => some (x, false)
    | none            => none
  left_inv v := by rcases v with _ | ⟨x, _ | _⟩ <;> simp
  right_inv v := by rcases v with _ | ⟨x, _ | _⟩ <;> simp

lemma twoLayerFun_swap (m s1 : ℕ) (u v : Option (ZMod m × Bool)) (h : u ≠ v) :
    twoLayerFun m s1 (twoLayerSwap m s1 u) (twoLayerSwap m s1 v)
      = twoLayerFun m s1 u v + (s1 : ZMod m) := by
  rcases u with _ | ⟨x, _ | _⟩ <;> rcases v with _ | ⟨y, _ | _⟩
  · exact absurd rfl h
  · simp [twoLayerSwap, twoLayerFun]
  · simp [twoLayerSwap, twoLayerFun]; ring
  · simp [twoLayerSwap, twoLayerFun]
  · simp [twoLayerSwap, twoLayerFun]
  · simp [twoLayerSwap, twoLayerFun]; ring
  · simp [twoLayerSwap, twoLayerFun]; ring
  · simp [twoLayerSwap, twoLayerFun]; ring
  · simp [twoLayerSwap, twoLayerFun]; ring

/-- Translation automorphism $T_t$ of `twoLayerLab m s1`: `(x, b) ↦ (x + t, b)`, `none ↦ none`. -/
def twoLayerTrans (m : ℕ) (t : ZMod m) : Option (ZMod m × Bool) ≃ Option (ZMod m × Bool) where
  toFun
    | some (x, b) => some (x + t, b)
    | none        => none
  invFun
    | some (x, b) => some (x - t, b)
    | none        => none
  left_inv v := by rcases v with _ | ⟨x, b⟩ <;> simp
  right_inv v := by rcases v with _ | ⟨x, b⟩ <;> simp

lemma twoLayerFun_trans (m s1 : ℕ) (t : ZMod m) (u v : Option (ZMod m × Bool)) (h : u ≠ v) :
    twoLayerFun m s1 (twoLayerTrans m t u) (twoLayerTrans m t v)
      = twoLayerFun m s1 u v + 2 * t := by
  rcases u with _ | ⟨x, _ | _⟩ <;> rcases v with _ | ⟨y, _ | _⟩
  · exact absurd rfl h
  · simp [twoLayerTrans, twoLayerFun]; ring
  · simp [twoLayerTrans, twoLayerFun]; ring
  · simp [twoLayerTrans, twoLayerFun]; ring
  · simp [twoLayerTrans, twoLayerFun]; ring
  · simp [twoLayerTrans, twoLayerFun]; ring
  · simp [twoLayerTrans, twoLayerFun]; ring
  · simp [twoLayerTrans, twoLayerFun]; ring
  · simp [twoLayerTrans, twoLayerFun]; ring

/-- Unit-scaling automorphism $M_u$ of `twoLayerLab m s1` for `u : (ZMod m)ˣ` fixing `s1`. -/
def twoLayerScale (m : ℕ) (u : (ZMod m)ˣ) : Option (ZMod m × Bool) ≃ Option (ZMod m × Bool) where
  toFun
    | some (x, b) => some ((u : ZMod m) * x, b)
    | none        => none
  invFun
    | some (x, b) => some (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * x, b)
    | none        => none
  left_inv v := by
    rcases v with _ | ⟨x, b⟩
    · rfl
    · simp [← mul_assoc]
  right_inv v := by
    rcases v with _ | ⟨x, b⟩
    · rfl
    · simp [← mul_assoc]

lemma twoLayerTrans_some (m : ℕ) (t x : ZMod m) (b : Bool) :
    twoLayerTrans m t (some (x, b)) = some (x + t, b) := rfl

lemma twoLayerTrans_none (m : ℕ) (t : ZMod m) :
    twoLayerTrans m t none = none := rfl

lemma twoLayerScale_some (m : ℕ) (u : (ZMod m)ˣ) (x : ZMod m) (b : Bool) :
    twoLayerScale m u (some (x, b)) = some ((u : ZMod m) * x, b) := rfl

lemma twoLayerScale_none (m : ℕ) (u : (ZMod m)ˣ) :
    twoLayerScale m u none = none := rfl

lemma twoLayerFun_scale (m s1 : ℕ) (u : (ZMod m)ˣ)
    (hus : (u : ZMod m) * (s1 : ZMod m) = (s1 : ZMod m))
    (x y : Option (ZMod m × Bool)) (h : x ≠ y) :
    twoLayerFun m s1 (twoLayerScale m u x) (twoLayerScale m u y)
      = (u : ZMod m) * twoLayerFun m s1 x y := by
  rcases x with _ | ⟨a, _ | _⟩ <;> rcases y with _ | ⟨b, _ | _⟩
  · exact absurd rfl h
  · simp only [twoLayerScale_none, twoLayerScale_some, twoLayerFun]; ring
  · simp only [twoLayerScale_none, twoLayerScale_some, twoLayerFun]; rw [mul_add, hus]; ring
  · simp only [twoLayerScale_none, twoLayerScale_some, twoLayerFun]; ring
  · simp only [twoLayerScale_some, twoLayerFun]; ring
  · simp only [twoLayerScale_some, twoLayerFun]; ring
  · simp only [twoLayerScale_none, twoLayerScale_some, twoLayerFun]; rw [mul_add, hus]; ring
  · simp only [twoLayerScale_some, twoLayerFun]; ring
  · simp only [twoLayerScale_some, twoLayerFun]; rw [mul_add, mul_add, hus]

/-- Helper: compose a clique copy with a vertex bijection preserving rainbow-ness via colour bijection. -/
def mapCopy {q : ℕ} {V : Type*} (e : V ≃ V) (f : (⊤ : SimpleGraph (Fin q)).Copy (⊤ : SimpleGraph V)) :
    (⊤ : SimpleGraph (Fin q)).Copy (⊤ : SimpleGraph V) where
  toHom :=
    { toFun := fun i => e (f i)
      map_rel' := fun {_ _} h => e.injective.ne (f.injective'.ne h) }
  injective' := e.injective.comp f.injective'

lemma isRainbow_mapCopy {q m s1 : ℕ} (eV : Option (ZMod m × Bool) ≃ Option (ZMod m × Bool))
    (eK : ZMod m ≃ ZMod m)
    (hcol : ∀ u v, u ≠ v → twoLayerFun m s1 (eV u) (eV v) = eK (twoLayerFun m s1 u v))
    (f : (⊤ : SimpleGraph (Fin q)).Copy ⊤)
    (hf : IsRainbow f.toHom (twoLayerLab m s1)) :
    IsRainbow (mapCopy eV f).toHom (twoLayerLab m s1) := by
  rw [isRainbow_top_iff] at hf ⊢
  intro a b c d hab hcd heq
  apply hf a b c d hab hcd
  rw [twoLayerLab_get, twoLayerLab_get] at heq ⊢
  change twoLayerFun m s1 (eV (f a)) (eV (f b)) = twoLayerFun m s1 (eV (f c)) (eV (f d)) at heq
  have hne1 : f a ≠ f b := f.injective'.ne hab
  have hne2 : f c ≠ f d := f.injective'.ne hcd
  rw [hcol _ _ hne1, hcol _ _ hne2] at heq
  exact eK.injective heq

/-- Canonical encoding `Option (ZMod m × Bool) → {0, ..., 2 * m}` matching `col2Layer m s1`. -/
def encV (m : ℕ) : Option (ZMod m × Bool) → ℕ
  | some (x, false) => x.val
  | some (x, true)  => x.val + m
  | none            => 2 * m

lemma encV_lt {m : ℕ} [NeZero m] (v : Option (ZMod m × Bool)) : encV m v < 2 * m + 1 := by
  rcases v with _ | ⟨x, _ | _⟩
  · simp [encV]
  · simp only [encV]; have := ZMod.val_lt x; omega
  · simp only [encV]; have := ZMod.val_lt x; omega

lemma encV_inj {m : ℕ} [NeZero m] : Function.Injective (encV m) := by
  intro u v h
  rcases u with _ | ⟨x, _ | _⟩ <;> rcases v with _ | ⟨y, _ | _⟩ <;> simp only [encV] at h
  · rfl
  · have := ZMod.val_lt y; omega
  · have := ZMod.val_lt y; omega
  · have := ZMod.val_lt x; omega
  · exact congrArg (fun z => some (z, false)) (ZMod.val_injective m h)
  · have := ZMod.val_lt x; have := ZMod.val_lt y; omega
  · have := ZMod.val_lt x; omega
  · have := ZMod.val_lt x; have := ZMod.val_lt y; omega
  · exact congrArg (fun z => some (z, true)) (ZMod.val_injective m (by omega))

lemma col2Layer_encV {m s1 : ℕ} [NeZero m] (u v : Option (ZMod m × Bool)) (h : u ≠ v) :
    col2Layer m s1 (encV m u) (encV m v) = (twoLayerFun m s1 u v).val := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rcases u with _ | ⟨x, _ | _⟩ <;> rcases v with _ | ⟨y, _ | _⟩
  · exact absurd rfl h
  · have hy := ZMod.val_lt y
    simp only [encV, col2Layer, beq_self_eq_true, ↓reduceIte, hy, twoLayerFun]
    rw [← ZMod.val_natCast (n := m) (2 * y.val)]
    congr 1; simp
  · have hy := ZMod.val_lt y
    have hge : ¬ (y.val + m < m) := by omega
    simp only [encV, col2Layer, beq_self_eq_true, ↓reduceIte, hge, Nat.add_sub_cancel, twoLayerFun]
    rw [← ZMod.val_natCast (n := m) (2 * y.val + s1)]
    congr 1; push_cast; simp
  · have hx := ZMod.val_lt x
    have hne : (x.val == 2 * m) = false := beq_false_of_ne (by omega)
    simp only [encV, col2Layer, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx, twoLayerFun]
    rw [← ZMod.val_natCast (n := m) (2 * x.val)]
    congr 1; simp
  · have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
    have hnx : (x.val == 2 * m) = false := beq_false_of_ne (by omega)
    have hny : (y.val == 2 * m) = false := beq_false_of_ne (by omega)
    simp only [encV, col2Layer, hnx, hny, Bool.false_eq_true, ↓reduceIte, hx, hy, twoLayerFun]
    rw [ZMod.val_add]
  · have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
    have hnx : (x.val == 2 * m) = false := beq_false_of_ne (by omega)
    have hny : (y.val + m == 2 * m) = false := beq_false_of_ne (by omega)
    have hge : ¬ (y.val + m < m) := by omega
    simp only [encV, col2Layer, hnx, hny, Bool.false_eq_true, ↓reduceIte, hx, hge,
      Nat.add_sub_cancel, twoLayerFun]
    rw [ZMod.val_add]
  · have hx := ZMod.val_lt x
    have hnx : (x.val + m == 2 * m) = false := beq_false_of_ne (by omega)
    have hge : ¬ (x.val + m < m) := by omega
    simp only [encV, col2Layer, hnx, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hge,
      Nat.add_sub_cancel, twoLayerFun]
    rw [← ZMod.val_natCast (n := m) (2 * x.val + s1)]
    congr 1; push_cast; simp
  · have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
    have hnx : (x.val + m == 2 * m) = false := beq_false_of_ne (by omega)
    have hny : (y.val == 2 * m) = false := beq_false_of_ne (by omega)
    have hge : ¬ (x.val + m < m) := by omega
    simp only [encV, col2Layer, hnx, hny, Bool.false_eq_true, ↓reduceIte, hge, hy,
      Nat.add_sub_cancel, twoLayerFun]
    rw [ZMod.val_add]
  · have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
    have hnx : (x.val + m == 2 * m) = false := beq_false_of_ne (by omega)
    have hny : (y.val + m == 2 * m) = false := beq_false_of_ne (by omega)
    have hgex : ¬ (x.val + m < m) := by omega
    have hgey : ¬ (y.val + m < m) := by omega
    simp only [encV, col2Layer, hnx, hny, Bool.false_eq_true, ↓reduceIte, hgex, hgey,
      Nat.add_sub_cancel, twoLayerFun]
    rw [← ZMod.val_natCast (n := m) (x.val + y.val + s1)]
    congr 1; push_cast; simp

lemma col2Layer_valid {m s1 : ℕ} (hm : 1 ≤ m) :
    ∀ u v, u < 2 * m + 1 → v < 2 * m + 1 → u ≠ v →
      col2Layer m s1 u v = col2Layer m s1 v u ∧ col2Layer m s1 u v < m := by
  intro u v hu hv huv
  unfold col2Layer
  constructor
  · by_cases hu2 : u = 2 * m <;> by_cases hv2 : v = 2 * m
    · exact absurd (hu2.trans hv2.symm) huv
    · simp [hu2, hv2]
    · simp [hu2, hv2]
    · simp only [beq_false_of_ne hu2, beq_false_of_ne hv2, Bool.false_eq_true, ↓reduceIte]
      by_cases hum : u < m <;> by_cases hvm : v < m <;> simp [hum, hvm, add_comm]
  · split_ifs <;> exact Nat.mod_lt _ (by omega)

/-- Generic symmetry-reduction bridge from orbital representative certificates in `Erdos811CertCore`
to rainbow-$K_q$-freeness of `twoLayerLab m s1`. -/
theorem twoLayer_noRainbow_of_rep_certs {q m s1 : ℕ} (hq : 8 ≤ q) (hm : m = q.choose 2)
    (hm2 : 2 ≤ m) (orbMin : ℕ → ℕ) (U reps : List ℕ) (edgesOfCol : ℕ → List (ℕ × ℕ))
    (hU_valid : ∀ u ∈ U, Nat.Coprime u m ∧ (u * s1) % m = s1 % m)
    (hU_hit : ∀ d : Fin m, d.val ≠ 0 → ∃ u ∈ U, (u * d.val) % m = orbMin d.val)
    (hU_inv : ∀ u ∈ U, ∀ d : Fin m, orbMin ((u * d.val) % m) = orbMin d.val)
    (hreps : ∀ d : Fin m, d.val ≠ 0 → orbMin d.val ≤ orbMin ((m - d.val) % m) → orbMin d.val ∈ reps)
    (hedges : checkEdgesComplete (2 * m + 1) (col2Layer m s1) edgesOfCol = true)
    (hcert_rep : ∀ r ∈ reps, ∃ omask cert,
      ((List.range m).all fun d => if d == 0 then true else omask.testBit d == decide (r ≤ orbMin d)) = true ∧
      (match tryAdd q (col2Layer m s1) (validOrbMask m omask) 0 r [] 0 0 ((1 <<< (2 * m + 1)) - 1) with
       | none => true
       | some (ch, chm, um, am) =>
           checkCert q m (2 * m + 1) 4 (col2Layer m s1) (validOrbMask m omask) edgesOfCol 10 ch chm um am cert) = true) :
    ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom (twoLayerLab m s1) := by
  classical
  have : NeZero m := ⟨by omega⟩
  intro f0 hf0
  -- Step 1: Ensure layer-0 count |A| ≥ 4 by applying twoLayerSwap if needed
  let S0 : Finset (Option (ZMod m × Bool)) := Finset.univ.image f0
  let A0 : Finset (ZMod m) := Finset.univ.filter (fun x => some (x, false) ∈ S0)
  let B0 : Finset (ZMod m) := Finset.univ.filter (fun x => some (x, true) ∈ S0)
  have hS0card : S0.card = q := by
    dsimp only [S0]
    have hinj : Function.Injective (⇑f0) := f0.injective'
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hAB0 : q - 1 ≤ A0.card + B0.card := by
    have hsub : S0 ⊆ A0.image (fun x => some (x, false)) ∪ B0.image (fun x => some (x, true))
        ∪ ({none} : Finset (Option (ZMod m × Bool))) := by
      intro v hv
      rcases v with _ | ⟨x, _ | _⟩
      · simp
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩))
    have hle := Finset.card_le_card hsub
    have h1 : (A0.image (fun x => (some (x, false) : Option (ZMod m × Bool)))
          ∪ B0.image (fun x => some (x, true))
          ∪ ({none} : Finset (Option (ZMod m × Bool)))).card
        ≤ (A0.image (fun x => (some (x, false) : Option (ZMod m × Bool)))).card
          + (B0.image (fun x => (some (x, true) : Option (ZMod m × Bool)))).card
          + ({none} : Finset (Option (ZMod m × Bool))).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h2 : (A0.image (fun x => (some (x, false) : Option (ZMod m × Bool)))).card ≤ A0.card := Finset.card_image_le
    have h3 : (B0.image (fun x => (some (x, true) : Option (ZMod m × Bool)))).card ≤ B0.card := Finset.card_image_le
    have h4 : ({none} : Finset (Option (ZMod m × Bool))).card = 1 := Finset.card_singleton _
    omega
  obtain ⟨f1, hf1, hA1_ge⟩ : ∃ f1 : (⊤ : SimpleGraph (Fin q)).Copy ⊤,
      IsRainbow f1.toHom (twoLayerLab m s1) ∧
      4 ≤ (Finset.univ.filter (fun x : ZMod m => some (x, false) ∈ Finset.univ.image f1)).card := by
    by_cases hA : 4 ≤ A0.card
    · exact ⟨f0, hf0, hA⟩
    · have hB : 4 ≤ B0.card := by omega
      let f1 := mapCopy (twoLayerSwap m s1) f0
      have hf1 : IsRainbow f1.toHom (twoLayerLab m s1) :=
        isRainbow_mapCopy (twoLayerSwap m s1) (Equiv.addRight (s1 : ZMod m))
          (fun u v huv => twoLayerFun_swap m s1 u v huv) f0 hf0
      refine ⟨f1, hf1, ?_⟩
      let A1 := Finset.univ.filter (fun x : ZMod m => some (x, false) ∈ Finset.univ.image f1)
      have hBsub : B0.image (fun x => x + (s1 : ZMod m)) ⊆ A1 := by
        intro y hy
        obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hy
        have hxS : some (x, true) ∈ S0 := (Finset.mem_filter.mp hxB).2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxS
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩⟩
        change twoLayerSwap m s1 (f0 i) = some (x + (s1 : ZMod m), false)
        rw [hi]; rfl
      have hinj : Function.Injective (fun x : ZMod m => x + (s1 : ZMod m)) := add_left_injective _
      have hcard := Finset.card_le_card hBsub
      rw [Finset.card_image_of_injective _ hinj] at hcard
      change 4 ≤ A1.card
      omega
  -- Step 2: Pick (x0, y0) ∈ A1.offDiag minimising orbMin ((y - x).val)
  let S1 : Finset (Option (ZMod m × Bool)) := Finset.univ.image f1
  let A1 : Finset (ZMod m) := Finset.univ.filter (fun x => some (x, false) ∈ S1)
  have hA1_off_ne : A1.offDiag.Nonempty := by
    rw [← Finset.card_pos, Finset.offDiag_card]
    have h1 : 4 ≤ A1.card := hA1_ge
    have h2 : 4 * A1.card ≤ A1.card * A1.card := Nat.mul_le_mul_right A1.card h1
    omega
  obtain ⟨⟨x0, y0⟩, hxy0_mem, hxy0_min⟩ :=
    Finset.exists_min_image A1.offDiag (fun p => orbMin ((p.2 - p.1).val)) hA1_off_ne
  have hxy0' := Finset.mem_offDiag.mp hxy0_mem
  have hd0_ne : (y0 - x0).val ≠ 0 := by
    intro h0
    apply hxy0'.2.2
    have : y0 - x0 = 0 := by rw [← ZMod.natCast_zmod_val (y0 - x0), h0, Nat.cast_zero]
    exact (sub_eq_zero.mp this).symm
  let r := orbMin (y0 - x0).val
  obtain ⟨u, huU, hur⟩ := hU_hit ⟨(y0 - x0).val, ZMod.val_lt _⟩ hd0_ne
  dsimp only at hur
  have hneg_val : (x0 - y0).val = (m - (y0 - x0).val) % m := by
    have hlt := ZMod.val_lt (y0 - x0)
    have hle : (y0 - x0).val ≤ m := le_of_lt hlt
    have hcast : ((m - (y0 - x0).val : ℕ) : ZMod m) = x0 - y0 := by
      have h1 : ((m - (y0 - x0).val : ℕ) : ZMod m) + ((y0 - x0).val : ZMod m) = (m : ZMod m) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hle]
      rw [ZMod.natCast_self, ZMod.natCast_zmod_val] at h1
      linear_combination h1
    rw [← ZMod.val_natCast (n := m) (m - (y0 - x0).val), hcast]
  have hr_le_neg : orbMin (y0 - x0).val ≤ orbMin ((m - (y0 - x0).val) % m) := by
    rw [← hneg_val]
    exact hxy0_min (y0, x0) (Finset.mem_offDiag.mpr ⟨hxy0'.2.1, hxy0'.1, hxy0'.2.2.symm⟩)
  have hr_mem : r ∈ reps := hreps ⟨(y0 - x0).val, ZMod.val_lt _⟩ hd0_ne hr_le_neg
  have hr_lt : r < m := by
    dsimp only [r]; rw [← hur]; exact Nat.mod_lt _ (by omega)
  obtain ⟨hcop, hus_mod⟩ := hU_valid u huU
  have hu_unit : IsUnit (u : ZMod m) := (ZMod.isUnit_iff_coprime u m).mpr hcop
  let uU : (ZMod m)ˣ := hu_unit.unit
  have huU_val : (uU : ZMod m) = (u : ZMod m) := IsUnit.unit_spec hu_unit
  have hus_eq : (uU : ZMod m) * (s1 : ZMod m) = (s1 : ZMod m) := by
    rw [huU_val]
    have h1 : ((u * s1 : ℕ) : ZMod m) = (((u * s1) % m : ℕ) : ZMod m) := by
      rw [ZMod.natCast_mod]
    have h2 : ((s1 : ℕ) : ZMod m) = (((s1 % m) : ℕ) : ZMod m) := by
      rw [ZMod.natCast_mod]
    calc (u : ZMod m) * (s1 : ZMod m) = ((u * s1 : ℕ) : ZMod m) := by push_cast; rfl
      _ = (((u * s1) % m : ℕ) : ZMod m) := h1
      _ = (((s1 % m) : ℕ) : ZMod m) := by rw [hus_mod]
      _ = (s1 : ZMod m) := h2.symm
  -- Step 3: Canonicalize f1 via translation T_{-x0} and scaling M_{uU}
  let f2 := mapCopy (twoLayerTrans m (-x0)) f1
  have hf2 : IsRainbow f2.toHom (twoLayerLab m s1) :=
    isRainbow_mapCopy (twoLayerTrans m (-x0)) (Equiv.addRight (2 * (-x0)))
      (fun a b hab => twoLayerFun_trans m s1 (-x0) a b hab) f1 hf1
  let f3 := mapCopy (twoLayerScale m uU) f2
  have hf3 : IsRainbow f3.toHom (twoLayerLab m s1) :=
    isRainbow_mapCopy (twoLayerScale m uU) (Units.mulLeft uU)
      (fun a b hab => twoLayerFun_scale m s1 uU hus_eq a b hab) f2 hf2
  -- Extract certificate for r
  obtain ⟨omask, cert, homask_spec, hcert_ok⟩ := hcert_rep r hr_mem
  -- Map f3 via encV m to S : Finset ℕ
  let S : Finset ℕ := Finset.univ.image (fun i => encV m (f3 i))
  have hf3_enc_inj : Function.Injective (fun i : Fin q => encV m (f3 i)) :=
    encV_inj.comp f3.injective'
  have hScard : S.card = q := by
    rw [Finset.card_image_of_injective _ hf3_enc_inj, Finset.card_fin]
  -- Helper: relate membership in S of a < m back to A1
  have hS_layer0 : ∀ a ∈ S, a < m →
      ∃ x ∈ A1, ((uU : ZMod m) * (x - x0)).val = a := by
    intro a ha ham
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    change encV m (twoLayerScale m uU (twoLayerTrans m (-x0) (f1 i))) = a at hi
    rcases hf1i : f1 i with _ | ⟨x, _ | _⟩
    · rw [hf1i] at hi
      simp only [twoLayerTrans_none, twoLayerScale_none, encV] at hi; omega
    · rw [hf1i] at hi
      simp only [twoLayerTrans_some, twoLayerScale_some, encV, ← sub_eq_add_neg] at hi
      have hxA1 : x ∈ A1 := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hf1i⟩⟩
      exact ⟨x, hxA1, hi⟩
    · rw [hf1i] at hi
      simp only [twoLayerTrans_some, twoLayerScale_some, encV] at hi
      omega
  -- Check 0 ∈ S and r ∈ S
  have h0S : 0 ∈ S := by
    have hx0S1 : some (x0, false) ∈ S1 := (Finset.mem_filter.mp hxy0'.1).2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx0S1
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    change encV m (twoLayerScale m uU (twoLayerTrans m (-x0) (f1 i))) = 0
    rw [hi, twoLayerTrans_some, twoLayerScale_some]
    simp [encV]
  have hrS : r ∈ S := by
    have hy0S1 : some (y0, false) ∈ S1 := (Finset.mem_filter.mp hxy0'.2.1).2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy0S1
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    change encV m (twoLayerScale m uU (twoLayerTrans m (-x0) (f1 i))) = r
    rw [hi, twoLayerTrans_some, twoLayerScale_some]
    simp only [encV, ← sub_eq_add_neg, huU_val]
    have hval : ((u : ZMod m) * (y0 - x0)).val = (u * (y0 - x0).val) % m := by
      rw [← ZMod.val_natCast (n := m) (u * (y0 - x0).val)]
      congr 1; simp
    rw [hval, hur]
  -- Check 4 ≤ (S.filter (· < m)).card
  have hminA : 4 ≤ (S.filter (· < m)).card := by
    let φ : ZMod m → ℕ := fun x => ((uU : ZMod m) * (x - x0)).val
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have h1 : (uU : ZMod m) * (a - x0) = (uU : ZMod m) * (b - x0) := ZMod.val_injective m hab
      have h2 : a - x0 = b - x0 := (Units.mul_right_inj uU).mp h1
      exact sub_left_inj.mp h2
    have hsub : A1.image φ ⊆ S.filter (· < m) := by
      intro w hw
      obtain ⟨x, hxA1, rfl⟩ := Finset.mem_image.mp hw
      have hxS1 : some (x, false) ∈ S1 := (Finset.mem_filter.mp hxA1).2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxS1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩, ZMod.val_lt _⟩
      change encV m (twoLayerScale m uU (twoLayerTrans m (-x0) (f1 i))) = φ x
      rw [hi]
      simp [twoLayerTrans, twoLayerScale, encV, φ, ← sub_eq_add_neg]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hφ_inj] at hle
    exact hA1_ge.trans hle
  -- Check orbital canonicalisation validOrbMask m omask a b = true for all distinct a, b ∈ S
  have horb_ok : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → validOrbMask m omask a b = true := by
    intro a ha b hb hab
    unfold validOrbMask
    by_cases hlt : a < m ∧ b < m
    · simp only [hlt.1, hlt.2, decide_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true]
      obtain ⟨xa, hxaA1, hxa_val⟩ := hS_layer0 a ha hlt.1
      obtain ⟨xb, hxbA1, hxb_val⟩ := hS_layer0 b hb hlt.2
      have hxa_ne_xb : xa ≠ xb := fun heq => hab (by rw [← hxa_val, ← hxb_val, heq])
      have hcheck_dir : ∀ (p1 p2 : ZMod m), p1 ∈ A1 → p2 ∈ A1 → p1 ≠ p2 →
          omask.testBit ((((uU : ZMod m) * (p2 - x0)).val + m - ((uU : ZMod m) * (p1 - x0)).val) % m) = true := by
        intro p1 p2 hp1 hp2 hpne
        set z1 := (uU : ZMod m) * (p1 - x0)
        set z2 := (uU : ZMod m) * (p2 - x0)
        have hdiff_val : (z2.val + m - z1.val) % m = (z2 - z1).val := by
          have hz1 := ZMod.val_lt z1; have hz2 := ZMod.val_lt z2
          have h1 : (((z2.val + m - z1.val : ℕ) : ZMod m)) = z2 - z1 := by
            have hle : z1.val ≤ z2.val + m := by omega
            have hcast : ((z2.val + m - z1.val : ℕ) : ZMod m) + (z1.val : ZMod m)
                = ((z2.val + m : ℕ) : ZMod m) := by
              rw [← Nat.cast_add, Nat.sub_add_cancel hle]
            rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val,
                ZMod.natCast_zmod_val] at hcast
            exact eq_sub_of_add_eq hcast
          rw [← ZMod.val_natCast (n := m) (z2.val + m - z1.val), h1]
        rw [hdiff_val]
        have hz_eq : z2 - z1 = (u : ZMod m) * (p2 - p1) := by
          dsimp only [z1, z2]; rw [huU_val]; ring
        have hd_val : (z2 - z1).val = (u * (p2 - p1).val) % m := by
          rw [hz_eq, ← ZMod.val_natCast (n := m) (u * (p2 - p1).val)]
          congr 1; simp
        have hd_ne : (z2 - z1).val ≠ 0 := by
          intro h0
          have hzz : z2 - z1 = 0 := by rw [← ZMod.natCast_zmod_val (z2 - z1), h0, Nat.cast_zero]
          have : (uU : ZMod m) * (p2 - p1) = 0 := by rw [huU_val, ← hz_eq]; exact hzz
          have : p2 - p1 = 0 := by
            have := (Units.mul_right_inj uU).mp (this.trans (mul_zero _).symm)
            exact this
          exact hpne (sub_eq_zero.mp this).symm
        have horb_ge : r ≤ orbMin (z2 - z1).val := by
          rw [hd_val, hU_inv u huU ⟨(p2 - p1).val, ZMod.val_lt _⟩]
          exact hxy0_min (p1, p2) (Finset.mem_offDiag.mpr ⟨hp1, hp2, hpne⟩)
        rw [List.all_eq_true] at homask_spec
        have hspec := homask_spec (z2 - z1).val (List.mem_range.mpr (ZMod.val_lt _))
        rw [beq_false_of_ne hd_ne] at hspec
        simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hspec
        rw [hspec, decide_eq_true_eq]
        exact horb_ge
      rw [← hxa_val, ← hxb_val]
      exact ⟨hcheck_dir xa xb hxaA1 hxbA1 hxa_ne_xb, hcheck_dir xb xa hxbA1 hxaA1 hxa_ne_xb.symm⟩
    · have hbf : (decide (a < m) && decide (b < m)) = false := by
        by_cases ha' : a < m
        · have hb' : ¬ b < m := fun hb' => hlt ⟨ha', hb'⟩
          simp [ha', hb']
        · simp [ha']
      simp [hbf]
  -- Assemble ValidSet for S
  have hf3_iff := (isRainbow_top_iff (twoLayerLab m s1) f3).mp hf3
  let edgeCol : (⊤ : SimpleGraph (Fin q)).edgeSet → ZMod m :=
    EdgeLabeling.pullback (twoLayerLab m s1) f3.toHom
  have hedgeBij : Function.Bijective edgeCol := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf3, ?_⟩
    have hcard_e : Fintype.card ↑(⊤ : SimpleGraph (Fin q)).edgeSet
        = ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard := by
      rw [Set.ncard_def, Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast, Set.toFinset_card]
    rw [hcard_e, top_fin_edgeSet_ncard, ZMod.card, hm]
  have hS : ValidSet q m (2 * m + 1) 4 (col2Layer m s1) (validOrbMask m omask) S := by
    refine ⟨hScard, ?_, horb_ok, hminA, ?_, ?_⟩
    · intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact encV_lt _
    · intro u1 hu1 v1 hv1 u2 hu2 v2 hv2 hne1 hne2 hcol
      obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp hu2
      obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp hv2
      have hij1 : i1 ≠ j1 := fun h => hne1 (congrArg (fun k => encV m (f3 k)) h)
      have hij2 : i2 ≠ j2 := fun h => hne2 (congrArg (fun k => encV m (f3 k)) h)
      have hne1' : f3 i1 ≠ f3 j1 := f3.injective'.ne hij1
      have hne2' : f3 i2 ≠ f3 j2 := f3.injective'.ne hij2
      rw [col2Layer_encV _ _ hne1', col2Layer_encV _ _ hne2'] at hcol
      have hget : (twoLayerLab m s1).get (f3 i1) (f3 j1) (f3.injective'.ne hij1)
          = (twoLayerLab m s1).get (f3 i2) (f3 j2) (f3.injective'.ne hij2) :=
        ZMod.val_injective m hcol
      have hsym := hf3_iff i1 j1 i2 j2 hij1 hij2 hget
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · intro c hc
      let cz : ZMod m := (c : ZMod m)
      have hcz_val : cz.val = c := by
        dsimp only [cz]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hc]
      obtain ⟨⟨e, he⟩, hec⟩ := hedgeBij.2 cz
      induction e using Sym2.inductionOn with
      | _ i j =>
        have hij : i ≠ j := he
        have hne_f : f3 i ≠ f3 j := f3.injective'.ne hij
        have hne_enc : encV m (f3 i) ≠ encV m (f3 j) := encV_inj.ne hne_f
        have hcol_ij : col2Layer m s1 (encV m (f3 i)) (encV m (f3 j)) = c := by
          rw [col2Layer_encV _ _ hne_f]
          exact (congrArg ZMod.val hec).trans hcz_val
        rcases lt_or_gt_of_ne hne_enc with hlt | hgt
        · exact ⟨encV m (f3 i), Finset.mem_image_of_mem _ (Finset.mem_univ i),
            encV m (f3 j), Finset.mem_image_of_mem _ (Finset.mem_univ j), hlt, hcol_ij⟩
        · have hsym := (col2Layer_valid (s1 := s1) (by omega : 1 ≤ m) (encV m (f3 j)) (encV m (f3 i))
            (encV_lt _) (encV_lt _) hne_enc.symm).1
          exact ⟨encV m (f3 j), Finset.mem_image_of_mem _ (Finset.mem_univ j),
            encV m (f3 i), Finset.mem_image_of_mem _ (Finset.mem_univ i), hgt, hsym.trans hcol_ij⟩
  -- Apply tryAdd_sound on (0, r) and checkCert_sound!
  have hsym : ∀ a b, a < 2 * m + 1 → b < 2 * m + 1 → a ≠ b → col2Layer m s1 a b = col2Layer m s1 b a :=
    fun a b ha hb hne => (col2Layer_valid (by omega : 1 ≤ m) a b ha hb hne).1
  have hlt : ∀ a b, a < 2 * m + 1 → b < 2 * m + 1 → a ≠ b → col2Layer m s1 a b < m :=
    fun a b ha hb hne => (col2Layer_valid (by omega : 1 ≤ m) a b ha hb hne).2
  have hM0 := matches_root hS
  obtain ⟨ch', chm', um', am', htry, hM'⟩ := tryAdd_sound hsym hlt hS h0S hrS hM0
  rw [htry] at hcert_ok
  exact checkCert_sound hsym hlt (checkEdgesComplete_sound hedges) hS 10 ch' chm' um' am' cert hcert_ok hM'

/-- $C_{28, 7}$ on $K_{57}$ contains no rainbow $K_8$. -/
theorem twoLayer_noRainbow_k8 :
    ∀ f : (⊤ : SimpleGraph (Fin 8)).Copy ⊤, ¬ IsRainbow f.toHom (twoLayerLab 28 7) := by
  apply twoLayer_noRainbow_of_rep_certs (q := 8) (m := 28) (s1 := 7)
    (by omega) (by decide) (by omega) orbMin28 [1, 5, 9, 13, 17, 25] [1, 2, 4, 7, 14] edgesOfCol8
  · decide
  · decide
  · decide
  · decide
  · exact k8_edges_complete
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨orbMask8_1, certK8_1, k8_orbMask_1_spec, k8_cert_1_ok⟩
    · exact ⟨orbMask8_2, certK8_2, k8_orbMask_2_spec, k8_cert_2_ok⟩
    · exact ⟨orbMask8_4, certK8_4, k8_orbMask_4_spec, k8_cert_4_ok⟩
    · exact ⟨orbMask8_7, certK8_7, k8_orbMask_7_spec, k8_cert_7_ok⟩
    · exact ⟨orbMask8_14, certK8_14, k8_orbMask_14_spec, k8_cert_14_ok⟩

/-- $K_8$ does not have the rainbow property. -/
theorem not_hasRainbowProperty_k8 :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 8)) := by
  obtain ⟨C0, hbal0, hno0⟩ :=
    twoLayer_base_exists (m := 28) (s1 := 7) (by omega) ⟨14, rfl⟩ ⟨3, rfl⟩ twoLayer_noRainbow_k8
  exact not_hasRainbowProperty_of_base (by omega) (by omega) (by decide) C0 hbal0 hno0

/-- $C_{36, 9}$ on $K_{73}$ contains no rainbow $K_9$. -/
theorem twoLayer_noRainbow_k9 :
    ∀ f : (⊤ : SimpleGraph (Fin 9)).Copy ⊤, ¬ IsRainbow f.toHom (twoLayerLab 36 9) := by
  apply twoLayer_noRainbow_of_rep_certs (q := 9) (m := 36) (s1 := 9)
    (by omega) (by decide) (by omega) orbMin36 [1, 5, 13, 17, 25, 29] [1, 2, 3, 4, 6, 9, 12, 18] edgesOfCol9
  · decide
  · decide
  · decide
  · decide
  · exact k9_edges_complete
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨orbMask9_1, certK9_1, k9_orbMask_1_spec, k9_cert_1_ok⟩
    · exact ⟨orbMask9_2, certK9_2, k9_orbMask_2_spec, k9_cert_2_ok⟩
    · exact ⟨orbMask9_3, certK9_3, k9_orbMask_3_spec, k9_cert_3_ok⟩
    · exact ⟨orbMask9_4, certK9_4, k9_orbMask_4_spec, k9_cert_4_ok⟩
    · exact ⟨orbMask9_6, certK9_6, k9_orbMask_6_spec, k9_cert_6_ok⟩
    · exact ⟨orbMask9_9, certK9_9, k9_orbMask_9_spec, k9_cert_9_ok⟩
    · exact ⟨orbMask9_12, certK9_12, k9_orbMask_12_spec, k9_cert_12_ok⟩
    · exact ⟨orbMask9_18, certK9_18, k9_orbMask_18_spec, k9_cert_18_ok⟩

/-- $K_9$ does not have the rainbow property. -/
theorem not_hasRainbowProperty_k9 :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin 9)) := by
  obtain ⟨C0, hbal0, hno0⟩ :=
    twoLayer_base_exists (m := 36) (s1 := 9) (by omega) ⟨18, rfl⟩ ⟨4, rfl⟩ twoLayer_noRainbow_k9
  exact not_hasRainbowProperty_of_base (by omega) (by omega) (by decide) C0 hbal0 hno0

end TwoLayerFiniteCases

end Erdos811

