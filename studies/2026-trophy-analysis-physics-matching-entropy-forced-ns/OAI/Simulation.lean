import OAI.Halt

/-! Uniform bounded simulation on the encoded machine and input.
All decoders and tape operations have defaults on arbitrary natural inputs.
The rational output uses the actual dense encoding supplied by Primcodable. -/

namespace OAI.BalancedTransport
namespace Simulation

open Primrec

/-- The uncompressed code records the signed numerator and the denominator. -/
def rawQ : ℚ → ℕ := @Encodable.encode ℚ Rat.instEncodable

lemma rawQ_eq (q : ℚ) : rawQ q = Nat.pair (Equiv.intEquivNat q.num) q.den := rfl

lemma abs_key (z : ℤ) : (Equiv.intEquivNat z + 1) / 2 = z.natAbs := by
  cases z with
  | ofNat n => change (2 * n + 1) / 2 = n; omega
  | negSucc n => change (2 * n + 1 + 1) / 2 = n + 1; omega

lemma rawQ_range (x : ℕ) : x ∈ Set.range rawQ ↔
    0 < x.unpair.2 ∧ ((x.unpair.1 + 1) / 2).Coprime x.unpair.2 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [rawQ_eq, Nat.unpair_pair]
    simp only [abs_key]
    exact ⟨q.den_pos, q.reduced⟩
  · rintro ⟨hd, hc⟩
    let z := Equiv.intEquivNat.symm x.unpair.1
    have hz : Equiv.intEquivNat z = x.unpair.1 := Equiv.apply_symm_apply _ _
    have hred : z.natAbs.Coprime x.unpair.2 := by rw [← abs_key, hz]; exact hc
    refine ⟨⟨z, x.unpair.2, hd.ne', hred⟩, ?_⟩
    rw [rawQ_eq]
    exact (congrArg (fun a => Nat.pair a x.unpair.2) hz).trans (Nat.pair_unpair x)

lemma primitive_rawQ_range : PrimrecPred (fun x => x ∈ Set.range rawQ) := by
  let a (x : ℕ) := (x.unpair.1 + 1) / 2
  let b (x : ℕ) := x.unpair.2
  have ha : Primrec a := nat_div.comp (succ.comp (fst.comp unpair)) (const 2)
  have hb : Primrec b := snd.comp unpair
  have hdvd : PrimrecRel (fun d n : ℕ => d ∣ n) := by
    unfold PrimrecRel
    exact (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)).of_eq
      (fun _ => Nat.dvd_iff_mod_eq_zero.symm)
  have hf : PrimrecRel (fun x d => d ∣ a x ∧ d ∣ b x) :=
    (hdvd.comp snd (ha.comp fst)).and (hdvd.comp snd (hb.comp fst))
  have hg := nat_findGreatest hb hf
  refine ((nat_lt.comp (const 0) hb).and (Primrec.eq.comp hg (const 1))).of_eq ?_
  intro x
  rw [rawQ_range]
  refine and_congr_right fun hd => ?_
  have h : Nat.findGreatest (fun d => d ∣ a x ∧ d ∣ b x) (b x) = Nat.gcd (a x) (b x) := by
    refine Nat.findGreatest_eq_iff.mpr ⟨Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _),
      fun _ => ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩, ?_⟩
    rintro n hn _ ⟨h₁,h₂⟩
    exact hn.not_ge (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hd) (Nat.dvd_gcd h₁ h₂))
  exact h.symm ▸ Nat.coprime_iff_gcd_eq_one.symm

/-- Mathlib compresses the sparse rational code by counting earlier valid codes. -/
theorem primitive_rat_of_raw {α : Type*} [Primcodable α] {f : α → ℚ}
    (hf : Primrec fun x => rawQ (f x)) : Primrec f := by
  let : DecidablePred (fun x => x ∈ Set.range rawQ) :=
    @Encodable.decidableRangeEncode ℚ Rat.instEncodable
  apply Primrec.encode_iff.mp
  refine (list_length.comp ((listFilter primitive_rawQ_range).comp
    (list_range.comp hf))).of_eq ?_
  intro x
  rw [← List.countP_eq_length_filter]
  rfl

theorem primitive_dyadic : Primrec (fun n : ℕ => (2 : ℚ)⁻¹ ^ n) := by
  apply primitive_rat_of_raw
  have hp : Primrec₂ (fun a n : ℕ => a ^ n) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  refine (Primrec₂.natPair.comp (const (Equiv.intEquivNat 1))
    (hp.comp (const 2) Primrec.id)).of_eq ?_
  intro n
  rw [rawQ_eq, Rat.num_pow, Rat.den_pow]
  norm_num [Rat.num_inv, Rat.den_inv]

abbrev Action := ℕ × ℕ × ℕ
abbrev Table := List (List (Option Action))
abbrev Program := ℕ × ℕ × ℕ × ℕ × Table
abbrev Data := Program × List ℕ
abbrev Config := ℕ × ℕ × List (ℕ × ℕ)

def decodeInput (x : ℕ) : Data :=
  let p := (Encodable.decode (α := ℕ × List ℕ) x).getD default
  ((Encodable.decode (α := Program) p.1).getD default, p.2)

/-- Tape positions use the even and odd codes of the two half lines. -/
def shift (k d : ℕ) : ℕ :=
  if d = 0 then k
  else if d = 1 then
    if k % 2 = 0 then (if k = 0 then 1 else k - 2) else k + 2
  else if k % 2 = 0 then k + 2 else (if k = 1 then 0 else k - 2)

def bootSymbol (u : Data) (k : ℕ) : ℕ :=
  if k % 2 = 0 then u.2[k/2]?.getD u.1.2.2.2.1 else u.1.2.2.2.1

/-- Later writes shadow earlier ones. -/
def peek (u : Data) (c : Config) (k : ℕ) : ℕ :=
  (c.2.2.lookup k).getD (bootSymbol u k)

def query (u : Data) (c : Config) : Option Action :=
  let row := u.1.2.2.2.2[c.1]?.getD []
  row[peek u c c.2.1]?.getD none

def start (u : Data) : Config := (u.1.2.2.1, 0, [])

def perform (c : Config) (e : Action) : Config :=
  (e.1, shift c.2.1 e.2.2, (c.2.1, e.2.1) :: c.2.2)

def nextConfig (u : Data) (c : Config) : Config :=
  Option.casesOn (query u c) c (perform c)

def terminal (u : Data) (j : ℕ) : Bool :=
  !(query u ((nextConfig u)^[j] (start u))).isSome

def scan (p : ℕ × ℕ) : ℕ :=
  (List.range (p.2 + 1)).findIdx (terminal (decodeInput p.1))

def readSignal (p : ℕ × ℕ) : ℚ :=
  if scan p ≤ p.2 then (2 : ℚ)⁻¹ ^ (scan p + 1) else 0

lemma primitive_decodeInput : Primrec decodeInput := by
  have h (α : Type) [Primcodable α] [Inhabited α] :
      Primrec (fun x => (Encodable.decode (α := α) x).getD default) :=
    option_getD_default.comp Primrec.decode
  exact ((h Program).comp (fst.comp (h (ℕ × List ℕ)))).pair (snd.comp (h (ℕ × List ℕ)))

lemma primitive_shift : Primrec₂ shift := by
  have h : PrimrecPred (fun p : ℕ × ℕ => p.1 % 2 = 0) :=
    Primrec.eq.comp (nat_mod.comp fst (const 2)) (const 0)
  have h₁ : Primrec (fun p : ℕ × ℕ => p.1 - 2) := nat_sub.comp fst (const 2)
  have h₂ : Primrec (fun p : ℕ × ℕ => p.1 + 2) := nat_add.comp fst (const 2)
  exact Primrec.ite (Primrec.eq.comp snd (const 0)) fst
    (Primrec.ite (Primrec.eq.comp snd (const 1))
      (Primrec.ite h (Primrec.ite (Primrec.eq.comp fst (const 0)) (const 1) h₁) h₂)
      (Primrec.ite h h₂ (Primrec.ite (Primrec.eq.comp fst (const 1)) (const 0) h₁)))

lemma primitive_bootSymbol : Primrec₂ bootSymbol := by
  have hb : Primrec (fun p : Data × ℕ => p.1.1.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))
  exact Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
    (option_getD.comp (list_getElem?.comp (snd.comp fst) (nat_div.comp snd (const 2))) hb) hb

lemma primitive_query : Primrec₂ query := by
  have hk : Primrec (fun p : Data × Config => p.2.2.1) := fst.comp (snd.comp snd)
  have hp : Primrec (fun p : Data × Config => peek p.1 p.2 p.2.2.1) :=
    option_getD.comp (listLookup.comp hk (snd.comp (snd.comp snd)))
      (primitive_bootSymbol.comp fst hk)
  have ht : Primrec (fun p : Data × Config => p.1.1.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))
  exact option_getD.comp (list_getElem?.comp
    (option_getD.comp (list_getElem?.comp ht (fst.comp snd)) (const [])) hp) (const none)

lemma primitive_perform : Primrec₂ perform := by
  have hk : Primrec (fun p : Config × Action => p.1.2.1) := fst.comp (snd.comp fst)
  exact (fst.comp snd).pair
    ((primitive_shift.comp hk (snd.comp (snd.comp snd))).pair
      (list_cons.comp (hk.pair (fst.comp (snd.comp snd))) (snd.comp (snd.comp fst))))

lemma primitive_nextConfig : Primrec₂ nextConfig :=
  option_casesOn (primitive_query.comp fst snd) snd
    (primitive_perform.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right)

lemma primitive_terminal : Primrec₂ terminal := by
  have h : Primrec (fun p : Data × ℕ => start p.1) :=
    (fst.comp (snd.comp (snd.comp (fst.comp fst)))).pair (const (0, []))
  exact Primrec.not.comp (option_isSome.comp (primitive_query.comp fst
    (nat_iterate snd h (primitive_nextConfig.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right))))

lemma primitive_scan : Primrec scan :=
  list_findIdx (list_range.comp (succ.comp snd)) (primitive_terminal.comp₂
    (primitive_decodeInput.comp₂ (fst.comp₂ Primrec₂.left)) Primrec₂.right)

theorem primitive_readSignal : Primrec readSignal :=
  Primrec.ite (nat_le.comp primitive_scan snd) (primitive_dyadic.comp (succ.comp primitive_scan))
    (const 0)

variable (M : FiniteMachine) (w : Input M)

def package : Data :=
  ((M.states, M.symbols, M.initial.val, M.blank.val,
    (List.finRange (M.states + 1)).map fun q =>
      (List.finRange (M.symbols + 1)).map fun a =>
        (M.transition q a).map fun v => (v.state.val, v.write.val, v.move.number)),
    w.map Fin.val)

lemma decode_package : decodeInput (inputCode M w) = package M w := by
  change (((Encodable.decode (α := Program)
    ((Encodable.decode (α := ℕ × List ℕ)
      (Encodable.encode (M.code, w.map Fin.val))).getD default).1).getD default),
    ((Encodable.decode (α := ℕ × List ℕ)
      (Encodable.encode (M.code, w.map Fin.val))).getD default).2) = package M w
  rw [Encodable.encodek]
  change ((Encodable.decode (α := Program) (Encodable.encode (package M w).1)).getD default,
    (package M w).2) = _
  rw [Encodable.encodek]
  rfl

lemma shift_eq (z : ℤ) (d : Recorder.Direction) :
    shift (Equiv.intEquivNat z) d.number =
      Equiv.intEquivNat (z + (match d with | .stay => 0 | .left => -1 | .right => 1)) := by
  cases d with
  | stay => simp [Recorder.Direction.number, shift]
  | left =>
    cases z with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [show Int.ofNat (n + 1) + (-1) = Int.ofNat n by simp]
        change shift (2 * (n + 1)) 1 = 2 * n
        unfold shift
        simp
        omega
    | negSucc n =>
      rw [show Int.negSucc n + (-1) = Int.negSucc (n+1) by omega]
      change shift (2 * n + 1) 1 = 2 * (n + 1) + 1
      unfold shift
      simp
      omega
  | right =>
    cases z with
    | ofNat n =>
      rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by simp]
      change shift (2 * n) 2 = 2 * (n + 1)
      unfold shift
      simp
      omega
    | negSucc n =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
        change shift (2 * (n+1) + 1) 2 = 2 * n + 1
        unfold shift
        simp
        omega

def Relates (u : Data) (c : Config) (t : TapeConfiguration M) : Prop :=
  c.1 = t.state.val ∧ c.2.1 = Equiv.intEquivNat t.head ∧
    ∀ z, peek u c (Equiv.intEquivNat z) = (t.tape z).val

lemma boot_relates :
    Relates M (package M w) (start (package M w)) (initialConfiguration M w) := by
  refine ⟨rfl, rfl, ?_⟩
  intro z
  change bootSymbol (package M w) (Equiv.intEquivNat z) =
    (if 0 ≤ z then w[z.toNat]?.getD M.blank else M.blank).val
  cases z with
  | ofNat n =>
    change bootSymbol (package M w) (2*n) =
      (if 0 ≤ Int.ofNat n then w[n]?.getD M.blank else M.blank).val
    simp [bootSymbol, package, List.getElem?_map]
  | negSucc n =>
    change bootSymbol (package M w) (2*n+1) = _
    rw [ite_eq_right (by omega)]
    unfold bootSymbol
    rw [ite_eq_right (by omega)]
    rfl

lemma get_finRange_map {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) :
    ((List.finRange n).map f)[i.val]? = some (f i) := by
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [i.isLt]),
    List.getElem_finRange]
  rfl

lemma query_eq {c : Config} {t : TapeConfiguration M}
    (h : Relates M (package M w) c t) :
    query (package M w) c =
      (M.transition t.state (t.tape t.head)).map
        (fun v => (v.state.val, v.write.val, v.move.number)) := by
  unfold query
  rw [h.1, h.2.1, h.2.2]
  simp only [package, get_finRange_map, Option.getD_some]

lemma step_relates {c : Config} {t : TapeConfiguration M}
    (h : Relates M (package M w) c t) :
    Relates M (package M w) (nextConfig (package M w) c) ((machineStep M t).getD t) := by
  rw [nextConfig, query_eq M w h, machineStep]
  cases M.transition t.state (t.tape t.head) with
  | none => exact h
  | some v =>
    refine ⟨rfl, ?_, ?_⟩
    · change shift c.2.1 v.move.number = _
      rw [h.2.1, shift_eq]
      rfl
    · intro z
      change (((c.2.1, v.write.val) :: c.2.2).lookup (Equiv.intEquivNat z)).getD
        (bootSymbol (package M w) (Equiv.intEquivNat z)) =
          (Function.update t.tape t.head v.write z).val
      rw [List.lookup_cons, h.2.1]
      by_cases hz : z = t.head
      · subst z
        simp
      · have hk := Equiv.intEquivNat.injective.ne hz
        rw [Function.update_of_ne hz, beq_eq_false_iff_ne.mpr hk]
        exact h.2.2 z

lemma iterate_relates (j : ℕ) :
    Relates M (package M w) ((nextConfig (package M w))^[j] (start (package M w)))
      (simulate M w j) := by
  induction j with
  | zero => exact boot_relates M w
  | succ j ih =>
    rw [Function.iterate_succ_apply', simulate]
    exact step_relates M w ih

lemma terminal_eq : terminal (package M w) = stopped M w := by
  funext j
  rw [terminal, query_eq M w (iterate_relates M w j), stopped, machineStep]
  cases M.transition (simulate M w j).state ((simulate M w j).tape (simulate M w j).head) <;> rfl

lemma readSignal_eq (n : ℕ) :
    readSignal (inputCode M w, n) = signalApprox M w n := by
  simp only [readSignal, scan, decode_package, terminal_eq]
  unfold signalApprox
  by_cases hs : (stopTimes M w n).Nonempty
  · rw [dite_eq_left hs]
    let i := (stopTimes M w n).min' hs
    obtain ⟨hi, hstop⟩ := (mem_stopTimes M w i n).mp (Finset.min'_mem _ hs)
    have hidx : (List.range (n + 1)).findIdx (stopped M w) = i := by
      rw [List.findIdx_eq (by simpa using hi)]
      simp only [List.getElem_range]
      refine ⟨hstop, ?_⟩
      intro j hj
      apply Bool.eq_false_iff.mpr
      intro h'
      exact hj.not_ge (Finset.min'_le _ _ ((mem_stopTimes M w j n).mpr ⟨by omega, h'⟩))
    rw [hidx, ite_eq_left hi]
  · rw [dite_eq_right hs]
    have hidx : (List.range (n + 1)).findIdx (stopped M w) = (List.range (n + 1)).length := by
      rw [List.findIdx_eq_length]
      intro j hj
      apply Bool.eq_false_iff.mpr
      intro h'
      exact hs ⟨j, (mem_stopTimes M w j n).mpr ⟨by simpa using hj, h'⟩⟩
    simp [hidx]

end Simulation

/-- A single total algorithm for all machine codes, input tapes and precisions. -/
theorem uniform_signal_name :
    ∃ E : ℕ × ℕ → ℚ, Computable E ∧
      ∀ (M : FiniteMachine) (w : Input M),
        RealName (fun n => E (inputCode M w, n)) (signal M w) := by
  refine ⟨Simulation.readSignal, Simulation.primitive_readSignal.to_comp, ?_⟩
  intro M w n
  dsimp only
  rw [Simulation.readSignal_eq M w n]
  exact signalApprox_realName M w n

end OAI.BalancedTransport
