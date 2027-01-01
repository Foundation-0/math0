import OAI.Localization

/-! Relative computation of an affine force from its two effective coefficients.
The raw code in a viscosity oracle and the dense code used by Primcodable
on the rationals are different. The conversion is proved here explicitly. -/

namespace OAI.BalancedTransport
noncomputable section

namespace RationalCoding

open Encodable

/-- This is the numbering used by nameOracle. -/
def raw : ℚ → ℕ := @encode ℚ Rat.instEncodable

/-- This is the numbering used by Computable. -/
def dense : ℚ → ℕ := @encode ℚ (inferInstance : Primcodable ℚ).toEncodable

local instance : DecidablePred (· ∈ Set.range raw) := @decidableRangeEncode ℚ Rat.instEncodable

def rank (j : ℕ) : ℕ :=
  (List.range j).countP fun k => decide (k ∈ Set.range raw)

theorem rank_raw (q : ℚ) : rank (raw q) = dense q := rfl

theorem raw_pair (q : ℚ) : raw q = Nat.pair (encode q.num) q.den := rfl

theorem intAbs : Primrec Int.natAbs := by
  have hn : Primrec (fun z : ℤ => encode z) := Primrec.encode
  have hd := Primrec.nat_div2.comp hn
  refine (Primrec.cond (Primrec.nat_bodd.comp hn) (Primrec.succ.comp hd) hd).of_eq ?_
  rintro (_ | n)
  · change (bif (Nat.bit false _).bodd then (Nat.bit false _).div2.succ
      else (Nat.bit false _).div2) = _
    rw [Nat.bodd_bit, Nat.div2_bit]
    rfl
  · change (bif (Nat.bit true n).bodd then (Nat.bit true n).div2.succ
      else (Nat.bit true n).div2) = _
    rw [Nat.bodd_bit, Nat.div2_bit]
    rfl

theorem gcd : Primrec₂ Nat.gcd := by
  have divides : PrimrecRel (fun k n : ℕ => k ∣ n) :=
    (Primrec.eq.comp₂ (Primrec.nat_mod.comp₂ .right .left) (.const 0)).of_eq
      fun _ _ => Nat.dvd_iff_mod_eq_zero.symm
  have both : PrimrecRel (fun p : ℕ × ℕ => fun i : ℕ => i ∣ p.1 ∧ i ∣ p.2) :=
    PrimrecPred.primrecRel ((divides.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).and
      (divides.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  refine Primrec₂.mk <| (Primrec.nat_findGreatest
    (Primrec.nat_add.comp Primrec.fst Primrec.snd) both).of_eq ?_
  rintro ⟨m,n⟩
  apply Nat.findGreatest_eq_iff.mpr
  change Nat.gcd m n ≤ m + n ∧ _
  refine ⟨?_, fun _ => ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩, ?_⟩
  · by_cases h : 0 < m
    · exact (Nat.gcd_le_left n h).trans (Nat.le_add_right ..)
    · simp [Nat.eq_zero_of_not_pos h]
  · intro k hk _ h
    have hdiv := Nat.dvd_gcd h.1 h.2
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · simp [hm, hn] at *
        omega
      · exact hk.not_ge (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hn)) hdiv)
    · exact hk.not_ge (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm)) hdiv)

theorem valid : PrimrecPred (· ∈ Set.range raw) := by
  let z (k : ℕ) := Denumerable.ofNat ℤ (Nat.unpair k).1
  have hz : Primrec z := (Primrec.ofNat ℤ).comp (Primrec.fst.comp Primrec.unpair)
  have hd := Primrec.snd.comp Primrec.unpair
  refine ((Primrec.nat_lt.comp (.const 0) hd).and
    (Primrec.eq.comp (gcd.comp (intAbs.comp hz) hd) (.const 1))).of_eq ?_
  intro k
  change (0 < (Nat.unpair k).2 ∧ (z k).natAbs.Coprime (Nat.unpair k).2) ↔ _
  constructor
  · rintro ⟨hp, hc⟩
    refine ⟨⟨z k, (Nat.unpair k).2, hp.ne', hc⟩, ?_⟩
    rw [raw_pair]
    change Nat.pair (@encode ℤ Denumerable.int.toEncodable (z k)) (Nat.unpair k).2 = k
    rw [show @encode ℤ Denumerable.int.toEncodable (z k) = (Nat.unpair k).1 from
      Denumerable.encode_ofNat _, Nat.pair_unpair]
  · rintro ⟨q,rfl⟩
    rw [raw_pair]
    unfold z
    rw [Nat.unpair_pair]
    change 0 < q.den ∧ (Denumerable.ofNat ℤ
      (@encode ℤ Denumerable.int.toEncodable q.num)).natAbs.Coprime q.den
    rw [Denumerable.ofNat_encode]
    exact ⟨q.den_pos,q.reduced⟩

theorem rank_primrec : Primrec rank := by
  refine (Primrec.list_length.comp ((Primrec.listFilter valid).comp Primrec.list_range)).of_eq ?_
  intro k
  exact (List.countP_eq_length_filter ..).symm

/-- A decidable graph with a unique total answer can be evaluated by search. -/
theorem search {α β : Type*} [Primcodable α] [Denumerable β] {f : α → β}
    (h : ComputablePred (fun p : α × β => f p.1 = p.2)) : Computable f := by
  classical
  let test (a : α) (k : ℕ) := decide (f a = Denumerable.ofNat β k)
  have ht : Computable₂ test := by
    have hh := h.decide.comp (Computable.fst.pair ((Computable.ofNat β).comp Computable.snd))
    exact hh.of_eq fun a => by simp [test]
  refine Computable.encode_iff.mp ((Partrec.rfind ht.partrec₂).of_eq_tot ?_)
  intro x
  refine Nat.mem_rfind.mpr ⟨?_, ?_⟩
  · change true ∈ Part.some (test x (encode (f x)))
    simp [test]
  · intro j hj
    have hn : f x ≠ Denumerable.ofNat β j := by
      intro he
      rw [he, Denumerable.encode_ofNat] at hj
      exact lt_irrefl _ hj
    change false ∈ Part.some (test x j)
    simp [test, hn]

theorem raw_computable : Computable raw := by
  apply search
  have he : Primrec dense := Primrec.encode
  refine (((valid.comp (Primrec.snd (α := ℚ))).and
    (Primrec.eq.comp (he.comp Primrec.fst) (rank_primrec.comp Primrec.snd))).computablePred).of_eq ?_
  rintro ⟨q,n⟩
  change (n ∈ Set.range raw ∧ dense q = rank n) ↔ raw q = n
  constructor
  · rintro ⟨⟨p,rfl⟩, h⟩
    rw [rank_raw] at h
    exact congrArg raw (@encode_injective ℚ (inferInstance : Primcodable ℚ).toEncodable _ _ h)
  · rintro rfl
    exact ⟨Set.mem_range_self _, (rank_raw _).symm⟩

theorem intPos : Primrec Int.toNat := by
  have hn : Primrec (fun z : ℤ => encode z) := Primrec.encode
  refine (Primrec.cond (Primrec.nat_bodd.comp hn) (.const 0)
    (Primrec.nat_div2.comp hn)).of_eq ?_
  rintro (n | n)
  · change (bif (Nat.bit false n).bodd then 0 else (Nat.bit false n).div2) = _
    rw [Nat.bodd_bit, Nat.div2_bit]
    rfl
  · change (bif (Nat.bit true n).bodd then 0 else (Nat.bit true n).div2) = _
    rw [Nat.bodd_bit]
    rfl

theorem intNeg : Primrec (fun z : ℤ => (-z).toNat) := by
  exact (Primrec.nat_sub.comp intAbs intPos).of_eq fun n => by omega

theorem ofNatInt : Primrec (fun n : ℕ => (n : ℤ)) := by
  apply Primrec.encode_iff.mp
  refine Primrec.nat_double.of_eq fun n => ?_
  change 2 * n = Nat.bit false n
  simp [Nat.bit_val]

theorem intDifference : Primrec₂ (fun m n : ℕ => (m : ℤ) - n) := by
  have hn : Primrec Int.negSucc := by
    apply Primrec.encode_iff.mp
    refine Primrec.nat_double_succ.of_eq fun n => ?_
    change 2 * n + 1 = Nat.bit true n
    simp [Nat.bit_val]
  refine Primrec₂.mk <| (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (ofNatInt.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (hn.comp (Primrec.pred.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)))).of_eq ?_
  rintro ⟨m,n⟩
  dsimp
  split <;> omega

theorem intAdd : Primrec₂ (fun m n : ℤ => m + n) := by
  have hp := Primrec.nat_add.comp (intPos.comp Primrec.fst) (intPos.comp Primrec.snd)
  have hn := Primrec.nat_add.comp (intNeg.comp Primrec.fst) (intNeg.comp Primrec.snd)
  exact Primrec₂.mk <| (intDifference.comp hp hn).of_eq fun _ => by omega

theorem intMul : Primrec₂ (fun m n : ℤ => m * n) := by
  have p := intPos.comp (Primrec.fst (β := ℤ))
  have q := intPos.comp (Primrec.snd (α := ℤ))
  have r := intNeg.comp (Primrec.fst (β := ℤ))
  have s := intNeg.comp (Primrec.snd (α := ℤ))
  refine Primrec₂.mk <| (intDifference.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp p q) (Primrec.nat_mul.comp r s))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp p s) (Primrec.nat_mul.comp r q))).of_eq ?_
  rintro ⟨m,n⟩
  dsimp
  have h (a : ℤ) : (a.toNat : ℤ) - (-a).toNat = a := by omega
  linear_combination ((n.toNat : ℤ) - (-n).toNat) * h m + m * h n

theorem num : Computable Rat.num := by
  refine ((Computable.ofNat ℤ).comp (Computable.fst.comp
    (Computable.unpair.comp raw_computable))).of_eq fun q => ?_
  rw [raw_pair, Nat.unpair_pair]
  exact Denumerable.ofNat_encode _

theorem den : Computable Rat.den := by
  refine (Computable.snd.comp (Computable.unpair.comp raw_computable)).of_eq fun q => ?_
  rw [raw_pair, Nat.unpair_pair]

theorem ratConstruct :
    Computable₂ (fun n : ℤ => fun d : ℕ => (n : ℚ) / (↑(d + 1) : ℚ)) := by
  apply search
  have d : Computable (fun p : (ℤ × ℕ) × ℚ => ((p.1.2 + 1 : ℕ) : ℤ)) :=
    ofNatInt.to_comp.comp (Computable.succ.comp (Computable.snd.comp Computable.fst))
  have m := Computable.fst.comp (Computable.fst (α := ℤ × ℕ) (β := ℚ))
  have leftCode := intMul.to_comp.comp m (ofNatInt.to_comp.comp (den.comp Computable.snd))
  have rightCode := intMul.to_comp.comp (num.comp Computable.snd) d
  have he := Primrec.eq.decide.to_comp.comp leftCode rightCode
  refine he.computablePred.of_eq ?_
  rintro ⟨⟨n,d⟩,q⟩
  change n * (q.den : ℤ) = q.num * (↑(d + 1) : ℤ) ↔
    (n : ℚ) / (↑(d + 1) : ℚ) = q
  conv => rhs; rhs; rw [← Rat.num_div_den q]
  rw [div_eq_div_iff (by positivity) (by exact_mod_cast q.den_ne_zero)]
  norm_cast

theorem ratAdd : Computable₂ (fun a b : ℚ => a + b) := by
  have l := intMul.to_comp.comp (num.comp Computable.fst)
    (ofNatInt.to_comp.comp (den.comp Computable.snd))
  have r := intMul.to_comp.comp (num.comp Computable.snd)
    (ofNatInt.to_comp.comp (den.comp Computable.fst))
  have d := Primrec.nat_mul.to_comp.comp (den.comp Computable.fst) (den.comp Computable.snd)
  refine (ratConstruct.comp (intAdd.to_comp.comp l r) (Computable.pred.comp d)).of_eq ?_
  rintro ⟨a,b⟩
  dsimp
  rw [Nat.sub_add_cancel (Nat.mul_pos a.den_pos b.den_pos)]
  push_cast
  conv => rhs; rw [← Rat.num_div_den a, ← Rat.num_div_den b]
  have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  field_simp

theorem ratMul : Computable₂ (fun a b : ℚ => a * b) := by
  have f := intMul.to_comp.comp (num.comp Computable.fst) (num.comp Computable.snd)
  have d := Primrec.nat_mul.to_comp.comp (den.comp Computable.fst) (den.comp Computable.snd)
  refine (ratConstruct.comp f (Computable.pred.comp d)).of_eq ?_
  rintro ⟨a,b⟩
  dsimp
  rw [Nat.sub_add_cancel (Nat.mul_pos a.den_pos b.den_pos)]
  push_cast
  rw [← div_mul_div_comm, Rat.num_div_den, Rat.num_div_den]

end RationalCoding

namespace ForceOracle

variable {O : Set (ℕ →. ℕ)}
variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

private theorem comp {f : β → γ} {g : α → β}
    (hf : ComputableIn O f) (hg : ComputableIn O g) : ComputableIn O (fun x => f (g x)) := by
  unfold ComputableIn RecursiveIn at *
  refine (hf.comp hg).of_eq fun n => ?_
  cases Encodable.decode (α := α) n <;> simp

private theorem pair {f : α → β} {g : α → γ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun x => (f x, g x) := by
  unfold ComputableIn RecursiveIn at *
  refine (hf.pair hg).of_eq fun n => ?_
  cases Encodable.decode (α := α) n <;> simp [Seq.seq]

private theorem recover {g : α → ℚ} (h : ComputableIn O (fun j => RationalCoding.dense (g j))) :
    ComputableIn O g := by
  have hc := comp (Primrec.ofNat ℚ).computableIn h
  have he (q : ℚ) : Denumerable.ofNat ℚ (RationalCoding.dense q) = q :=
    @Denumerable.ofNat_encode ℚ Rat.instDenumerable q
  simp only [he] at hc
  exact hc

theorem query (name : ℕ → ℚ) : ComputableIn {nameOracle name} name := by
  have hraw : ComputableIn {nameOracle name} (fun j => RationalCoding.raw (name j)) := by
    unfold ComputableIn
    exact RecursiveIn.oracle (nameOracle name) (Set.mem_singleton _)
  apply recover
  have hd := comp RationalCoding.rank_primrec.computableIn hraw
  simp only [RationalCoding.rank_raw] at hd
  exact hd

private theorem affineVec : Computable (fun p : (Fin 3 → ℚ) × ℚ × (Fin 3 → ℚ) =>
    fun i => p.1 i + p.2.1 * p.2.2 i) := by
  let f (i : Fin 3) (p : (Fin 3 → ℚ) × ℚ × (Fin 3 → ℚ)) := p.1 i + p.2.1 * p.2.2 i
  have hf (i : Fin 3) : Computable (f i) :=
    RationalCoding.ratAdd.comp (Computable.fin_app.comp Computable.fst (.const i))
      (RationalCoding.ratMul.comp (Computable.fst.comp Computable.snd)
        (Computable.fin_app.comp (Computable.snd.comp Computable.snd) (.const i)))
  refine (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn hf)).of_eq ?_
  intro p
  funext i
  simp [f]

end ForceOracle

namespace Localized
variable {u v : Velocity}

private theorem derivTime (hu : Localized u) (t : ℝ) (x : Space) :
    DifferentiableWithinAt ℝ (fun s => u s x) (Set.Ici 0) t :=
  (((contDiff_infty_iff_fderiv.mp hu.regular).1 (t,x)).comp
    (f := fun s : ℝ => (s,x)) t
    (differentiableAt_id.prodMk (differentiableAt_const x))).differentiableWithinAt

private theorem derivSpace (hu : Localized u) (t : ℝ) (x : Space) :
    DifferentiableAt ℝ (u t) x :=
  ((contDiff_infty_iff_fderiv.mp hu.regular).1 (t,x)).comp
    (f := fun y : Space => (t,y)) x
    ((differentiableAt_const t).prodMk differentiableAt_id)

theorem mixed_affine (hu : Localized u) (hv : Localized v) (ν : ℝ) (a : MultiIndex) :
    mixedD a (affineForce u v ν) = affineForce (mixedD a u) (mixedD a v) ν := by
  induction a with
  | nil => rfl
  | cons j a ih =>
    have h := hu.mixed a
    have g := hv.mixed a
    cases j with
    | none =>
      simp only [mixedD, ih]
      funext t x
      by_cases ht : 0 ≤ t
      · exact (((h.derivTime t x).hasDerivWithinAt.add
          ((g.derivTime t x).hasDerivWithinAt.const_smul ν)).derivWithin
          (uniqueDiffOn_Ici 0 t ht))
      · have hp : t ≤ 0 := le_of_not_ge ht
        rw [((h.affine g ν).time).past t hp x]
        simp [affineForce, h.time.past t hp x, g.time.past t hp x]
    | some i =>
      simp only [mixedD, ih]
      funext t x
      have hs := ((h.derivSpace t x).hasFDerivAt.add
        ((g.derivSpace t x).hasFDerivAt.const_smul ν)).fderiv
      exact congrArg (fun f : Space →L[ℝ] Space => f (Pi.single i 1)) hs

end Localized

namespace ForceOracle

/-- Spend k extra bits to absorb a multiplicative error factor k. -/
private theorem precision (n k : ℕ) : k * error (n+k) ≤ error n := by
  have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  unfold error
  rw [pow_add, mul_left_comm, inv_pow, inv_pow]
  calc
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * (2 ^ k * (2 ^ k)⁻¹) := by gcongr
    _ = _ := by simp

private theorem approximate (n B K : ℕ) (u v ν u' v' q : ℝ)
    (hB : |v| ≤ B) (hK : |ν| ≤ K)
    (hu : |u' - u| ≤ error (n + (K + B + 2)))
    (hv : |v' - v| ≤ error (n + (K + B + 2)))
    (hq : |q - ν| ≤ error (n + (K + B + 2))) :
    |u' + q * v' - (u + ν * v)| ≤ error n := by
  let k := K + B + 2
  let δ := error (n + k)
  have hd : δ ≤ 1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hq' : |q| ≤ K + (1 : ℝ) := by
    have h := abs_add_le (q - ν) ν
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add (hq.trans hd) hK).trans_eq (add_comm ..))
  have ev := mul_le_mul hq' hv (abs_nonneg _) (by positivity)
  have eq := mul_le_mul hq hB (abs_nonneg _) (by unfold error; positivity)
  calc
    _ = |(u' - u) + q * (v' - v) + (q - ν) * v| := by congr 1; ring
    _ ≤ |u' - u| + |q| * |v' - v| + |q - ν| * |v| := by
      rw [← abs_mul, ← abs_mul]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ δ + (K + 1) * δ + δ * B := add_le_add (add_le_add hu ev) eq
    _ = k * error (n + k) := by dsimp only [δ,k]; push_cast; ring
    _ ≤ error n := precision n k

private abbrev Point := MultiIndex × RationalPoint × ℕ
private abbrev Table := ℕ × Point → Fin 3 → ℚ

private def shift (b : ℕ × MultiIndex → ℕ) (c K : ℕ) (p : Point) : ℕ :=
  p.2.2 + (K + b (c,p.1) + 2)

private def evaluate (E F : Table) (b : ℕ × MultiIndex → ℕ) (c K : ℕ)
    (name : ℕ → ℚ) (p : Point) (i : Fin 3) : ℚ :=
  let k := shift b c K p
  E (c,p.1,p.2.1,k) i + name k * F (c,p.1,p.2.1,k) i

private theorem evaluate_computable {O : Set (ℕ →. ℕ)} {E F : Table}
    {b : ℕ × MultiIndex → ℕ} {name : ℕ → ℚ}
    (hE : Computable E) (hF : Computable F) (hb : Computable b)
    (c K : ℕ) (hn : ComputableIn O name) :
    ComputableIn O (evaluate E F b c K name) := by
  have hs : Computable (shift b c K) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (.const K)
        (hb.comp ((Computable.const c).pair Computable.fst))) (.const 2))
  have hi : Computable (fun p : Point => (c,p.1,p.2.1,shift b c K p)) :=
    (Computable.const c).pair (Computable.fst.pair
      ((Computable.fst.comp Computable.snd).pair hs))
  have hp := pair (hE.comp hi).computableIn
    (pair (comp hn hs.computableIn) (hF.comp hi).computableIn)
  have hc := comp affineVec.computableIn hp
  exact hc

/-- No uniform choice of a bound across different names is needed. The
witness K can be hard-coded once the viscosity has been fixed. -/
theorem effective {O : Set (ℕ →. ℕ)} {f₀ f₁ : Family Velocity}
    (h₀ : EffectiveFamily f₀) (h₁ : EffectiveFamily f₁)
    (M : FiniteMachine) (w : Input M) (hl₀ : Localized (f₀ M w)) (hl₁ : Localized (f₁ M w))
    {ν : ℝ} {name : ℕ → ℚ} (hn : ComputableIn O name) (hr : RealName name ν) :
    EffectiveFieldIn O (affineForce (f₀ M w) (f₁ M w) ν) := by
  obtain ⟨E,a,_,hE,ha,_,he,hu,_⟩ := h₀
  obtain ⟨F,b,_,hF,hb,_,hf,hv,_⟩ := h₁
  obtain ⟨K,hK⟩ := exists_nat_ge |ν|
  let c := inputCode M w
  refine ⟨evaluate E F b c K name, fun j => a (c,j) + K * b (c,j),
    evaluate_computable hE hF hb c K hn, ?_, ?_, ?_⟩
  · have hj := (Computable.const c).pair (Computable.id (α := MultiIndex))
    exact (Primrec.nat_add.to_comp.comp (ha.comp hj)
      (Primrec.nat_mul.to_comp.comp (.const K) (hb.comp hj))).computableIn
  · intro j z n hz i
    let k := shift b c K (j,z,n)
    have hz' : 0 ≤ (z.1 : ℝ) := by exact_mod_cast hz
    have hbound := hv M w j _ hz' (rationalSpace z.2)
    have hi := (norm_le_pi_norm _ i).trans hbound
    rw [Real.norm_eq_abs] at hi
    rw [hl₀.mixed_affine hl₁]
    simp only [evaluate, Rat.cast_add, Rat.cast_mul, affineForce, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact approximate n (b (c,j)) K _ _ _ _ _ _ hi hK
      (he M w j z k hz i) (hf M w j z k hz i) (hr k)
  · intro j t ht x
    rw [hl₀.mixed_affine hl₁, affineForce, Nat.cast_add, Nat.cast_mul]
    refine (norm_add_le _ _).trans (add_le_add (hu M w j t ht x) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hK (hv M w j t ht x) (norm_nonneg _) (Nat.cast_nonneg _)

end ForceOracle

/-- The two viscosity clauses for the same affine family and fixed input. -/
theorem effective_force_clauses {f₀ f₁ : Family Velocity}
    (h₀ : EffectiveFamily f₀) (h₁ : EffectiveFamily f₁)
    (M : FiniteMachine) (w : Input M) (hl₀ : Localized (f₀ M w)) (hl₁ : Localized (f₁ M w))
    (ν : ℝ) :
    let f := affineForce (f₀ M w) (f₁ M w) ν
    (ComputableReal ν → EffectiveFieldIn ∅ f) ∧
    (∀ name : ℕ → ℚ, RealName name ν → EffectiveFieldIn {nameOracle name} f) := by
  constructor
  · rintro ⟨name,hn,hr⟩
    exact ForceOracle.effective h₀ h₁ M w hl₀ hl₁ hn.computableIn hr
  · intro name hr
    exact ForceOracle.effective h₀ h₁ M w hl₀ hl₁ (ForceOracle.query name) hr

end
end OAI.BalancedTransport
