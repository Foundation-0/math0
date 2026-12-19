import Blocks
import Transport
import Deficit
import Surgery
import Density

/-!
# A uniform improvement to the two-step cyclic gap bound
The first six layers of cyclic differences cannot simultaneously mimic six
packed intervals. Compare their phase sums to the cut bound in Blocks.
-/
open Erdos155Partial Cyclic155 Transport Finset

namespace Exclusion

variable {M t d b : ℕ} {a : Fin t → ℕ}

def layer (M : ℕ) (a : Fin t → ℕ) (d : ℕ) : Finset ℕ :=
  univ.image (gap M a d)

lemma size (h : Ordered M a) (hd : 0 < d) (ht : d < t) :
    (layer M a d).card = t := by
  rw [layer, card_image_of_injective _ (gaps_distinct h hd ht), card_fin]

lemma total (h : Ordered M a) (hd : 0 < d) (ht : d < t) :
    ∑ x ∈ layer M a d, x = d*M := by
  rw [layer, sum_image (gaps_distinct h hd ht).injOn, gaps_total h hd ht.le]

lemma separate {e : ℕ} (h : Ordered M a) (hd : 0 < d) (he : e < t) (hlt : d < e) :
    Disjoint (layer M a d) (layer M a e) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  obtain ⟨j, -, hh⟩ := mem_image.mp hy
  exact hlt.ne (gaps_inj h hd (hlt.trans he) (hd.trans hlt) he hh.symm).1

/-- A small high-order gap is either a hole left by the first two layers,
or it starts at an index with an unusually short second gap. -/
lemma short {R : ℕ} (h : Ordered M a) (hd : 3 ≤ d) (ht : d < t)
    (hh : ((Icc t R) \ (layer M a 1 ∪ layer M a 2)).card ≤ 100*b)
    (hs : ((layer M a 2).filter (· < t)).card ≤ 100*b) :
    ((layer M a d).filter (· < R+1)).card ≤ 200*b := by
  let P := univ.filter (fun i => gap M a 2 i < t)
  have he : P.image (gap M a 2) = (layer M a 2).filter (· < t) := by
    ext x
    simp only [P,layer,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i, h1,rfl⟩
      exact ⟨⟨i,rfl⟩,h1⟩
    · rintro ⟨⟨i,rfl⟩, h1⟩
      exact ⟨i,h1,rfl⟩
  rw [← he, card_image_of_injective _ (gaps_distinct h (by decide) (by omega))] at hs
  have sub : ((layer M a d).filter (· < R+1)) ⊆
      (Icc t R \ (layer M a 1 ∪ layer M a 2)) ∪ P.image (gap M a d) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    by_cases he' : t ≤ x
    · refine mem_union_left _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨he',by omega⟩,?_⟩)
      intro hi
      rcases mem_union.mp hi with hi|hi
      · exact disjoint_left.mp (separate h (by decide) ht (by omega)) hi hx
      · exact disjoint_left.mp (separate h (by decide) ht (by omega)) hi hx
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      exact mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,
        (gaps_mono h (by decide : 0 < 2) ht.le (by omega) i).trans_lt (by omega)⟩,rfl⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    ((add_le_add hh (card_image_le.trans hs)).trans (by omega)))

/-- Left boundary of the benchmark for layer d. -/
def start (t b d : ℕ) := t/2+b+1+(d-1)*t

lemma offset {d : ℕ} (hd : 1 ≤ d) (hb : 0 < b) :
    |2*(start t b d : ℤ)+(t:ℤ)-1-2*(d:ℤ)*t| ≤ 4*(b:ℤ) := by
  unfold start
  push_cast [Nat.cast_sub hd]
  ring_nf
  rw [abs_le]
  omega

lemma row (h : Ordered M a) (ht : 7 ≤ t) (hb : 0 < b)
    (hm : |(M:ℤ)-(t:ℤ)*t| ≤ (b:ℤ)*t) (hd : 1 ≤ d) (hd' : d ≤ 6) :
    Row t b (start t b d) 1 (layer M a d) := by
  constructor
  · rw [one_mul, size h hd (by omega)]
  rw [one_mul, Nat.cast_one]
  have he : mass (layer M a d) = (d:ℤ)*M := by
    unfold mass
    rw [← Nat.cast_sum, total h hd (by omega), Nat.cast_mul]
  rw [he]
  have off := abs_le.mp (offset (t := t) hd hb)
  have h1 := mul_le_mul_of_nonneg_left off.1 (Int.natCast_nonneg t)
  have h2 := mul_le_mul_of_nonneg_left off.2 (Int.natCast_nonneg t)
  have h3 : |(d:ℤ)*((M:ℤ)-(t:ℤ)*t)| ≤ 6*((b:ℤ)*t) := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
    exact mul_le_mul (by omega) hm (abs_nonneg _) (by decide)
  rw [abs_le] at h3 ⊢
  constructor <;> nlinarith only [h1,h2,h3,ico_mass (start t b d) t,
    show 0 ≤ (b:ℤ)*t by positivity]



lemma compare (h : Ordered M a) (ht : 1000000000 ≤ t) (hb : b = t/100000000+1)
    (hm : t*t ≤ M+t) (cap : ∀ i, gap M a 2 i ≤ 5*t/2 + b)
    (hd : 1 ≤ d) (he : d ≤ 6) {f : ℕ → ℤ} (hf : Test f) :
    |err (layer M a d) (Ico (start t b d) (start t b d + t)) f| ≤ 136000*(b:ℤ)*t := by
  let R := 5*t/2+b
  have hr : ∀ x ∈ layer M a 1 ∪ layer M a 2, x ≤ R := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨i,-,rfl⟩ := mem_image.mp hx
      exact (gaps_mono h (by decide : 0 < 1) (by omega : 2 ≤ t) (by decide) i).trans (cap i)
    · obtain ⟨i,-,rfl⟩ := mem_image.mp hx
      exact cap i
  have hab := separate h (by decide : 0 < 1) (by omega : 2 < t) (by decide)
  have ha := size h (by decide : 0 < 1) (by omega)
  have h2 := size h (by decide : 0 < 2) (by omega)
  have sa := total h (by decide : 0 < 1) (by omega)
  rw [one_mul] at sa
  have s2 := total h (by decide : 0 < 2) (by omega)
  obtain ⟨_,hh,hs⟩ := Deficit.missing hab ha h2 hr sa s2 ht hm (by dsimp [R]; omega)
  rw [← hb] at hh hs
  have hm' : |(M:ℤ)-(t:ℤ)*t| ≤ (b:ℤ)*t := by
    have hu := sum_cap (layer M a 2) (R+1) (fun x hx =>
      Nat.lt_succ_of_le (hr x (mem_union_right _ hx)))
    rw [h2,s2] at hu
    have hp : 2*R ≤ 5*t+2*b := by dsimp [R]; omega
    have hb' : t ≤ b*t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ b by omega)
    have hhi : M ≤ t*t+b*t := by nlinarith only [hu, Nat.mul_le_mul_left t hp, hb', Nat.zero_le t]
    rw [abs_le]
    constructor
    · have : (t:ℤ)*t ≤ (M:ℤ)+b*t := by exact_mod_cast hm.trans (Nat.add_le_add_left hb' _)
      linarith
    · exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast hhi)
  have row' := fun (e : ℕ) (h1 : 1 ≤ e) (h6 : e ≤ 6) =>
    row h (by omega) (by omega : 0 < b) hm' h1 h6
  have pos : 0 ≤ (b:ℤ)*t := by positivity
  by_cases hsmall : d ≤ 2
  · have r1 := row' 1 le_rfl (by decide)
    have r2 := row' 2 (by decide) (by decide)
    have hh2 := r2.top hf (by decide) (fun x hx => by
      have := hr x (mem_union_right _ hx)
      unfold start
      dsimp [R] at *
      omega)
    have hstart : start t b 2 = start t b 1 + 1*t := by unfold start; omega
    rw [one_mul] at hh2
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · rw [hstart] at r2
      have hh1 := (r1.join r2 hab).top hf (by decide) (fun x hx => by
        have := hr x hx
        unfold start
        dsimp [R] at *
        omega)
      rw [err_join (k:=1) (m:=1) hab, ← hstart, one_mul] at hh1
      rw [one_mul] at hstart
      rw [← hstart]
      rw [abs_le] at hh1 hh2 ⊢
      constructor <;> linarith only [hh1,hh2,pos]
    · linarith only [hh2,pos]
  let A := fun i => layer M a (3+i)
  have eq (i : ℕ) : start t b (3+i) = R+1+i*t := by
    unfold start
    rw [show 3+i-1 = 2+i by omega,add_mul]
    unfold R
    omega
  have q : ∀ i < 4, Row t b (R+1+i*t) 1 (A i) := by
    intro i hi
    rw [← eq]
    exact row' _ (by omega) (by omega)
  obtain ⟨_,_,_,_,hh'⟩ := series A (by dsimp [R]; omega) q
    (fun i j hij hj => separate h (by omega : 0 < 3+i) (by omega : 3+j < t) (by omega))
    (fun i hi => short h (by omega : 3 ≤ 3+i) (by omega) hh hs) hf 4 le_rfl
  have res := hh' (d-3) (by omega)
  unfold A at res
  rw [← eq, show 3 + (d-3) = d by omega] at res
  exact res



/-- For sufficiently many marks, some two-step gap exceeds the elementary
constant 5/2 by a fixed multiple of t. -/
theorem large_two (h : Ordered M a) (ht : 1000000000 ≤ t) (hm : t*t ≤ M+t) :
    ∃ i, 5*t/2 + (t/100000000 + 1) < gap M a 2 i := by
  by_contra! cap
  let b := t/100000000 + 1
  apply incompatible h ht (b := b) rfl
  intro d hd
  obtain ⟨hd,he⟩ := mem_Icc.mp hd
  let f (x : ℕ) := Phase.dist t (6*((x:ℤ)-(d:ℤ)*t))
  have hf : Test f := by
    intro x y
    unfold f
    apply le_trans (Phase.lip (by omega : 0 < t) _ _)
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (by decide : (0:ℤ)<6)]
  have hl := Phase.nearby (by omega : 0 < t) (offset hd (by dsimp [b]; omega : 0 < b))
  have hh := (abs_le.mp (compare h ht (b := b) rfl hm cap hd he hf)).1
  unfold err layer at hh
  rw [sum_image (gaps_distinct h hd (by omega)).injOn] at hh
  unfold f at hh
  linarith only [hl, hh, show 0 ≤ (b:ℤ)*t by positivity]

/-- Cyclic exclusion zone for two jumps, irrespective of the choice of cut. -/
theorem cyclic_exclusion {S : Finset ℕ} {N : ℕ} (h : ModularSidon M S)
    (ht : 1000000000 ≤ S.card)
    (hN : M ≤ N + (5*S.card/2 + (S.card/100000000 + 1))) :
    S.card ≤ F N + 1 := by
  have h' := ordered_of_finset h
  obtain ⟨i, hi⟩ := large_two h' ht (volume h)
  have he := of_gap h' (by decide : 0 < 2) (by omega) i (N := N) (by omega)
  omega


/-- A sum collision modulo a whole interval width can only have carry one. -/
private lemma carry {x y : ℕ} (h : x ≡ y [MOD M]) (hl : x < y)
    (hu : y < x+2*M) : y = x+M := by
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_exists_eq_add hl.le).mp h
  rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn'
  · simp at hn; omega
  · simpa using hn
  · have := Nat.mul_le_mul_left M hn'
    omega

/-- Membership in the sum of two positive difference sets. -/
def Covered (S : Finset ℕ) (m : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ u ∈ S, ∃ v ∈ S, u < x ∧ v < y ∧ x+y=u+v+m

lemma modular_of_hole {S : Finset ℕ} (h : IsSidon (S : Set ℕ))
    (hs : S ⊆ Icc 1 M) (hh : ¬Covered S M) :
    ∃ B, ModularSidon M B ∧ B.card = S.card := by
  have hi : Set.InjOn (fun x => x-1) (S : Set ℕ) := by
    intro x hx y hy he
    have := mem_Icc.mp (hs hx)
    have := mem_Icc.mp (hs hy)
    dsimp at he
    omega
  refine ⟨S.image (fun x => x-1), ?_, card_image_of_injOn hi⟩
  constructor
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have := mem_Icc.mp (hs hx)
    omega
  intro xx hxx yy hyy uu huu vv hvv he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hxx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hyy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp huu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hvv
  have := mem_Icc.mp (hs hx)
  have := mem_Icc.mp (hs hy)
  have := mem_Icc.mp (hs hu)
  have := mem_Icc.mp (hs hv)
  rcases lt_trichotomy (x-1+(y-1)) (u-1+(v-1)) with hl | hl | hl
  · have := carry he hl (by omega)
    exact (hh ⟨u,hu,v,hv,x,hx,y,hy,by omega,by omega,by omega⟩).elim
  · rcases h x hx u hu y hy v hv (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · have := carry he.symm hl (by omega)
    exact (hh ⟨x,hx,y,hy,u,hu,v,hv,by omega,by omega,by omega⟩).elim

/-- A full interval of forced sums of positive differences in every witness. -/
theorem forced_interval {S : Finset ℕ} {N k : ℕ} (h : IsSidon (S : Set ℕ))
    (hs : S ⊆ Icc 1 (N+k)) (hbad : F N + 2 ≤ S.card) (ht : 1000000000 ≤ S.card)
    (hm : N+k ≤ M) (hu : M ≤ N + (5*S.card/2 + (S.card/100000000 + 1))) :
    Covered S M := by
  by_contra hh
  obtain ⟨B,hB,he⟩ := modular_of_hole h (hs.trans (Icc_subset_Icc_right hm)) hh
  have := cyclic_exclusion hB (by omega) (N := N) (by rw [he]; exact hu)
  omega

/-- The inner interval remains covered after any single deletion. -/
theorem robust_interval {S : Finset ℕ} {N k : ℕ} (h : IsSidon (S : Set ℕ))
    (hs : S ⊆ Icc 1 (N+k)) (hbad : F N + 2 ≤ S.card) (ht : 3 ≤ S.card)
    (hm : N+k ≤ M) (hu : 2*M + 8 ≤ 2*N + 3*S.card) (r : ℕ) :
    Covered (S.erase r) M := by
  by_contra hh
  have he := erase_subset r S
  obtain ⟨B,hB,hc⟩ := modular_of_hole (h.mono he)
    ((he.trans hs).trans (Icc_subset_Icc_right hm)) hh
  have hi : S.card - 1 ≤ (S.erase r).card := pred_card_le_card_erase
  have hv := volume hB
  have hpos : 2 ≤ B.card := by omega
  have h1 : 2 * B.card * (M-N) < 2*(1*M) + B.card * (B.card-1) := by
    have h2 : 2*(M-N)+5 ≤ 3*B.card := by omega
    have h3 : B.card-1+1 = B.card := by omega
    nlinarith only [hv, Nat.mul_le_mul_left B.card h2, congrArg (B.card * ·) h3, hpos]
  have := turning_bound hB (by decide : 0 < 1) (by omega) h1
  omega

end Exclusion

#print axioms Exclusion.large_two
#print axioms Exclusion.cyclic_exclusion
#print axioms Exclusion.forced_interval
#print axioms Exclusion.robust_interval

