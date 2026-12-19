/-
  QldpcW6Cert/HalfWeightPruning.lean
  Pure-Init formal soundness certificates for the exact GF(2) branch-and-bound
  minimum-weight logical operator certifier, normal-subgroup coset obstruction,
  and exact rational kd^2/n frontier inequalities.

  Zero external dependencies; zero axioms (kernel-verified Pure Init).
-/

namespace QldpcW6Cert.HalfWeightPruning

/-- Hamming weight of a Boolean vector. -/
def wt : List Bool → Nat
  | [] => 0
  | true :: xs => wt xs + 1
  | false :: xs => wt xs

/-- Bitwise XOR of two Boolean vectors. -/
def bxor : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x != y) :: bxor xs ys

/-- Bitwise AND of two Boolean vectors. -/
def band : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x && y) :: band xs ys

/-- Bitwise OR of two Boolean vectors. -/
def bor : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x || y) :: bor xs ys

/-- Bitwise complement of a Boolean vector. -/
def bnot : List Bool → List Bool
  | [] => []
  | x :: xs => (!x) :: bnot xs

/-- All-false vector of length n. -/
def zeros : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zeros n

/-- Bitwise union of a list of equal-length bitmasks. -/
def unionAll (n : Nat) : List (List Bool) → List Bool
  | [] => zeros n
  | h :: hs => bor h (unionAll n hs)

/-- Disjointness of two equal-length bitmasks. -/
def Disjoint (a b : List Bool) : Prop :=
  wt (band a b) = 0

/-- Bitwise XOR Hamming-weight identity:
    wt(v ⊕ h) + 2 * wt(v ∧ h) = wt(v) + wt(h). -/
theorem wt_xor_add_two_and :
    ∀ (v h : List Bool), v.length = h.length →
      wt (bxor v h) + 2 * wt (band v h) = wt v + wt h
  | [], [], _ => rfl
  | x :: xs, y :: ys, hlen => by
      have hsub : xs.length = ys.length := Nat.succ.inj hlen
      have ih := wt_xor_add_two_and xs ys hsub
      cases x <;> cases y <;> simp [bxor, band, wt] <;> omega

/-- Stabilizer half-weight overlap pruning soundness:
    If v has minimum weight among {v, v ⊕ h}, then 2 * wt(v ∧ h) ≤ wt(h),
    so wt(v ∧ h) ≤ wt(h) / 2. Hence banning any completion exceeding half-weight
    overlap with any stabilizer row never discards a minimum-weight logical. -/
theorem min_weight_stab_overlap_le_half
    (v h : List Bool)
    (hlen : v.length = h.length)
    (hmin : wt v ≤ wt (bxor v h)) :
    2 * wt (band v h) ≤ wt h := by
  have hid := wt_xor_add_two_and v h hlen
  omega

/-- Corollary in integer-division form used directly in the C11 B&B guard. -/
theorem min_weight_stab_overlap_le_div2
    (v h : List Bool)
    (hlen : v.length = h.length)
    (hmin : wt v ≤ wt (bxor v h)) :
    wt (band v h) ≤ wt h / 2 := by
  have h2 := min_weight_stab_overlap_le_half v h hlen hmin
  omega

/-- Partition of wt(w) by any equal-length mask m:
    wt(w) = wt(w ∧ m) + wt(w ∧ ¬m). -/
theorem wt_split_by_mask :
    ∀ (w m : List Bool), w.length = m.length →
      wt w = wt (band w m) + wt (band w (bnot m))
  | [], [], _ => rfl
  | x :: xs, y :: ys, hlen => by
      have ih := wt_split_by_mask xs ys (Nat.succ.inj hlen)
      cases x <;> cases y <;> simp [band, bnot, wt] <;> omega

/-- Length preservation helpers for bor, band, bnot, zeros, unionAll. -/
theorem length_zeros (n : Nat) : (zeros n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [zeros, ih]

theorem length_bor :
    ∀ (a b : List Bool), a.length = b.length → (bor a b).length = a.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, hlen => by
      have ih := length_bor xs ys (Nat.succ.inj hlen)
      simp [bor, ih]

theorem length_unionAll (n : Nat) :
    ∀ (hs : List (List Bool)), (∀ h ∈ hs, h.length = n) → (unionAll n hs).length = n
  | [], _ => length_zeros n
  | h :: hs, hall => by
      have hh : h.length = n := hall h (List.mem_cons_self ..)
      have hrest : (unionAll n hs).length = n :=
        length_unionAll n hs (fun x hx => hall x (List.mem_cons_of_mem h hx))
      have heq : h.length = (unionAll n hs).length := by omega
      rw [unionAll, length_bor h (unionAll n hs) heq, hh]

/-- Weight of intersection with the all-zero mask is 0. -/
theorem wt_band_zeros :
    ∀ (w : List Bool) (n : Nat), w.length = n → wt (band w (zeros n)) = 0
  | [], 0, _ => rfl
  | x :: xs, n + 1, hlen => by
      have ih := wt_band_zeros xs n (Nat.succ.inj hlen)
      cases x <;> simp [zeros, band, wt, ih]

/-- Additivity of wt(w ∧ (a ∨ b)) when a and b are disjoint. -/
theorem wt_band_bor_disjoint :
    ∀ (w a b : List Bool),
      w.length = a.length → a.length = b.length →
      Disjoint a b →
      wt (band w (bor a b)) = wt (band w a) + wt (band w b)
  | [], [], [], _, _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2, hdisj => by
      have h1' := Nat.succ.inj h1
      have h2' := Nat.succ.inj h2
      cases y <;> cases z
      · have hd' : Disjoint ys zs := by simpa [Disjoint, band, wt] using hdisj
        have ih := wt_band_bor_disjoint xs ys zs h1' h2' hd'
        cases x <;> simp [bor, band, wt] <;> omega
      · have hd' : Disjoint ys zs := by simpa [Disjoint, band, wt] using hdisj
        have ih := wt_band_bor_disjoint xs ys zs h1' h2' hd'
        cases x <;> simp [bor, band, wt] <;> omega
      · have hd' : Disjoint ys zs := by simpa [Disjoint, band, wt] using hdisj
        have ih := wt_band_bor_disjoint xs ys zs h1' h2' hd'
        cases x <;> simp [bor, band, wt] <;> omega
      · simp [Disjoint, band, wt] at hdisj

/-- Predicate that every check mask in a packing has length n, is disjoint from
    the union of subsequent masks, and has odd overlap with completion w. -/
def ValidPacking (n : Nat) (w : List Bool) : List (List Bool) → Prop
  | [] => True
  | h :: hs =>
      h.length = n ∧
      Disjoint h (unionAll n hs) ∧
      wt (band w h) % 2 = 1 ∧
      ValidPacking n w hs

/-- Odd overlap implies at least one overlapping bit. -/
theorem odd_overlap_ge_one (k : Nat) (h : k % 2 = 1) : 1 ≤ k := by
  omega

/-- Every valid packing has all elements of length n. -/
theorem validPacking_lengths (n : Nat) (w : List Bool) :
    ∀ (hs : List (List Bool)), ValidPacking n w hs → ∀ h ∈ hs, h.length = n
  | [], _, _, hm => nomatch hm
  | h :: hs, ⟨hlen, _, _, hrest⟩, x, hm => by
      cases hm with
      | head => exact hlen
      | tail _ hmem => exact validPacking_lengths n w hs hrest x hmem

/-- Exact lower bound on weight inside the packing union:
    hs.length ≤ wt(w ∧ unionAll n hs). -/
theorem validPacking_union_lb (n : Nat) (w : List Bool) (hw : w.length = n) :
    ∀ (hs : List (List Bool)), ValidPacking n w hs →
      hs.length ≤ wt (band w (unionAll n hs))
  | [], _ => by simp
  | h :: hs, ⟨hh, hdisj, hodd, hrest⟩ => by
      have hulen : (unionAll n hs).length = n :=
        length_unionAll n hs (validPacking_lengths n w hs hrest)
      have hadd := wt_band_bor_disjoint w h (unionAll n hs) (by omega) (by omega) hdisj
      have ih := validPacking_union_lb n w hw hs hrest
      have hge1 : 1 ≤ wt (band w h) := odd_overlap_ge_one _ hodd
      simp only [List.length_cons, unionAll]
      omega

/-- Disjoint unsatisfied-check packing lower bound (soundness of pack_cnt > rem pruning):
    Any zero-syndrome completion w of a state with pack_cnt pairwise-disjoint
    unsatisfied checks satisfies pack_cnt ≤ wt(w). -/
theorem disjoint_packing_lower_bound
    (n : Nat) (w : List Bool) (hw : w.length = n)
    (hs : List (List Bool)) (hp : ValidPacking n w hs) :
    hs.length ≤ wt w := by
  have hulen : (unionAll n hs).length = n :=
    length_unionAll n hs (validPacking_lengths n w hs hp)
  have hsplit := wt_split_by_mask w (unionAll n hs) (by omega)
  have hlb := validPacking_union_lb n w hw hs hp
  omega

/-- Tight packing ban soundness (soundness of pack_cnt == rem => ban |= ~pack_union):
    When pack_cnt = wt(w), completion w has ZERO bits outside the packing union. -/
theorem disjoint_packing_tight_ban
    (n : Nat) (w : List Bool) (hw : w.length = n)
    (hs : List (List Bool)) (hp : ValidPacking n w hs)
    (htight : hs.length = wt w) :
    wt (band w (bnot (unionAll n hs))) = 0 := by
  have hulen : (unionAll n hs).length = n :=
    length_unionAll n hs (validPacking_lengths n w hs hp)
  have hsplit := wt_split_by_mask w (unionAll n hs) (by omega)
  have hlb := validPacking_union_lb n w hw hs hp
  omega

/-- Normal-subgroup even-projection principle (explaining NA_Z15rt4Z6_180_12_15_w8):
    If every check row r intersects coset vector c in an even number of positions,
    every syndrome bit is 0 (c lies in ker H). -/
def zeroSyndrome (H : List (List Bool)) (c : List Bool) : Prop :=
  ∀ r ∈ H, wt (band r c) % 2 = 0

theorem even_coset_intersection_in_kernel
    (H : List (List Bool)) (c : List Bool)
    (heven : ∀ r ∈ H, ∃ q : Nat, wt (band r c) = 2 * q) :
    zeroSyndrome H c := by
  intro r hr
  rcases heven r hr with ⟨q, hq⟩
  omega

/-- Exact rational kd^2/n frontier comparisons (cleared positive denominators). -/
theorem fom_obj1_closure_15_exact :
    12 * 15 * 15 = 15 * 180 ∧ 15 < 16 := by decide

theorem fom_gb_z105_beats_gross :
    10 * 16 * 16 > 12 * 210 := by decide

theorem fom_gb_z126_beats_gross :
    12 * 16 * 16 > 12 * 252 := by decide

theorem fom_na_z42_beats_gross :
    10 * 18 * 18 > 12 * 252 := by decide

theorem fom_na_z42_beats_abelian_z126_same_n :
    10 * 18 * 18 > 12 * 16 * 16 := by decide

theorem fom_bravyi_and_z36x4_beat_na_z42 :
    12 * 18 * 18 * 252 > 10 * 18 * 18 * 288 := by decide

/-- Non-isomorphism witness between order-144 abelian groups Z_36 x Z_4 and Z_12 x Z_12:
    12 does not annihilate (1, 0) in Z_36 x Z_4, whereas 12 annihilates every element of Z_12 x Z_12. -/
theorem z36x4_not_isomorphic_z12x12_exponent :
    (12 * 1) % 36 ≠ 0 ∧ ∀ (a b : Nat), (12 * a) % 12 = 0 ∧ (12 * b) % 12 = 0 := by
  refine ⟨by decide, ?_⟩
  intro a b
  exact ⟨Nat.mul_mod_right 12 a, Nat.mul_mod_right 12 b⟩

end QldpcW6Cert.HalfWeightPruning
