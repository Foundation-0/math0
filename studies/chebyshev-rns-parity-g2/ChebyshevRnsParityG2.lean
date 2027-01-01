import Init

/-!
# Chebyshev Single-Byte Prime-Power RNS Ceiling, p=2 Ramification, al-Kishnawi SRAM Swizzle, and Infinite-Order G_2(Q) Automorphism

Standalone `import Init` Lean 4.37.1 formalization covering four linked
structural laws:
1. Universal Chebyshev-LCM optimality of the 54-channel single-byte
   prime-power RNS pool (`362.83` bits vs `341.88` prime-only, `+20.95`
   free bits with 0 extra channels, `gcd(8, m) = 1` and balanced signed
   residues `<= 125` on all 53 odd prime-power channels).
2. `p = 2` Cartan ramification dichotomy (`det C_{D_4} = 4` with 2-bit
   `F_2` radical vs `det C_{E_8} = 1` unimodular over `F_2`).
3. al-Kishnawi modular affine bank indices: odd-slope gcd inequalities
   for 32 banks, slope-3 row/column injectivity and diagonal gcd values,
   XOR main-diagonal collapse, and slope-2 four-axis injectivity for
   bank counts coprime to 6; multiplicity tuples are Python grid checks.
4. Exact infinite-order `G_2(Q)` Pythagorean automorphism `g2Rot5`
   (`3/5, 4/5`) on cyclic-Fano octonions preserving `octMul`, `octNormSq`,
   `Re`, and the associative 3-form `phi3`, plus `phi3` chiral separation
   and `SU(4)` single-vector norm collapse (`S4M-03`).
-/

namespace ChebyshevRnsParityG2

/-! ## Section 1: Chebyshev Single-Byte Prime-Power RNS Ceiling -/

def oddPrimes251 : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
   149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251]

def primePool256 : List Nat :=
  256 :: oddPrimes251

/-- Replace `(3, 5, 7, 11, 13)` with maximal odd prime powers `<= 251`:
`(243, 125, 49, 121, 169)`. Same channel count (53 odd, 54 with 256). -/
def chebyshevOdd251 : List Nat :=
  [243, 125, 49, 121, 169, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
   149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251]

def chebyshevPool256 : List Nat :=
  256 :: chebyshevOdd251

def listProd : List Nat → Nat
  | [] => 1
  | m :: ms => m * listProd ms

inductive PairwiseCoprime : List Nat → Prop where
  | nil : PairwiseCoprime []
  | cons {x : Nat} {xs : List Nat} :
      (∀ y, y ∈ xs → Nat.Coprime x y) → PairwiseCoprime xs → PairwiseCoprime (x :: xs)

def coprimeAllB (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => (Nat.gcd x y == 1) && coprimeAllB x ys

def pairwiseCoprimeB : List Nat → Bool
  | [] => true
  | x :: xs => coprimeAllB x xs && pairwiseCoprimeB xs

theorem coprimeAllB_sound (x : Nat) :
    ∀ xs : List Nat, coprimeAllB x xs = true → ∀ y, y ∈ xs → Nat.Coprime x y
  | [], _, _, hy => False.elim (List.not_mem_nil hy)
  | y :: ys, h, z, hz => by
      simp only [coprimeAllB, Bool.and_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact h.1
      · exact coprimeAllB_sound x ys h.2 z hmem

theorem pairwiseCoprimeB_sound :
    ∀ xs : List Nat, pairwiseCoprimeB xs = true → PairwiseCoprime xs
  | [], _ => PairwiseCoprime.nil
  | x :: xs, h => by
      simp only [pairwiseCoprimeB, Bool.and_eq_true] at h
      exact PairwiseCoprime.cons (coprimeAllB_sound x xs h.1) (pairwiseCoprimeB_sound xs h.2)

theorem coprime_listProd_right {a : Nat} :
    ∀ {ms : List Nat}, (∀ m, m ∈ ms → Nat.Coprime a m) → Nat.Coprime a (listProd ms)
  | [], _ => Nat.coprime_one_right a
  | m :: ms, h => by
      have hm : Nat.Coprime a m := h m List.mem_cons_self
      have hms : Nat.Coprime a (listProd ms) :=
        coprime_listProd_right (fun y hy => h y (List.mem_cons_of_mem m hy))
      exact Nat.Coprime.mul_right hm hms

theorem listProd_dvd_of_pairwiseCoprime {M : Nat} :
    ∀ {ms : List Nat}, PairwiseCoprime ms → (∀ m, m ∈ ms → m ∣ M) → listProd ms ∣ M
  | [], _, _ => Nat.one_dvd M
  | m :: ms, PairwiseCoprime.cons hhead htail, hdvd => by
      have hm : m ∣ M := hdvd m List.mem_cons_self
      have hms : listProd ms ∣ M :=
        listProd_dvd_of_pairwiseCoprime htail (fun y hy => hdvd y (List.mem_cons_of_mem m hy))
      have hcop : Nat.Coprime m (listProd ms) := coprime_listProd_right hhead
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hm hms

theorem listProd_le_of_pairwiseCoprime_dvd {M : Nat} {ms : List Nat}
    (hM : 0 < M) (hpc : PairwiseCoprime ms) (hdvd : ∀ m, m ∈ ms → m ∣ M) :
    listProd ms ≤ M :=
  Nat.le_of_dvd hM (listProd_dvd_of_pairwiseCoprime hpc hdvd)

theorem oddPrimes251_len : oddPrimes251.length = 53 := by decide
theorem primePool256_len : primePool256.length = 54 := by decide
theorem chebyshevPool256_len : chebyshevPool256.length = 54 := by decide

private theorem pow2_eq_mul (n a b : Nat) (h : n = a + b) : 2 ^ n = 2 ^ a * 2 ^ b := by
  rw [h, Nat.pow_add]

theorem oddPrimes251_bit_bracket :
    2 ^ 333 ≤ listProd oddPrimes251 ∧ listProd oddPrimes251 < 2 ^ 334 := by
  rw [pow2_eq_mul 333 200 133 (by decide), pow2_eq_mul 334 200 134 (by decide)]
  decide

theorem primePool256_bit_bracket :
    2 ^ 341 ≤ listProd primePool256 ∧ listProd primePool256 < 2 ^ 342 := by
  rw [pow2_eq_mul 341 200 141 (by decide), pow2_eq_mul 342 200 142 (by decide)]
  decide

theorem chebyshevPool256_bit_bracket :
    2 ^ 362 ≤ listProd chebyshevPool256 ∧ listProd chebyshevPool256 < 2 ^ 363 := by
  rw [pow2_eq_mul 362 200 162 (by decide), pow2_eq_mul 363 200 163 (by decide)]
  decide

theorem chebyshev_exact_lift_factor :
    listProd chebyshevPool256 = 2027025 * listProd primePool256 := by decide

theorem chebyshev_gain_over_20_bits :
    2 ^ 20 * listProd primePool256 < listProd chebyshevPool256 ∧
      listProd chebyshevPool256 < 2 ^ 21 * listProd primePool256 := by decide

theorem chebyshevPool256_pairwiseCoprime : PairwiseCoprime chebyshevPool256 :=
  pairwiseCoprimeB_sound chebyshevPool256 (by decide)

def allCheckB (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => p x && allCheckB p xs

theorem allCheckB_sound (p : Nat → Bool) :
    ∀ xs : List Nat, allCheckB p xs = true → ∀ x, x ∈ xs → p x = true
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | y :: ys, h, z, hz => by
      simp only [allCheckB, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact h.1
      · exact allCheckB_sound p ys h.2 z hmem

/-- Every odd prime-power channel is coprime to 8 (so `/2` in Howell-Lafon
and `/8` in `Cl(0,6)` Gram unpack remain invertible). -/
theorem chebyshevOdd_coprime_eight (m : Nat) (hm : m ∈ chebyshevOdd251) :
    Nat.Coprime 8 m := by
  have h := allCheckB_sound (fun x => Nat.gcd 8 x == 1) chebyshevOdd251 (by decide) m hm
  exact beq_iff_eq.mp h

/-- Every odd prime-power channel has balanced signed residues inside `[-125, 125]`. -/
theorem chebyshevOdd_balanced_int8 (m : Nat) (hm : m ∈ chebyshevOdd251) :
    m / 2 ≤ 125 := by
  have h := allCheckB_sound (fun x => decide (x / 2 ≤ 125)) chebyshevOdd251 (by decide) m hm
  exact of_decide_eq_true h

def dvdChunkB (M lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => (M % (lo + n) == 0) && dvdChunkB M lo n

theorem dvdChunkB_sound (M lo : Nat) :
    ∀ len : Nat, dvdChunkB M lo len = true → ∀ k : Nat, lo ≤ k → k < lo + len → k ∣ M
  | 0, _, k, hlo, hhi => by omega
  | n + 1, h, k, hlo, hhi => by
      simp only [dvdChunkB, Bool.and_eq_true, beq_iff_eq] at h
      cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hhi) with
      | inl heq =>
          subst heq
          exact Nat.dvd_of_mod_eq_zero h.1
      | inr hlt =>
          exact dvdChunkB_sound M lo n h.2 k hlo hlt

theorem chebyshevPool256_dvd_all_upto_256 (k : Nat) (hk1 : 1 ≤ k) (hk256 : k ≤ 256) :
    k ∣ listProd chebyshevPool256 := by
  have h1 : dvdChunkB (listProd chebyshevPool256) 1 64 = true := by decide
  have h2 : dvdChunkB (listProd chebyshevPool256) 65 64 = true := by decide
  have h3 : dvdChunkB (listProd chebyshevPool256) 129 64 = true := by decide
  have h4 : dvdChunkB (listProd chebyshevPool256) 193 64 = true := by decide
  by_cases c1 : k < 65
  · exact dvdChunkB_sound _ 1 64 h1 k hk1 c1
  · by_cases c2 : k < 129
    · exact dvdChunkB_sound _ 65 64 h2 k (by omega) c2
    · by_cases c3 : k < 193
      · exact dvdChunkB_sound _ 129 64 h3 k (by omega) c3
      · exact dvdChunkB_sound _ 193 64 h4 k (by omega) (by omega)

/-- Universal Chebyshev-LCM optimality: NO pairwise-coprime single-byte
RNS pool (`1 <= m <= 256`) can exceed `listProd chebyshevPool256` (`< 2^363`). -/
theorem chebyshev_single_byte_rns_optimal (ms : List Nat)
    (hpc : PairwiseCoprime ms) (hbound : ∀ m, m ∈ ms → 1 ≤ m ∧ m ≤ 256) :
    listProd ms ≤ listProd chebyshevPool256 ∧ listProd ms < 2 ^ 363 := by
  have hpos : 0 < listProd chebyshevPool256 := by
    have hge := chebyshevPool256_bit_bracket.1
    omega
  have hle : listProd ms ≤ listProd chebyshevPool256 :=
    listProd_le_of_pairwiseCoprime_dvd hpos hpc
      (fun m hm => chebyshevPool256_dvd_all_upto_256 m (hbound m hm).1 (hbound m hm).2)
  exact ⟨hle, Nat.lt_of_le_of_lt hle chebyshevPool256_bit_bracket.2⟩

/-- Exact signed `int32` channel-accumulation limits: uint8 width-4 (`Zorn`)
retires at `K = 8256`, whereas signed 15-bit `int16` (`m_max = 16374`) on
`Cl(0,6)` (`S = 8`) retires at `block = 1`. -/
theorem s32_accum_limits :
    (2 ^ 31 - 1) / (4 * 255 * 255) = 8256 ∧
      (2 ^ 31 - 1) / (8 * 16374 * 16374) = 1 ∧
      2 ^ 24 < 16374 * 16374 := by decide

/-! ## Section 2: p=2 Ramification (Cartan D_4 vs E_8) & al-Kishnawi SRAM Swizzle -/

def dropNth {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: dropNth n xs

def cofSign (j : Nat) : Int :=
  if j % 2 = 0 then 1 else -1

def expandRow (ih : List (List Int) → Int) (below : List (List Int)) :
    Nat → List Int → Int
  | _, [] => 0
  | j, a :: as =>
      if a = 0 then expandRow ih below (j + 1) as
      else cofSign j * a * ih (below.map (dropNth j)) + expandRow ih below (j + 1) as

def detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, row :: below => expandRow (detFuel fuel) below 0 row

def det (A : List (List Int)) : Int :=
  detFuel A.length A

def cD4 : List (List Int) :=
  [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]]

def cE8 : List (List Int) :=
  [[2, -1, 0, 0, 0, 0, 0, 0],
   [-1, 2, -1, 0, 0, 0, 0, 0],
   [0, -1, 2, -1, 0, 0, 0, 0],
   [0, 0, -1, 2, -1, 0, 0, 0],
   [0, 0, 0, -1, 2, -1, 0, -1],
   [0, 0, 0, 0, -1, 2, -1, 0],
   [0, 0, 0, 0, 0, -1, 2, 0],
   [0, 0, 0, 0, -1, 0, 0, 2]]

theorem det_cD4 : det cD4 = 4 := by decide
theorem det_cE8 : det cE8 = 1 := by decide

theorem cartan_mod2_dichotomy : det cD4 % 2 = 0 ∧ det cE8 % 2 = 1 := by
  rw [det_cD4, det_cE8]
  decide

structure I8 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int

def e8C (x : I8) : I8 where
  x0 := 2 * x.x0 - x.x1
  x1 := -x.x0 + 2 * x.x1 - x.x2
  x2 := -x.x1 + 2 * x.x2 - x.x3
  x3 := -x.x2 + 2 * x.x3 - x.x4
  x4 := -x.x3 + 2 * x.x4 - x.x5 - x.x7
  x5 := -x.x4 + 2 * x.x5 - x.x6
  x6 := -x.x5 + 2 * x.x6
  x7 := -x.x4 + 2 * x.x7

def e8B (y : I8) : I8 where
  x0 := 2 * y.x0 + 3 * y.x1 + 4 * y.x2 + 5 * y.x3 + 6 * y.x4 + 4 * y.x5 + 2 * y.x6 + 3 * y.x7
  x1 := 3 * y.x0 + 6 * y.x1 + 8 * y.x2 + 10 * y.x3 + 12 * y.x4 + 8 * y.x5 + 4 * y.x6 + 6 * y.x7
  x2 := 4 * y.x0 + 8 * y.x1 + 12 * y.x2 + 15 * y.x3 + 18 * y.x4 + 12 * y.x5 + 6 * y.x6 + 9 * y.x7
  x3 := 5 * y.x0 + 10 * y.x1 + 15 * y.x2 + 20 * y.x3 + 24 * y.x4 + 16 * y.x5 + 8 * y.x6 + 12 * y.x7
  x4 := 6 * y.x0 + 12 * y.x1 + 18 * y.x2 + 24 * y.x3 + 30 * y.x4 + 20 * y.x5 + 10 * y.x6 + 15 * y.x7
  x5 := 4 * y.x0 + 8 * y.x1 + 12 * y.x2 + 16 * y.x3 + 20 * y.x4 + 14 * y.x5 + 7 * y.x6 + 10 * y.x7
  x6 := 2 * y.x0 + 4 * y.x1 + 6 * y.x2 + 8 * y.x3 + 10 * y.x4 + 7 * y.x5 + 4 * y.x6 + 5 * y.x7
  x7 := 3 * y.x0 + 6 * y.x1 + 9 * y.x2 + 12 * y.x3 + 15 * y.x4 + 10 * y.x5 + 5 * y.x6 + 8 * y.x7

theorem e8_left_inverse (x : I8) : e8B (e8C x) = x := by
  cases x
  simp [e8B, e8C]
  omega

theorem e8_right_inverse (y : I8) : e8C (e8B y) = y := by
  cases y
  simp [e8B, e8C]
  omega

def allEven8 (x : I8) : Prop :=
  x.x0 % 2 = 0 ∧ x.x1 % 2 = 0 ∧ x.x2 % 2 = 0 ∧ x.x3 % 2 = 0 ∧
    x.x4 % 2 = 0 ∧ x.x5 % 2 = 0 ∧ x.x6 % 2 = 0 ∧ x.x7 % 2 = 0

def e8Ker (x : I8) : Prop :=
  allEven8 (e8C x)

theorem e8_radical_trivial (x : I8) (h : e8Ker x) : allEven8 x := by
  have hinv := e8_left_inverse x
  cases x with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 =>
      simp only [e8Ker, allEven8, e8C] at h ⊢
      omega

def d4Ker (x0 x1 x2 x3 : Int) : Prop :=
  (2 * x0 - x1) % 2 = 0 ∧
    (-x0 + 2 * x1 - x2 - x3) % 2 = 0 ∧
    (-x1 + 2 * x2) % 2 = 0 ∧
    (-x1 + 2 * x3) % 2 = 0

theorem d4_radical_two_bits (x0 x1 x2 x3 : Int) :
    d4Ker x0 x1 x2 x3 ↔ x1 % 2 = 0 ∧ x0 % 2 = (x2 + x3) % 2 := by
  simp only [d4Ker]
  omega

theorem d4_radical_nontrivial : d4Ker 1 0 1 0 ∧ (1 : Int) % 2 ≠ 0 := by
  simp only [d4Ker]
  omega

/-! ### al-Kishnawi Modular Affine SRAM Swizzle -/

/-- Universal `p = 2` obstruction for any odd affine slope `a`: `a - 1` and
`a + 1` are consecutive even numbers, so one is divisible by 4. -/
theorem even_bank_odd_slope_obstruction (a : Nat) (hodd : a % 2 = 1) :
    (2 ∣ (a - 1) ∧ 2 ∣ (a + 1)) ∧ (4 ∣ (a - 1) ∨ 4 ∣ (a + 1)) := by
  omega

def allFinB (n : Nat) (p : Fin n → Bool) : Bool :=
  Fin.foldr n (fun i acc => p i && acc) true

theorem allFinB_sound {n : Nat} (p : Fin n → Bool) :
    allFinB n p = true → ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
      intro _ i
      exact Fin.elim0 i
  | succ m ih =>
      unfold allFinB
      rw [Fin.foldr_succ, Bool.and_eq_true_iff]
      intro h i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact h.1
      · exact ih (fun k => p k.succ) h.2 j

/-- For odd slopes modulo 32, the two gcds have product at least 8
and at least one gcd is at least 4. No bank multiplicity bound is stated. -/
theorem bank32_affine_lower_bound (a : Fin 32) (hodd : a.val % 2 = 1) :
    8 ≤ Nat.gcd (a.val + 31) 32 * Nat.gcd (a.val + 1) 32 ∧
      (4 ≤ Nat.gcd (a.val + 31) 32 ∨ 4 ≤ Nat.gcd (a.val + 1) 32) := by
  have h := allFinB_sound
    (fun i : Fin 32 =>
      decide (i.val % 2 = 1 →
        8 ≤ Nat.gcd (i.val + 31) 32 * Nat.gcd (i.val + 1) 32 ∧
          (4 ≤ Nat.gcd (i.val + 31) 32 ∨ 4 ≤ Nat.gcd (i.val + 1) 32)))
    (by decide) a
  exact (of_decide_eq_true h) hodd

/-- Standard GPU XOR swizzle `c ^^^ r` collapses the entire main diagonal
`r = c` onto bank 0 (32-way conflict). -/
theorem bank32_xor_diag_crash (r : Fin 32) : (r.val ^^^ r.val) % 32 = 0 := by
  simp [Nat.xor_self]

/-- Slope 3 on 32 banks: row injectivity. The following lemmas separately
state column injectivity and diagonal gcd values, not collision counts. -/
theorem bank32_kishnawi3_row_bijective (r c1 c2 : Fin 32)
    (h : (c1.val + 3 * r.val) % 32 = (c2.val + 3 * r.val) % 32) : c1 = c2 := by
  apply Fin.ext
  omega

theorem bank32_kishnawi3_col_bijective (c r1 r2 : Fin 32)
    (h : (c.val + 3 * r1.val) % 32 = (c.val + 3 * r2.val) % 32) : r1 = r2 := by
  apply Fin.ext
  omega

theorem bank32_kishnawi3_diag_bounds :
    Nat.gcd (3 + 1) 32 = 4 ∧ Nat.gcd (3 - 1) 32 = 2 := by decide

private theorem dvd_sub_of_mod_eq {N x y : Nat} (hle : x ≤ y) (h : x % N = y % N) :
    N ∣ (y - x) := by
  have hx := Nat.div_add_mod x N
  have hy := Nat.div_add_mod y N
  refine ⟨y / N - x / N, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem mul_mod_cancel {N a x y : Nat}
    (hcop : Nat.Coprime a N) (hx : x < N) (hy : y < N)
    (h : (a * x) % N = (a * y) % N) : x = y := by
  rcases Nat.le_total x y with hle | hle
  · have hmul : a * x ≤ a * y := Nat.mul_le_mul_left a hle
    have hdvd : N ∣ a * (y - x) := by
      have hsub := dvd_sub_of_mod_eq hmul h
      rwa [← Nat.mul_sub_left_distrib] at hsub
    have hdvd' : N ∣ (y - x) := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvd
    have hlt : y - x < N := by omega
    have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
    omega
  · have hmul : a * y ≤ a * x := Nat.mul_le_mul_left a hle
    have hdvd : N ∣ a * (x - y) := by
      have hsub := dvd_sub_of_mod_eq hmul h.symm
      rwa [← Nat.mul_sub_left_distrib] at hsub
    have hdvd' : N ∣ (x - y) := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvd
    have hlt : x - y < N := by omega
    have hz : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
    omega

private theorem add_mod_cancel_right {N k x y : Nat}
    (h : (x + k) % N = (y + k) % N) : x % N = y % N := by
  rcases Nat.le_total x y with hle | hle
  · have hdvd : N ∣ (y - x) := by
      have hsub := dvd_sub_of_mod_eq (Nat.add_le_add_right hle k) h
      have heq : (y + k) - (x + k) = y - x := by omega
      rwa [heq] at hsub
    rcases hdvd with ⟨q, hq⟩
    have hy : y = x + N * q := by omega
    rw [hy, Nat.add_mul_mod_self_left]
  · have hdvd : N ∣ (x - y) := by
      have hsub := dvd_sub_of_mod_eq (Nat.add_le_add_right hle k) h.symm
      have heq : (x + k) - (y + k) = x - y := by omega
      rwa [heq] at hsub
    rcases hdvd with ⟨q, hq⟩
    have hx : x = y + N * q := by omega
    rw [hx, Nat.add_mul_mod_self_left]

/-- Universal al-Kishnawi 4-axis pandiagonal conflict freedom: for EVERY bank
count `N` coprime to 2 and 3 (`gcd(N, 6) = 1`), `bank(r, c) = (c + 2r) % N`
is injective along rows, columns, main diagonals, and anti-diagonals. -/
theorem kishnawi2_row_inj (N r c1 c2 : Nat) (hc1 : c1 < N) (hc2 : c2 < N)
    (h : (c1 + 2 * r) % N = (c2 + 2 * r) % N) : c1 = c2 := by
  have hm := add_mod_cancel_right h
  rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hm
  exact hm

theorem kishnawi2_col_inj (N c r1 r2 : Nat) (h2 : Nat.Coprime 2 N)
    (hr1 : r1 < N) (hr2 : r2 < N)
    (h : (c + 2 * r1) % N = (c + 2 * r2) % N) : r1 = r2 := by
  have h' : (2 * r1 + c) % N = (2 * r2 + c) % N := by
    simpa [Nat.add_comm] using h
  exact mul_mod_cancel h2 hr1 hr2 (add_mod_cancel_right h')

theorem kishnawi2_diag_inj (N k r1 r2 : Nat) (h3 : Nat.Coprime 3 N)
    (hr1 : r1 < N) (hr2 : r2 < N)
    (h : ((r1 + k) + 2 * r1) % N = ((r2 + k) + 2 * r2) % N) : r1 = r2 := by
  have h' : (3 * r1 + k) % N = (3 * r2 + k) % N := by
    have e1 : (r1 + k) + 2 * r1 = 3 * r1 + k := by omega
    have e2 : (r2 + k) + 2 * r2 = 3 * r2 + k := by omega
    rwa [e1, e2] at h
  exact mul_mod_cancel h3 hr1 hr2 (add_mod_cancel_right h')

theorem kishnawi2_antidiag_inj (N k r1 r2 : Nat)
    (hr1 : r1 < N) (hr2 : r2 < N) (hk1 : r1 ≤ k) (hk2 : r2 ≤ k)
    (h : ((k - r1) + 2 * r1) % N = ((k - r2) + 2 * r2) % N) : r1 = r2 := by
  have h' : (r1 + k) % N = (r2 + k) % N := by
    have e1 : (k - r1) + 2 * r1 = r1 + k := by omega
    have e2 : (k - r2) + 2 * r2 = r2 + k := by omega
    rwa [e1, e2] at h
  have hm := add_mod_cancel_right h'
  rw [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hm
  exact hm

theorem kishnawi_31_all_four_axes :
    (∀ r c1 c2 : Fin 31, (c1.val + 2 * r.val) % 31 = (c2.val + 2 * r.val) % 31 → c1 = c2) ∧
    (∀ c r1 r2 : Fin 31, (c.val + 2 * r1.val) % 31 = (c.val + 2 * r2.val) % 31 → r1 = r2) ∧
    (∀ k r1 r2 : Fin 31, ((r1.val + k.val) + 2 * r1.val) % 31 = ((r2.val + k.val) + 2 * r2.val) % 31 → r1 = r2) ∧
    (∀ k r1 r2 : Fin 31, r1.val ≤ k.val → r2.val ≤ k.val →
      ((k.val - r1.val) + 2 * r1.val) % 31 = ((k.val - r2.val) + 2 * r2.val) % 31 → r1 = r2) := by
  have h2 : Nat.Coprime 2 31 := by decide
  have h3 : Nat.Coprime 3 31 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r c1 c2 h
    exact Fin.ext (kishnawi2_row_inj 31 r.val c1.val c2.val c1.isLt c2.isLt h)
  · intro c r1 r2 h
    exact Fin.ext (kishnawi2_col_inj 31 c.val r1.val r2.val h2 r1.isLt r2.isLt h)
  · intro k r1 r2 h
    exact Fin.ext (kishnawi2_diag_inj 31 k.val r1.val r2.val h3 r1.isLt r2.isLt h)
  · intro k r1 r2 hk1 hk2 h
    exact Fin.ext (kishnawi2_antidiag_inj 31 k.val r1.val r2.val r1.isLt r2.isLt hk1 hk2 h)

/-! ## Section 3: Exact Infinite-Order G_2(Q) Automorphism `g2Rot5`, `phi3`, & `S4M-03` -/

/-- Exact integer octonion in cyclic-Fano convention:
`(1,2,4), (2,3,5), (3,4,6), (4,5,7), (5,6,1), (6,7,2), (7,1,3)`. -/
structure Oct8 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int

def octScale (s : Int) (x : Oct8) : Oct8 where
  x0 := s * x.x0
  x1 := s * x.x1
  x2 := s * x.x2
  x3 := s * x.x3
  x4 := s * x.x4
  x5 := s * x.x5
  x6 := s * x.x6
  x7 := s * x.x7

def octMul (a b : Oct8) : Oct8 where
  x0 := a.x0 * b.x0 - a.x1 * b.x1 - a.x2 * b.x2 - a.x3 * b.x3 - a.x4 * b.x4 - a.x5 * b.x5 - a.x6 * b.x6 - a.x7 * b.x7
  x1 := a.x0 * b.x1 + a.x1 * b.x0 + a.x2 * b.x4 - a.x4 * b.x2 + a.x5 * b.x6 - a.x6 * b.x5 + a.x3 * b.x7 - a.x7 * b.x3
  x2 := a.x0 * b.x2 + a.x2 * b.x0 + a.x4 * b.x1 - a.x1 * b.x4 + a.x3 * b.x5 - a.x5 * b.x3 + a.x6 * b.x7 - a.x7 * b.x6
  x3 := a.x0 * b.x3 + a.x3 * b.x0 + a.x5 * b.x2 - a.x2 * b.x5 + a.x4 * b.x6 - a.x6 * b.x4 + a.x7 * b.x1 - a.x1 * b.x7
  x4 := a.x0 * b.x4 + a.x4 * b.x0 + a.x1 * b.x2 - a.x2 * b.x1 + a.x6 * b.x3 - a.x3 * b.x6 + a.x5 * b.x7 - a.x7 * b.x5
  x5 := a.x0 * b.x5 + a.x5 * b.x0 + a.x2 * b.x3 - a.x3 * b.x2 + a.x7 * b.x4 - a.x4 * b.x7 + a.x6 * b.x1 - a.x1 * b.x6
  x6 := a.x0 * b.x6 + a.x6 * b.x0 + a.x3 * b.x4 - a.x4 * b.x3 + a.x1 * b.x5 - a.x5 * b.x1 + a.x7 * b.x2 - a.x2 * b.x7
  x7 := a.x0 * b.x7 + a.x7 * b.x0 + a.x4 * b.x5 - a.x5 * b.x4 + a.x2 * b.x6 - a.x6 * b.x2 + a.x1 * b.x3 - a.x3 * b.x1

def octNormSq (x : Oct8) : Int :=
  x.x0 * x.x0 + x.x1 * x.x1 + x.x2 * x.x2 + x.x3 * x.x3 +
    x.x4 * x.x4 + x.x5 * x.x5 + x.x6 * x.x6 + x.x7 * x.x7

def octDot (x y : Oct8) : Int :=
  x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 +
    x.x4 * y.x4 + x.x5 * y.x5 + x.x6 * y.x6 + x.x7 * y.x7

/-- Associative 3-form `phi3(u, v, w) = -Re((u * v) * w)`. -/
def phi3 (u v w : Oct8) : Int :=
  -(octMul (octMul u v) w).x0

/-- Cleared-denominator Babylonian `(3/5, 4/5)` `G_2(Q)` automorphism fixing
the quaternion subalgebra `{1, e1, e2, e4}` and rotating `(e3, e7)` by `(3, 4)/5`
and `(e5, e6)` by `(3, -4)/5`. -/
def g2Rot5 (x : Oct8) : Oct8 where
  x0 := 5 * x.x0
  x1 := 5 * x.x1
  x2 := 5 * x.x2
  x3 := 3 * x.x3 - 4 * x.x7
  x4 := 5 * x.x4
  x5 := 3 * x.x5 + 4 * x.x6
  x6 := -4 * x.x5 + 3 * x.x6
  x7 := 4 * x.x3 + 3 * x.x7

/-- Finite order-7 cyclic Fano automorphism `e_i -> e_{i+1 mod 7}`. -/
def g2Shift (x : Oct8) : Oct8 where
  x0 := x.x0
  x1 := x.x7
  x2 := x.x1
  x3 := x.x2
  x4 := x.x3
  x5 := x.x4
  x6 := x.x5
  x7 := x.x6

theorem oct_re_mul_comm (x y : Oct8) : (octMul x y).x0 = (octMul y x).x0 := by
  cases x; cases y
  simp only [octMul]
  grind

theorem g2Rot5_mul_hom (x y : Oct8) :
    octMul (g2Rot5 x) (g2Rot5 y) = octScale 5 (g2Rot5 (octMul x y)) := by
  cases x; cases y
  simp only [octMul, g2Rot5, octScale, Oct8.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem g2Rot5_normSq (x : Oct8) :
    octNormSq (g2Rot5 x) = 25 * octNormSq x := by
  cases x
  simp only [octNormSq, g2Rot5]
  grind

theorem g2Rot5_re_invariant (x : Oct8) : (g2Rot5 x).x0 = 5 * x.x0 := rfl

theorem g2Rot5_phi3_invariant (u v w : Oct8) :
    phi3 (g2Rot5 u) (g2Rot5 v) (g2Rot5 w) = 125 * phi3 u v w := by
  unfold phi3
  rw [g2Rot5_mul_hom u v]
  have hsc : ∀ (s : Int) (a b : Oct8), octMul (octScale s a) b = octScale s (octMul a b) := by
    intro s a b; cases a; cases b
    simp only [octMul, octScale, Oct8.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  rw [hsc 5 (g2Rot5 (octMul u v)) (g2Rot5 w), g2Rot5_mul_hom (octMul u v) w]
  simp only [octScale, g2Rot5]
  omega

theorem g2Shift_mul_hom (x y : Oct8) :
    octMul (g2Shift x) (g2Shift y) = g2Shift (octMul x y) := by
  cases x; cases y
  simp only [octMul, g2Shift, Oct8.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem g2Shift_normSq (x : Oct8) : octNormSq (g2Shift x) = octNormSq x := by
  cases x
  simp only [octNormSq, g2Shift]
  grind

theorem g2Shift_phi3_invariant (u v w : Oct8) :
    phi3 (g2Shift u) (g2Shift v) (g2Shift w) = phi3 u v w := by
  unfold phi3
  rw [g2Shift_mul_hom u v, g2Shift_mul_hom (octMul u v) w]
  rfl

def g2Rot5Pow : Nat → Oct8 → Oct8
  | 0, x => x
  | n + 1, x => g2Rot5 (g2Rot5Pow n x)

def e1 : Oct8 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def e2 : Oct8 := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
def e3 : Oct8 := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
def e4 : Oct8 := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
def negE4 : Oct8 := ⟨0, 0, 0, 0, -1, 0, 0, 0⟩

/-- Elementary mod-5 invariant proving `g2Rot5 / 5 ∈ G_2(Q)` has strictly
infinite order: for every `n >= 1`, the `e7`-coordinate of `g2Rot5^n(e3)` is
congruent to `4 (mod 5)`, hence nonzero, so `g2Rot5^n(e3) ≠ 5^n * e3`. -/
theorem g2Rot5Pow_mod5 :
    ∀ n : Nat, (g2Rot5Pow (n + 1) e3).x3 % 5 = 3 ∧ (g2Rot5Pow (n + 1) e3).x7 % 5 = 4
  | 0 => by decide
  | n + 1 => by
      have ih := g2Rot5Pow_mod5 n
      have h3 : (g2Rot5Pow (n + 1) e3).x3 % 5 = 3 := ih.1
      have h7 : (g2Rot5Pow (n + 1) e3).x7 % 5 = 4 := ih.2
      change (3 * (g2Rot5Pow (n + 1) e3).x3 - 4 * (g2Rot5Pow (n + 1) e3).x7) % 5 = 3 ∧
        (4 * (g2Rot5Pow (n + 1) e3).x3 + 3 * (g2Rot5Pow (n + 1) e3).x7) % 5 = 4
      omega

theorem g2Rot5_infinite_order (n : Nat) (hn : 1 ≤ n) :
    g2Rot5Pow n e3 ≠ octScale (5 ^ n) e3 := by
  cases n with
  | zero => omega
  | succ m =>
      intro heq
      have h7 : (g2Rot5Pow (m + 1) e3).x7 = (octScale (5 ^ (m + 1)) e3).x7 :=
        congrArg Oct8.x7 heq
      have hz : (octScale (5 ^ (m + 1)) e3).x7 = 0 := by
        simp [octScale, e3]
      have hmod := (g2Rot5Pow_mod5 m).2
      rw [hz] at h7
      rw [h7] at hmod
      omega

/-- Constructive chiral repair (`S4M-03`): `(e1, e2, e4)` and `(e1, e2, -e4)`
share identical unit norms and identical zero pairwise dot products, yet the
`G_2`-invariant 3-form `phi3` separates them (`+1 ≠ -1`). -/
theorem phi3_chiral_separation :
    octNormSq e1 = 1 ∧ octNormSq e2 = 1 ∧ octNormSq e4 = 1 ∧ octNormSq negE4 = 1 ∧
      octDot e1 e2 = 0 ∧ octDot e1 e4 = 0 ∧ octDot e2 e4 = 0 ∧
      octDot e1 negE4 = 0 ∧ octDot e2 negE4 = 0 ∧
      phi3 e1 e2 e4 = 1 ∧ phi3 e1 e2 negE4 = -1 ∧ phi3 e1 e2 e4 ≠ phi3 e1 e2 negE4 := by
  decide

/-- Recorded dimension bookkeeping: literal subtraction identities only;
no group action, orbit structure or quotient geometry is established. -/
theorem s4m03_quotient_dimensions :
    14 - 8 = 6 ∧ 7 - 6 = 1 ∧ 15 - 8 = 7 ∧ 7 - 7 = 0 := by decide

/-- Cleared-denominator `SU(4) ~= Spin(6)` unitary generators on `C^4` (`4`
Gaussian pairs), preserving Hermitian norm identically. -/
structure C4 where
  r0 : Int
  i0 : Int
  r1 : Int
  i1 : Int
  r2 : Int
  i2 : Int
  r3 : Int
  i3 : Int

def c4NormSq (z : C4) : Int :=
  z.r0 * z.r0 + z.i0 * z.i0 + z.r1 * z.r1 + z.i1 * z.i1 +
    z.r2 * z.r2 + z.i2 * z.i2 + z.r3 * z.r3 + z.i3 * z.i3

def su4Rot01 (z : C4) : C4 where
  r0 := 3 * z.r0 - 4 * z.r1
  i0 := 3 * z.i0 - 4 * z.i1
  r1 := 4 * z.r0 + 3 * z.r1
  i1 := 4 * z.i0 + 3 * z.i1
  r2 := 5 * z.r2
  i2 := 5 * z.i2
  r3 := 5 * z.r3
  i3 := 5 * z.i3

def su4Phase01 (z : C4) : C4 where
  r0 := -z.i0
  i0 := z.r0
  r1 := z.i1
  i1 := -z.r1
  r2 := z.r2
  i2 := z.i2
  r3 := z.r3
  i3 := z.i3

def su4Swap01 (z : C4) : C4 where
  r0 := -z.r1
  i0 := -z.i1
  r1 := z.r0
  i1 := z.i0
  r2 := z.r2
  i2 := z.i2
  r3 := z.r3
  i3 := z.i3

theorem su4Rot01_preserves_norm (z : C4) :
    c4NormSq (su4Rot01 z) = 25 * c4NormSq z := by
  cases z
  simp only [c4NormSq, su4Rot01]
  grind

theorem su4Phase01_preserves_norm (z : C4) :
    c4NormSq (su4Phase01 z) = c4NormSq z := by
  cases z
  simp only [c4NormSq, su4Phase01]
  grind

theorem su4Swap01_preserves_norm (z : C4) :
    c4NormSq (su4Swap01 z) = c4NormSq z := by
  cases z
  simp only [c4NormSq, su4Swap01]
  grind

end ChebyshevRnsParityG2
