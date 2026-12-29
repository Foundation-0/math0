import BilinearRankAndCoxeter.Rank
import BilinearRankAndCoxeter.Parabolic

/-! # Tensor rank intervals and the all-rank Coxeter cutoff -/

/-! ## ZornRank -/

/-! # Lower bound in the stored Zorn basis and after scalar extension -/

namespace BilinearRankAndCoxeter.Tensor.Lower

open Lean.Grind Semiring CommSemiring Ring
open BilinearRankAndCoxeter.Tensor.LA
open BilinearRankAndCoxeter.Tensor.Pencil (Decomposes Embedding)

attribute [local instance] Ring.intCast

variable {K R : Type} [Field K] [Field R] {m : Nat}

def pull (x : Fin 8 → K) (i : Fin 8) : K :=
  fsum fun j => Int.cast (P j i) * x j

def hit (a b c : Mat K m 8) (i j k : Fin 8) :=
  fsum fun s => a s i * (b s j * c s k)

theorem pull_cycle (a b c : Mat K m 8) (i j k : Fin 8) :
    pull (fun z => hit a b c z j k) i = hit b c (fun s => pull (a s)) j k i := by
  simp only [pull, hit, ← fsum_mul_left]
  rw [fsum_comm (fun z s => Int.cast (P z i) * (a s z * (b s j * c s k)))]
  apply congrArg fsum
  funext s
  apply congrArg fsum
  funext z
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem pullback_cast (i j k : Fin 8) :
    (pull (fun w => pull (fun u => pull (fun v =>
      Int.cast (zornTensor u v w)) j) i) k : K) = 2 * Int.cast (splitLCoeff i k j) := by
  have t := congrArg (fun z => (Int.cast z : K)) (zorn_pullback i j k)
  simp only [pullInputs, splitSumZ_cast, intCast_mul] at t
  rw [show (Int.cast 2 : K) = 2 from Ring.intCast_ofNat 2] at t
  exact t

variable {A : Mat K m 8} {U : Mat K 8 m} {W : Mat K m 8}

theorem zorn_expansion (h : Decomposes zorn A U W) (u v w : Fin 8) :
    (Int.cast (zornTensor u v w) : K) = hit W A (transpose U) v u w := by
  refine (h u w v).trans ?_
  apply congrArg fsum
  funext s
  simp only [transpose, mul_comm, mul_left_comm]

theorem zorn_hit (h : Decomposes zorn A U W) (i j k : Fin 8) :
    hit (fun s => pull (W s)) (fun s => pull (A s))
      (fun s => pull (transpose U s)) j i k = 2 * Int.cast (splitLCoeff i k j) := by
  rw [← pullback_cast]
  simp only [zorn_expansion h, pull_cycle]

theorem map_sum {n : Nat} (e : Embedding R K) (f : Fin n → R) :
    e.toFun (fsum f) = fsum (fun i => e.toFun (f i)) := by
  induction n with
  | zero => exact e.zero
  | succ n ih => rw [fsum, e.add, ih, fsum]

theorem map_int (e : Embedding R K) (z : Int) :
    e.toFun (Int.cast z) = Int.cast z := by
  have pos (n : Nat) : e.toFun (Int.cast (Int.ofNat n)) = Int.cast (Int.ofNat n) := by
    induction n with
    | zero => exact (congrArg e.toFun intCast_zero).trans (e.zero.trans intCast_zero.symm)
    | succ n ih =>
      have succ : Int.ofNat (n+1) = Int.ofNat n + 1 := rfl
      rw [succ, intCast_add, intCast_add, e.add, ih, intCast_one, intCast_one, e.one]
  cases z with
  | ofNat n => exact pos n
  | negSucc n =>
    have neg (x : R) : e.toFun (-x) = -e.toFun x := by
      apply cancel_sum (a := e.toFun x)
      rw [← e.add, AddCommGroup.add_neg_cancel, e.zero, AddCommGroup.add_neg_cancel]
    have ne : Int.negSucc n = -Int.ofNat (n+1) := rfl
    rw [ne, intCast_neg, intCast_neg, neg, pos]

theorem map_decomposition {n : Nat} {A : Mat R m n} {U : Mat R n m} {W : Mat R m n}
    {op : Pencil.Law} (e : Embedding R K) (h : Decomposes op A U W) :
    Decomposes op (fun i j => e.toFun (A i j)) (fun i j => e.toFun (U i j))
      (fun i j => e.toFun (W i j)) := by
  intro i j k
  have t := congrArg e.toFun (h i j k)
  change e.toFun (Int.cast _) = _ at t
  rw [map_int, map_sum] at t
  simp only [e.mul] at t
  exact t

variable [IsCharP K 0]

theorem zorn_rank_ge_17 (sq : ∀ z : K, ∃ r, r*r = z) (h : Decomposes zorn A U W) :
    17 ≤ m := by
  apply split_rank (a := fun s => pull (A s))
    (x := fun s k => (2 : K)⁻¹ * pull (transpose U s) k)
    (y := fun s => pull (W s)) sq
  intro i j k
  have t := congrArg (fun x => (2 : K)⁻¹ * x) (zorn_hit h i j k)
  rw [← mul_assoc (2 : K)⁻¹ 2, Field.inv_mul_cancel two_ne_zero, one_mul] at t
  rw [← t, hit, ← fsum_mul_left]
  apply congrArg fsum
  funext s
  simp only [mul_comm, mul_left_comm]

theorem split_rank_ge_17 (sq : ∀ z : K, ∃ r, r*r = z) (h : Decomposes split A U W) :
    17 ≤ m := by
  apply split_rank (a := A) (x := transpose U) (y := W) sq
  intro i j k
  refine (h i k j).trans ?_
  apply congrArg fsum
  funext s
  rw [mul_comm (U k s), mul_assoc]
  rfl

theorem zorn_base (e : Embedding R K) (sq : ∀ z : K, ∃ r, r*r = z)
    {A : Mat R m 8} {U : Mat R 8 m} {W : Mat R m 8}
    (h : Decomposes zorn A U W) : 17 ≤ m :=
  zorn_rank_ge_17 sq (map_decomposition e h)

theorem split_base (e : Embedding R K) (sq : ∀ z : K, ∃ r, r*r = z)
    {A : Mat R m 8} {U : Mat R 8 m} {W : Mat R m 8}
    (h : Decomposes split A U W) : 17 ≤ m :=
  split_rank_ge_17 sq (map_decomposition e h)

end BilinearRankAndCoxeter.Tensor.Lower

/- End ZornRank -/

/-! ## Lower -/

/-!
# Tensor field bounds

The extension K supplies square roots. It may be the same field as the
base R for the split argument. The compact bounds additionally use the
order on R to rule out nonzero isotropic base-field directions.
-/

namespace BilinearRankAndCoxeter.Tensor.Lower
open Lean.Grind
open BilinearRankAndCoxeter.Tensor.Pencil (Embedding HasScheme)

variable {R K : Type} [Field R] [Field K] [IsCharP R 0] [IsCharP K 0]

theorem zorn_bounds (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a) :
    HasScheme R zorn 8 21 ∧ ∀ r, HasScheme R zorn 8 r → 17 ≤ r := by
  refine ⟨Pencil.zorn_upper, ?_⟩
  rintro r ⟨_, _, _, h⟩
  exact zorn_base e sq h

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem tensor_bounds (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a) :
    (HasScheme R zorn 8 21 ∧ ∀ r, HasScheme R zorn 8 r → 17 ≤ r) ∧
    (HasScheme R fano 7 20 ∧ ∀ r, HasScheme R fano 7 r → 15 ≤ r) ∧
    (HasScheme R compact 8 24 ∧ ∀ r, HasScheme R compact 8 r → 18 ≤ r) :=
  ⟨zorn_bounds e sq, Pencil.fano_bounds e sq, Pencil.compact_bounds e sq⟩

end BilinearRankAndCoxeter.Tensor.Lower

/- End Lower -/

/-! # The mixed prime cutoff on the whole coroot lattice -/
namespace BilinearRankAndCoxeter.Coxeter
open Torus

/-- The squared product of the positive root forms, in fundamental coordinates. -/
def squaredCoeff (n : Nat) (rs : List (List Nat)) (a : List Nat) : Int :=
  Packing.coeff a (Packing.expand n (rs ++ rs))

/-- The finite torus argument. The size parameter is a multiple of the orbit
cardinality. The proof needs only that all its prime factors are at most h. -/
theorem torus_upper {n q b : Nat} (rs : List (List Nat)) (A : Fin n → V n) (rho : V n)
    (hd : DenData A (rs.map (parse n)) rho (h ⟨.E,n⟩))
    (hs : ∀ i j, A i j = A j i)
    (hr : ∀ r ∈ rs.map (parse n), ∃ i, Orbit (refl A) (basis i) r)
    (hc : ∀ i, (((rs.map (parse n) ++ (rs.map (parse n)).map neg).map
      fun v => dot (A i) v * dot (A i) v).sum) = ((4 * h ⟨.E,n⟩ : Nat) : Int))
    (hw : Chain.Spread (refl A) rho n b) (hb : b ∣ fac (h ⟨.E,n⟩)^2)
    (hlen : (rs ++ rs).length = degree ⟨.E,n⟩) (hrs : ∀ r ∈ rs, r.length = n)
    (hp : Prime q) (hq : h ⟨.E,n⟩ < q) : ¬ q ∣ mixed ⟨.E,n⟩ (squaredCoeff n rs) := by
  have hmin : 4 ≤ h ⟨.E,n⟩ := by simp only [h]; split <;> first | decide | split <;> decide
  have ho : ¬ q ∣ 2 := fun e => by have := Nat.le_of_dvd (by decide : 0 < 2) e; omega
  have nd : ¬ q ∣ 4 * h ⟨.E,n⟩ := by
    intro hdv
    rcases hp.2 _ _ hdv with e | e
    · have := Nat.le_of_dvd (by decide : 0 < 4) e
      omega
    · exact Nat.not_le_of_gt hq (Nat.le_of_dvd (by omega) e)
  have hn (L : List (V n)) (hl : L.Nodup) (he : ∀ x, x ∈ L ↔ Orbit (refl A) rho x) :
      ¬ q ∣ L.length := by
    intro e
    have hle := Chain.size (Weyl.r_twice hd.diag) hw hl he
    exact Nat.not_le_of_gt hq ((prime_fac_iff hp _).mp
      (prime_dvd_pow hp _ _ (Nat.dvd_trans (Nat.dvd_trans e hle) hb)))
  obtain ⟨R,r,s,⟨B⟩⟩ := exists_algebra n hp
  have nz := denominator_nonzero hd hq ho hp hn B
  intro hdiv
  refine Transfer.survives B hp nd hd.diag hs hd.signed_perm hc rs hr nz ?_
  apply eval_zero ⟨.E,n⟩ hp _ hlen _ hdiv
  · exact Transfer.nilpotent B hp (Transfer.original B) _ _
  · intro r hmem
    exact hrs r (or_self_iff.mp (List.mem_append.mp hmem))

def exceptionalRows (n : Nat) : Roots.Rows :=
  if n = 6 then Roots.positiveE6 else if n = 7 then Roots.positiveE7 else Roots.positiveE8

def rootCoeff (n : Nat) :=
  squaredCoeff n ((exceptionalRows n).map (List.map Int.toNat))

def rootGcd (n : Nat) :=
  Frame.frameGcd ⟨.E,n⟩ (rootCoeff n) (Frame.rows n (eCartan n))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem root_support_E (n : Nat) (hn : Valid ⟨.E,n⟩) {q : Nat} (hp : Prime q) :
    q ∣ rootGcd n ↔ q ≤ h ⟨.E,n⟩ := by
  constructor
  · intro hdiv
    apply Nat.le_of_not_gt
    intro hq
    have hd := (e_good_prime n hn (rootCoeff n) hp hq).mp hdiv
    change n = 6 ∨ n = 7 ∨ n = 8 at hn
    rcases hn with rfl | rfl | rfl
    · exact torus_upper (Roots.positiveE6.map (List.map Int.toNat)) A6 rho6 den6
        symm6 reach6 sq6 (Chain.spread6 _) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) hp hq hd
    · exact torus_upper (Roots.positiveE7.map (List.map Int.toNat)) A7 rho7 den7
        symm7 reach7 sq7 (Chain.spread7 _) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) hp hq hd
    · exact torus_upper (Roots.positiveE8.map (List.map Int.toNat)) A8 rho8 den8
        symm8 reach8 sq8 (Chain.spread8 _) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) hp hq hd
  · intro hl
    exact Nat.dvd_trans (mixed_lower ⟨.E,n⟩ hn (rootCoeff n) hp hl)
      (Frame.mixed_dvd_frameGcd ⟨.E,n⟩ _ _)

end BilinearRankAndCoxeter.Coxeter

namespace BilinearRankAndCoxeter.Coxeter
open Frame Roots

theorem small_root_lists :
    rootsG.map (List.map Int.ofNat) = Roots.positiveG2 ∧
    rootsF.map (List.map Int.ofNat) = Roots.positiveF4 := by decide +kernel

/-- Two witnesses suffice whenever their gcd is smooth up to h.
The exponent k is only a divisibility bound. -/
theorem two_entries (g : TypeId) (c : List Nat → Int)
    {a b : List Nat} {x y : Nat} (ha : entry c a = x) (hb : entry c b = y)
    (hla : a.length = g.n) (hwa : wt a = degree g)
    (hlb : b.length = g.n) (hwb : wt b = degree g)
    (k : Nat) (hc : Nat.gcd x y ∣ fac (h g)^k) :
    mixed g c ∣ fac (h g)^k := by
  rw [← ha, ← hb] at hc
  exact Nat.dvd_trans (Nat.dvd_gcd (mixed_dvd_entry g c a hla hwa)
    (mixed_dvd_entry g c b hlb hwb)) hc

theorem cut_G2 : mixed ⟨.G,2⟩ (smallCoeff ⟨.G,2⟩) ∣ fac 6 ^ 32 :=
  two_entries ⟨.G,2⟩ _ small_g1 small_g2 rfl rfl rfl rfl 32 (by decide +kernel)

theorem cut_F4 : mixed ⟨.F,4⟩ (smallCoeff ⟨.F,4⟩) ∣ fac 12 ^ 32 :=
  two_entries ⟨.F,4⟩ _ small_f1 small_f2 rfl rfl rfl rfl 32 (by decide +kernel)

theorem actual_G2 {q : Nat} (hp : Prime q) :
    q ∣ frameGcd ⟨.G,2⟩ (smallCoeff ⟨.G,2⟩) (rows 2 cartanG2) ↔ q ≤ 6 := by
  rw [corootG_eq]
  exact ⟨fun hd => (prime_fac_iff hp 6).mp (prime_dvd_pow hp _ _ (Nat.dvd_trans hd cut_G2)),
    mixed_lower ⟨.G,2⟩ rfl _ hp⟩

theorem actual_F4 {q : Nat} (hp : Prime q) :
    q ∣ frameGcd ⟨.F,4⟩ (smallCoeff ⟨.F,4⟩) (rows 4 cartanF4) ↔ q ≤ 12 := by
  rw [corootF_eq]
  exact ⟨fun hd => (prime_fac_iff hp 12).mp (prime_dvd_pow hp _ _ (Nat.dvd_trans hd cut_F4)),
    mixed_lower ⟨.F,4⟩ rfl _ hp⟩

/-- The mixed generator on the full lattice. Classical types use the
sum congruence in the determinant coordinates. Exceptional types use the
Cartan rows in the fundamental coordinates of the squared root product. -/
def M (g : TypeId) (hg : Valid g) : Nat :=
  match g.fam with
  | .G => frameGcd ⟨.G,2⟩ (smallCoeff ⟨.G,2⟩) (rows 2 cartanG2)
  | .F => frameGcd ⟨.F,4⟩ (smallCoeff ⟨.F,4⟩) (rows 4 cartanF4)
  | .E => rootGcd g.n
  | _ => classicalGcd g hg

theorem forced_lattice (g : TypeId) (hg : Valid g) (c : List Nat → Int)
    {k : Nat} (B : Fin k → Frame.Vec g.n) : fac (h g) ∣ frameGcd g c B :=
  Nat.dvd_trans (height_forced g hg c) (mixed_dvd_frameGcd g c B)

theorem forced_M (g : TypeId) (hg : Valid g) : fac (h g) ∣ M g hg := by
  obtain ⟨f,n⟩ := g
  cases f with
  | A | B | C | D => exact forced_lattice _ hg _ _
  | G => change n = 2 at hg; subst n; exact forced_lattice ⟨.G,2⟩ rfl _ _
  | F => change n = 4 at hg; subst n; exact forced_lattice ⟨.F,4⟩ rfl _ _
  | E => exact forced_lattice ⟨.E,n⟩ hg _ _

theorem mixed_support (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    q ∣ M g hg ↔ q ≤ h g := by
  obtain ⟨f,n⟩ := g
  cases f with
  | A | B | C | D => exact classical_lattice_support _ hg (by simp [Classical]) hp
  | G => exact actual_G2 hp
  | F => exact actual_F4 hp
  | E => exact root_support_E _ hg hp

theorem dual_support (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    q ∣ M (dual g) (valid_dual g hg) ↔ q ∣ M g hg := by
  rw [mixed_support _ _ hp, mixed_support _ _ hp, h_dual]

theorem prime_collapse (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    (q ∣ fixed g ↔ q ≤ g.n * h g) ∧ (q ∣ M g hg ↔ q ≤ h g) ∧
    (q ∣ fixed g ∧ ¬ q ∣ M g hg ↔ h g < q ∧ q ≤ g.n * h g) := by
  refine ⟨fixed_support g hg hp,mixed_support g hg hp,?_⟩
  rw [fixed_support g hg hp,mixed_support g hg hp,degree]
  omega

end BilinearRankAndCoxeter.Coxeter
