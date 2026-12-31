import Init
import DavenportSupport4And3DBox
import Box3DDavenportSpectrum

/-!
# 3D Box Support-5 Rank-3 Wall Collapse & Chiral Intersection Rigidity

Proves the higher-support 3D frontier theorems on centered boxes
`B = ([-m1, m1] × [-m2, m2] × [-m3, m3]) ∩ ℤ³ \ {(0,0,0)}` for all `2 ≤ m1 ≤ m2 ≤ m3`:

1. **Chiral 2-Vertex Intersection Rigidity (`two_chiral_sharing_two_eq`)**:
   Any two chiral ceiling tetrahedra in `B` that share at least 2 distinct vertices must coincide
   identically as 4-element sets.
2. **3D Support-5 Rank-3 Wall Collapse (`box3d_rank3_support5_lt_ceiling`)**:
   Every minimal rank-3 zero-sum sequence of support size 5 in `B` satisfies
   `L ≤ Ceiling3D m1 m2 m3 - 1 = 8*m1*m2*m3 + (2*m1 - 1)*(2*m2 - 1)*(2*m3 - 1) - 1`.
   The proof applies the universal 2D-cone Hilbert-basis pigeonhole lemma (`int_cone_pigeonhole`)
   to the 2D kernel `ker(V) ∩ ℝ_{≥ 0}^5` and kills any tie at `Ceiling3D` via chiral 2-vertex
   intersection rigidity and 5-in-4 pigeonhole.
3. **Triple-Contraction Construction (`box3d_rank3_support5_exists_ceiling_sub_two`)**:
   Whenever `Box3DAttainsCeiling m1 m2 m3` holds, no pairwise sum of the 4 chiral ceiling vertices
   lies in `B`, but the unique triple sum `vX + vY + vZ = (m1 - 1, -(m2 - 1), m3 - 1) ∈ B`
   yields an explicit minimal rank-3 support-5 zero-sum sequence of length `Ceiling3D m1 m2 m3 - 2`.

All proofs use Pure-`Init` Lean 4.36.0 only (no Mathlib, no `sorry`, no custom axioms).
-/

open DavenportSupport4And3DBox
open DavenportSupport4And3DBox.Part2_2D
open DavenportSupport4And3DBox.Part3_2D_Support4
open Box3DDavenportSpectrum

namespace Box3DSupport5Collapse

/-! ## Section 5.1: Finite-Index `Fin 5` Utilities, Swaps, and `int_prim5` -/

def sum5 (f : Fin 5 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4

def ZeroSum5_3D (v : Fin 5 → Int × Int × Int) (a : Fin 5 → Int) : Prop :=
  sum5 (fun i => a i * (v i).1) = 0 ∧
  sum5 (fun i => a i * (v i).2.1) = 0 ∧
  sum5 (fun i => a i * (v i).2.2) = 0

def Minimal5_3D (v : Fin 5 → Int × Int × Int) (a : Fin 5 → Int) : Prop :=
  ∀ b : Fin 5 → Int,
    (∀ i, 0 ≤ b i ∧ b i ≤ a i) → 0 < sum5 b →
    ZeroSum5_3D v b → ∀ i, b i = a i

def MinZeroSum5_3D_Rank3 (m1 m2 m3 L : Int) : Prop :=
  ∃ (v : Fin 5 → Int × Int × Int) (a : Fin 5 → Int),
    (∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2) ∧
    (∀ i j, i ≠ j → v i ≠ v j) ∧
    (∀ i, 0 < a i) ∧
    L = sum5 a ∧
    ZeroSum5_3D v a ∧
    Minimal5_3D v a ∧
    ∃ i j k : Fin 5,
      det3 (v i).1 (v i).2.1 (v i).2.2
           (v j).1 (v j).2.1 (v j).2.2
           (v k).1 (v k).2.1 (v k).2.2 ≠ 0

def swap5 (p q x : Fin 5) : Fin 5 :=
  if x = p then q else if x = q then p else x

theorem swap5_self (p q : Fin 5) : swap5 p q p = q ∧ swap5 p q q = p := by
  dsimp [swap5]
  constructor
  · simp
  · by_cases h : q = p <;> simp [h]

theorem swap5_other {p q x : Fin 5} (h1 : x ≠ p) (h2 : x ≠ q) : swap5 p q x = x := by
  dsimp [swap5]; simp [h1, h2]

theorem swap5_invol (p q x : Fin 5) : swap5 p q (swap5 p q x) = x := by
  dsimp [swap5]
  by_cases h1 : x = p
  · rw [h1]; by_cases h2 : q = p <;> simp [h2]
  · by_cases h2 : x = q
    · rw [h2]; simp
    · simp [h1, h2]

theorem swap5_inj {p q x y : Fin 5} (h : swap5 p q x = swap5 p q y) : x = y := by
  have := congrArg (swap5 p q) h
  rw [swap5_invol, swap5_invol] at this
  exact this

theorem fin5_elim (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem sum5_swap (p q : Fin 5) (f : Fin 5 → Int) :
    sum5 (fun i => f (swap5 p q i)) = sum5 f := by
  rcases fin5_elim p with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_elim q with rfl | rfl | rfl | rfl | rfl <;>
  (dsimp [sum5, swap5] <;> omega)

theorem sum5_add (f g : Fin 5 → Int) :
    sum5 (fun i => f i + g i) = sum5 f + sum5 g := by
  dsimp [sum5]; omega

theorem sum5_mul (c : Int) (f : Fin 5 → Int) :
    sum5 (fun i => c * f i) = c * sum5 f := by
  dsimp [sum5]; grind

theorem zeroSum5_swap (p q : Fin 5) {v : Fin 5 → Int × Int × Int} {a : Fin 5 → Int}
    (hz : ZeroSum5_3D v a) :
    ZeroSum5_3D (fun i => v (swap5 p q i)) (fun i => a (swap5 p q i)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (sum5_swap p q (fun i => a i * (v i).1)).trans hz.1
  · simpa using (sum5_swap p q (fun i => a i * (v i).2.1)).trans hz.2.1
  · simpa using (sum5_swap p q (fun i => a i * (v i).2.2)).trans hz.2.2

theorem minimal5_swap (p q : Fin 5) {v : Fin 5 → Int × Int × Int} {a : Fin 5 → Int}
    (hm : Minimal5_3D v a) :
    Minimal5_3D (fun i => v (swap5 p q i)) (fun i => a (swap5 p q i)) := by
  intro b hb hpos hzb i
  let b' : Fin 5 → Int := fun j => b (swap5 p q j)
  have hb' : ∀ j, 0 ≤ b' j ∧ b' j ≤ a j := fun j => by
    have := hb (swap5 p q j); dsimp only [b'] at this ⊢; rw [swap5_invol] at this; exact this
  have hpos' : 0 < sum5 b' := by
    have := sum5_swap p q b; dsimp [b']; omega
  have hzb' : ZeroSum5_3D v b' := by
    have h1 := zeroSum5_swap p q hzb
    have hveq : (fun j => v (swap5 p q (swap5 p q j))) = v := funext (fun j => by rw [swap5_invol])
    rw [hveq] at h1; exact h1
  have heq := hm b' hb' hpos' hzb' (swap5 p q i)
  dsimp [b'] at heq; rw [swap5_invol] at heq; exact heq

theorem int_prim5 {a : Fin 5 → Int} (ha : ∀ i, 0 ≤ a i) (hpos : 0 < sum5 a) :
    ∃ (g : Int) (r u : Fin 5 → Int),
      0 < g ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, a i = g * r i) ∧
      sum5 (fun i => u i * r i) = 1 := by
  by_cases h4 : 0 < a 0 + a 1 + a 2 + a 3
  · obtain ⟨g4, t0, t1, t2, t3, v0, v1, v2, v3, hg4, ht0, ht1, ht2, ht3,
      e0, e1, e2, e3, hbez4⟩ :=
      int_prim4 (ha 0) (ha 1) (ha 2) (ha 3) h4
    let g : Int := (Int.gcd g4 (a 4) : Int)
    obtain ⟨u0, v4, huv⟩ := int_bezout g4 (a 4)
    obtain ⟨q4, hq4⟩ := Int.gcd_dvd_left g4 (a 4)
    obtain ⟨r4, hr4⟩ := Int.gcd_dvd_right g4 (a 4)
    have hg_pos : 0 < g := by
      have hne : Int.gcd g4 (a 4) ≠ 0 := by
        intro h0; rw [h0] at hq4; omega
      dsimp [g]; omega
    have hq4_pos : 0 < q4 := Int.pos_of_mul_pos_right (show 0 < g * q4 by dsimp [g]; omega) hg_pos
    have hr4_nn : 0 ≤ r4 := by
      by_cases hneg : r4 < 0
      · have hm := Int.mul_neg_of_pos_of_neg hg_pos hneg; have h4' := ha 4; dsimp [g] at hm; omega
      · omega
    let r : Fin 5 → Int
      | ⟨0, _⟩ => q4 * t0
      | ⟨1, _⟩ => q4 * t1
      | ⟨2, _⟩ => q4 * t2
      | ⟨3, _⟩ => q4 * t3
      | ⟨4, _⟩ => r4
    let u : Fin 5 → Int
      | ⟨0, _⟩ => u0 * v0
      | ⟨1, _⟩ => u0 * v1
      | ⟨2, _⟩ => u0 * v2
      | ⟨3, _⟩ => u0 * v3
      | ⟨4, _⟩ => v4
    refine ⟨g, r, u, hg_pos, ?_, ?_, ?_⟩
    · intro i
      rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
      · exact Int.mul_nonneg (by omega) ht0
      · exact Int.mul_nonneg (by omega) ht1
      · exact Int.mul_nonneg (by omega) ht2
      · exact Int.mul_nonneg (by omega) ht3
      · exact hr4_nn
    · intro i
      rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
      · dsimp [r, g]; rw [e0, hq4]; grind
      · dsimp [r, g]; rw [e1, hq4]; grind
      · dsimp [r, g]; rw [e2, hq4]; grind
      · dsimp [r, g]; rw [e3, hq4]; grind
      · exact hr4
    · have hsum_mul : g * sum5 (fun i => u i * r i) = g := by
        dsimp [sum5, r, u, g]
        have h1 : (u0 * v0) * (q4 * t0) + (u0 * v1) * (q4 * t1) +
                  (u0 * v2) * (q4 * t2) + (u0 * v3) * (q4 * t3) =
                  u0 * q4 * (v0 * t0 + v1 * t1 + v2 * t2 + v3 * t3) := by grind
        rw [h1, hbez4, Int.mul_one]
        have h2 : (Int.gcd g4 (a 4) : Int) * (u0 * q4 + v4 * r4) =
                  u0 * ((Int.gcd g4 (a 4) : Int) * q4) + v4 * ((Int.gcd g4 (a 4) : Int) * r4) := by grind
        rw [h2, ← hq4, ← hr4, huv]
      rcases Int.mul_eq_zero.1 (show g * (sum5 (fun i => u i * r i) - 1) = 0 by
        rw [Int.mul_sub, hsum_mul, Int.mul_one]; omega) with h | h <;> omega
  · have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3; have h4' := ha 4
    dsimp [sum5] at hpos
    have ha4_pos : 0 < a 4 := by omega
    let r : Fin 5 → Int := fun i => if i = 4 then 1 else 0
    refine ⟨a 4, r, r, ha4_pos, ?_, ?_, by dsimp [sum5, r]⟩
    · intro i; rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl <;> (dsimp [r] <;> omega)
    · intro i; rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl <;> (dsimp [r] <;> omega)

theorem min_max_ratio5_fin {w a : Fin 5 → Int} (ha : ∀ i, 0 < a i)
    (hne : ∃ i j : Fin 5, w i * a j ≠ w j * a i) :
    ∃ p q : Fin 5,
      p ≠ q ∧ w p * a q < w q * a p ∧
      (∀ i, w p * a i ≤ w i * a p) ∧
      (∀ i, w i * a q ≤ w q * a i) := by
  have min_fin : ∃ p : Fin 5, ∀ i : Fin 5, w p * a i ≤ w i * a p := by
    have h01 : ∃ p : Fin 5, w p * a 0 ≤ w 0 * a p ∧ w p * a 1 ≤ w 1 * a p := by
      by_cases h : w 0 * a 1 ≤ w 1 * a 0
      · exact ⟨0, by omega, h⟩
      · exact ⟨1, by omega, by omega⟩
    have h23 : ∃ p : Fin 5, w p * a 2 ≤ w 2 * a p ∧ w p * a 3 ≤ w 3 * a p := by
      by_cases h : w 2 * a 3 ≤ w 3 * a 2
      · exact ⟨2, by omega, h⟩
      · exact ⟨3, by omega, by omega⟩
    rcases h01 with ⟨p1, hp10, hp11⟩
    rcases h23 with ⟨p2, hp22, hp23⟩
    have h0123 : ∃ p : Fin 5, w p * a 0 ≤ w 0 * a p ∧ w p * a 1 ≤ w 1 * a p ∧
                              w p * a 2 ≤ w 2 * a p ∧ w p * a 3 ≤ w 3 * a p := by
      by_cases h : w p1 * a p2 ≤ w p2 * a p1
      · exact ⟨p1, hp10, hp11, ratio_trans (ha p1) (ha p2) (ha 2) h hp22, ratio_trans (ha p1) (ha p2) (ha 3) h hp23⟩
      · have h' : w p2 * a p1 ≤ w p1 * a p2 := by omega
        exact ⟨p2, ratio_trans (ha p2) (ha p1) (ha 0) h' hp10, ratio_trans (ha p2) (ha p1) (ha 1) h' hp11, hp22, hp23⟩
    rcases h0123 with ⟨p, h0, h1, h2, h3⟩
    by_cases h : w p * a 4 ≤ w 4 * a p
    · refine ⟨p, fun i => by rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl <;> assumption⟩
    · have h' : w 4 * a p ≤ w p * a 4 := by omega
      refine ⟨4, fun i => by
        rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
        · exact ratio_trans (ha 4) (ha p) (ha 0) h' h0
        · exact ratio_trans (ha 4) (ha p) (ha 1) h' h1
        · exact ratio_trans (ha 4) (ha p) (ha 2) h' h2
        · exact ratio_trans (ha 4) (ha p) (ha 3) h' h3
        · omega⟩
  have max_fin : ∃ q : Fin 5, ∀ i : Fin 5, w i * a q ≤ w q * a i := by
    have h01 : ∃ q : Fin 5, w 0 * a q ≤ w q * a 0 ∧ w 1 * a q ≤ w q * a 1 := by
      by_cases h : w 1 * a 0 ≤ w 0 * a 1
      · exact ⟨0, by omega, h⟩
      · exact ⟨1, by omega, by omega⟩
    have h23 : ∃ q : Fin 5, w 2 * a q ≤ w q * a 2 ∧ w 3 * a q ≤ w q * a 3 := by
      by_cases h : w 3 * a 2 ≤ w 2 * a 3
      · exact ⟨2, by omega, h⟩
      · exact ⟨3, by omega, by omega⟩
    rcases h01 with ⟨q1, hq10, hq11⟩
    rcases h23 with ⟨q2, hq22, hq23⟩
    have h0123 : ∃ q : Fin 5, w 0 * a q ≤ w q * a 0 ∧ w 1 * a q ≤ w q * a 1 ∧
                              w 2 * a q ≤ w q * a 2 ∧ w 3 * a q ≤ w q * a 3 := by
      by_cases h : w q2 * a q1 ≤ w q1 * a q2
      · exact ⟨q1, hq10, hq11, ratio_trans (ha 2) (ha q2) (ha q1) hq22 h, ratio_trans (ha 3) (ha q2) (ha q1) hq23 h⟩
      · have h' : w q1 * a q2 ≤ w q2 * a q1 := by omega
        exact ⟨q2, ratio_trans (ha 0) (ha q1) (ha q2) hq10 h', ratio_trans (ha 1) (ha q1) (ha q2) hq11 h', hq22, hq23⟩
    rcases h0123 with ⟨q, h0, h1, h2, h3⟩
    by_cases h : w 4 * a q ≤ w q * a 4
    · refine ⟨q, fun i => by rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl <;> assumption⟩
    · have h' : w q * a 4 ≤ w 4 * a q := by omega
      refine ⟨4, fun i => by
        rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
        · exact ratio_trans (ha 0) (ha q) (ha 4) h0 h'
        · exact ratio_trans (ha 1) (ha q) (ha 4) h1 h'
        · exact ratio_trans (ha 2) (ha q) (ha 4) h2 h'
        · exact ratio_trans (ha 3) (ha q) (ha 4) h3 h'
        · omega⟩
  rcases min_fin with ⟨p, hp⟩
  rcases max_fin with ⟨q, hq⟩
  have hle : w p * a q ≤ w q * a p := hp q
  have hlt : w p * a q < w q * a p := by
    by_cases heq : w p * a q = w q * a p
    · exfalso
      rcases hne with ⟨i, j, hij⟩
      have h1 : w i * a p ≤ w p * a i :=
        ratio_trans (ha i) (ha q) (ha p) (hq i) (show w q * a p ≤ w p * a q by omega)
      have h2 : w p * a i = w i * a p := by have := hp i; omega
      have h3 : w j * a p ≤ w p * a j :=
        ratio_trans (ha j) (ha q) (ha p) (hq j) (show w q * a p ≤ w p * a q by omega)
      have h4 : w p * a j = w j * a p := by have := hp j; omega
      have hmul : a p * (w i * a j - w j * a i) = 0 := by grind
      rcases Int.mul_eq_zero.1 hmul with h | h
      · have := ha p; omega
      · exact hij (by omega)
    · omega
  have hpq : p ≠ q := by
    intro h; subst h; omega
  exact ⟨p, q, hpq, hlt, hp, hq⟩

/-! ## Section 5.2: Chiral 2-Vertex Intersection Rigidity & 5-in-4 Pigeonhole -/

theorem sign_mul_eq {s t m : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hm : 1 ≤ m) (heq : s * m = t * m) : s = t := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> omega

theorem sign_neg_mul_eq {s t m : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hm : 1 ≤ m) (heq : (-s) * m = t * m) : s = -t := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> omega

theorem chiral_type_bounds {m1 m2 m3 : Int} (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    {vC vX vY vZ : Int × Int × Int} (ht : ChiralCeilTuple m1 m2 m3 vC vX vY vZ) :
    ((vC.1 = m1 ∨ vC.1 = -m1) ∧ (vC.2.1 = m2 ∨ vC.2.1 = -m2) ∧ (vC.2.2 = m3 ∨ vC.2.2 = -m3)) ∧
    ((vX.1 = m1 - 1 ∨ vX.1 = -(m1 - 1)) ∧ (vX.2.1 = m2 ∨ vX.2.1 = -m2) ∧ (vX.2.2 = m3 ∨ vX.2.2 = -m3)) ∧
    ((vY.1 = m1 ∨ vY.1 = -m1) ∧ (vY.2.1 = m2 - 1 ∨ vY.2.1 = -(m2 - 1)) ∧ (vY.2.2 = m3 ∨ vY.2.2 = -m3)) ∧
    ((vZ.1 = m1 ∨ vZ.1 = -m1) ∧ (vZ.2.1 = m2 ∨ vZ.2.1 = -m2) ∧ (vZ.2.2 = m3 - 1 ∨ vZ.2.2 = -(m3 - 1))) := by
  rcases ht with ⟨sx, sy, sz, hsx, hsy, hsz, rfl, rfl, rfl, rfl⟩ |
                 ⟨sx, sy, sz, hsx, hsy, hsz, rfl, rfl, rfl, rfl⟩
  all_goals
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl <;>
    (dsimp only; exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
                        ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩)

theorem abs_ne_sub_one {m x y : Int} (hm : 2 ≤ m)
    (hx : x = m ∨ x = -m) (hy : y = m - 1 ∨ y = -(m - 1)) (heq : x = y) : False := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

theorem chiral_slot_unique {m1 m2 m3 : Int} (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    {vC vX vY vZ wC wX wY wZ u : Int × Int × Int}
    (ht1 : ChiralCeilTuple m1 m2 m3 vC vX vY vZ)
    (ht2 : ChiralCeilTuple m1 m2 m3 wC wX wY wZ)
    (hu1 : u = vC ∨ u = vX ∨ u = vY ∨ u = vZ)
    (hu2 : u = wC ∨ u = wX ∨ u = wY ∨ u = wZ) :
    (u = vC ∧ u = wC) ∨ (u = vX ∧ u = wX) ∨ (u = vY ∧ u = wY) ∨ (u = vZ ∧ u = wZ) := by
  obtain ⟨⟨hCx, hCy, hCz⟩, ⟨hXx, _, _⟩, ⟨hYx, hYy, _⟩, ⟨hZx, hZy, hZz⟩⟩ :=
    chiral_type_bounds hm1 hm2 hm3 ht1
  obtain ⟨⟨gCx, gCy, gCz⟩, ⟨gXx, _, _⟩, ⟨gYx, gYy, _⟩, ⟨gZx, gZy, gZz⟩⟩ :=
    chiral_type_bounds hm1 hm2 hm3 ht2
  rcases hu1 with rfl | rfl | rfl | rfl <;> rcases hu2 with h | h | h | h
  · exact Or.inl ⟨rfl, h⟩
  · exact False.elim (abs_ne_sub_one hm1 hCx gXx (congrArg Prod.fst h))
  · exact False.elim (abs_ne_sub_one hm2 hCy gYy (congrArg (fun p => p.2.1) h))
  · exact False.elim (abs_ne_sub_one hm3 hCz gZz (congrArg (fun p => p.2.2) h))
  · exact False.elim (abs_ne_sub_one hm1 gCx hXx (congrArg Prod.fst h).symm)
  · exact Or.inr (Or.inl ⟨rfl, h⟩)
  · exact False.elim (abs_ne_sub_one hm1 gYx hXx (congrArg Prod.fst h).symm)
  · exact False.elim (abs_ne_sub_one hm1 gZx hXx (congrArg Prod.fst h).symm)
  · exact False.elim (abs_ne_sub_one hm2 gCy hYy (congrArg (fun p => p.2.1) h).symm)
  · exact False.elim (abs_ne_sub_one hm1 hYx gXx (congrArg Prod.fst h))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
  · exact False.elim (abs_ne_sub_one hm2 gZy hYy (congrArg (fun p => p.2.1) h).symm)
  · exact False.elim (abs_ne_sub_one hm3 gCz hZz (congrArg (fun p => p.2.2) h).symm)
  · exact False.elim (abs_ne_sub_one hm1 hZx gXx (congrArg Prod.fst h))
  · exact False.elim (abs_ne_sub_one hm2 hZy gYy (congrArg (fun p => p.2.1) h))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))

theorem chiral_plus_minus_disjoint_pairs {m1 m2 m3 sx sy sz tx ty tz : Int}
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hsz : sz = 1 ∨ sz = -1)
    (htx : tx = 1 ∨ tx = -1) (hty : ty = 1 ∨ ty = -1) (htz : tz = 1 ∨ tz = -1) :
    let vC := (-sx * m1, sy * m2, -sz * m3)
    let vX := (sx * (m1 - 1), sy * m2, sz * m3)
    let vY := (sx * m1, -sy * (m2 - 1), -sz * m3)
    let vZ := (-sx * m1, -sy * m2, sz * (m3 - 1))
    let wC := (-tx * m1, ty * m2, -tz * m3)
    let wX := (tx * (m1 - 1), -ty * m2, -tz * m3)
    let wY := (-tx * m1, -ty * (m2 - 1), tz * m3)
    let wZ := (tx * m1, ty * m2, tz * (m3 - 1))
    ¬ ((vC = wC ∧ vX = wX) ∨ (vC = wC ∧ vY = wY) ∨ (vC = wC ∧ vZ = wZ) ∨
       (vX = wX ∧ vY = wY) ∨ (vX = wX ∧ vZ = wZ) ∨ (vY = wY ∧ vZ = wZ)) := by
  intro vC vX vY vZ wC wX wY wZ h
  have eqC : vC = wC → sx = tx ∧ sy = ty ∧ sz = tz := by
    intro h0
    have e1 := congrArg Prod.fst h0; dsimp [vC, wC] at e1
    have e2 := congrArg (fun p => p.2.1) h0; dsimp [vC, wC] at e2
    have e3 := congrArg (fun p => p.2.2) h0; dsimp [vC, wC] at e3
    have h1 : sx = tx := by
      have : sx * m1 = tx * m1 := by grind
      exact sign_mul_eq hsx htx (by omega) this
    have h2 : sy = ty := sign_mul_eq hsy hty (by omega) e2
    have h3 : sz = tz := by
      have : sz * m3 = tz * m3 := by grind
      exact sign_mul_eq hsz htz (by omega) this
    exact ⟨h1, h2, h3⟩
  have eqX : vX = wX → sx = tx ∧ sy = -ty ∧ sz = -tz := by
    intro h0
    have e1 := congrArg Prod.fst h0; dsimp [vX, wX] at e1
    have e2 := congrArg (fun p => p.2.1) h0; dsimp [vX, wX] at e2
    have e3 := congrArg (fun p => p.2.2) h0; dsimp [vX, wX] at e3
    have h1 : sx = tx := sign_mul_eq hsx htx (by omega) e1
    have h2 : sy = -ty := by
      have : (-ty) * m2 = sy * m2 := by grind
      have := sign_neg_mul_eq hty hsy (by omega) this; omega
    have h3 : sz = -tz := by
      have : (-tz) * m3 = sz * m3 := by grind
      have := sign_neg_mul_eq htz hsz (by omega) this; omega
    exact ⟨h1, h2, h3⟩
  have eqY : vY = wY → sx = -tx ∧ sy = ty ∧ sz = -tz := by
    intro h0
    have e1 := congrArg Prod.fst h0; dsimp [vY, wY] at e1
    have e2 := congrArg (fun p => p.2.1) h0; dsimp [vY, wY] at e2
    have e3 := congrArg (fun p => p.2.2) h0; dsimp [vY, wY] at e3
    have h1 : sx = -tx := by
      have : (-tx) * m1 = sx * m1 := by grind
      have := sign_neg_mul_eq htx hsx (by omega) this; omega
    have h2 : sy = ty := by
      have : sy * (m2 - 1) = ty * (m2 - 1) := by grind
      exact sign_mul_eq hsy hty (by omega) this
    have h3 : sz = -tz := by
      have : (-sz) * m3 = tz * m3 := by grind
      exact sign_neg_mul_eq hsz htz (by omega) this
    exact ⟨h1, h2, h3⟩
  have eqZ : vZ = wZ → sx = -tx ∧ sy = -ty ∧ sz = tz := by
    intro h0
    have e1 := congrArg Prod.fst h0; dsimp [vZ, wZ] at e1
    have e2 := congrArg (fun p => p.2.1) h0; dsimp [vZ, wZ] at e2
    have e3 := congrArg (fun p => p.2.2) h0; dsimp [vZ, wZ] at e3
    have h1 : sx = -tx := by
      have : (-sx) * m1 = tx * m1 := by grind
      exact sign_neg_mul_eq hsx htx (by omega) this
    have h2 : sy = -ty := by
      have : (-sy) * m2 = ty * m2 := by grind
      exact sign_neg_mul_eq hsy hty (by omega) this
    have h3 : sz = tz := sign_mul_eq hsz htz (by omega) e3
    exact ⟨h1, h2, h3⟩
  rcases h with ⟨hC, hX⟩ | ⟨hC, hY⟩ | ⟨hC, hZ⟩ | ⟨hX, hY⟩ | ⟨hX, hZ⟩ | ⟨hY, hZ⟩
  · obtain ⟨_, h2, _⟩ := eqC hC; obtain ⟨_, g2, _⟩ := eqX hX; rcases hsy with rfl | rfl <;> omega
  · obtain ⟨h1, _, _⟩ := eqC hC; obtain ⟨g1, _, _⟩ := eqY hY; rcases hsx with rfl | rfl <;> omega
  · obtain ⟨h1, _, _⟩ := eqC hC; obtain ⟨g1, _, _⟩ := eqZ hZ; rcases hsx with rfl | rfl <;> omega
  · obtain ⟨h1, _, _⟩ := eqX hX; obtain ⟨g1, _, _⟩ := eqY hY; rcases hsx with rfl | rfl <;> omega
  · obtain ⟨h1, _, _⟩ := eqX hX; obtain ⟨g1, _, _⟩ := eqZ hZ; rcases hsx with rfl | rfl <;> omega
  · obtain ⟨_, h2, _⟩ := eqY hY; obtain ⟨_, g2, _⟩ := eqZ hZ; rcases hsy with rfl | rfl <;> omega

/-- Chiral 2-Vertex Intersection Rigidity:
    Any two chiral ceiling tetrahedra sharing at least 2 distinct vertices coincide identically. -/
theorem two_chiral_sharing_two_eq {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    {vC vX vY vZ wC wX wY wZ u1 u2 : Int × Int × Int}
    (hne : u1 ≠ u2)
    (ht1 : ChiralCeilTuple m1 m2 m3 vC vX vY vZ)
    (ht2 : ChiralCeilTuple m1 m2 m3 wC wX wY wZ)
    (hu1a : u1 = vC ∨ u1 = vX ∨ u1 = vY ∨ u1 = vZ)
    (hu1b : u1 = wC ∨ u1 = wX ∨ u1 = wY ∨ u1 = wZ)
    (hu2a : u2 = vC ∨ u2 = vX ∨ u2 = vY ∨ u2 = vZ)
    (hu2b : u2 = wC ∨ u2 = wX ∨ u2 = wY ∨ u2 = wZ) :
    vC = wC ∧ vX = wX ∧ vY = wY ∧ vZ = wZ := by
  have hs1 := chiral_slot_unique hm1 hm2 hm3 ht1 ht2 hu1a hu1b
  have hs2 := chiral_slot_unique hm1 hm2 hm3 ht1 ht2 hu2a hu2b
  have h2 : (vC = wC ∧ vX = wX) ∨ (vC = wC ∧ vY = wY) ∨ (vC = wC ∧ vZ = wZ) ∨
            (vX = wX ∧ vY = wY) ∨ (vX = wX ∧ vZ = wZ) ∨ (vY = wY ∧ vZ = wZ) := by
    rcases hs1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
    rcases hs2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact False.elim (hne (a1.trans a2.symm))
    · exact Or.inl ⟨a1.symm.trans b1, a2.symm.trans b2⟩
    · exact Or.inr (Or.inl ⟨a1.symm.trans b1, a2.symm.trans b2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a1.symm.trans b1, a2.symm.trans b2⟩))
    · exact Or.inl ⟨a2.symm.trans b2, a1.symm.trans b1⟩
    · exact False.elim (hne (a1.trans a2.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a1.symm.trans b1, a2.symm.trans b2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a1.symm.trans b1, a2.symm.trans b2⟩))))
    · exact Or.inr (Or.inl ⟨a2.symm.trans b2, a1.symm.trans b1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a2.symm.trans b2, a1.symm.trans b1⟩)))
    · exact False.elim (hne (a1.trans a2.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a1.symm.trans b1, a2.symm.trans b2⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨a2.symm.trans b2, a1.symm.trans b1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a2.symm.trans b2, a1.symm.trans b1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a2.symm.trans b2, a1.symm.trans b1⟩))))
    · exact False.elim (hne (a1.trans a2.symm))
  rcases ht1 with ⟨sx, sy, sz, hsx, hsy, hsz, rfl, rfl, rfl, rfl⟩ |
                  ⟨sx, sy, sz, hsx, hsy, hsz, rfl, rfl, rfl, rfl⟩ <;>
  rcases ht2 with ⟨tx, ty, tz, htx, hty, htz, rfl, rfl, rfl, rfl⟩ |
                  ⟨tx, ty, tz, htx, hty, htz, rfl, rfl, rfl, rfl⟩
  · -- Plus, Plus: ANY single slot equality forces (sx, sy, sz) = (tx, ty, tz)!
    have h1 : sx = tx ∧ sy = ty ∧ sz = tz := by
      rcases h2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · have e1 := congrArg Prod.fst h0; have e2 := congrArg (fun p => p.2.1) h0; have e3 := congrArg (fun p => p.2.2) h0
        dsimp only at e1 e2 e3
        exact ⟨sign_mul_eq hsx htx (show 1 ≤ m1 by omega) (by grind), sign_mul_eq hsy hty (show 1 ≤ m2 by omega) e2, sign_mul_eq hsz htz (show 1 ≤ m3 by omega) (by grind)⟩
      · have e1 := congrArg Prod.fst h0; have e2 := congrArg (fun p => p.2.1) h0; have e3 := congrArg (fun p => p.2.2) h0
        dsimp only at e1 e2 e3
        exact ⟨sign_mul_eq hsx htx (show 1 ≤ m1 by omega) (by grind), sign_mul_eq hsy hty (show 1 ≤ m2 by omega) e2, sign_mul_eq hsz htz (show 1 ≤ m3 by omega) (by grind)⟩
      · have e1 := congrArg Prod.fst h0; have e2 := congrArg (fun p => p.2.1) h0; have e3 := congrArg (fun p => p.2.2) h0
        dsimp only at e1 e2 e3
        exact ⟨sign_mul_eq hsx htx (show 1 ≤ m1 by omega) (by grind), sign_mul_eq hsy hty (show 1 ≤ m2 by omega) e2, sign_mul_eq hsz htz (show 1 ≤ m3 by omega) (by grind)⟩
      · have e1 := congrArg Prod.fst h0; have e2 := congrArg (fun p => p.2.1) h0; have e3 := congrArg (fun p => p.2.2) h0
        dsimp only at e1 e2 e3
        exact ⟨sign_mul_eq hsx htx (show 1 ≤ m1 - 1 by omega) e1, sign_mul_eq hsy hty (show 1 ≤ m2 by omega) e2, sign_mul_eq hsz htz (show 1 ≤ m3 by omega) e3⟩
      · have e1 := congrArg Prod.fst h0; have e2 := congrArg (fun p => p.2.1) h0; have e3 := congrArg (fun p => p.2.2) h0
        dsimp only at e1 e2 e3
        exact ⟨sign_mul_eq hsx htx (show 1 ≤ m1 - 1 by omega) e1, sign_mul_eq hsy hty (show 1 ≤ m2 by omega) e2, sign_mul_eq hsz htz (show 1 ≤ m3 by omega) e3⟩
      · have e1 := congrArg Prod.fst h0; have e2 := congrArg (fun p => p.2.1) h0; have e3 := congrArg (fun p => p.2.2) h0
        dsimp only at e1 e2 e3
        exact ⟨sign_mul_eq hsx htx (show 1 ≤ m1 by omega) e1, sign_mul_eq hsy hty (show 1 ≤ m2 - 1 by omega) (by grind), sign_mul_eq hsz htz (show 1 ≤ m3 by omega) (by grind)⟩
    rcases h1 with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  · exact False.elim (chiral_plus_minus_disjoint_pairs hm1 hm2 hm3 hsx hsy hsz htx hty htz h2)
  · have h2' : ((-tx * m1, ty * m2, -tz * m3) = (-sx * m1, sy * m2, -sz * m3) ∧
                (tx * (m1 - 1), ty * m2, tz * m3) = (sx * (m1 - 1), -sy * m2, -sz * m3)) ∨
               ((-tx * m1, ty * m2, -tz * m3) = (-sx * m1, sy * m2, -sz * m3) ∧
                (tx * m1, -ty * (m2 - 1), -tz * m3) = (-sx * m1, -sy * (m2 - 1), sz * m3)) ∨
               ((-tx * m1, ty * m2, -tz * m3) = (-sx * m1, sy * m2, -sz * m3) ∧
                (-tx * m1, -ty * m2, tz * (m3 - 1)) = (sx * m1, sy * m2, sz * (m3 - 1))) ∨
               ((tx * (m1 - 1), ty * m2, tz * m3) = (sx * (m1 - 1), -sy * m2, -sz * m3) ∧
                (tx * m1, -ty * (m2 - 1), -tz * m3) = (-sx * m1, -sy * (m2 - 1), sz * m3)) ∨
               ((tx * (m1 - 1), ty * m2, tz * m3) = (sx * (m1 - 1), -sy * m2, -sz * m3) ∧
                (-tx * m1, -ty * m2, tz * (m3 - 1)) = (sx * m1, sy * m2, sz * (m3 - 1))) ∨
               ((tx * m1, -ty * (m2 - 1), -tz * m3) = (-sx * m1, -sy * (m2 - 1), sz * m3) ∧
                (-tx * m1, -ty * m2, tz * (m3 - 1)) = (sx * m1, sy * m2, sz * (m3 - 1))) := by
      rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a.symm, b.symm⟩
      · exact Or.inr (Or.inl ⟨a.symm, b.symm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a.symm, b.symm⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a.symm, b.symm⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a.symm, b.symm⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a.symm, b.symm⟩))))
    exact False.elim (chiral_plus_minus_disjoint_pairs hm1 hm2 hm3 htx hty htz hsx hsy hsz h2')
  · -- Minus, Minus: ANY single slot equality forces (sx, sy, sz) = (tx, ty, tz)!
    have h1 : sx = tx ∧ sy = ty ∧ sz = tz := by
      rcases h2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · have e1 := congrArg Prod.fst h0; have e2 := congrArg (fun p => p.2.1) h0; have e3 := congrArg (fun p => p.2.2) h0
        dsimp only at e1 e2 e3
        exact ⟨sign_mul_eq hsx htx (show 1 ≤ m1 by omega) (by grind), sign_mul_eq hsy hty (show 1 ≤ m2 by omega) e2, sign_mul_eq hsz htz (show 1 ≤ m3 by omega) (by grind)⟩
      · have e1 := congrArg Prod.fst h0; have e2 := congrArg (fun p => p.2.1) h0; have e3 := congrArg (fun p => p.2.2) h0
        dsimp only at e1 e2 e3
        exact ⟨sign_mul_eq hsx htx (show 1 ≤ m1 by omega) (by grind), sign_mul_eq hsy hty (show 1 ≤ m2 by omega) e2, sign_mul_eq hsz htz (show 1 ≤ m3 by omega) (by grind)⟩
      · have e1 := congrArg Prod.fst h0; have e2 := congrArg (fun p => p.2.1) h0; have e3 := congrArg (fun p => p.2.2) h0
        dsimp only at e1 e2 e3
        exact ⟨sign_mul_eq hsx htx (show 1 ≤ m1 by omega) (by grind), sign_mul_eq hsy hty (show 1 ≤ m2 by omega) e2, sign_mul_eq hsz htz (show 1 ≤ m3 by omega) (by grind)⟩
      · have e1 := congrArg Prod.fst h0; have e2 := congrArg (fun p => p.2.1) h0; have e3 := congrArg (fun p => p.2.2) h0
        dsimp only at e1 e2 e3
        exact ⟨sign_mul_eq hsx htx (show 1 ≤ m1 - 1 by omega) e1, sign_mul_eq hsy hty (show 1 ≤ m2 by omega) (by grind), sign_mul_eq hsz htz (show 1 ≤ m3 by omega) (by grind)⟩
      · have e1 := congrArg Prod.fst h0; have e2 := congrArg (fun p => p.2.1) h0; have e3 := congrArg (fun p => p.2.2) h0
        dsimp only at e1 e2 e3
        exact ⟨sign_mul_eq hsx htx (show 1 ≤ m1 - 1 by omega) e1, sign_mul_eq hsy hty (show 1 ≤ m2 by omega) (by grind), sign_mul_eq hsz htz (show 1 ≤ m3 by omega) (by grind)⟩
      · have e1 := congrArg Prod.fst h0; have e2 := congrArg (fun p => p.2.1) h0; have e3 := congrArg (fun p => p.2.2) h0
        dsimp only at e1 e2 e3
        exact ⟨sign_mul_eq hsx htx (show 1 ≤ m1 by omega) (by grind), sign_mul_eq hsy hty (show 1 ≤ m2 - 1 by omega) (by grind), sign_mul_eq hsz htz (show 1 ≤ m3 by omega) e3⟩
    rcases h1 with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩

theorem pigeonhole_3_in_2 {α : Type} {x1 x2 x3 a b : α}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (m1 : x1 = a ∨ x1 = b) (m2 : x2 = a ∨ x2 = b) (m3 : x3 = a ∨ x3 = b) : False := by
  rcases m1 with rfl | rfl <;> rcases m2 with h | h <;> rcases m3 with g | g
  · exact h12 h.symm
  · exact h12 h.symm
  · exact h13 g.symm
  · exact h23 (h.trans g.symm)
  · exact h23 (h.trans g.symm)
  · exact h13 g.symm
  · exact h12 h.symm
  · exact h12 h.symm

theorem pigeonhole_4_in_3 {α : Type} {x1 x2 x3 x4 a b c : α}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (m1 : x1 = a ∨ x1 = b ∨ x1 = c) (m2 : x2 = a ∨ x2 = b ∨ x2 = c)
    (m3 : x3 = a ∨ x3 = b ∨ x3 = c) (m4 : x4 = a ∨ x4 = b ∨ x4 = c) : False := by
  rcases m1 with rfl | m1'
  · rcases m2 with h | m2'
    · exact h12 h.symm
    · rcases m3 with h | m3'
      · exact h13 h.symm
      · rcases m4 with h | m4'
        · exact h14 h.symm
        · exact pigeonhole_3_in_2 h23 h24 h34 m2' m3' m4'
  · rcases m2 with rfl | m2'
    · rcases m3 with h | m3'
      · exact h23 h.symm
      · rcases m4 with h | m4'
        · exact h24 h.symm
        · exact pigeonhole_3_in_2 h13 h14 h34 m1' m3' m4'
    · rcases m3 with rfl | m3'
      · rcases m4 with h | m4'
        · exact h34 h.symm
        · exact pigeonhole_3_in_2 h12 h14 h24 m1' m2' m4'
      · exact pigeonhole_3_in_2 h12 h13 h23 m1' m2' m3'

theorem pigeonhole_5_in_4 {α : Type} {v : Fin 5 → α} {a b c d : α}
    (hinj : ∀ i j : Fin 5, i ≠ j → v i ≠ v j)
    (hmem : ∀ i : Fin 5, v i = a ∨ v i = b ∨ v i = c ∨ v i = d) : False := by
  have n01 : v 0 ≠ v 1 := hinj 0 1 (by decide)
  have n02 : v 0 ≠ v 2 := hinj 0 2 (by decide)
  have n03 : v 0 ≠ v 3 := hinj 0 3 (by decide)
  have n04 : v 0 ≠ v 4 := hinj 0 4 (by decide)
  have n12 : v 1 ≠ v 2 := hinj 1 2 (by decide)
  have n13 : v 1 ≠ v 3 := hinj 1 3 (by decide)
  have n14 : v 1 ≠ v 4 := hinj 1 4 (by decide)
  have n23 : v 2 ≠ v 3 := hinj 2 3 (by decide)
  have n24 : v 2 ≠ v 4 := hinj 2 4 (by decide)
  have n34 : v 3 ≠ v 4 := hinj 3 4 (by decide)
  rcases hmem 0 with h0 | m0
  · rcases hmem 1 with h1 | m1
    · exact n01 (h0.trans h1.symm)
    · rcases hmem 2 with h2 | m2
      · exact n02 (h0.trans h2.symm)
      · rcases hmem 3 with h3 | m3
        · exact n03 (h0.trans h3.symm)
        · rcases hmem 4 with h4 | m4
          · exact n04 (h0.trans h4.symm)
          · exact pigeonhole_4_in_3 n12 n13 n14 n23 n24 n34 m1 m2 m3 m4
  · rcases hmem 1 with h1 | m1
    · rcases hmem 2 with h2 | m2
      · exact n12 (h1.trans h2.symm)
      · rcases hmem 3 with h3 | m3
        · exact n13 (h1.trans h3.symm)
        · rcases hmem 4 with h4 | m4
          · exact n14 (h1.trans h4.symm)
          · exact pigeonhole_4_in_3 n02 n03 n04 n23 n24 n34 m0 m2 m3 m4
    · rcases hmem 2 with h2 | m2
      · rcases hmem 3 with h3 | m3
        · exact n23 (h2.trans h3.symm)
        · rcases hmem 4 with h4 | m4
          · exact n24 (h2.trans h4.symm)
          · exact pigeonhole_4_in_3 n01 n03 n04 n13 n14 n34 m0 m1 m3 m4
      · rcases hmem 3 with h3 | m3
        · rcases hmem 4 with h4 | m4
          · exact n34 (h3.trans h4.symm)
          · exact pigeonhole_4_in_3 n01 n02 n04 n12 n14 n24 m0 m1 m2 m4
        · exact pigeonhole_4_in_3 n01 n02 n03 n12 n13 n23 m0 m1 m2 m3

/-! ## Section 5.3: Support-2, Support-3, and Sub-Minimal Support-≤4 Bounds in 3D -/

theorem four_m2m3_lt_ceiling {m1 m2 m3 : Int} (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3) :
    4 * m2 * m3 < Ceiling3D m1 m2 m3 := by
  dsimp [Ceiling3D]
  have hm23 : 0 ≤ m2 * m3 := Int.mul_nonneg (by omega) (by omega)
  have p1 : 2 * m2 ≤ m1 * m2 := Int.mul_le_mul_of_nonneg_right hm1 (by omega)
  have p2 : 2 * m2 * m3 ≤ m1 * m2 * m3 := Int.mul_le_mul_of_nonneg_right p1 (by omega)
  have p3 := Int.mul_pos (Int.mul_pos (show 0 < 2 * m1 - 1 by omega) (show 0 < 2 * m2 - 1 by omega)) (show 0 < 2 * m3 - 1 by omega)
  have h8 : 8 * m1 * m2 * m3 = 8 * (m1 * m2 * m3) := by grind
  have h2 : 2 * m2 * m3 = 2 * (m2 * m3) := by grind
  have h4 : 4 * m2 * m3 = 4 * (m2 * m3) := by grind
  omega

theorem four_m3_lt_ceiling {m1 m2 m3 : Int} (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3) :
    4 * m3 < Ceiling3D m1 m2 m3 := by
  have h4 := four_m2m3_lt_ceiling hm1 hm2 hm3
  have p : 2 * m3 ≤ m2 * m3 := Int.mul_le_mul_of_nonneg_right (show 2 ≤ m2 by omega) (by omega)
  have h4' : 4 * m2 * m3 = 4 * (m2 * m3) := by grind
  omega

theorem min2_3d_lt_ceiling {m1 m2 m3 x1 y1 z1 x2 y2 z2 a1 a2 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hz : a1 * x1 + a2 * x2 = 0 ∧ a1 * y1 + a2 * y2 = 0 ∧ a1 * z1 + a2 * z2 = 0)
    (hmin : ∀ b1 b2 : Int, 0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 < b1 + b2 →
      b1 * x1 + b2 * x2 = 0 → b1 * y1 + b2 * y2 = 0 → b1 * z1 + b2 * z2 = 0 →
      b1 = a1 ∧ b2 = a2) :
    a1 + a2 < Ceiling3D m1 m2 m3 := by
  rcases hb1 with ⟨bx1l, bx1r, by1l, by1r, bz1l, bz1r⟩
  rcases hb2 with ⟨bx2l, bx2r, by2l, by2r, bz2l, bz2r⟩
  have hlt := four_m3_lt_ceiling hm1 hm2 hm3
  have hg1 : Int.gcd a1 a2 = 1 := by
    let g := Int.gcd a1 a2
    obtain ⟨c1, hc1⟩ := Int.gcd_dvd_left a1 a2
    obtain ⟨c2, hc2⟩ := Int.gcd_dvd_right a1 a2
    have hc1' : a1 = (g : Int) * c1 := hc1
    have hc2' : a2 = (g : Int) * c2 := hc2
    have hg_pos : 0 < (g : Int) := by
      have hne : g ≠ 0 := by intro h0; rw [h0] at hc1'; omega
      dsimp [g]; omega
    have hc1_pos : 0 < c1 := Int.pos_of_mul_pos_right (show 0 < (g : Int) * c1 by omega) hg_pos
    have hc2_pos : 0 < c2 := Int.pos_of_mul_pos_right (show 0 < (g : Int) * c2 by omega) hg_pos
    have hc1_le : c1 ≤ a1 := by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (g : Int) by omega) (show 0 ≤ c1 by omega); omega
    have hc2_le : c2 ≤ a2 := by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (g : Int) by omega) (show 0 ≤ c2 by omega); omega
    have hzx : c1 * x1 + c2 * x2 = 0 := by
      rcases Int.mul_eq_zero.1 (show (g : Int) * (c1 * x1 + c2 * x2) = 0 by clear hmin; grind) with h | h <;> omega
    have hzy : c1 * y1 + c2 * y2 = 0 := by
      rcases Int.mul_eq_zero.1 (show (g : Int) * (c1 * y1 + c2 * y2) = 0 by clear hmin; grind) with h | h <;> omega
    have hzz : c1 * z1 + c2 * z2 = 0 := by
      rcases Int.mul_eq_zero.1 (show (g : Int) * (c1 * z1 + c2 * z2) = 0 by clear hmin; grind) with h | h <;> omega
    have heq := hmin c1 c2 (by omega) hc1_le (by omega) hc2_le (by omega) hzx hzy hzz
    have : (g : Int) * c1 = 1 * c1 := by omega
    have : ((g : Int) - 1) * c1 = 0 := by clear hmin; grind
    rcases Int.mul_eq_zero.1 this with h | h <;> omega
  obtain ⟨u, v, huv⟩ := (int_gcd_eq_one_iff a1 a2).1 hg1
  have bound_coord : ∀ c1 c2 : Int, -m3 ≤ c1 → c1 ≤ m3 → -m3 ≤ c2 → c2 ≤ m3 → c1 ≠ 0 →
      a1 * c1 + a2 * c2 = 0 → a1 + a2 ≤ 2 * m3 := by
    intro c1 c2 hc1l hc1r hc2l hc2r hc1ne hsum
    have hc2ne : c2 ≠ 0 := by
      intro h0; rw [h0, Int.mul_zero] at hsum
      rcases Int.mul_eq_zero.1 (show a1 * c1 = 0 by omega) with h | h <;> omega
    have hd1 : a1 ∣ c2 := int_dvd_of_dvd_mul_coprime (a := a2) ⟨v, u, by omega⟩ ⟨-c1, by clear hmin; grind⟩
    have hd2 : a2 ∣ c1 := int_dvd_of_dvd_mul_coprime (a := a1) ⟨u, v, by omega⟩ ⟨-c2, by clear hmin; grind⟩
    have ha1_le : a1 ≤ m3 := by
      by_cases hp : 0 < c2
      · have := Int.le_of_dvd hp hd1; omega
      · have := Int.le_of_dvd (show 0 < -c2 by omega) (Int.dvd_neg.2 hd1); omega
    have ha2_le : a2 ≤ m3 := by
      by_cases hp : 0 < c1
      · have := Int.le_of_dvd hp hd2; omega
      · have := Int.le_of_dvd (show 0 < -c1 by omega) (Int.dvd_neg.2 hd2); omega
    omega
  have hnz1 : x1 ≠ 0 ∨ y1 ≠ 0 ∨ z1 ≠ 0 := by
    by_cases hx : x1 = 0
    · by_cases hy : y1 = 0
      · by_cases hz' : z1 = 0
        · exfalso
          have := hmin 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp [hx]) (by simp [hy]) (by simp [hz'])
          omega
        · exact Or.inr (Or.inr hz')
      · exact Or.inr (Or.inl hy)
    · exact Or.inl hx
  rcases hnz1 with hx1 | hy1 | hz1
  · have := bound_coord x1 x2 (by omega) (by omega) (by omega) (by omega) hx1 hz.1; omega
  · have := bound_coord y1 y2 (by omega) (by omega) (by omega) (by omega) hy1 hz.2.1; omega
  · have := bound_coord z1 z2 (by omega) (by omega) (by omega) (by omega) hz1 hz.2.2; omega

theorem min3_3d_proj_bound {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 a1 a2 a3 : Int}
    (hm2 : 2 ≤ m2) (hm3 : m2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2) (hb3 : InBox3 m1 m2 m3 x3 y3 z3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hz : a1 * x1 + a2 * x2 + a3 * x3 = 0 ∧ a1 * y1 + a2 * y2 + a3 * y3 = 0 ∧ a1 * z1 + a2 * z2 + a3 * z3 = 0)
    (hmin : ∀ b1 b2 b3 : Int, 0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 → 0 < b1 + b2 + b3 →
      b1 * x1 + b2 * x2 + b3 * x3 = 0 → b1 * y1 + b2 * y2 + b3 * y3 = 0 → b1 * z1 + b2 * z2 + b3 * z3 = 0 →
      b1 = a1 ∧ b2 = a2 ∧ b3 = a3)
    (hdet : y1 * z2 - z1 * y2 ≠ 0) :
    a1 + a2 + a3 ≤ 4 * m2 * m3 := by
  have hlift : ∀ b1 b2 b3 : Int,
      b1 * y1 + b2 * y2 + b3 * y3 = 0 → b1 * z1 + b2 * z2 + b3 * z3 = 0 →
      b1 * x1 + b2 * x2 + b3 * x3 = 0 := by
    intro b1 b2 b3 hby hbz
    have e1 : (b1 * a3 - b3 * a1) * (y1 * z2 - z1 * y2) = 0 := by clear hmin; grind
    have e2 : (b2 * a3 - b3 * a2) * (y1 * z2 - z1 * y2) = 0 := by clear hmin; grind
    have r1 : b1 * a3 = b3 * a1 := by
      rcases Int.mul_eq_zero.1 e1 with h | h; omega; exact False.elim (hdet h)
    have r2 : b2 * a3 = b3 * a2 := by
      rcases Int.mul_eq_zero.1 e2 with h | h; omega; exact False.elim (hdet h)
    have ex : a3 * (b1 * x1 + b2 * x2 + b3 * x3) = 0 := by clear hmin; grind
    rcases Int.mul_eq_zero.1 ex with h | h <;> omega
  have hne12 : (y1, z1) ≠ (y2, z2) := by
    intro h; have := Prod.mk.inj h; exact hdet (by rw [this.1, this.2]; clear hmin; grind)
  have hne13 : (y1, z1) ≠ (y3, z3) := by
    intro h; have h' := Prod.mk.inj h
    have : a2 * (y1 * z2 - z1 * y2) = 0 := by rw [← h'.1, ← h'.2] at hz; clear hmin; grind
    rcases Int.mul_eq_zero.1 this with h0 | h0; omega; exact hdet h0
  have hne23 : (y2, z2) ≠ (y3, z3) := by
    intro h; have h' := Prod.mk.inj h
    have : a1 * (y1 * z2 - z1 * y2) = 0 := by rw [← h'.1, ← h'.2] at hz; clear hmin; grind
    rcases Int.mul_eq_zero.1 this with h0 | h0; omega; exact hdet h0
  have hm3_2d : MinZeroSum3 m2 m3 (a1 + a2 + a3) :=
    ⟨y1, z1, y2, z2, y3, z3, a1, a2, a3,
     ⟨hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩,
     ⟨hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2⟩,
     ⟨hb3.2.2.1, hb3.2.2.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2⟩,
     hne12, hne23, hne13.symm, ha1, ha2, ha3, rfl, ⟨hz.2.1, hz.2.2⟩,
     fun b1 b2 b3 h1 h2 h3 h4 h5 h6 hp ⟨hby, hbz⟩ =>
       hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 hp (hlift b1 b2 b3 hby hbz) hby hbz⟩
  obtain ⟨D3, ii, jj, _, hadm, hD3_eq, _, _, hD3_max, _⟩ := sharp_davenport3 hm2 hm3
  have hij_pos : 0 < ii * jj := Int.mul_pos hadm.1 hadm.2.1
  have := hD3_max (a1 + a2 + a3) hm3_2d
  omega

theorem min3_3d_lt_ceiling {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 a1 a2 a3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2) (hb3 : InBox3 m1 m2 m3 x3 y3 z3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hz : a1 * x1 + a2 * x2 + a3 * x3 = 0 ∧ a1 * y1 + a2 * y2 + a3 * y3 = 0 ∧ a1 * z1 + a2 * z2 + a3 * z3 = 0)
    (hmin : ∀ b1 b2 b3 : Int, 0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 → 0 < b1 + b2 + b3 →
      b1 * x1 + b2 * x2 + b3 * x3 = 0 → b1 * y1 + b2 * y2 + b3 * y3 = 0 → b1 * z1 + b2 * z2 + b3 * z3 = 0 →
      b1 = a1 ∧ b2 = a2 ∧ b3 = a3) :
    a1 + a2 + a3 < Ceiling3D m1 m2 m3 := by
  have h4lt := four_m2m3_lt_ceiling hm1 hm2 hm3
  have h2lt := four_m3_lt_ceiling hm1 hm2 hm3
  by_cases hyz : y1 * z2 - z1 * y2 ≠ 0
  · have := min3_3d_proj_bound (by omega) hm3 hb1 hb2 hb3 ha1 ha2 ha3 hz hmin hyz; omega
  · by_cases hxz : x1 * z2 - z1 * x2 ≠ 0
    · have := min3_3d_proj_bound (m1 := m2) (m2 := m1) (m3 := m3) hm1 (by omega)
        ⟨hb1.2.2.1, hb1.2.2.2.1, hb1.1, hb1.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩
        ⟨hb2.2.2.1, hb2.2.2.2.1, hb2.1, hb2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2⟩
        ⟨hb3.2.2.1, hb3.2.2.2.1, hb3.1, hb3.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2⟩
        ha1 ha2 ha3 ⟨hz.2.1, hz.1, hz.2.2⟩
        (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hby hbx hbz => hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbx hby hbz) hxz
      have p : m1 * m3 ≤ m2 * m3 := Int.mul_le_mul_of_nonneg_right hm2 (by omega)
      have h4a : 4 * m1 * m3 = 4 * (m1 * m3) := by clear hmin; grind
      have h4b : 4 * m2 * m3 = 4 * (m2 * m3) := by clear hmin; grind
      omega
    · by_cases hxy : x1 * y2 - y1 * x2 ≠ 0
      · have := min3_3d_proj_bound (m1 := m3) (m2 := m1) (m3 := m2) hm1 hm2
          ⟨hb1.2.2.2.2.1, hb1.2.2.2.2.2, hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1⟩
          ⟨hb2.2.2.2.2.1, hb2.2.2.2.2.2, hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2.1⟩
          ⟨hb3.2.2.2.2.1, hb3.2.2.2.2.2, hb3.1, hb3.2.1, hb3.2.2.1, hb3.2.2.2.1⟩
          ha1 ha2 ha3 ⟨hz.2.2, hz.1, hz.2.1⟩
          (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbz hbx hby => hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbx hby hbz) hxy
        have p1 : m1 * m2 ≤ m2 * m2 := Int.mul_le_mul_of_nonneg_right hm2 (by omega)
        have p2 : m2 * m2 ≤ m2 * m3 := Int.mul_le_mul_of_nonneg_left hm3 (by omega)
        have h4a : 4 * m1 * m2 = 4 * (m1 * m2) := by clear hmin; grind
        have h4b : 4 * m2 * m3 = 4 * (m2 * m3) := by clear hmin; grind
        omega
      · -- Rank 1 (collinear): apply min1D_bound!
        rcases hb1 with ⟨bx1l, bx1r, by1l, by1r, bz1l, bz1r⟩
        rcases hb2 with ⟨bx2l, bx2r, by2l, by2r, bz2l, bz2r⟩
        rcases hb3 with ⟨bx3l, bx3r, by3l, by3r, bz3l, bz3r⟩
        have e12 : y1 * z2 - z1 * y2 = 0 ∧ x1 * z2 - z1 * x2 = 0 ∧ x1 * y2 - y1 * x2 = 0 := by omega
        have e13 : y1 * z3 - z1 * y3 = 0 ∧ x1 * z3 - z1 * x3 = 0 ∧ x1 * y3 - y1 * x3 = 0 := by
          refine ⟨?_, ?_, ?_⟩
          · rcases Int.mul_eq_zero.1 (show a3 * (y1 * z3 - z1 * y3) = 0 by clear hmin; grind) with h | h <;> omega
          · rcases Int.mul_eq_zero.1 (show a3 * (x1 * z3 - z1 * x3) = 0 by clear hmin; grind) with h | h <;> omega
          · rcases Int.mul_eq_zero.1 (show a3 * (x1 * y3 - y1 * x3) = 0 by clear hmin; grind) with h | h <;> omega
        have hnz : ∀ (x y z : Int), (x, y, z) ≠ (0, 0, 0) → x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
          intro x y z hne
          by_cases hx : x = 0
          · by_cases hy : y = 0
            · by_cases hz' : z = 0
              · exact False.elim (hne (mk3_eq hx hy hz'))
              · exact Or.inr (Or.inr hz')
            · exact Or.inr (Or.inl hy)
          · exact Or.inl hx
        have hnz1 : x1 ≠ 0 ∨ y1 ≠ 0 ∨ z1 ≠ 0 := hnz x1 y1 z1 (by
          intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
          have := hmin 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp [h1.1]) (by simp [h2.1]) (by simp [h2.2]); omega)
        have hnz2 : x2 ≠ 0 ∨ y2 ≠ 0 ∨ z2 ≠ 0 := hnz x2 y2 z2 (by
          intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
          have := hmin 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp [h1.1]) (by simp [h2.1]) (by simp [h2.2]); omega)
        have hnz3 : x3 ≠ 0 ∨ y3 ≠ 0 ∨ z3 ≠ 0 := hnz x3 y3 z3 (by
          intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
          have := hmin 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp [h1.1]) (by simp [h2.1]) (by simp [h2.2]); omega)
        rcases hnz1 with hx1 | hy1 | hz1
        · have hx2 : x2 ≠ 0 := by
            intro h0; rw [h0] at e12
            have hy2 : y2 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * y2 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            have hz2 : z2 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * z2 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            rcases hnz2 with h | h | h <;> contradiction
          have hx3 : x3 ≠ 0 := by
            intro h0; rw [h0] at e13
            have hy3 : y3 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * y3 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            have hz3 : z3 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * z3 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            rcases hnz3 with h | h | h <;> contradiction
          have h1d := min1D_bound (M := m3) (by omega) (by omega) hx1 (by omega) (by omega) hx2
            (by omega) (by omega) hx3 ha1 ha2 ha3 hz.1
            (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbx => by
              have hby : b1 * y1 + b2 * y2 + b3 * y3 = 0 := by
                rcases Int.mul_eq_zero.1 (show x1 * (b1 * y1 + b2 * y2 + b3 * y3) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hx1 h)
                · exact h
              have hbz : b1 * z1 + b2 * z2 + b3 * z3 = 0 := by
                rcases Int.mul_eq_zero.1 (show x1 * (b1 * z1 + b2 * z2 + b3 * z3) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hx1 h)
                · exact h
              exact hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbx hby hbz)
          omega
        · have hy2 : y2 ≠ 0 := by
            intro h0; rw [h0] at e12
            have hx2 : x2 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * x2 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            have hz2 : z2 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * z2 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            rcases hnz2 with h | h | h <;> contradiction
          have hy3 : y3 ≠ 0 := by
            intro h0; rw [h0] at e13
            have hx3 : x3 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * x3 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            have hz3 : z3 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * z3 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            rcases hnz3 with h | h | h <;> contradiction
          have h1d := min1D_bound (M := m3) (by omega) (by omega) hy1 (by omega) (by omega) hy2
            (by omega) (by omega) hy3 ha1 ha2 ha3 hz.2.1
            (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hby => by
              have hbx : b1 * x1 + b2 * x2 + b3 * x3 = 0 := by
                rcases Int.mul_eq_zero.1 (show y1 * (b1 * x1 + b2 * x2 + b3 * x3) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hy1 h)
                · exact h
              have hbz : b1 * z1 + b2 * z2 + b3 * z3 = 0 := by
                rcases Int.mul_eq_zero.1 (show y1 * (b1 * z1 + b2 * z2 + b3 * z3) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hy1 h)
                · exact h
              exact hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbx hby hbz)
          omega
        · have hz2 : z2 ≠ 0 := by
            intro h0; rw [h0] at e12
            have hx2 : x2 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * x2 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            have hy2 : y2 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * y2 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            rcases hnz2 with h | h | h <;> contradiction
          have hz3 : z3 ≠ 0 := by
            intro h0; rw [h0] at e13
            have hx3 : x3 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * x3 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            have hy3 : y3 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * y3 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            rcases hnz3 with h | h | h <;> contradiction
          have h1d := min1D_bound (M := m3) (by omega) (by omega) hz1 (by omega) (by omega) hz2
            (by omega) (by omega) hz3 ha1 ha2 ha3 hz.2.2
            (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbz => by
              have hbx : b1 * x1 + b2 * x2 + b3 * x3 = 0 := by
                rcases Int.mul_eq_zero.1 (show z1 * (b1 * x1 + b2 * x2 + b3 * x3) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hz1 h)
                · exact h
              have hby : b1 * y1 + b2 * y2 + b3 * y3 = 0 := by
                rcases Int.mul_eq_zero.1 (show z1 * (b1 * y1 + b2 * y2 + b3 * y3) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hz1 h)
                · exact h
              exact hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbx hby hbz)
          omega

theorem sum5_congr {f g : Fin 5 → Int} (h : ∀ i, f i = g i) : sum5 f = sum5 g := by
  dsimp [sum5]; rw [h 0, h 1, h 2, h 3, h 4]

theorem sum5_ite1 (i : Fin 5) (c : Int) : sum5 (fun t => if t = i then c else 0) = c := by
  rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl <;> (dsimp [sum5]; omega)

theorem sum5_eq_single {f : Fin 5 → Int} {i : Fin 5} (h : ∀ t, t ≠ i → f t = 0) :
    sum5 f = f i := by
  rw [sum5_congr (g := fun t => if t = i then f i else 0) (fun t => by
    by_cases ht : t = i
    · subst ht; simp
    · simp [ht, h t ht])]
  exact sum5_ite1 i (f i)

theorem sum5_eq_pair {f : Fin 5 → Int} {i j : Fin 5} (hij : i ≠ j)
    (h : ∀ t, t ≠ i → t ≠ j → f t = 0) :
    sum5 f = f i + f j := by
  rw [sum5_congr (g := fun t => (if t = i then f i else 0) + (if t = j then f j else 0)) (fun t => by
    by_cases h1 : t = i
    · subst h1; simp [hij]
    · by_cases h2 : t = j
      · subst h2; simp [h1]
      · simp [h1, h2, h t h1 h2])]
  rw [sum5_add, sum5_ite1, sum5_ite1]

theorem sum5_eq_triple {f : Fin 5 → Int} {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∀ t, t ≠ i → t ≠ j → t ≠ k → f t = 0) :
    sum5 f = f i + f j + f k := by
  rw [sum5_congr (g := fun t => ((if t = i then f i else 0) + (if t = j then f j else 0)) +
                                (if t = k then f k else 0)) (fun t => by
    by_cases h1 : t = i
    · subst h1; simp [hij, hik]
    · by_cases h2 : t = j
      · subst h2; simp [h1, hjk]
      · by_cases h3 : t = k
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3, h t h1 h2 h3])]
  rw [sum5_add, sum5_add, sum5_ite1, sum5_ite1, sum5_ite1]

theorem sub_minimal_4_3d_bound {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    {v : Fin 5 → Int × Int × Int} {r : Fin 5 → Int}
    (hb : ∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2)
    (hinj : ∀ i j, i ≠ j → v i ≠ v j)
    (hnz : ∀ i, v i ≠ (0, 0, 0))
    (hr : ∀ i, 0 ≤ r i) (hpos : 0 < sum5 r)
    (hz : ZeroSum5_3D v r) (hmin : Minimal5_3D v r)
    (hr4 : r 4 = 0) :
    sum5 r ≤ Ceiling3D m1 m2 m3 ∧
    (sum5 r = Ceiling3D m1 m2 m3 →
      IsChiralCeilSet m1 m2 m3 (v 0) (v 1) (v 2) (v 3)) := by
  have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
  have sup1 : ∀ i : Fin 5, 0 < r i → (∀ t, t ≠ i → r t = 0) → False := by
    intro i hri hother
    have hx : r i * (v i).1 = 0 := by
      have := sum5_eq_single (f := fun t => r t * (v t).1) (i := i)
        (fun t ht => by rw [hother t ht, Int.zero_mul])
      have := hz.1; omega
    have hy : r i * (v i).2.1 = 0 := by
      have := sum5_eq_single (f := fun t => r t * (v t).2.1) (i := i)
        (fun t ht => by rw [hother t ht, Int.zero_mul])
      have := hz.2.1; omega
    have hz' : r i * (v i).2.2 = 0 := by
      have := sum5_eq_single (f := fun t => r t * (v t).2.2) (i := i)
        (fun t ht => by rw [hother t ht, Int.zero_mul])
      have := hz.2.2; omega
    have ex : (v i).1 = 0 := by rcases Int.mul_eq_zero.1 hx with h | h <;> omega
    have ey : (v i).2.1 = 0 := by rcases Int.mul_eq_zero.1 hy with h | h <;> omega
    have ez : (v i).2.2 = 0 := by rcases Int.mul_eq_zero.1 hz' with h | h <;> omega
    exact hnz i (mk3_eq ex ey ez)
  have sup2 : ∀ i j : Fin 5, i ≠ j → 0 < r i → 0 < r j →
      (∀ t, t ≠ i → t ≠ j → r t = 0) → sum5 r < Ceiling3D m1 m2 m3 := by
    intro i j hij hri hrj hother
    have hsum : sum5 r = r i + r j := sum5_eq_pair hij hother
    have hzx : r i * (v i).1 + r j * (v j).1 = 0 := by
      have := sum5_eq_pair (f := fun t => r t * (v t).1) hij (fun t h1 h2 => by rw [hother t h1 h2, Int.zero_mul])
      have := hz.1; omega
    have hzy : r i * (v i).2.1 + r j * (v j).2.1 = 0 := by
      have := sum5_eq_pair (f := fun t => r t * (v t).2.1) hij (fun t h1 h2 => by rw [hother t h1 h2, Int.zero_mul])
      have := hz.2.1; omega
    have hzz : r i * (v i).2.2 + r j * (v j).2.2 = 0 := by
      have := sum5_eq_pair (f := fun t => r t * (v t).2.2) hij (fun t h1 h2 => by rw [hother t h1 h2, Int.zero_mul])
      have := hz.2.2; omega
    have hlt := min2_3d_lt_ceiling hm1 hm2 hm3 (hb i) (hb j) hri hrj ⟨hzx, hzy, hzz⟩
      (fun b1 b2 hb1l hb1r hb2l hb2r hbp hbx hby hbz => by
        let b : Fin 5 → Int := fun t => if t = i then b1 else if t = j then b2 else 0
        have hb_bnd : ∀ t, 0 ≤ b t ∧ b t ≤ r t := fun t => by
          dsimp [b]
          by_cases ht1 : t = i
          · subst ht1; simp [hb1l, hb1r]
          · by_cases ht2 : t = j
            · subst ht2; simp [ht1, hb2l, hb2r]
            · simp [ht1, ht2, hr t]
        have hb_pos : 0 < sum5 b := by
          have hs := sum5_eq_pair (f := b) hij (fun t h1 h2 => by dsimp [b]; simp [h1, h2])
          have bi : b i = b1 := by dsimp [b]; simp
          have bj : b j = b2 := by dsimp [b]; simp [hij.symm]
          omega
        have hb_z : ZeroSum5_3D v b := by
          have bi : b i = b1 := by dsimp [b]; simp
          have bj : b j = b2 := by dsimp [b]; simp [hij.symm]
          refine ⟨?_, ?_, ?_⟩
          · rw [sum5_eq_pair (f := fun t => b t * (v t).1) hij (fun t h1 h2 => by dsimp [b]; simp [h1, h2]), bi, bj]; exact hbx
          · rw [sum5_eq_pair (f := fun t => b t * (v t).2.1) hij (fun t h1 h2 => by dsimp [b]; simp [h1, h2]), bi, bj]; exact hby
          · rw [sum5_eq_pair (f := fun t => b t * (v t).2.2) hij (fun t h1 h2 => by dsimp [b]; simp [h1, h2]), bi, bj]; exact hbz
        have heq := hmin b hb_bnd hb_pos hb_z
        have e1 := heq i; have e2 := heq j
        dsimp [b] at e1 e2; simp [hij.symm] at e1 e2
        exact ⟨e1, e2⟩)
    omega
  have sup3 : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      0 < r i → 0 < r j → 0 < r k →
      (∀ t, t ≠ i → t ≠ j → t ≠ k → r t = 0) → sum5 r < Ceiling3D m1 m2 m3 := by
    intro i j k hij hik hjk hri hrj hrk hother
    have hsum : sum5 r = r i + r j + r k := sum5_eq_triple hij hik hjk hother
    have hzx : r i * (v i).1 + r j * (v j).1 + r k * (v k).1 = 0 := by
      have := sum5_eq_triple (f := fun t => r t * (v t).1) hij hik hjk (fun t h1 h2 h3 => by rw [hother t h1 h2 h3, Int.zero_mul])
      have := hz.1; omega
    have hzy : r i * (v i).2.1 + r j * (v j).2.1 + r k * (v k).2.1 = 0 := by
      have := sum5_eq_triple (f := fun t => r t * (v t).2.1) hij hik hjk (fun t h1 h2 h3 => by rw [hother t h1 h2 h3, Int.zero_mul])
      have := hz.2.1; omega
    have hzz : r i * (v i).2.2 + r j * (v j).2.2 + r k * (v k).2.2 = 0 := by
      have := sum5_eq_triple (f := fun t => r t * (v t).2.2) hij hik hjk (fun t h1 h2 h3 => by rw [hother t h1 h2 h3, Int.zero_mul])
      have := hz.2.2; omega
    have hlt := min3_3d_lt_ceiling hm1 hm2 hm3 (hb i) (hb j) (hb k) hri hrj hrk ⟨hzx, hzy, hzz⟩
      (fun b1 b2 b3 hb1l hb1r hb2l hb2r hb3l hb3r hbp hbx hby hbz => by
        let b : Fin 5 → Int := fun t => if t = i then b1 else if t = j then b2 else if t = k then b3 else 0
        have bi : b i = b1 := by dsimp [b]; simp
        have bj : b j = b2 := by dsimp [b]; simp [hij.symm]
        have bk : b k = b3 := by dsimp [b]; simp [hik.symm, hjk.symm]
        have hb_bnd : ∀ t, 0 ≤ b t ∧ b t ≤ r t := fun t => by
          dsimp [b]
          by_cases ht1 : t = i
          · subst ht1; simp [hb1l, hb1r]
          · by_cases ht2 : t = j
            · subst ht2; simp [ht1, hb2l, hb2r]
            · by_cases ht3 : t = k
              · subst ht3; simp [ht1, ht2, hb3l, hb3r]
              · simp [ht1, ht2, ht3, hr t]
        have hb_pos : 0 < sum5 b := by
          have hs := sum5_eq_triple (f := b) hij hik hjk (fun t h1 h2 h3 => by dsimp [b]; simp [h1, h2, h3])
          omega
        have hb_z : ZeroSum5_3D v b := by
          refine ⟨?_, ?_, ?_⟩
          · rw [sum5_eq_triple (f := fun t => b t * (v t).1) hij hik hjk (fun t h1 h2 h3 => by dsimp [b]; simp [h1, h2, h3]), bi, bj, bk]; exact hbx
          · rw [sum5_eq_triple (f := fun t => b t * (v t).2.1) hij hik hjk (fun t h1 h2 h3 => by dsimp [b]; simp [h1, h2, h3]), bi, bj, bk]; exact hby
          · rw [sum5_eq_triple (f := fun t => b t * (v t).2.2) hij hik hjk (fun t h1 h2 h3 => by dsimp [b]; simp [h1, h2, h3]), bi, bj, bk]; exact hbz
        have heq := hmin b hb_bnd hb_pos hb_z
        have e1 := heq i; have e2 := heq j; have e3 := heq k
        rw [bi] at e1; rw [bj] at e2; rw [bk] at e3
        exact ⟨e1, e2, e3⟩)
    omega
  by_cases h0z : r 0 = 0 <;> by_cases h1z : r 1 = 0 <;> by_cases h2z : r 2 = 0 <;> by_cases h3z : r 3 = 0
  · dsimp [sum5] at hpos; omega
  · exfalso; exact sup1 3 (by omega) (fun t ht => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht rfl))
  · exfalso; exact sup1 2 (by omega) (fun t ht => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht rfl))
  · have := sup2 2 3 (by decide) (by omega) (by omega)
      (fun t ht1 ht2 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl))
    exact ⟨by omega, fun heq => by omega⟩
  · exfalso; exact sup1 1 (by omega) (fun t ht => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht rfl))
  · have := sup2 1 3 (by decide) (by omega) (by omega)
      (fun t ht1 ht2 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl))
    exact ⟨by omega, fun heq => by omega⟩
  · have := sup2 1 2 (by decide) (by omega) (by omega)
      (fun t ht1 ht2 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl))
    exact ⟨by omega, fun heq => by omega⟩
  · have := sup3 1 2 3 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
      (fun t ht1 ht2 ht3 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl) | exact False.elim (ht3 rfl))
    exact ⟨by omega, fun heq => by omega⟩
  · exfalso; exact sup1 0 (by omega) (fun t ht => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht rfl))
  · have := sup2 0 3 (by decide) (by omega) (by omega)
      (fun t ht1 ht2 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl))
    exact ⟨by omega, fun heq => by omega⟩
  · have := sup2 0 2 (by decide) (by omega) (by omega)
      (fun t ht1 ht2 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl))
    exact ⟨by omega, fun heq => by omega⟩
  · have := sup3 0 2 3 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
      (fun t ht1 ht2 ht3 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl) | exact False.elim (ht3 rfl))
    exact ⟨by omega, fun heq => by omega⟩
  · have := sup2 0 1 (by decide) (by omega) (by omega)
      (fun t ht1 ht2 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl))
    exact ⟨by omega, fun heq => by omega⟩
  · have := sup3 0 1 3 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
      (fun t ht1 ht2 ht3 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl) | exact False.elim (ht3 rfl))
    exact ⟨by omega, fun heq => by omega⟩
  · have := sup3 0 1 2 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
      (fun t ht1 ht2 ht3 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl) | exact False.elim (ht3 rfl))
    exact ⟨by omega, fun heq => by omega⟩
  · -- Full 4-support on {v 0, v 1, v 2, v 3}:
    have hsum4 : sum5 r = r 0 + r 1 + r 2 + r 3 := by dsimp [sum5]; omega
    have hz4 : ZeroSum4_3D (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2
                           (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
                           (r 0) (r 1) (r 2) (r 3) := by
      refine ⟨?_, ?_, ?_⟩
      · have h := hz.1; dsimp [sum5] at h; rw [hr4, Int.zero_mul] at h; omega
      · have h := hz.2.1; dsimp [sum5] at h; rw [hr4, Int.zero_mul] at h; omega
      · have h := hz.2.2; dsimp [sum5] at h; rw [hr4, Int.zero_mul] at h; omega
    have hm4 : Minimal4_3D (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2
                           (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
                           (r 0) (r 1) (r 2) (r 3) := by
      intro b0 b1 b2 b3 h0l h0r h1l h1r h2l h2r h3l h3r hbp hbz
      let b : Fin 5 → Int
        | ⟨0, _⟩ => b0
        | ⟨1, _⟩ => b1
        | ⟨2, _⟩ => b2
        | ⟨3, _⟩ => b3
        | ⟨4, _⟩ => 0
      have hb_bnd : ∀ t, 0 ≤ b t ∧ b t ≤ r t := fun t => by
        rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> dsimp [b] <;> omega
      have hb_pos : 0 < sum5 b := by dsimp [sum5, b]; omega
      have hb_z : ZeroSum5_3D v b := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp [sum5, b]; have := hbz.1; omega
        · dsimp [sum5, b]; have := hbz.2.1; omega
        · dsimp [sum5, b]; have := hbz.2.2; omega
      have heq := hmin b hb_bnd hb_pos hb_z
      exact ⟨heq 0, heq 1, heq 2, heq 3⟩
    by_cases hdet : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2
                         (v 2).1 (v 2).2.1 (v 2).2.2 = 0
    · have hlt := rank_le2_3d_min4_lt_ceiling hm1 hm2 hm3 (hb 0) (hb 1) (hb 2) (hb 3)
        (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 0 3 (by decide))
        (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
        (by omega) (by omega) (by omega) (by omega) hz4 hm4 hdet
      exact ⟨by omega, fun heq => by omega⟩
    · obtain ⟨hle, hlock⟩ := rank3_3d_min4_bound_and_lock hm1 hm2 hm3 (hb 0) (hb 1) (hb 2) (hb 3)
        (by omega) (by omega) (by omega) (by omega) hz4 hm4 hdet
      exact ⟨by omega, fun heq => (hlock (by omega)).1⟩

theorem sub_minimal_5_3d_bound {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    {v : Fin 5 → Int × Int × Int} {r : Fin 5 → Int} {p : Fin 5}
    (hb : ∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2)
    (hinj : ∀ i j, i ≠ j → v i ≠ v j)
    (hnz : ∀ i, v i ≠ (0, 0, 0))
    (hr : ∀ i, 0 ≤ r i) (hpos : 0 < sum5 r)
    (hz : ZeroSum5_3D v r) (hmin : Minimal5_3D v r)
    (hrp : r p = 0) :
    sum5 r ≤ Ceiling3D m1 m2 m3 ∧
    (sum5 r = Ceiling3D m1 m2 m3 →
      ∃ vC vX vY vZ : Int × Int × Int,
        ChiralCeilTuple m1 m2 m3 vC vX vY vZ ∧
        ∀ i : Fin 5, i ≠ p → v i = vC ∨ v i = vX ∨ v i = vY ∨ v i = vZ) := by
  let v' : Fin 5 → Int × Int × Int := fun i => v (swap5 p 4 i)
  let r' : Fin 5 → Int := fun i => r (swap5 p 4 i)
  have hsum : sum5 r' = sum5 r := sum5_swap p 4 r
  have hr4' : r' 4 = 0 := by dsimp [r']; rw [(swap5_self p 4).2]; exact hrp
  obtain ⟨hle, hlock⟩ := sub_minimal_4_3d_bound hm1 hm2 hm3 (v := v') (r := r')
    (fun i => hb (swap5 p 4 i))
    (fun i j hij => hinj _ _ (fun h => hij (swap5_inj h)))
    (fun i => hnz (swap5 p 4 i))
    (fun i => hr (swap5 p 4 i))
    (by omega)
    (zeroSum5_swap p 4 hz)
    (minimal5_swap p 4 hmin)
    hr4'
  refine ⟨by omega, fun heq => ?_⟩
  rcases hlock (by omega) with ⟨vC, vX, vY, vZ, htup, hm0, hm1', hm2', hm3'⟩
  refine ⟨vC, vX, vY, vZ, htup, fun i hip => ?_⟩
  have hne4 : swap5 p 4 i ≠ 4 := by
    intro h
    have := swap5_inj (h.trans (swap5_self p 4).1.symm)
    exact hip this
  have hvi : v i = v' (swap5 p 4 i) := by dsimp [v']; rw [swap5_invol]
  rw [hvi]
  rcases fin5_elim (swap5 p 4 i) with h | h | h | h | h
  · rw [h]; exact hm0
  · rw [h]; exact hm1'
  · rw [h]; exact hm2'
  · rw [h]; exact hm3'
  · exact False.elim (hne4 h)

/-! ## Section 5.4: 2D Kernel Span & 3D Support-5 Rank-3 Wall Collapse -/

theorem det3_kill_zero {x0 y0 z0 x1 y1 z1 x2 y2 z2 c0 c1 c2 : Int}
    (hdet : det3 x0 y0 z0 x1 y1 z1 x2 y2 z2 ≠ 0)
    (hx : c0 * x0 + c1 * x1 + c2 * x2 = 0)
    (hy : c0 * y0 + c1 * y1 + c2 * y2 = 0)
    (hz : c0 * z0 + c1 * z1 + c2 * z2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have e0 : c0 * det3 x0 y0 z0 x1 y1 z1 x2 y2 z2 = 0 := by dsimp [det3]; grind
  have e1 : c1 * det3 x0 y0 z0 x1 y1 z1 x2 y2 z2 = 0 := by dsimp [det3]; grind
  have e2 : c2 * det3 x0 y0 z0 x1 y1 z1 x2 y2 z2 = 0 := by dsimp [det3]; grind
  refine ⟨?_, ?_, ?_⟩
  · rcases Int.mul_eq_zero.1 e0 with h | h; exact h; exact False.elim (hdet h)
  · rcases Int.mul_eq_zero.1 e1 with h | h; exact h; exact False.elim (hdet h)
  · rcases Int.mul_eq_zero.1 e2 with h | h; exact h; exact False.elim (hdet h)

theorem alg5_lin_zero {K α β a0 a1 a2 a3 a4 w0 w1 w2 w3 w4 b0 b1 b2 b3 b4 x0 x1 x2 x3 x4 : Int}
    (ha : a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 = 0)
    (hw : w0 * x0 + w1 * x1 + w2 * x2 + w3 * x3 + w4 * x4 = 0)
    (hb : b0 * x0 + b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4 = 0) :
    (K * b0 - α * a0 - β * w0) * x0 + (K * b1 - α * a1 - β * w1) * x1 +
    (K * b2 - α * a2 - β * w2) * x2 + (K * b3 - α * a3 - β * w3) * x3 +
    (K * b4 - α * a4 - β * w4) * x4 = 0 := by
  have t0 : (K * b0 - α * a0 - β * w0) * x0 = K * (b0 * x0) - α * (a0 * x0) - β * (w0 * x0) := by grind
  have t1 : (K * b1 - α * a1 - β * w1) * x1 = K * (b1 * x1) - α * (a1 * x1) - β * (w1 * x1) := by grind
  have t2 : (K * b2 - α * a2 - β * w2) * x2 = K * (b2 * x2) - α * (a2 * x2) - β * (w2 * x2) := by grind
  have t3 : (K * b3 - α * a3 - β * w3) * x3 = K * (b3 * x3) - α * (a3 * x3) - β * (w3 * x3) := by grind
  have t4 : (K * b4 - α * a4 - β * w4) * x4 = K * (b4 * x4) - α * (a4 * x4) - β * (w4 * x4) := by grind
  rw [t0, t1, t2, t3, t4]
  have hK : K * (b0 * x0) + K * (b1 * x1) + K * (b2 * x2) + K * (b3 * x3) + K * (b4 * x4) = 0 := by
    rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add, hb, Int.mul_zero]
  have hA : α * (a0 * x0) + α * (a1 * x1) + α * (a2 * x2) + α * (a3 * x3) + α * (a4 * x4) = 0 := by
    rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add, ha, Int.mul_zero]
  have hW : β * (w0 * x0) + β * (w1 * x1) + β * (w2 * x2) + β * (w3 * x3) + β * (w4 * x4) = 0 := by
    rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add, hw, Int.mul_zero]
  omega

theorem ker5_span_det012 {v : Fin 5 → Int × Int × Int} {a w b : Fin 5 → Int}
    (hdet : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0)
    (hza : ZeroSum5_3D v a) (hzw : ZeroSum5_3D v w) (hzb : ZeroSum5_3D v b)
    (hw4 : w 4 = 0) :
    ∀ i : Fin 5,
      (a 4 * w 3) * b i = (b 4 * w 3) * a i + (a 4 * b 3 - b 4 * a 3) * w i := by
  let e : Fin 5 → Int := fun i =>
    (a 4 * w 3) * b i - (b 4 * w 3) * a i - (a 4 * b 3 - b 4 * a 3) * w i
  have he4 : e 4 = 0 := by dsimp [e]; rw [hw4]; grind
  have he3 : e 3 = 0 := by dsimp [e]; grind
  have hze_x : e 0 * (v 0).1 + e 1 * (v 1).1 + e 2 * (v 2).1 = 0 := by
    have hall := alg5_lin_zero (K := a 4 * w 3) (α := b 4 * w 3) (β := a 4 * b 3 - b 4 * a 3) hza.1 hzw.1 hzb.1
    change e 0 * (v 0).1 + e 1 * (v 1).1 + e 2 * (v 2).1 + e 3 * (v 3).1 + e 4 * (v 4).1 = 0 at hall
    rw [he3, he4, Int.zero_mul, Int.zero_mul] at hall; omega
  have hze_y : e 0 * (v 0).2.1 + e 1 * (v 1).2.1 + e 2 * (v 2).2.1 = 0 := by
    have hall := alg5_lin_zero (K := a 4 * w 3) (α := b 4 * w 3) (β := a 4 * b 3 - b 4 * a 3) hza.2.1 hzw.2.1 hzb.2.1
    change e 0 * (v 0).2.1 + e 1 * (v 1).2.1 + e 2 * (v 2).2.1 + e 3 * (v 3).2.1 + e 4 * (v 4).2.1 = 0 at hall
    rw [he3, he4, Int.zero_mul, Int.zero_mul] at hall; omega
  have hze_z : e 0 * (v 0).2.2 + e 1 * (v 1).2.2 + e 2 * (v 2).2.2 = 0 := by
    have hall := alg5_lin_zero (K := a 4 * w 3) (α := b 4 * w 3) (β := a 4 * b 3 - b 4 * a 3) hza.2.2 hzw.2.2 hzb.2.2
    change e 0 * (v 0).2.2 + e 1 * (v 1).2.2 + e 2 * (v 2).2.2 + e 3 * (v 3).2.2 + e 4 * (v 4).2.2 = 0 at hall
    rw [he3, he4, Int.zero_mul, Int.zero_mul] at hall; omega
  obtain ⟨he0, he1, he2⟩ := det3_kill_zero hdet hze_x hze_y hze_z
  intro i
  have hei : e i = 0 := by rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl <;> assumption
  dsimp [e] at hei; omega

theorem alg5_prop_zero {K α β ap wp g bi ai wi ri : Int}
    (h1 : K * bi = α * ai + β * wi) (h2 : 0 = α * ap + β * wp) (h3 : ap * wi - wp * ai = g * ri) :
    (K * ap) * bi = (β * g) * ri := by grind

theorem alg5_bez_step {M B u0 u1 u2 u3 u4 b0 b1 b2 b3 b4 r0 r1 r2 r3 r4 : Int}
    (h0 : M * b0 = B * r0) (h1 : M * b1 = B * r1) (h2 : M * b2 = B * r2)
    (h3 : M * b3 = B * r3) (h4 : M * b4 = B * r4)
    (hbez : u0 * r0 + u1 * r1 + u2 * r2 + u3 * r3 + u4 * r4 = 1) :
    M * (u0 * b0 + u1 * b1 + u2 * b2 + u3 * b3 + u4 * b4) = B := by
  have t0 : u0 * (M * b0) = u0 * (B * r0) := congrArg (u0 * ·) h0
  have t1 : u1 * (M * b1) = u1 * (B * r1) := congrArg (u1 * ·) h1
  have t2 : u2 * (M * b2) = u2 * (B * r2) := congrArg (u2 * ·) h2
  have t3 : u3 * (M * b3) = u3 * (B * r3) := congrArg (u3 * ·) h3
  have t4 : u4 * (M * b4) = u4 * (B * r4) := congrArg (u4 * ·) h4
  have hL : M * (u0 * b0 + u1 * b1 + u2 * b2 + u3 * b3 + u4 * b4) =
            u0 * (M * b0) + u1 * (M * b1) + u2 * (M * b2) + u3 * (M * b3) + u4 * (M * b4) := by grind
  have hR : B * (u0 * r0 + u1 * r1 + u2 * r2 + u3 * r3 + u4 * r4) =
            u0 * (B * r0) + u1 * (B * r1) + u2 * (B * r2) + u3 * (B * r3) + u4 * (B * r4) := by grind
  rw [hbez, Int.mul_one] at hR
  omega

theorem alg5_coprime_step {pd pu pv d u v c0 c1 c2 c3 c4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 s0 s1 s2 s3 s4 : Int}
    (hbez : pd * d + pu * u + pv * v = 1)
    (hs : c0 * s0 + c1 * s1 + c2 * s2 + c3 * s3 + c4 * s4 = 1)
    (e0 : d * a0 = u * r0 + v * s0) (e1 : d * a1 = u * r1 + v * s1)
    (e2 : d * a2 = u * r2 + v * s2) (e3 : d * a3 = u * r3 + v * s3)
    (e4 : d * a4 = u * r4 + v * s4) :
    (pd + pv * (c0 * a0 + c1 * a1 + c2 * a2 + c3 * a3 + c4 * a4)) * d +
    (pu - pv * (c0 * r0 + c1 * r1 + c2 * r2 + c3 * r3 + c4 * r4)) * u = 1 := by
  have t0 : c0 * (d * a0) = c0 * (u * r0) + c0 * (v * s0) := by rw [e0, Int.mul_add]
  have t1 : c1 * (d * a1) = c1 * (u * r1) + c1 * (v * s1) := by rw [e1, Int.mul_add]
  have t2 : c2 * (d * a2) = c2 * (u * r2) + c2 * (v * s2) := by rw [e2, Int.mul_add]
  have t3 : c3 * (d * a3) = c3 * (u * r3) + c3 * (v * s3) := by rw [e3, Int.mul_add]
  have t4 : c4 * (d * a4) = c4 * (u * r4) + c4 * (v * s4) := by rw [e4, Int.mul_add]
  let SA := c0 * a0 + c1 * a1 + c2 * a2 + c3 * a3 + c4 * a4
  let SR := c0 * r0 + c1 * r1 + c2 * r2 + c3 * r3 + c4 * r4
  have hA : d * SA = c0 * (d * a0) + c1 * (d * a1) + c2 * (d * a2) + c3 * (d * a3) + c4 * (d * a4) := by dsimp [SA]; grind
  have hR : u * SR = c0 * (u * r0) + c1 * (u * r1) + c2 * (u * r2) + c3 * (u * r3) + c4 * (u * r4) := by dsimp [SR]; grind
  have hS : v = c0 * (v * s0) + c1 * (v * s1) + c2 * (v * s2) + c3 * (v * s3) + c4 * (v * s4) := by
    have : v * (c0 * s0 + c1 * s1 + c2 * s2 + c3 * s3 + c4 * s4) =
           c0 * (v * s0) + c1 * (v * s1) + c2 * (v * s2) + c3 * (v * s3) + c4 * (v * s4) := by grind
    rw [hs, Int.mul_one] at this; exact this
  have hrel : d * SA = u * SR + v := by omega
  change (pd + pv * SA) * d + (pu - pv * SR) * u = 1
  have : (pd + pv * SA) * d + (pu - pv * SR) * u = pd * d + pu * u + pv * (d * SA - u * SR) := by grind
  rw [this, show d * SA - u * SR = v by omega, hbez]

theorem fin5_two_other (p q : Fin 5) (hpq : p ≠ q) :
    ∃ i1 i2 : Fin 5, i1 ≠ i2 ∧ i1 ≠ p ∧ i1 ≠ q ∧ i2 ≠ p ∧ i2 ≠ q := by
  rcases fin5_elim p with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_elim q with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; exact hpq rfl)
    | exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩

theorem rank3_min5_det012_lt_ceiling {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    {v : Fin 5 → Int × Int × Int} {a : Fin 5 → Int}
    (hb : ∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2)
    (hinj : ∀ i j, i ≠ j → v i ≠ v j)
    (ha : ∀ i, 0 < a i)
    (hz : ZeroSum5_3D v a)
    (hmin : Minimal5_3D v a)
    (hdet : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0) :
    sum5 a ≤ Ceiling3D m1 m2 m3 - 1 := by
  have hnz : ∀ i, v i ≠ (0, 0, 0) := by
    intro i h0
    let b : Fin 5 → Int := fun t => if t = i then 1 else 0
    have hb_bnd : ∀ t, 0 ≤ b t ∧ b t ≤ a t := fun t => by
      dsimp [b]; by_cases ht : t = i
      · subst ht; have := ha t; simp; omega
      · have := ha t; simp [ht]; omega
    have hb_pos : 0 < sum5 b := by dsimp [b]; rw [sum5_ite1]; omega
    have hb_z : ZeroSum5_3D v b := by
      have ex : (v i).1 = 0 := by rw [h0]
      have ey : (v i).2.1 = 0 := by rw [h0]
      have ez : (v i).2.2 = 0 := by rw [h0]
      refine ⟨?_, ?_, ?_⟩
      · rw [sum5_eq_single (f := fun t => b t * (v t).1) (i := i) (fun t ht => by dsimp [b]; simp [ht]),
            show b i = 1 by dsimp [b]; simp, ex]; omega
      · rw [sum5_eq_single (f := fun t => b t * (v t).2.1) (i := i) (fun t ht => by dsimp [b]; simp [ht]),
            show b i = 1 by dsimp [b]; simp, ey]; omega
      · rw [sum5_eq_single (f := fun t => b t * (v t).2.2) (i := i) (fun t ht => by dsimp [b]; simp [ht]),
            show b i = 1 by dsimp [b]; simp, ez]; omega
    have heq := hmin b hb_bnd hb_pos hb_z
    -- Pick any j ≠ i: b j = 0 = a j contradicts ha j!
    by_cases hi0 : i = 0
    · have := heq 1; dsimp [b] at this; subst hi0; simp at this; have := ha 1; omega
    · have := heq 0; dsimp [b] at this; simp [Ne.symm hi0] at this; have := ha 0; omega
  -- Explicit second kernel vector w supported on {0, 1, 2, 3} with w 3 = -det3 ≠ 0, w 4 = 0!
  let w : Fin 5 → Int
    | ⟨0, _⟩ => det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨1, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨2, _⟩ => det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨3, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2
    | ⟨4, _⟩ => 0
  have hw4 : w 4 = 0 := rfl
  have hw3 : w 3 ≠ 0 := by dsimp [w]; omega
  have hzw : ZeroSum5_3D v w := by
    obtain ⟨cx, cy, cz⟩ := cramer4_3d (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2
                                     (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    refine ⟨?_, ?_, ?_⟩
    · dsimp [sum5, w]; omega
    · dsimp [sum5, w]; omega
    · dsimp [sum5, w]; omega
  have hne_ratio : ∃ i j : Fin 5, w i * a j ≠ w j * a i := by
    refine ⟨3, 4, ?_⟩
    rw [hw4, Int.zero_mul]
    intro h0
    rcases Int.mul_eq_zero.1 h0 with h | h
    · exact hw3 h
    · have := ha 4; omega
  obtain ⟨p, q, hpq, hlt_pq, hp_min, hq_max⟩ := min_max_ratio5_fin ha hne_ratio
  let y : Fin 5 → Int := fun i => a p * w i - w p * a i
  let z : Fin 5 → Int := fun i => w q * a i - a q * w i
  have hy_nn : ∀ i, 0 ≤ y i := fun i => by dsimp [y]; have := hp_min i; grind
  have hz_nn : ∀ i, 0 ≤ z i := fun i => by dsimp [z]; have := hq_max i; grind
  have hyp : y p = 0 := by dsimp [y]; grind
  have hzq : z q = 0 := by dsimp [z]; grind
  have hyq : 0 < y q := by dsimp [y]; grind
  have hzp : 0 < z p := by dsimp [z]; grind
  have hy_pos : 0 < sum5 y := by
    have h0 := hy_nn 0; have h1 := hy_nn 1; have h2 := hy_nn 2; have h3 := hy_nn 3; have h4 := hy_nn 4
    dsimp [sum5]
    rcases fin5_elim q with rfl | rfl | rfl | rfl | rfl <;> omega
  have hz_pos : 0 < sum5 z := by
    have h0 := hz_nn 0; have h1 := hz_nn 1; have h2 := hz_nn 2; have h3 := hz_nn 3; have h4 := hz_nn 4
    dsimp [sum5]
    rcases fin5_elim p with rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨g1, r, u1, hg1, hr_nn, hy_eq, hbez_r⟩ := int_prim5 hy_nn hy_pos
  obtain ⟨g2, s, u2, hg2, hs_nn, hz_eq, hbez_s⟩ := int_prim5 hz_nn hz_pos
  have hrp : r p = 0 := by
    have := hy_eq p; rw [hyp] at this
    rcases Int.mul_eq_zero.1 this.symm with h | h <;> omega
  have hsq : s q = 0 := by
    have := hz_eq q; rw [hzq] at this
    rcases Int.mul_eq_zero.1 this.symm with h | h <;> omega
  have hrq : 0 < r q := Int.pos_of_mul_pos_right (show 0 < g1 * r q by rw [← hy_eq q]; exact hyq) hg1
  have hsp : 0 < s p := Int.pos_of_mul_pos_right (show 0 < g2 * s p by rw [← hz_eq p]; exact hzp) hg2
  have hzr : ZeroSum5_3D v r := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 : g1 * sum5 (fun i => r i * (v i).1) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g1 * (r i * (v i).1)) =
                   a p * sum5 (fun i => w i * (v i).1) - w p * sum5 (fun i => a i * (v i).1) := by
          dsimp [sum5]
          have e0 := hy_eq 0; have e1 := hy_eq 1; have e2 := hy_eq 2; have e3 := hy_eq 3; have e4 := hy_eq 4
          dsimp [y] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hzw.1, hz.1]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
    · have h1 : g1 * sum5 (fun i => r i * (v i).2.1) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g1 * (r i * (v i).2.1)) =
                   a p * sum5 (fun i => w i * (v i).2.1) - w p * sum5 (fun i => a i * (v i).2.1) := by
          dsimp [sum5]
          have e0 := hy_eq 0; have e1 := hy_eq 1; have e2 := hy_eq 2; have e3 := hy_eq 3; have e4 := hy_eq 4
          dsimp [y] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hzw.2.1, hz.2.1]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
    · have h1 : g1 * sum5 (fun i => r i * (v i).2.2) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g1 * (r i * (v i).2.2)) =
                   a p * sum5 (fun i => w i * (v i).2.2) - w p * sum5 (fun i => a i * (v i).2.2) := by
          dsimp [sum5]
          have e0 := hy_eq 0; have e1 := hy_eq 1; have e2 := hy_eq 2; have e3 := hy_eq 3; have e4 := hy_eq 4
          dsimp [y] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hzw.2.2, hz.2.2]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
  have hzs : ZeroSum5_3D v s := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 : g2 * sum5 (fun i => s i * (v i).1) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g2 * (s i * (v i).1)) =
                   w q * sum5 (fun i => a i * (v i).1) - a q * sum5 (fun i => w i * (v i).1) := by
          dsimp [sum5]
          have e0 := hz_eq 0; have e1 := hz_eq 1; have e2 := hz_eq 2; have e3 := hz_eq 3; have e4 := hz_eq 4
          dsimp [z] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hz.1, hzw.1]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
    · have h1 : g2 * sum5 (fun i => s i * (v i).2.1) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g2 * (s i * (v i).2.1)) =
                   w q * sum5 (fun i => a i * (v i).2.1) - a q * sum5 (fun i => w i * (v i).2.1) := by
          dsimp [sum5]
          have e0 := hz_eq 0; have e1 := hz_eq 1; have e2 := hz_eq 2; have e3 := hz_eq 3; have e4 := hz_eq 4
          dsimp [z] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hz.2.1, hzw.2.1]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
    · have h1 : g2 * sum5 (fun i => s i * (v i).2.2) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g2 * (s i * (v i).2.2)) =
                   w q * sum5 (fun i => a i * (v i).2.2) - a q * sum5 (fun i => w i * (v i).2.2) := by
          dsimp [sum5]
          have e0 := hz_eq 0; have e1 := hz_eq 1; have e2 := hz_eq 2; have e3 := hz_eq 3; have e4 := hz_eq 4
          dsimp [z] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hz.2.2, hzw.2.2]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
  -- Minimality of r and s via ker5_span_det012!
  have hmin_r : Minimal5_3D v r := by
    intro b hb_bnd hb_pos hzb
    have hbp : b p = 0 := by have := hb_bnd p; omega
    have hspan := ker5_span_det012 hdet hz hzw hzb hw4
    have hspan_p := hspan p; rw [hbp, Int.mul_zero] at hspan_p
    let M := (a 4 * w 3) * a p
    let B := (a 4 * b 3 - b 4 * a 3) * g1
    have hMne : M ≠ 0 := by
      dsimp [M]; intro h0
      rcases Int.mul_eq_zero.1 h0 with h1 | h1
      · rcases Int.mul_eq_zero.1 h1 with h2 | h2
        · have := ha 4; omega
        · exact hw3 h2
      · have := ha p; omega
    have hprop : ∀ i, M * b i = B * r i := fun i =>
      alg5_prop_zero (hspan i) hspan_p (hy_eq i)
    let t := sum5 (fun i => u1 i * b i)
    have hMt : M * t = B :=
      alg5_bez_step (hprop 0) (hprop 1) (hprop 2) (hprop 3) (hprop 4) hbez_r
    have hbt : ∀ i, b i = t * r i := fun i => by
      have h0 := alg_mul_eq_of_Mt (hprop i) hMt
      rcases Int.mul_eq_zero.1 h0 with h | h
      · exact False.elim (hMne h)
      · omega
    have hbq_eq : b q = t * r q := hbt q
    have hsum_eq : sum5 b = t * sum5 r := by
      rw [sum5_congr hbt, sum5_mul]
    have hsum_r_pos : 0 < sum5 r := Int.pos_of_mul_pos_right (show 0 < g1 * sum5 r by
      rw [← sum5_mul, sum5_congr (fun i => (hy_eq i).symm)]; exact hy_pos) hg1
    have ht_pos : 0 < t := Int.pos_of_mul_pos_left (show 0 < t * sum5 r by omega) hsum_r_pos
    have ht_le : t ≤ 1 := by
      by_cases h2 : 2 ≤ t
      · have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ r q by omega)
        have := (hb_bnd q).2; omega
      · omega
    have ht1 : t = 1 := by omega
    intro i; rw [hbt i, ht1, Int.one_mul]
  have hmin_s : Minimal5_3D v s := by
    intro b hb_bnd hb_pos hzb
    have hbq : b q = 0 := by have := hb_bnd q; omega
    have hspan := ker5_span_det012 hdet hz hzw hzb hw4
    have hspan_q := hspan q; rw [hbq, Int.mul_zero] at hspan_q
    let M := (a 4 * w 3) * a q
    let B := -(a 4 * b 3 - b 4 * a 3) * g2
    have hMne : M ≠ 0 := by
      dsimp [M]; intro h0
      rcases Int.mul_eq_zero.1 h0 with h1 | h1
      · rcases Int.mul_eq_zero.1 h1 with h2 | h2
        · have := ha 4; omega
        · exact hw3 h2
      · have := ha q; omega
    have hprop : ∀ i, M * b i = B * s i := fun i => by
      have h3 : a q * w i - w q * a i = -(g2 * s i) := by have := hz_eq i; dsimp [z] at this; omega
      have h1 := hspan i
      dsimp [M, B]; clear hmin hmin_r; grind
    let t := sum5 (fun i => u2 i * b i)
    have hMt : M * t = B :=
      alg5_bez_step (hprop 0) (hprop 1) (hprop 2) (hprop 3) (hprop 4) hbez_s
    have hbt : ∀ i, b i = t * s i := fun i => by
      have h0 := alg_mul_eq_of_Mt (hprop i) hMt
      rcases Int.mul_eq_zero.1 h0 with h | h
      · exact False.elim (hMne h)
      · omega
    have hsum_eq : sum5 b = t * sum5 s := by
      rw [sum5_congr hbt, sum5_mul]
    have hsum_s_pos : 0 < sum5 s := Int.pos_of_mul_pos_right (show 0 < g2 * sum5 s by
      rw [← sum5_mul, sum5_congr (fun i => (hz_eq i).symm)]; exact hz_pos) hg2
    have ht_pos : 0 < t := Int.pos_of_mul_pos_left (show 0 < t * sum5 s by omega) hsum_s_pos
    have ht_le : t ≤ 1 := by
      by_cases h2 : 2 ≤ t
      · have hbp_eq : b p = t * s p := hbt p
        have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ s p by omega)
        have := (hb_bnd p).2; omega
      · omega
    have ht1 : t = 1 := by omega
    intro i; rw [hbt i, ht1, Int.one_mul]
  -- Primitive cone decomposition d * a = u * r + v' * s with u + v' ≤ d via int_cone_pigeonhole!
  let G := w q * a p - w p * a q
  let A1 := a q * g1
  let A2 := a p * g2
  have hG_pos : 0 < G := by dsimp [G]; omega
  have hA1_pos : 0 < A1 := Int.mul_pos (ha q) hg1
  have hA2_pos : 0 < A2 := Int.mul_pos (ha p) hg2
  obtain ⟨gd, d, u, vv, pd, pu, pv, hgd, hd, hu, hvv, hGeq, hA1eq, hA2eq, hbez_duv⟩ :=
    int_prim3 hG_pos hA1_pos hA2_pos
  have hdecomp : ∀ i, d * a i = u * r i + vv * s i := fun i => by
    have hstep := alg_decomp_step hGeq hA1eq hA2eq (hy_eq i) (hz_eq i)
    rcases Int.mul_eq_zero.1 hstep with h | h <;> omega
  have hcop_u : Int.gcd u d = 1 := by
    refine (int_gcd_eq_one_iff u d).2 ?_
    have hstep := alg5_coprime_step hbez_duv hbez_s
      (hdecomp 0) (hdecomp 1) (hdecomp 2) (hdecomp 3) (hdecomp 4)
    exact ⟨pu - pv * sum5 (fun i => u2 i * r i),
           pd + pv * sum5 (fun i => u2 i * a i), by dsimp [sum5]; omega⟩
  have hcop_v : Int.gcd vv d = 1 := by
    refine (int_gcd_eq_one_iff vv d).2 ?_
    have hbez_swap : pd * d + pv * vv + pu * u = 1 := by omega
    have hd_swap : ∀ i, d * a i = vv * s i + u * r i := fun i => by have := hdecomp i; omega
    have hstep := alg5_coprime_step hbez_swap hbez_r
      (hd_swap 0) (hd_swap 1) (hd_swap 2) (hd_swap 3) (hd_swap 4)
    exact ⟨pv - pu * sum5 (fun i => u1 i * s i),
           pd + pu * sum5 (fun i => u1 i * a i), by dsimp [sum5]; omega⟩
  have huv_le_d : u + vv ≤ d := by
    by_cases hgt : d < u + vv
    · exfalso
      have hd2 : 2 ≤ d := by
        by_cases hd1 : d = 1
        · subst hd1
          -- If d = 1, then a = u*r + vv*s with u ≥ 1, vv ≥ 1, so r ≤ a and r p = 0 < a p contradicts Minimal5_3D!
          have hr_le : ∀ i, 0 ≤ r i ∧ r i ≤ a i := fun i => by
            have e := hdecomp i; rw [Int.one_mul] at e
            have h1 := Int.mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (hr_nn i)
            rw [Int.one_mul] at h1
            have h2 := Int.mul_nonneg (by omega : 0 ≤ vv) (hs_nn i)
            exact ⟨hr_nn i, by omega⟩
          have hsum_r_pos : 0 < sum5 r := Int.pos_of_mul_pos_right (show 0 < g1 * sum5 r by
            rw [← sum5_mul, sum5_congr (fun i => (hy_eq i).symm)]; exact hy_pos) hg1
          have heq := hmin r hr_le hsum_r_pos hzr p
          have := ha p; omega
        · omega
      have h_no_le : u < d ∧ vv < d := by
        constructor
        · by_cases hdu : d ≤ u
          · exfalso
            have hr_le : ∀ i, 0 ≤ r i ∧ r i ≤ a i := fun i => by
              have e := hdecomp i
              have h1 := Int.mul_le_mul_of_nonneg_right hdu (hr_nn i)
              have h2 := Int.mul_nonneg (by omega : 0 ≤ vv) (hs_nn i)
              have hle_mul : d * r i ≤ d * a i := by omega
              have hle : r i ≤ a i := by
                by_cases hlt : a i < r i
                · have := Int.mul_lt_mul_of_pos_left hlt hd; omega
                · omega
              exact ⟨hr_nn i, hle⟩
            have hsum_r_pos : 0 < sum5 r := Int.pos_of_mul_pos_right (show 0 < g1 * sum5 r by
              rw [← sum5_mul, sum5_congr (fun i => (hy_eq i).symm)]; exact hy_pos) hg1
            have heq := hmin r hr_le hsum_r_pos hzr p
            have := ha p; omega
          · omega
        · by_cases hdv : d ≤ vv
          · exfalso
            have hs_le : ∀ i, 0 ≤ s i ∧ s i ≤ a i := fun i => by
              have e := hdecomp i
              have h1 := Int.mul_le_mul_of_nonneg_right hdv (hs_nn i)
              have h2 := Int.mul_nonneg (by omega : 0 ≤ u) (hr_nn i)
              have hle_mul : d * s i ≤ d * a i := by omega
              have hle : s i ≤ a i := by
                by_cases hlt : a i < s i
                · have := Int.mul_lt_mul_of_pos_left hlt hd; omega
                · omega
              exact ⟨hs_nn i, hle⟩
            have hsum_s_pos : 0 < sum5 s := Int.pos_of_mul_pos_right (show 0 < g2 * sum5 s by
              rw [← sum5_mul, sum5_congr (fun i => (hz_eq i).symm)]; exact hz_pos) hg2
            have heq := hmin s hs_le hsum_s_pos hzs q
            have := ha q; omega
          · omega
      obtain ⟨k, qu, qv, u', v', _, _, hu'_pos, hu'_lt, hv'_pos, hv'_lt, hku, hkv⟩ :=
        int_cone_pigeonhole hd2 hu h_no_le.1 hvv h_no_le.2 hcop_u hcop_v hgt
      let b : Fin 5 → Int := fun i => k * a i - qu * r i - qv * s i
      have hdb : ∀ i, d * b i = u' * r i + v' * s i := fun i =>
        alg_cone_b_step (hdecomp i) hku hkv
      have hb_bnd : ∀ i, 0 ≤ b i ∧ b i ≤ a i := fun i => by
        have h1 := hdb i; have h2 := hdecomp i
        have hnn : 0 ≤ d * b i := by
          have p1 := Int.mul_nonneg (by omega : 0 ≤ u') (hr_nn i)
          have p2 := Int.mul_nonneg (by omega : 0 ≤ v') (hs_nn i)
          omega
        have hle_m : d * b i ≤ d * a i := by
          have p1 := Int.mul_le_mul_of_nonneg_right (show u' ≤ u by omega) (hr_nn i)
          have p2 := Int.mul_le_mul_of_nonneg_right (show v' ≤ vv by omega) (hs_nn i)
          omega
        constructor
        · by_cases hneg : b i < 0
          · have := Int.mul_neg_of_pos_of_neg hd hneg; omega
          · omega
        · by_cases hgt' : a i < b i
          · have := Int.mul_lt_mul_of_pos_left hgt' hd; omega
          · omega
      have hbp_pos : 0 < b p := by
        have h1 := hdb p; rw [hrp, Int.mul_zero, Int.zero_add] at h1
        have hpos' := Int.mul_pos hv'_pos hsp
        exact Int.pos_of_mul_pos_right (show 0 < d * b p by omega) hd
      have hbp_lt : b p < a p := by
        have h1 := hdb p; have h2 := hdecomp p
        rw [hrp, Int.mul_zero, Int.zero_add] at h1 h2
        have hlt' := Int.mul_lt_mul_of_pos_right hv'_lt hsp
        by_cases hge : a p ≤ b p
        · have := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ d); omega
        · omega
      have hb_pos : 0 < sum5 b := by
        have b0 := (hb_bnd 0).1; have b1 := (hb_bnd 1).1; have b2 := (hb_bnd 2).1
        have b3 := (hb_bnd 3).1; have b4 := (hb_bnd 4).1
        dsimp [sum5]
        rcases fin5_elim p with rfl | rfl | rfl | rfl | rfl <;> omega
      have hb_z : ZeroSum5_3D v b := by
        have step : ∀ (x : Fin 5 → Int),
            sum5 (fun i => r i * x i) = 0 → sum5 (fun i => s i * x i) = 0 →
            sum5 (fun i => b i * x i) = 0 := fun x hr0 hs0 => by
          have h1 : d * sum5 (fun i => b i * x i) = 0 := by
            rw [← sum5_mul]
            have hc : ∀ i, d * (b i * x i) = u' * (r i * x i) + v' * (s i * x i) := fun i => by
              have ei := hdb i
              have hL : d * (b i * x i) = (d * b i) * x i := (Int.mul_assoc d (b i) (x i)).symm
              rw [hL, ei, Int.add_mul, Int.mul_assoc, Int.mul_assoc]
            rw [sum5_congr hc, sum5_add, sum5_mul, sum5_mul, hr0, hs0]; omega
          rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
        exact ⟨step (fun i => (v i).1) hzr.1 hzs.1,
               step (fun i => (v i).2.1) hzr.2.1 hzs.2.1,
               step (fun i => (v i).2.2) hzr.2.2 hzs.2.2⟩
      have heq := hmin b hb_bnd hb_pos hb_z p
      omega
    · omega
  -- Apply sub_minimal_5_3d_bound to r and s + Chiral 2-vertex rigidity!
  have hsum_r_pos : 0 < sum5 r := Int.pos_of_mul_pos_right (show 0 < g1 * sum5 r by
    rw [← sum5_mul, sum5_congr (fun i => (hy_eq i).symm)]; exact hy_pos) hg1
  have hsum_s_pos : 0 < sum5 s := Int.pos_of_mul_pos_right (show 0 < g2 * sum5 s by
    rw [← sum5_mul, sum5_congr (fun i => (hz_eq i).symm)]; exact hz_pos) hg2
  obtain ⟨hr_le, hr_eq⟩ := sub_minimal_5_3d_bound hm1 hm2 hm3 hb hinj hnz hr_nn hsum_r_pos hzr hmin_r hrp
  obtain ⟨hs_le, hs_eq⟩ := sub_minimal_5_3d_bound hm1 hm2 hm3 hb hinj hnz hs_nn hsum_s_pos hzs hmin_s hsq
  have hnot_both : ¬ (sum5 r = Ceiling3D m1 m2 m3 ∧ sum5 s = Ceiling3D m1 m2 m3) := by
    rintro ⟨her, hes⟩
    obtain ⟨vC, vX, vY, vZ, ht1, hm_r⟩ := hr_eq her
    obtain ⟨wC, wX, wY, wZ, ht2, hm_s⟩ := hs_eq hes
    obtain ⟨i1, i2, h12, h1p, h1q, h2p, h2q⟩ := fin5_two_other p q hpq
    obtain ⟨eC, eX, eY, eZ⟩ := two_chiral_sharing_two_eq hm1 (by omega) (by omega)
      (hinj i1 i2 h12) ht1 ht2 (hm_r i1 h1p) (hm_s i1 h1q) (hm_r i2 h2p) (hm_s i2 h2q)
    subst eC; subst eX; subst eY; subst eZ
    exact pigeonhole_5_in_4 hinj (fun i => by
      by_cases hip : i = p
      · subst hip; exact hm_s i hpq
      · exact hm_r i hip)
  have hsum_decomp : d * sum5 a = u * sum5 r + vv * sum5 s := by
    rw [← sum5_mul, ← sum5_mul, ← sum5_mul, ← sum5_add]
    exact sum5_congr hdecomp
  have hC_pos : 0 < Ceiling3D m1 m2 m3 := by
    have := four_m3_lt_ceiling hm1 hm2 hm3; omega
  have hlt_mul : d * sum5 a < d * Ceiling3D m1 m2 m3 := by
    have huv_C : (u + vv) * Ceiling3D m1 m2 m3 ≤ d * Ceiling3D m1 m2 m3 :=
      Int.mul_le_mul_of_nonneg_right huv_le_d (by omega)
    have hsplit : (u + vv) * Ceiling3D m1 m2 m3 = u * Ceiling3D m1 m2 m3 + vv * Ceiling3D m1 m2 m3 :=
      Int.add_mul u vv _
    by_cases her : sum5 r = Ceiling3D m1 m2 m3
    · have hes : sum5 s < Ceiling3D m1 m2 m3 := by
        by_cases h : sum5 s = Ceiling3D m1 m2 m3
        · exact False.elim (hnot_both ⟨her, h⟩)
        · omega
      have h1 := Int.mul_lt_mul_of_pos_left hes hvv
      rw [her] at hsum_decomp; omega
    · have her' : sum5 r < Ceiling3D m1 m2 m3 := by omega
      have h1 := Int.mul_lt_mul_of_pos_left her' hu
      have h2 := Int.mul_le_mul_of_nonneg_left hs_le (by omega : 0 ≤ vv)
      omega
  by_cases hge : Ceiling3D m1 m2 m3 ≤ sum5 a
  · have := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ d); omega
  · omega

/-- Main Theorem 3A (3D Support-5 Rank-3 Wall Collapse):
    For ALL centered 3D boxes `2 ≤ m1 ≤ m2 ≤ m3`, EVERY minimal rank-3 support-5 zero-sum sequence
    has length STRICTLY below the 3D ceiling: `L ≤ 8*m1*m2*m3 + (2*m1 - 1)*(2*m2 - 1)*(2*m3 - 1) - 1`. -/
theorem box3d_rank3_support5_lt_ceiling {m1 m2 m3 L : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (h5 : MinZeroSum5_3D_Rank3 m1 m2 m3 L) :
    L ≤ Ceiling3D m1 m2 m3 - 1 := by
  rcases h5 with ⟨v, a, hb, hinj, ha, hLeq, hz, hmin, i, j, k, hdet⟩
  have hij : i ≠ j := by
    intro h; subst h; apply hdet; dsimp [det3]; grind
  have hik : i ≠ k := by
    intro h; subst h; apply hdet; dsimp [det3]; grind
  have hjk : j ≠ k := by
    intro h; subst h; apply hdet; dsimp [det3]; grind
  -- Step 1: swap i to 0
  let v1 := fun t => v (swap5 0 i t)
  let a1 := fun t => a (swap5 0 i t)
  let j1 := swap5 0 i j
  let k1 := swap5 0 i k
  have hv1_0 : v1 0 = v i := by dsimp [v1]; rw [(swap5_self 0 i).1]
  have hv1_j1 : v1 j1 = v j := by dsimp [v1, j1]; rw [swap5_invol]
  have hv1_k1 : v1 k1 = v k := by dsimp [v1, k1]; rw [swap5_invol]
  have hj1_ne0 : j1 ≠ 0 := by
    intro h; exact hij (swap5_inj (h.trans (swap5_self 0 i).2.symm)).symm
  have hk1_ne0 : k1 ≠ 0 := by
    intro h; exact hik (swap5_inj (h.trans (swap5_self 0 i).2.symm)).symm
  have hj1k1 : j1 ≠ k1 := fun h => hjk (swap5_inj h)
  -- Step 2: swap j1 to 1 (fixing 0 since j1 ≠ 0!)
  let v2 := fun t => v1 (swap5 1 j1 t)
  let a2 := fun t => a1 (swap5 1 j1 t)
  let k2 := swap5 1 j1 k1
  have hv2_0 : v2 0 = v i := by
    dsimp only [v2]; rw [swap5_other (by decide) hj1_ne0.symm]; exact hv1_0
  have hv2_1 : v2 1 = v j := by
    dsimp only [v2]; rw [(swap5_self 1 j1).1]; exact hv1_j1
  have hv2_k2 : v2 k2 = v k := by
    dsimp only [v2, k2]; rw [swap5_invol]; exact hv1_k1
  have hk2_ne0 : k2 ≠ 0 := by
    by_cases h1 : k1 = 1
    · dsimp only [k2]; rw [h1, (swap5_self 1 j1).1]; exact hj1_ne0
    · by_cases h2 : k1 = j1
      · exact False.elim (hj1k1 h2.symm)
      · dsimp only [k2]; rw [swap5_other h1 h2]; exact hk1_ne0
  have hk2_ne1 : k2 ≠ 1 := by
    intro h
    have := swap5_inj (h.trans (swap5_self 1 j1).2.symm)
    exact hj1k1 this.symm
  -- Step 3: swap k2 to 2 (fixing 0 and 1 since k2 ≠ 0 and k2 ≠ 1!)
  let v3 := fun t => v2 (swap5 2 k2 t)
  let a3 := fun t => a2 (swap5 2 k2 t)
  have hv3_0 : v3 0 = v i := by
    dsimp only [v3]; rw [swap5_other (by decide) hk2_ne0.symm]; exact hv2_0
  have hv3_1 : v3 1 = v j := by
    dsimp only [v3]; rw [swap5_other (by decide) hk2_ne1.symm]; exact hv2_1
  have hv3_2 : v3 2 = v k := by
    dsimp only [v3]; rw [(swap5_self 2 k2).1]; exact hv2_k2
  have hdet3 : det3 (v3 0).1 (v3 0).2.1 (v3 0).2.2 (v3 1).1 (v3 1).2.1 (v3 1).2.2
                    (v3 2).1 (v3 2).2.1 (v3 2).2.2 ≠ 0 := by
    rw [hv3_0, hv3_1, hv3_2]; exact hdet
  have hsum_eq : sum5 a3 = sum5 a := by
    have e3 : sum5 a3 = sum5 a2 := sum5_swap 2 k2 a2
    have e2 : sum5 a2 = sum5 a1 := sum5_swap 1 j1 a1
    have e1 : sum5 a1 = sum5 a := sum5_swap 0 i a
    omega
  have hb3 : ∀ t, InBox3 m1 m2 m3 (v3 t).1 (v3 t).2.1 (v3 t).2.2 := fun t => hb _
  have hinj3 : ∀ t1 t2, t1 ≠ t2 → v3 t1 ≠ v3 t2 := fun t1 t2 hne =>
    hinj _ _ (fun h => hne (swap5_inj (swap5_inj (swap5_inj h))))
  have ha3 : ∀ t, 0 < a3 t := fun t => ha _
  have hz3 : ZeroSum5_3D v3 a3 := zeroSum5_swap 2 k2 (zeroSum5_swap 1 j1 (zeroSum5_swap 0 i hz))
  have hmin3 : Minimal5_3D v3 a3 := minimal5_swap 2 k2 (minimal5_swap 1 j1 (minimal5_swap 0 i hmin))
  have hres := rank3_min5_det012_lt_ceiling hm1 hm2 hm3 hb3 hinj3 ha3 hz3 hmin3 hdet3
  omega

/-! ## Section 5.5: Explicit Triple-Contraction Witness of Length `Ceiling3D - 2` -/

theorem chiralPlus_minZeroSum5_rank3 {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hgcd : Int.gcd (4 * m2 * m3 - 2 * m3 + 1) (4 * m3 * m1 - 2 * m1 + 1) = 1) :
    MinZeroSum5_3D_Rank3 m1 m2 m3 (Ceiling3D m1 m2 m3 - 2) := by
  obtain ⟨haC, haX, haY, haZ, hsum, hbC, hbX, hbY, hbZ, hne1, hne2, hne3, hne4, hne5, hne6, hz4, hmin4⟩ :=
    chiralPlus_minZeroSum4_3D hm1 hm2 hm3 hgcd
  let vC : Int × Int × Int := (-m1, m2, -m3)
  let vX : Int × Int × Int := (m1 - 1, m2, m3)
  let vY : Int × Int × Int := (m1, -(m2 - 1), -m3)
  let vZ : Int × Int × Int := (-m1, -m2, m3 - 1)
  let v5 : Int × Int × Int := (m1 - 1, -(m2 - 1), m3 - 1)
  let aC := chiralDC m1 m2 m3
  let aX := chiralDX m1 m2 m3
  let aY := chiralDY m1 m2 m3
  let aZ := chiralDZ m1 m2 m3
  let v : Fin 5 → Int × Int × Int
    | ⟨0, _⟩ => vC
    | ⟨1, _⟩ => vX
    | ⟨2, _⟩ => vY
    | ⟨3, _⟩ => vZ
    | ⟨4, _⟩ => v5
  let a : Fin 5 → Int
    | ⟨0, _⟩ => aC
    | ⟨1, _⟩ => aX - 1
    | ⟨2, _⟩ => aY - 1
    | ⟨3, _⟩ => aZ - 1
    | ⟨4, _⟩ => 1
  have hb5 : InBox3 m1 m2 m3 v5.1 v5.2.1 v5.2.2 := by
    dsimp [v5]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hneC5 : vC ≠ v5 := by intro h; have := congrArg Prod.fst h; dsimp [vC, v5] at this; omega
  have hneX5 : vX ≠ v5 := by intro h; have := congrArg (fun p => p.2.1) h; dsimp [vX, v5] at this; omega
  have hneY5 : vY ≠ v5 := by intro h; have := congrArg Prod.fst h; dsimp [vY, v5] at this; omega
  have hneZ5 : vZ ≠ v5 := by intro h; have := congrArg Prod.fst h; dsimp [vZ, v5] at this; omega
  refine ⟨v, a, ?_, ?_, ?_, ?_, ?_, ?_, 0, 1, 2, ?_⟩
  · intro i; rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro i j hij
    rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_elim j with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; exact hij rfl)
      | exact hne1 | exact hne1.symm | exact hne2 | exact hne2.symm
      | exact hne3 | exact hne3.symm | exact hne4 | exact hne4.symm
      | exact hne5 | exact hne5.symm | exact hne6 | exact hne6.symm
      | exact hneC5 | exact hneC5.symm | exact hneX5 | exact hneX5.symm
      | exact hneY5 | exact hneY5.symm | exact hneZ5 | exact hneZ5.symm
  · intro i; rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl <;> (dsimp [a]; omega)
  · dsimp [sum5, a]; omega
  · refine ⟨?_, ?_, ?_⟩
    · dsimp [sum5, v, a, vC, vX, vY, vZ, v5]; have h := hz4.1; grind
    · dsimp [sum5, v, a, vC, vX, vY, vZ, v5]; have h := hz4.2.1; grind
    · dsimp [sum5, v, a, vC, vX, vY, vZ, v5]; have h := hz4.2.2; grind
  · intro b hb_bnd hb_pos hzb
    have h0 := hb_bnd 0; have h1 := hb_bnd 1; have h2 := hb_bnd 2; have h3 := hb_bnd 3; have h4 := hb_bnd 4
    dsimp [a] at h0 h1 h2 h3 h4
    have hzb4 : ZeroSum4_3D vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2
                            (b 0) (b 1 + b 4) (b 2 + b 4) (b 3 + b 4) := by
      refine ⟨?_, ?_, ?_⟩
      · have h := hzb.1; dsimp [sum5, v, vC, vX, vY, vZ, v5] at h ⊢; clear hmin4; grind
      · have h := hzb.2.1; dsimp [sum5, v, vC, vX, vY, vZ, v5] at h ⊢; clear hmin4; grind
      · have h := hzb.2.2; dsimp [sum5, v, vC, vX, vY, vZ, v5] at h ⊢; clear hmin4; grind
    have hsum4_pos : 0 < b 0 + (b 1 + b 4) + (b 2 + b 4) + (b 3 + b 4) := by
      dsimp [sum5] at hb_pos; omega
    obtain ⟨e0, e1, e2, e3⟩ := hmin4 (b 0) (b 1 + b 4) (b 2 + b 4) (b 3 + b 4)
      h0.1 h0.2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsum4_pos hzb4
    intro i; rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl <;> (dsimp [a]; omega)
  · obtain ⟨_, _, _, d4⟩ := det3_chiralPlus_values (m1 := m1) (m2 := m2) (m3 := m3) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    simp only [Int.one_mul, Int.neg_mul] at d4
    dsimp [v, vC, vX, vY] at d4 ⊢
    rw [d4]; omega

/-- Main Theorem 3B (Triple-Contraction Rank-3 Support-5 Witness):
    Whenever `Box3DAttainsCeiling m1 m2 m3` holds (`2 ≤ m1 ≤ m2 ≤ m3`), there exists a minimal
    rank-3 support-5 zero-sum sequence of length `Ceiling3D m1 m2 m3 - 2` (obtained by contracting
    the unique in-box triple sum `vX + vY + vZ` of the chiral ceiling tetrahedron). -/
theorem box3d_rank3_support5_exists_ceiling_sub_two {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (hatt : Box3DAttainsCeiling m1 m2 m3) :
    MinZeroSum5_3D_Rank3 m1 m2 m3 (Ceiling3D m1 m2 m3 - 2) := by
  rcases hatt with hpos | hneg
  · exact chiralPlus_minZeroSum5_rank3 hm1 (by omega) (by omega) hpos
  · have hgcd' : Int.gcd (4 * m3 * m2 - 2 * m2 + 1) (4 * m2 * m1 - 2 * m1 + 1) = 1 := by
      have e1 : 4 * m3 * m2 - 2 * m2 + 1 = 4 * m2 * m3 - 2 * m2 + 1 := by grind
      have e2 : 4 * m2 * m1 - 2 * m1 + 1 = 4 * m1 * m2 - 2 * m1 + 1 := by grind
      rw [e1, e2]; exact hneg
    rcases chiralPlus_minZeroSum5_rank3 hm1 (by omega) (by omega) hgcd' with
      ⟨v, a, hb, hinj, ha, hLeq, hz, hmin, i, j, k, hdet⟩
    have hceil_swap : Ceiling3D m1 m3 m2 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; grind
    let v' : Fin 5 → Int × Int × Int := fun t => ((v t).1, (v t).2.2, (v t).2.1)
    refine ⟨v', a, ?_, ?_, ha, by omega, ⟨hz.1, hz.2.2, hz.2.1⟩, ?_, i, j, k, ?_⟩
    · intro t; have h := hb t
      exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩
    · intro t1 t2 hne h
      apply hinj t1 t2 hne
      have e1 := congrArg Prod.fst h; have e2 := congrArg (fun p => p.2.1) h; have e3 := congrArg (fun p => p.2.2) h
      dsimp [v'] at e1 e2 e3
      exact mk3_eq e1 e3 e2
    · intro b hb_bnd hb_pos ⟨hx, hy, hz'⟩
      exact hmin b hb_bnd hb_pos ⟨hx, hz', hy⟩
    · intro h0
      apply hdet
      have hneg_det : det3 (v' i).1 (v' i).2.1 (v' i).2.2 (v' j).1 (v' j).2.1 (v' j).2.2
                           (v' k).1 (v' k).2.1 (v' k).2.2 =
                     -det3 (v i).1 (v i).2.1 (v i).2.2 (v j).1 (v j).2.1 (v j).2.2
                           (v k).1 (v k).2.1 (v k).2.2 := by
        dsimp [v', det3]; clear hmin; grind
      omega

end Box3DSupport5Collapse
