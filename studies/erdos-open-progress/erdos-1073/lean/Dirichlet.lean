import Thin
import Triangle
open Nat Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1073

def Good (u : ℕ) := 1 < u ∧ ¬ u.Prime ∧ ∃ n, u ∣ n ! + 1
def Pair (u : ℕ) := Good u ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ u = p*q
def Edge (i j : ℕ) := i.Prime ∧ j.Prime ∧ Pair (i*j)
def Base (u : ℕ) := Pair u ∨ ∃ i j k, Edge i j ∧ Edge j k ∧ Edge k i ∧ i*j*k = u

theorem pair_of_dvd {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : p*q ∣ n ! + 1) : Pair (p*q) := by
  have h1 := hp.one_lt
  have h2 := hq.one_lt
  exact ⟨⟨by nlinarith, by simp [Nat.prime_mul_iff, h1.ne', h2.ne'], ⟨n, hd⟩⟩, p,q,hp,hq,rfl⟩

theorem split_composite {u : ℕ} (hu : 1 < u) (hn : ¬ u.Prime) :
    ∃ v, 1 < v ∧ u = u.minFac * v := by
  obtain ⟨v, hv⟩ := Nat.minFac_dvd u
  refine ⟨v, ?_, hv⟩
  by_contra h
  interval_cases v
  · simp at hv; omega
  · rw [mul_one] at hv
    exact hn (hv.symm ▸ Nat.minFac_prime (show u ≠ 1 by omega))

/-- Peeling two factors preserves the same witness. A bounded first pair
bounds the original modulus through that witness. -/
theorem split_good {u : ℕ} (hu : Good u) (N : ℕ) :
    u ≤ N ! + 1 ∨ Base u ∨ ∃ d v, Pair d ∧ N ≤ d ∧ Good v ∧ u = d*v := by
  obtain ⟨h1,hn,n,hd⟩ := hu
  by_cases h : n ≤ N
  · exact Or.inl ((Nat.le_of_dvd (by positivity) hd).trans (Nat.add_le_add_right (Nat.factorial_le h) 1))
  right
  obtain ⟨b,hb,eu⟩ := split_composite h1 hn
  have hp := Nat.minFac_prime (show u ≠ 1 by omega)
  have hl : n < u.minFac := Erdos1073Partial.lt_minFac (by omega) hd
  by_cases hbp : b.Prime
  · left; left
    exact ⟨⟨h1,hn,n,hd⟩,u.minFac,b,hp,hbp,eu⟩
  obtain ⟨v,hv,eb⟩ := split_composite hb hbp
  have hq := Nat.minFac_prime (show b ≠ 1 by omega)
  have e : u = u.minFac * b.minFac * v := by
    calc
      u = _ := eu
      _ = _ := by rw [mul_assoc, ← eb]
  have hd1 : u.minFac * b.minFac ∣ u := ⟨v,e⟩
  have hd2 : b ∣ u := ⟨u.minFac, by rw [mul_comm]; exact eu⟩
  have hpair := pair_of_dvd hp hq (hd1.trans hd)
  by_cases hvp : v.Prime
  · left; right
    have hd3 : v * u.minFac ∣ u := ⟨b.minFac, e.trans (by ring)⟩
    have hbc : b.minFac * v ∣ u := eb ▸ hd2
    exact ⟨u.minFac,b.minFac,v,⟨hp,hq,hpair⟩,⟨hq,hvp,pair_of_dvd hq hvp (hbc.trans hd)⟩,
      ⟨hvp,hp,pair_of_dvd hvp hp (hd3.trans hd)⟩,e.symm⟩
  · right
    have hvd : v ∣ u := ⟨u.minFac * b.minFac, by rw [mul_comm]; exact e⟩
    exact ⟨_,v,hpair,le_trans (show N ≤ u.minFac by omega) (Nat.le_mul_of_pos_right _ hq.pos),
      ⟨hv,hvp,n,hvd.trans hd⟩,e⟩

theorem union_bound (s : ℝ) (a b : Finset ℕ) :
    ∑ u ∈ a ∪ b, w s u ≤ ∑ u ∈ a, w s u + ∑ u ∈ b, w s u := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => w0 _ _)

theorem image_bound {α : Type} (s : ℝ) (a : Finset α) (f : α → ℕ) :
    ∑ u ∈ a.image f, w s u ≤ ∑ i ∈ a, w s (f i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert b a hb ih =>
    rw [image_insert, sum_insert hb]
    by_cases he : f b ∈ a.image f
    · rw [insert_eq_of_mem he]
      exact ih.trans (le_add_of_nonneg_left (w0 _ _))
    · rw [sum_insert he]
      exact add_le_add_right ih _

theorem tail_of_mass {P : ℕ → Prop} {s : ℝ} (h : Mass P s) :
    ∃ N : ℕ, ∀ t : Finset ℕ, (∀ d ∈ t, P d ∧ N ≤ d) → ∑ d ∈ t, w s d ≤ 1/2 := by
  obtain ⟨C,_,hc⟩ := h
  let S : Set ℝ := {y | ∃ a : Finset ℕ, (∀ d ∈ a, P d) ∧ y = ∑ d ∈ a, w s d}
  have hne : S.Nonempty := ⟨0, ∅, by simp⟩
  have hb : BddAbove S := by
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hc t ht
  obtain ⟨_,⟨a,ha,rfl⟩,hl⟩ := exists_lt_of_lt_csSup hne
    (show sSup S - 1/2 < sSup S by linarith)
  refine ⟨a.sup id + 1,fun t ht => ?_⟩
  have hdj : Disjoint a t := by
    apply Finset.disjoint_left.mpr
    intro j hja hjt
    have h1 : j ≤ a.sup id := le_sup (f:=id) hja
    have h2 := (ht _ hjt).2
    omega
  have he : ∑ d ∈ a ∪ t, w s d ≤ sSup S := by
    refine le_csSup hb ⟨a ∪ t,?_,rfl⟩
    intro d hd
    exact (mem_union.mp hd).elim (ha d) (fun hd' => (ht _ hd').1)
  rw [sum_union hdj] at he
  linarith

open Classical in
def edgeWeight (s : ℝ) (i j : ℕ) := if Edge i j then w (s/2) (i*j) else 0
theorem edge_nonneg (s : ℝ) (i j : ℕ) : 0 ≤ edgeWeight s i j := by
  unfold edgeWeight; split_ifs <;> simp [w0]
theorem edge_symm (s : ℝ) (i j : ℕ) : edgeWeight s i j = edgeWeight s j i := by
  have he : Edge i j ↔ Edge j i := by unfold Edge; rw [mul_comm]; tauto
  unfold edgeWeight
  by_cases h : Edge i j
  · rw [if_pos h, if_pos (he.mp h), mul_comm i j]
  · rw [if_neg h, if_neg (mt he.mpr h)]

theorem w_half (s : ℝ) {u : ℕ} (h : 0 < u) : w (s/2) u ^ 2 = w s u := by
  unfold w
  rw [sq, ← Real.rpow_add (by positivity : 0 < (u:ℝ)), show -(s/2) + -(s/2) = -s by ring]

theorem pair_unique {p q i j : ℕ} (a : Edge p q) (b : Edge i j)
    (hp : p ≤ q) (hi : i ≤ j) (e : p*q = i*j) : p = i ∧ q = j := by
  have hpi : p = i ∨ p = j := by
    rcases a.1.dvd_mul.mp (show p ∣ i*j from ⟨q,e.symm⟩) with h|h
    · exact Or.inl ((b.1.eq_one_or_self_of_dvd p h).resolve_left a.1.one_lt.ne')
    · exact Or.inr ((b.2.1.eq_one_or_self_of_dvd p h).resolve_left a.1.one_lt.ne')
  have h : p = i := by
    rcases hpi with h|h
    · exact h
    · have h' : q = i := Nat.eq_of_mul_eq_mul_left a.1.pos
        (e.trans (by rw [h,mul_comm]))
      omega
  subst i
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left a.1.pos e⟩

theorem edge_sum {s C : ℝ} (hC : ∀ t : Finset ℕ, (∀ d ∈ t, Pair d) → ∑ d ∈ t, w s d ≤ C)
    (t : Finset ℕ) : (∑ i ∈ t, ∑ j ∈ t, (edgeWeight s i j)^2) ≤ 2*C := by
  classical
  let U := (t ×ˢ t).filter fun z => Edge z.1 z.2 ∧ z.1 ≤ z.2
  let f := fun z : ℕ × ℕ => z.1*z.2
  have hi : Set.InjOn f ↑U := by
    intro a ha b hb e
    obtain ⟨_,a1,a2⟩ := mem_filter.mp ha
    obtain ⟨_,b1,b2⟩ := mem_filter.mp hb
    exact Prod.ext (pair_unique a1 b1 a2 b2 e).1 (pair_unique a1 b1 a2 b2 e).2
  let g := fun i j => if Edge i j ∧ i ≤ j then w s (i*j) else 0
  have bound : ∑ i ∈ t, ∑ j ∈ t, g i j ≤ C := by
    have hh := hC (U.image f) (by
      rintro _ hz
      obtain ⟨z,hz1,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hz1).2.1.2.2)
    rw [sum_image hi] at hh
    unfold U at hh
    rw [sum_filter, sum_product] at hh
    exact hh
  have both : ∀ i j, edgeWeight s i j ^ 2 ≤ g i j + g j i := by
    intro i j
    have gn : ∀ a b, 0 ≤ g a b := by
      intro a b
      unfold g; split_ifs <;> simp [w0]
    by_cases he : Edge i j
    · unfold edgeWeight
      rw [if_pos he,w_half s (Nat.mul_pos he.1.pos he.2.1.pos)]
      rcases le_total i j with h|h
      · exact (show w s (i*j) ≤ g i j from (if_pos ⟨he,h⟩).symm.le).trans
          (le_add_of_nonneg_right (gn _ _))
      · have hj : Edge j i := ⟨he.2.1,he.1,by rw [mul_comm]; exact he.2.2⟩
        rw [mul_comm i j]
        have heq : g j i = w s (j*i) := if_pos ⟨hj,h⟩
        exact heq.symm.le.trans (le_add_of_nonneg_left (gn _ _))
    · unfold edgeWeight
      rw [if_neg he,zero_pow (by decide : 2 ≠ 0)]
      exact add_nonneg (gn _ _) (gn _ _)
  calc
    _ ≤ ∑ i ∈ t, ∑ j ∈ t, (g i j + g j i) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => both _ _
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun i j => g j i),two_mul]
      exact add_le_add bound bound

theorem weight_three (s : ℝ) {i j k : ℕ} (h1 : Edge i j) (h2 : Edge j k) (h3 : Edge k i) :
    w s (i*j*k) = edgeWeight s i j * edgeWeight s j k * edgeWeight s k i := by
  unfold edgeWeight
  rw [if_pos h1,if_pos h2,if_pos h3,← wmul,← wmul,
    show i*j*(j*k)*(k*i) = (i*j*k)*(i*j*k) by ring,
    wmul (s/2) (i*j*k) (i*j*k),← sq, w_half s (Nat.mul_pos (Nat.mul_pos h1.1.pos h2.1.pos) h3.1.pos)]

theorem base_mass {s : ℝ} (h : Mass Pair s) : Mass Base s := by
  classical
  obtain ⟨C,hc,hC⟩ := h
  refine ⟨C + 2*C * Real.sqrt (2*C), by positivity, ?_⟩
  intro t ht
  let u := range (t.sup id + 1)
  let R := fun z : ℕ × ℕ × ℕ => Edge z.1 z.2.1 ∧ Edge z.2.1 z.2.2 ∧ Edge z.2.2 z.1
  let V := (u ×ˢ u ×ˢ u).filter R
  let f := fun z : ℕ × ℕ × ℕ => z.1*z.2.1*z.2.2
  have sub : t ⊆ t.filter Pair ∪ V.image f := by
    intro d hd
    rcases ht d hd with h|⟨i,j,k,h1,h2,h3,e⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,h⟩)
    have hi := h1.1.pos
    have hj := h2.1.pos
    have hk := h3.1.pos
    have dp : 0 < d := by rw [← e]; positivity
    have ub : ∀ z, z ∣ d → z ∈ u := fun z hz => mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_dvd dp hz).trans (le_sup (f:=id) hd)))
    have iu := ub i ⟨j*k,e.symm.trans (by ring)⟩
    have ju := ub j ⟨i*k,e.symm.trans (by ring)⟩
    have ku := ub k ⟨i*j,e.symm.trans (by ring)⟩
    exact mem_union_right _ (mem_image.mpr ⟨(i,j,k),mem_filter.mpr
      ⟨mem_product.mpr ⟨iu,mem_product.mpr ⟨ju,ku⟩⟩,h1,h2,h3⟩,e⟩)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => w0 s i)).trans ?_
  refine (union_bound s _ _).trans (add_le_add (hC _ (fun d hd => (mem_filter.mp hd).2)) ?_)
  refine (image_bound s V f).trans ?_
  let a := edgeWeight s
  calc
    _ ≤ ∑ i ∈ u, ∑ j ∈ u, ∑ k ∈ u, a i j * a j k * a k i := by
      unfold V
      rw [sum_filter,sum_product]
      refine sum_le_sum fun i _ => ?_
      rw [sum_product]
      refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      split_ifs with H
      · exact (weight_three s H.1 H.2.1 H.2.2).le
      · exact mul_nonneg (mul_nonneg (edge_nonneg _ _ _) (edge_nonneg _ _ _)) (edge_nonneg _ _ _)
    _ ≤ _ := (triangle (s:=u) a (edge_symm s) (edge_nonneg s)).trans
      (mul_le_mul (edge_sum hC u) (Real.sqrt_le_sqrt (edge_sum hC u)) (Real.sqrt_nonneg _) (by positivity))

/-- The full and semiprime Dirichlet sums converge for exactly the same exponents. -/
theorem mass_iff (s : ℝ) : Mass Good s ↔ Mass Pair s := by
  classical
  constructor
  · rintro ⟨C,hc,hC⟩
    exact ⟨C,hc,fun t ht => hC _ (fun d hd => (ht d hd).1)⟩
  intro h
  obtain ⟨C,hc,hC⟩ := base_mass h
  obtain ⟨N,hN⟩ := tail_of_mass h
  let L := range (N ! + 2)
  have hl : 0 ≤ ∑ d ∈ L, w s d := sum_nonneg fun _ _ => w0 _ _
  refine ⟨2 * ((∑ d ∈ L, w s d) + C), by positivity, ?_⟩
  intro t ht
  let X := t.sup id + 1
  let A := sectionOf Good X
  let S := (sectionOf Pair X).filter (N ≤ ·)
  let B := sectionOf Base X
  let f := fun z : ℕ × ℕ => z.1 * z.2
  let T := (S ×ˢ A).image f
  have sub : A ⊆ L ∪ B ∪ T := by
    intro u hu
    obtain ⟨huX,hg⟩ := mem_section.mp hu
    have up : 0 < u := lt_trans Nat.zero_lt_one hg.1
    rcases split_good hg N with hl'|hb|⟨d,v,hd,hn,hv,e⟩
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
    · exact mem_union_left _ (mem_union_right _ (mem_section.mpr ⟨huX,hb⟩))
    · have dd : d ∣ u := ⟨v,e⟩
      have dv : v ∣ u := ⟨d, by rw [mul_comm]; exact e⟩
      have ds : d ∈ S := mem_filter.mpr ⟨mem_section.mpr
        ⟨(Nat.le_of_dvd up dd).trans_lt huX,hd⟩,hn⟩
      have va : v ∈ A := mem_section.mpr ⟨(Nat.le_of_dvd up dv).trans_lt huX,hv⟩
      exact mem_union_right _ (mem_image.mpr ⟨(d,v),mem_product.mpr ⟨ds,va⟩,e.symm⟩)
  have tr : ∑ u ∈ T, w s u ≤ 1/2 * ∑ u ∈ A, w s u := by
    refine (image_bound s (S ×ˢ A) f).trans ?_
    rw [sum_product]
    simp only [f, wmul, ← mul_sum, ← sum_mul]
    refine mul_le_mul_of_nonneg_right (hN _ ?_) (sum_nonneg fun _ _ => w0 _ _)
    intro d hd
    exact ⟨(mem_section.mp (mem_filter.mp hd).1).2, (mem_filter.mp hd).2⟩
  have ha := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => w0 s i)
  have hb := hC B fun i hi => (mem_section.mp hi).2
  have ta : t ⊆ A := fun d hd => mem_section.mpr ⟨Nat.lt_succ_of_le (le_sup (f:=id) hd),ht d hd⟩
  refine (sum_le_sum_of_subset_of_nonneg ta (fun i _ _ => w0 s i)).trans ?_
  linarith [union_bound s (L ∪ B) T, union_bound s L B]

/-- Erdős 1073 is equivalent to its restriction to products of two primes,
allowing the two primes to coincide. -/
theorem erdos1073_iff : Small Good ↔ Small Pair := by
  constructor
  · intro h s hs
    filter_upwards [h s hs] with X hx
    refine le_trans ?_ hx
    exact_mod_cast (card_le_card (show sectionOf Pair X ⊆ sectionOf Good X by
      intro u hu
      simp only [mem_section] at *
      exact ⟨hu.1,hu.2.1⟩))
  · intro h
    apply small_of_mass (fun d hd => lt_trans Nat.zero_lt_one hd.1)
    exact fun s hs => (mass_iff s).mpr (mass_of_small (fun d hd => lt_trans Nat.zero_lt_one hd.1.1) h hs)

#print axioms mass_iff
#print axioms erdos1073_iff
end Erdos1073
