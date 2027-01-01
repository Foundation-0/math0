/-
Arithmetic for the fractional odd-cycle cover in Harmonic.md.

All quantities here are natural numbers. The signed shift c is stored
as offset = c + 5, so the lower bound on s reads g + offset ≤ s + 5.
The graph construction and the continuous interpolation are on paper.
-/
namespace OddGirth.Harmonic

def J (t : Nat) := (t-1)/2

def evenFlag (t : Nat) := if t % 2 = 0 then 1 else 0

def offset (t : Nat) := 2*J t + 4*evenFlag t

def D (t : Nat) := 9*t - 22*J t

def R (t s : Nat) := s + t - 6*J t

def Cases (t : Nat) : Prop :=
  t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 8 ∨ t = 10

/-- The rational comparison 22/9 < √6 leaves just six deficits. -/
theorem splitCases (t : Nat) (ht : 3 ≤ t) : Cases t ∨ t*t < 6*(J t)^2 := by
  by_cases h : Cases t
  · exact .inl h
  right
  have a : 9*t ≤ 22*J t := by unfold Cases at h; unfold J; omega
  apply Nat.lt_of_mul_lt_mul_left (a := 81)
  calc
    81*(t*t) = (9*t)*(9*t) := by grind only
    _ ≤ (22*J t)*(22*J t) := Nat.mul_self_le_mul_self a
    _ = 484*(J t)^2 := by grind only
    _ < 81*(6*(J t)^2) := by
      have pos : 0 < (J t)^2 := Nat.pow_pos (by unfold J; omega)
      rw [← Nat.mul_assoc]
      omega

/-- The lower bound on s from the lengths of the odd and even gaps. -/
theorem gapShift {g h t s d : Nat}
    (deficit : h+t = g) (odd : d%2 = 1) (far : t ≤ d)
    (gaps : 2*h + 3*(d-2) ≤ g+s) :
    g + offset t ≤ s + 5 := by
  unfold offset evenFlag J
  split <;> omega

private def Good (d a b c : Nat) : Prop :=
  d*a*c < 324*b*b ∧ d*(18*a+c) ≤ 648*b ∧ d*18 ≤ 324

/-- After a shift by a, the three comparisons in Good certify the
constant, linear and quadratic coefficients respectively. -/
private theorem positive {d a b c : Nat} (ok : Good d a b c) (x : Nat) :
    d*(a+x)*(c+18*x) < 324*(b+x)*(b+x) := by
  obtain ⟨h₀,h₁,h₂⟩ := ok
  have l := Nat.mul_le_mul_right x h₁
  have q := Nat.mul_le_mul_right (x*x) h₂
  rw [show d*(a+x)*(c+18*x) =
        d*a*c + d*(18*a+c)*x + d*18*(x*x) by grind only,
      show 324*(b+x)*(b+x) =
        324*b*b + 648*b*x + 324*(x*x) by grind only]
  omega

private theorem data {t : Nat} (ht : Cases t) :
    0 < D t ∧ D t + 22*J t = 9*t ∧ 18 ≤ 22*J t ∧
    t ≤ 6*J t ∧ t ≤ 10 ∧ offset t ≤ 14 ∧
    6*J t ≤ 20+t ∧ 6*J t ≤ 6+offset t+t ∧
    D t ≤ 18*(25-offset t) ∧
    Good (D t) 20 (R t 20) (18*(25-offset t)-D t) ∧
    Good (D t) (6+offset t) (R t (6+offset t)) (18*(11-t)+D t) := by
  unfold Good
  rcases ht with h|h|h|h|h|h <;> subst t <;> decide

/-- P(s) > 0 for all s ≥ 20, with c = offset t − 5. -/
theorem P_pos {t s : Nat} (ht : Cases t) (hs : 20 ≤ s) :
    D t*s*(18*(s+5-offset t)-D t) < 324*R t s*R t s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := data ht
  have p := positive hp (s-20)
  have cfg := data ht
  rw [show 20+(s-20) = s by omega,
      show R t 20 + (s-20) = R t s by unfold R; omega,
      show 18*(25-offset t)-D t+18*(s-20) = 18*(s+5-offset t)-D t by omega] at p
  exact p

/-- Q(s) > 0 above s = 11+c, including the range s ≤ 20 where
the secondary entries of the mixture stay at least 1/6. -/
theorem Q_pos {t s : Nat} (ht : Cases t) (hs : 6+offset t ≤ s) :
    D t*s*(18*(s+5-offset t-t)+D t) < 324*R t s*R t s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hq⟩ := data ht
  have q := positive hq (s-(6+offset t))
  have cfg := data ht
  rw [show 6+offset t + (s-(6+offset t)) = s by omega,
      show R t (6+offset t)+(s-(6+offset t)) = R t s by unfold R; omega,
      show 18*(11-t)+D t+18*(s-(6+offset t)) = 18*(s+5-offset t-t)+D t by omega] at q
  exact q

/-- For s ≥ 20 the rational comparison gives both admissibility and
(h + 22 J/9)² + 4 R²/s > g², with denominators cleared. -/
theorem largeMix {g h t s : Nat} (ht : Cases t) (hs : 20 ≤ s)
    (shift : g + offset t ≤ s + 5) (deficit : h+t = g) (marks : 3 ≤ h) :
    36*R t s ≤ s*(9*h+22*J t) ∧
    (9*g)^2*s < (9*h+22*J t)^2*s + 324*R t s*R t s := by
  have cfg := data ht
  constructor
  · have h₁ := Nat.mul_le_mul_left s (show 36 ≤ 9*h+22*J t by omega)
    rw [Nat.mul_comm s 36] at h₁
    unfold R
    omega
  · have smaller : 9*g+(9*h+22*J t) ≤ 18*(s+5-offset t)-D t := by omega
    have cmp := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (D t*s) smaller) (P_pos ht hs)
    have eq : (9*g)^2*s =
        (9*h+22*J t)^2*s + D t*s*(9*g+(9*h+22*J t)) := by
      have hd : 9*g = (9*h+22*J t) + D t := by omega
      rw [hd]
      grind only
    rw [eq]
    omega

/-- For s ≤ 20, using the unchanged lower bound on the secondary
entries gives h² + 4 R²/s > (g − 22 J/9)². -/
theorem smallMix {g h t s : Nat} (ht : Cases t) (hs : s ≤ 20)
    (hg : 11 ≤ g) (shift : g + offset t ≤ s + 5)
    (deficit : h+t = g) (marks : 3 ≤ h) :
    4*R t s ≤ s*h ∧
    (9*g-22*J t)^2*s < (9*h)^2*s + 324*R t s*R t s := by
  have cfg := data ht
  constructor
  · by_cases hm : 4 ≤ h
    · have h₁ := Nat.mul_le_mul_left s hm
      rw [Nat.mul_comm s 4] at h₁
      unfold R
      omega
    · have h₁ := Nat.mul_le_mul_left s marks
      rw [Nat.mul_comm s 3] at h₁
      unfold R J
      omega
  · have smaller : (9*g-22*J t)+9*h ≤ 18*(s+5-offset t-t)+D t := by omega
    have cmp := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (D t*s) smaller)
      (Q_pos ht (by omega))
    have eq : (9*g-22*J t)^2*s =
        (9*h)^2*s + D t*s*((9*g-22*J t)+9*h) := by
      have hd : 9*g-22*J t = 9*h + D t := by omega
      rw [hd]
      grind only
    rw [eq]
    omega

/-- If exactly one mark is missing, r denotes the number of unused
vertices. The first inequality makes the optimizing parameter admissible. -/
theorem lastUnit {g h r : Nat} (hg : 7 ≤ g) (deficit : h+1 = g)
    (triples : h ≤ 2*r) :
    4*r ≤ (r-1)*h ∧ g^2*(r-1) < h^2*(r-1)+4*r*r := by
  have hr : 3 ≤ r := by omega
  constructor
  · have p := Nat.mul_le_mul_left (r-1) (show 6 ≤ h by omega)
    omega
  · have p := Nat.mul_le_mul_right (r-1) (show 2*h+1 ≤ 4*r+1 by omega)
    have eq : g^2*(r-1) = h^2*(r-1) + (2*h+1)*(r-1) := by
      rw [← deficit]
      grind only
    have last : (4*r+1)*(r-1) + (3*r+1) = 4*r*r := by
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r by omega)
      rw [show 1+x-1=x by omega]
      grind only
    omega

/-- The two-unit deficit uses the original interpolation. -/
theorem twoUnits {g h s : Nat} (hg : 11 ≤ g) (deficit : h+2 = g) (hs : g ≤ s+3) :
    4*(s+2) ≤ s*h ∧ g^2*s < h^2*s+4*(s+2)^2 := by
  have fee := Nat.mul_le_mul_left s (show 9 ≤ h by omega)
  have p := Nat.mul_le_mul_right s (show h ≤ s+1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at p
  have eq : g^2*s = h^2*s + 4*(h*s) + 4*s := by
    rw [← deficit]
    grind only
  rw [show 4*(s+2)^2 = 4*(s*s)+16*s+16 by grind only]
  omega

/-- With three additional marks of weight 1/3, the three-gap
construction has score √6 (g−3)/2 + √3 > g for every g ≥ 9.
Use the strict lower estimates 22/9 and 5/3 for the roots. -/
theorem threeGaps {g : Nat} (hg : 9 ≤ g) :
    22^2 < 6*9^2 ∧ 5^2 < 3*3^2 ∧ 9*g ≤ 11*(g-3)+15 :=
  ⟨by decide, by decide, by omega⟩

/-- The constant vector 2/q succeeds if 4(L+g) ≥ g². -/
theorem uniform {g L : Nat} (hg : g ≤ L) (h : g^2 ≤ 4*(L+g)) :
    g^2*(L-g+4) ≤ 4*L^2 := by
  have a := Nat.mul_le_mul_right (L-g) h
  have eq : 4*L^2 = 4*(L+g)*(L-g)+g^2*4 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hg
    rw [show g+x-g=x by omega]
    grind only
  rw [eq, Nat.mul_add]
  omega

/-- If the constant vector fails to give a strict score on a longer
odd cycle, either g ≥ 11 or the pair must be (9,11). -/
theorem uniformCases {g L : Nat} (hg : 5 ≤ g) (odd : g%2 = 1)
    (oddL : L%2 = 1) (longer : g < L) :
    g^2*(L-g+4) < 4*L^2 ∨ (g = 9 ∧ L = 11) ∨ 11 ≤ g := by
  by_cases small : g < 11
  · by_cases special : g = 9 ∧ L = 11
    · exact Or.inr (Or.inl special)
    left
    have bound : g^2 < 4*(L+g) := by
      have cases : g = 5 ∨ g = 7 ∨ g = 9 := by omega
      rcases cases with h|h|h <;> subst g <;> simp only [Nat.reducePow] <;> omega
    have a := Nat.mul_lt_mul_of_pos_right bound (show 0 < L-g by omega)
    have eq : 4*L^2 = 4*(L+g)*(L-g)+g^2*4 := by
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt longer)
      rw [show g+x-g=x by omega]
      grind only
    rw [eq, Nat.mul_add]
    omega
  · exact Or.inr (Or.inr (by omega))

/-- An exact certificate for the interpolation. Put z = Z / √K.
The side conditions imply z² ≤ 4/(s+4) and √(1−sz²/4) = A / √K.
The last comparison gives (b/9)√(1−sz²/4) + r z > target/9. -/
def MixWitness (s r b target : Nat) : Prop :=
  ∃ Z A K : Nat, 0 < K ∧ (s+4)*Z^2 ≤ 4*K ∧
    4*A^2 + s*Z^2 = 4*K ∧ target^2*K < (b*A + 9*r*Z)^2

theorem witness {s r b target : Nat} (hs : 0 < s)
    (admissible : 36*r ≤ s*b) (gain : target^2*s < b^2*s+324*r*r) :
    MixWitness s r b target := by
  let N := b^2*s+324*r*r
  have hn : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) gain
  have eq : 4*(s*b)^2 + s*(36*r)^2 = 4*(s*N) := by unfold N; grind only
  refine ⟨36*r, s*b, s*N, Nat.mul_pos hs hn, ?_, eq, ?_⟩
  · rw [← eq, Nat.add_mul, Nat.add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _
      (by simpa only [Nat.pow_two] using Nat.mul_self_le_mul_self admissible))
      (Nat.le_refl _)
  · rw [show b*(s*b)+9*r*(36*r)=N by unfold N; grind only, Nat.pow_two N,
        ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right gain hn

/-- All cases with at least three missing marks. Either the layers
already suffice, or there is an admissible interpolation with the
indicated strict score comparison. -/
theorem longCases {g h t s : Nat} (hg : 11 ≤ g) (marks : 3 ≤ h)
    (shift : g + offset t ≤ s+5) (deficit : h+t = g) (ht : 3 ≤ t) :
    t*t < 6*(J t)^2 ∨
    MixWitness s (R t s) (9*h+22*J t) (9*g) ∨
    (s ≤ 20 ∧ MixWitness s (R t s) (9*h) (9*g-22*J t)) := by
  rcases splitCases t ht with cases | direct
  · right
    rcases Nat.le_total 20 s with high | low
    · have mix := largeMix cases high shift deficit marks
      exact Or.inl (witness (by omega) mix.1 mix.2)
    · have mix := smallMix cases low hg shift deficit marks
      have scaled : 36*R t s ≤ s*(9*h) := by
        have a := Nat.mul_le_mul_left 9 mix.1
        rw [show s*(9*h) = 9*(s*h) by grind only]
        omega
      exact Or.inr ⟨low, witness (by omega) scaled mix.2⟩
  · exact Or.inl direct

/-- For a pure mark vector, scale the two square comparisons by 81. -/
private theorem pureMix {s r h g : Nat} (hs : 0 < s) (ok : 4*r ≤ s*h)
    (gain : g^2*s < h^2*s+4*r^2) : MixWitness s r (9*h) (9*g) := by
  apply witness hs
  · have a := Nat.mul_le_mul_left 9 ok
    rw [show s*(9*h) = 9*(s*h) by grind only]
    omega
  · rw [show (9*g)^2*s = 81*(g^2*s) by grind only,
        show (9*h)^2*s + 324*r*r = 81*(h^2*s+4*r^2) by grind only]
    omega

theorem oneMix {g h r : Nat} (hg : 7 ≤ g) (deficit : h+1 = g)
    (triples : h ≤ 2*r) : MixWitness (r-1) r (9*h) (9*g) := by
  have a := lastUnit hg deficit triples
  exact pureMix (by omega) a.1 (by rw [Nat.pow_two r, ← Nat.mul_assoc 4]; exact a.2)

theorem twoMix {g h s : Nat} (hg : 11 ≤ g) (deficit : h+2 = g) (hs : g ≤ s+3) :
    MixWitness s (s+2) (9*h) (9*g) := by
  have a := twoUnits hg deficit hs
  exact pureMix (by omega) a.1 a.2

#print axioms witness
#print axioms longCases
#print axioms oneMix
#print axioms twoMix
#print axioms splitCases
#print axioms gapShift
#print axioms P_pos
#print axioms Q_pos
#print axioms largeMix
#print axioms smallMix
#print axioms lastUnit
#print axioms twoUnits
#print axioms threeGaps
#print axioms uniform
#print axioms uniformCases
end OddGirth.Harmonic
