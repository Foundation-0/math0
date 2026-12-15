module

@[expose] public section

namespace Bala

/-- Ordinary natural primality, using the positive divisors. -/
def Prime (p : Nat) := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def Mod (d x y : Int) := d ∣ x - y

def fold (op : Int → Int → Int) (z : Int) (f : Nat → Int) : Nat → Int
  | 0 => z
  | n+1 => op (fold op z f n) (f (n+1))
abbrev sum := fold (· + ·) 0
abbrev prod := fold (· * ·) 1

def rise (x : Int) := prod (fun i => x+i)
abbrev fac := rise 0
/-- The generalized binomial (x+n choose n), with x signed. -/
def bin (x : Int) (n : Nat) := rise x n / fac n
def choose (x : Int) (n : Nat) := bin (x-n) n
def central (n : Nat) := bin n n

def terms (f : Nat → Int) (n : Nat) := f 0 + sum f n
def B (M : Int) (s N : Nat) (c : Int) : Int :=
  terms (fun k => c^(N-k) * choose N k * bin M (s*k) * central k) N
def v (m : Int) (s N : Nat) (c : Int) : Int := B (m*N) s N c

structure Base where
  num : Int
  den : Nat
  pos : 0 < den
  reduced : ∀ d : Nat, d ∣ num.natAbs → d ∣ den → d = 1

/-- Numerator over the common denominator den^N. -/
def cleared (m : Int) (s N : Nat) (a b : Int) : Int :=
  terms (fun k => a^(N-k) * b^k * choose N k * bin (m*N) (s*k) * central k) N
def vQ (m : Int) (s N : Nat) (c : Base) : Int × Nat :=
  (cleared m s N c.num c.den, c.den^N)

def Tower (s : Nat) (c : Int) : Prop :=
  ∀ (m : Int) (p n r : Nat), Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    (p:Int)^(3*r) ∣ v m s (n*p^r) c - v m s (n*p^(r-1)) c

def TowerQ (s : Nat) (c : Base) : Prop :=
  ∀ (m : Int) (p n r : Nat), Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    let x := vQ m s (n*p^r) c
    let y := vQ m s (n*p^(r-1)) c
    let D := x.2*y.2
    ∃ u : Int, ¬ (p:Int) ∣ u ∧
      (p:Int)^(3*r) * D ∣ u * (x.1*y.2-y.1*x.2)

def integralBase (a : Int) : Base :=
  ⟨a,1,Nat.succ_pos _,fun _ _ h => Nat.dvd_one.mp h⟩

/-- One cross-multiplied comparison, allowing a multiplier prime to p as in TowerQ. -/
def LocalQ (s p r : Nat) (m : Int) (N n : Nat) (a : Int) (den : Nat) : Prop :=
  ∃ u : Int, ¬ (p:Int) ∣ u ∧
    (p:Int)^(3*r)*↑(den^N*den^n) ∣
      u*(cleared m s N a den*↑(den^n)-cleared m s n a den*↑(den^N))

def FiveTowerQ (s R : Nat) (c : Base) : Prop :=
  ∀ (m : Int) (n r : Nat), 1 ≤ n → 1 ≤ r → r ≤ R →
    LocalQ s 5 r m (n*5^r) (n*5^(r-1)) c.num c.den

/-- An element of Q₅ presented as a coherent 5-adic integer divided by 5^denExp.
The numerator is a unit whenever the denominator is nontrivial. Representatives
need not be least residues. No quotient or field library is required. -/
structure FiveAdic where
  num : Nat → Int
  compatible : ∀ i j, i ≤ j → Mod ((5:Int)^i) (num i) (num j)
  denExp : Nat
  normalized : 0 < denExp → ¬ (5:Int) ∣ num 1

/-- x is in b + 5^k Z₅, after clearing its denominator. -/
def FiveAdic.InBall (x : FiveAdic) (b : Int) (k : Nat) : Prop :=
  Mod ((5:Int)^(k+x.denExp)) (x.num (k+x.denExp)) (b*(5:Int)^x.denExp)

/-- At each comparison the cleared congruence holds for all sufficiently
accurate representatives of the numerator. The two denominators together
cost denExp*(N+L) powers of 5 in the cross product. -/
def FiveAdicTower (s R : Nat) (x : FiveAdic) : Prop :=
  ∀ (m : Int) (n r : Nat), 1 ≤ n → 1 ≤ r → r ≤ R →
    let N := n*5^r
    let L := n*5^(r-1)
    let b := (5:Int)^x.denExp
    ∃ i, ∀ j, i ≤ j →
      Mod ((5:Int)^(3*r+x.denExp*(N+L)))
        (cleared m s N (x.num j) b*b^L) (cleared m s L (x.num j) b*b^N)

private structure Obligations : Prop where
  rationalClassification (c : Base) (s : Nat) (hs : 1 ≤ s) :
    TowerQ s c ↔ c = integralBase 0 ∨ (s ≤ 2 ∧ c = integralBase (-4))
  integerClassification (a : Int) (s : Nat) (hs : 1 ≤ s) :
    Tower s a ↔ a = 0 ∨ (s ≤ 2 ∧ a = -4)
  fiveAdicLocus (x : FiveAdic) (s R : Nat) (hs : 1 ≤ s) (hR : 1 ≤ R) :
    FiveAdicTower s R x ↔ x.InBall 0 (R+2) ∨ (s ≤ 2 ∧ x.InBall (-4) (R+2))
  fiveAdicLocusQ (c : Base) (s R : Nat) (hs : 1 ≤ s) (hR : 1 ≤ R) :
    FiveTowerQ s R c ↔ ¬5 ∣ c.den ∧
      ((5:Int)^(R+2) ∣ c.num ∨ s ≤ 2 ∧ (5:Int)^(R+2) ∣ c.num + 4*↑c.den)

/-- This challenge-only specification postulate stands only for exactly these four goals. It is never imported by the solution and MUST NOT be added to permitted_axioms. -/
private axiom specification : Obligations

theorem rationalClassification (c : Base) (s : Nat) (hs : 1 ≤ s) :
    TowerQ s c ↔ c = integralBase 0 ∨ (s ≤ 2 ∧ c = integralBase (-4)) :=
  specification.rationalClassification c s hs

theorem integerClassification (a : Int) (s : Nat) (hs : 1 ≤ s) :
    Tower s a ↔ a = 0 ∨ (s ≤ 2 ∧ a = -4) :=
  specification.integerClassification a s hs

theorem fiveAdicLocus (x : FiveAdic) (s R : Nat) (hs : 1 ≤ s) (hR : 1 ≤ R) :
    FiveAdicTower s R x ↔ x.InBall 0 (R+2) ∨ (s ≤ 2 ∧ x.InBall (-4) (R+2)) :=
  specification.fiveAdicLocus x s R hs hR

theorem fiveAdicLocusQ (c : Base) (s R : Nat) (hs : 1 ≤ s) (hR : 1 ≤ R) :
    FiveTowerQ s R c ↔ ¬5 ∣ c.den ∧
      ((5:Int)^(R+2) ∣ c.num ∨ s ≤ 2 ∧ (5:Int)^(R+2) ∣ c.num + 4*↑c.den) :=
  specification.fiveAdicLocusQ c s R hs hR

end Bala
