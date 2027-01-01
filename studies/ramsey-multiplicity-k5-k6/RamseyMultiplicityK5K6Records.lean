import Init

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

namespace Cube
abbrev Row := Nat × Nat × Nat × Nat × Nat
def R5 : List Row := [(0,0,0,0,1800),(1,0,0,0,1500),(1,1,0,0,180),(2,0,0,0,1350),
    (3,0,0,0,360),(4,0,0,0,30),(4,0,0,1,135)]
def B5 : List Row := [(0,0,0,0,2104),(1,0,0,0,3080),(1,1,0,0,180),(2,0,0,0,1230),
    (2,1,0,0,90),(3,0,0,0,160),(4,0,0,0,5),(4,0,0,1,75),(6,0,0,2,10)]
def R6 : List Row := [(0,0,0,0,218610),(1,0,0,0,172620),(1,1,0,0,24570),(1,1,1,0,630),
    (2,0,0,0,90720),(3,0,0,0,15120),(4,0,0,0,1260),(4,0,0,1,6615)]
def B6 : List Row := [(0,0,0,0,271111),(1,0,0,0,306450),(1,1,0,0,26460),(1,1,1,0,630),
    (2,0,0,0,84450),(2,1,0,0,7560),(2,2,0,0,630),(3,0,0,0,8640),
    (3,1,0,0,420),(4,0,0,0,930),(4,0,0,1,4590),(4,1,0,1,315),
    (5,0,0,0,12),(5,0,0,1,180),(6,0,0,2,660),(8,0,0,3,30),(9,0,0,4,20)]

abbrev Fn := Nat → Nat → Nat → Nat → Nat

def tot : List Row → Fn → Nat
  | [], _ => 0
  | (a,b,c,d,w) :: xs, f => w * f a b c d + tot xs f

def mass (rs bs : List Row) (x y : Nat) : Nat :=
  let red := tot rs fun a b c _ => (y-x)^(a+b+c) * y^(9-(a+b+c))
  let sub := tot rs fun _ _ _ d => d * x^4 * y^5
  let blue := tot bs fun a b c d => 2^d * x^(a+b+c) * y^(9-(a+b+c))
  red + blue - sub

def audit (rs bs : List Row) (gap : Nat) : Bool :=
  let both := fun f : Fn => tot rs f + tot bs f
  let r := tot rs fun _ _ _ d => d
  let u := tot bs fun a b _ d => if a == 4 && b == 0 then d else 0
  let t := both fun a b _ _ => if a == 2 && b == 0 then 1 else 0
  let w := both fun a b c d => 2^d * (a*b + a*c + b*c)
  let k := tot bs fun _ _ _ d => d * 2^(d-1)
  let h := tot bs fun a _ _ d => d * 2^(d-1) * 2^(9-a)
  decide (r ≤ 2*u ∧ h < 32*r ∧ t = gap + w + 4*(k-r) ∧ 0 < gap)

def positive (n x y : Nat) : Nat :=
  if n == 5 then
    7459*y^9 + 5010*x^2*y^7 + 185*x^4*y^5 + 40*x^6*y^3
  else
    801256*y^9 + 320700*x^2*y^7 + 12420*x^4*y^5 + 1002*x^5*y^4 +
    2640*x^6*y^3 + 240*x^8*y + 320*x^9

def negative (n x y : Nat) : Nat :=
  if n == 5 then 3220*x*y^8 + 770*x^3*y^6
  else 175500*x*y^8 + 30420*x^3*y^6

def derivPos (n x y : Nat) : Nat :=
  if n == 5 then
    10020*x*y^4 + 740*x^3*y^2 + 240*x^5
  else
    641400*x*y^7 + 49680*x^3*y^5 + 5010*x^4*y^4 +
    15840*x^5*y^3 + 1920*x^7*y + 2880*x^8

def derivNeg (n x y : Nat) : Nat :=
  if n == 5 then 3220*y^5 + 2310*x^2*y^3
  else 175500*y^8 + 91260*x^2*y^6

def grid (n : Nat) (rs bs : List Row) : Nat → Bool
  | 0 => true
  | x+1 => (mass rs bs x 18 + negative n x 18 == positive n x 18) &&
           grid n rs bs x

def test (rs bs : List Row) (e x y a b p q g : Nat) : Prop :=
  0 < x ∧ 2*x ≤ y ∧ 0 < a ∧ 2*a ≤ b ∧ 0 < q ∧
  mass rs bs a b * q = p * (2^e*b^9) ∧
  (mass rs bs x y * q * 10^g + q * (2^e*y^9)) < p * (2^e*y^9) * 10^g

def exactVal (rs bs : List Row) (e x y p q : Nat) : Prop :=
  0 < x ∧ 2*x ≤ y ∧ 0 < q ∧ mass rs bs x y * q = p * (2^e*y^9)

theorem check5 : audit R5 B5 2040 = true ∧ grid 5 R5 B5 10 = true := by
  decide +kernel

theorem check6 : audit R6 B6 90500 = true ∧ grid 6 R6 B6 10 = true := by
  decide +kernel

theorem bound5 : test R5 B5 22 15033 43480 3417 9883
    1610998912284106855769456749 977085763430832241672736210944 18 := by
  unfold test
  decide +kernel

theorem bound5_exact : exactVal R5 B5 22 15033 43480
    1168152889275177906235096808569 708495548270167254878283366400000 := by
  unfold exactVal
  decide +kernel

theorem bound5_tight : test R5 B5 22 157879 456634 15033 43480
    1168152889275177906235096808569 708495548270167254878283366400000 23 := by
  unfold test
  decide +kernel

theorem bound5_tight_exact : exactVal R5 B5 22 157879 456634
    15673714979759994163603416177079938391
    9506253325201064188052898478602128982016 := by
  unfold exactVal
  decide +kernel

theorem bound6 : test R6 B6 34 19547 69028 1609 5682
    74914549705283230600451866438529054135
    1657108492662805434606443703473304860884992 22 := by
  unfold test
  decide +kernel

theorem bound6_exact : exactVal R6 B6 34 19547 69028
    215900042162730926088628274586379576970198961019
    4775705051176300900732593966454836906269086029185024 := by
  unfold exactVal
  decide +kernel

theorem bound6_tight : test R6 B6 34 88766 313467 19547 69028
    215900042162730926088628274586379576970198961019
    4775705051176300900732593966454836906269086029185024 26 := by
  unfold test
  decide +kernel

theorem bound6_tight_exact : exactVal R6 B6 34 88766 313467
    177317484356058583191507813054634696381717660665298943
    3922259566132139792965847407095371200939231757396361609216 := by
  unfold exactVal
  decide +kernel

/-- Sign change of the derivative of `P5` on a rational interval, so `P5` has a
stationary point there.  Uniqueness of the stationary point and irrationality of
its location are NOT proved here. -/
theorem stationary5 :
    71423 * 456634 < 157879 * 206577 ∧
    derivPos 5 71423 206577 < derivNeg 5 71423 206577 ∧
    derivNeg 5 157879 456634 < derivPos 5 157879 456634 := by
  unfold derivPos derivNeg
  decide +kernel

/-- Same as `stationary5`, for `P6`. -/
theorem stationary6 :
    88766 * 69028 < 19547 * 313467 ∧
    derivPos 6 88766 313467 < derivNeg 6 88766 313467 ∧
    derivNeg 6 19547 69028 < derivPos 6 19547 69028 := by
  unfold derivPos derivNeg
  decide +kernel

/-- Numeric sanity check on literal numerals only.  It is not connected to `R5`, `B5`,
`R6`, `B6`; the rank histogram behind the decomposition 2320 + 4515 + 1890 is
recomputed (not kernel-checked) by `verify_ramsey_k5_k6.py`. -/
theorem ranks :
    180 + 180 + 4*240 + 12*30 + 32*20 = 2320 ∧
    2520 + 315 + 4*420 = 4515 ∧
    2*1890 > 2320 ∧ 2320 + 4515 + 1890 = 8725 := by
  decide +kernel

end Cube
