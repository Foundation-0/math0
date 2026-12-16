import Init

namespace BalaInert

theorem fuel (a b x : Nat) (ha : x < a) (hb : x < b) :
    Nat.div.go 2 (by decide) a x ha = Nat.div.go 2 (by decide) b x hb := by
  induction a generalizing b x with
  | zero => exact False.elim (Nat.not_lt_zero _ ha)
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ hb)
    | succ b =>
      rw [Nat.div.go, Nat.div.go]
      split
      · exact congrArg Nat.succ (ih _ _ _ _)
      · rfl

theorem halfStep (x : Nat) : (x+2)/2 = x/2+1 := by
  change Nat.div (x+2) 2 = Nat.div x 2 + 1
  unfold Nat.div
  change Nat.div.go 2 (by decide) (x+3) (x+2) (Nat.lt_succ_self _) =
    Nat.div.go 2 (by decide) (x+1) x (Nat.lt_succ_self _) + 1
  rw [Nat.div.go, dite_eq_left (Nat.le_add_left 2 x)]
  exact congrArg Nat.succ (fuel _ _ x _ _)

theorem pairs (P : Nat → Prop) (a : P 0) (b : P 1)
    (step : ∀ n, P n → P (n+2)) (n : Nat) : P n := by
  have both : P n ∧ P (n+1) := by
    induction n with
    | zero => exact ⟨a,b⟩
    | succ n ih => exact ⟨ih.2, step n ih.1⟩
  exact both.1

def floorBound (r : Nat) := 5*r/2 - 2

theorem floorStep (r : Nat) (hr : 2 ≤ r) :
    floorBound (r+2) = floorBound r + 5 := by
  cases r with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hr)
  | succ r =>
    cases r with
    | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hr))
    | succ r =>
      unfold floorBound
      rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ]
      repeat rw [halfStep]
      rfl

theorem extraDigits (n : Nat) :
    floorBound (n+2) = (2*(n+2)-1) + ((n+2)/2-1) := by
  refine pairs (fun k => floorBound (k+2) = (2*(k+2)-1) + ((k+2)/2-1)) rfl rfl ?_ n
  intro k ih
  rw [floorStep _ (Nat.le_add_left 2 k), ih, halfStep (k+2), halfStep k,
      Nat.mul_succ 2 (k+3), Nat.mul_succ 2 (k+2)]
  change (2*k+3 + k/2) + 5 = (2*k+3+4) + (k/2+1)
  rw [← Nat.add_assoc (2*k+3+4), Nat.add_assoc (2*k+3) 4, Nat.add_comm 4 (k/2)]
  rw [← Nat.add_assoc (2*k+3)]

theorem errorBudget (n : Nat) : floorBound (n+4) ≤ 3*(n+4)-4 := by
  refine pairs (fun k => floorBound (k+4) ≤ 3*(k+4)-4) (by decide) (by decide) ?_ n
  intro k ih
  rw [floorStep _ (Nat.le_add_left 2 (k+2))]
  exact Nat.le_trans (Nat.add_le_add_right ih 5) (by
    repeat rw [Nat.mul_succ]
    exact Nat.le_succ _)

-- Valuation form of F(r) = Q21(r) - p^5 F(r-2).
theorem inertFloor (v : Nat → Nat) (h2 : 3 ≤ v 2) (h3 : 5 ≤ v 3)
    (couple : ∀ r t, 4 ≤ r → t ≤ 3*r-4 → t ≤ v (r-2)+5 → t ≤ v r)
    (n : Nat) : floorBound (n+2) ≤ v (n+2) := by
  refine pairs (fun k => floorBound (k+2) ≤ v (k+2)) h2 h3 ?_ n
  intro k ih
  apply couple _ _ (Nat.le_add_left 4 k) (errorBudget k)
  rw [floorStep _ (Nat.le_add_left 2 k)]
  exact Nat.add_le_add_right ih 5

theorem oddBudget (k : Nat) : floorBound (2*k+3) = 5*k+5 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact (floorStep (2*k+3) (Nat.le_add_left 2 (2*k+1))).trans
      (congrArg (· + 5) ih)

theorem oddLift (d v : Nat → Nat) (first : 2 ≤ d 1)
    (bound : ∀ n, floorBound (n+2) ≤ v (n+2))
    (raw : ∀ k t, t ≤ v (2*k+3) → t ≤ d (2*k+1)+3 → t ≤ d (2*k+3))
    (k : Nat) : 3*k+2 ≤ d (2*k+1) := by
  induction k with
  | zero => exact first
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    apply raw k _ _ (Nat.add_le_add_right ih 3)
    have h := bound (2*k+1)
    rw [oddBudget] at h
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right k (by decide : 3 ≤ 5)) 5) h

theorem oddExact (d v : Nat → Nat) (first : d 1 = 2) (third : d 3 = 5)
    (bound : ∀ n, floorBound (n+2) ≤ v (n+2))
    (strict : ∀ k, d (2*k+1)+3 < v (2*k+3) → d (2*k+3) = d (2*k+1)+3)
    (k : Nat) : d (2*k+1) = 3*k+2 := by
  cases k with
  | zero => exact first
  | succ k =>
    induction k with
    | zero => exact third
    | succ k ih =>
      apply Eq.trans (strict (k+1) ?_)
      · rw [ih, Nat.mul_succ 3 (k+1)]
      rw [ih]
      have h := bound (2*(k+1)+1)
      rw [oddBudget, Nat.mul_succ 5] at h
      rw [Nat.mul_succ 3]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right k (by decide : 3 ≤ 5)) 9)
        (Nat.le_trans (Nat.le_succ _) h)

-- All harmonic numerators below are magnitudes. Both sums have a minus sign.
def fac (n : Nat) : Nat := Nat.rec 1 (fun i a => (i+1)*a) n
def bin (n k : Nat) := fac n / (fac k * fac (n-k))
def sumTo (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun i a => a + f (i+1)) n
def denom (p : Nat) := fac (p/2) * 4^(p/2)
def mag (s p : Nat) (multi : Bool) :=
  sumTo (p/2) fun k =>
    let c := s*k/p
    (if multi then c else min c 1) * bin (2*k) k * (denom p / (k*4^k))

theorem harmonicSeven :
    bin 4 2 * (3*4^3) * 24 + bin 6 3 * (2*4^2) * 24 = 7*(2*4^2)*(3*4^3) ∧
    mag 4 7 true * 24 = 7 * denom 7 ∧ 7 % 7 = 0 ∧ 7 % 49 ≠ 0 ∧ 24 % 7 ≠ 0 := by
  decide +kernel

-- Encode signed powers of -4 in Z/q.
def value (q s m n : Nat) :=
  let term := fun k => bin n k * (q-4)^(n-k) * bin (2*k) k * bin (m*n+s*k) (s*k)
  (term 0 + sumTo n term) % q

def diff (q s m n p : Nat) := (value q s m (n*p) + q - value q s m n) % q

def checkRow (s p a b c d v : Nat) : Bool :=
  let x := diff (p^3) s 1 1 p
  mag s p false * b == denom p * a &&
  mag s p true * d == denom p * c &&
  denom p % p != 0 && b % p != 0 && d % p != 0 &&
  x*d % (p^2) == 4*p*c % (p^2) &&
  x % (p^v) == 0 && x % (p^(v+1)) != 0 &&
  (c % p == 0) == (v == 2)

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem neighbors3 : (
    checkRow 3 5 3 16 3 16 1 &&
    checkRow 3 7 5 48 5 48 1 &&
    checkRow 3 11 301 2560 301 2560 1 &&
    checkRow 3 13 889 10240 889 10240 1 &&
    checkRow 3 17 168949 1835008 168949 1835008 1 &&
    checkRow 3 19 1239953 16515072 1239953 16515072 1 &&
    checkRow 3 23 633113 8110080 633113 8110080 1 &&
    checkRow 3 29 69464204611 1007639592960 69464204611 1007639592960 1 &&
    checkRow 3 31 1535360797 25190989824 1535360797 25190989824 1 &&
    checkRow 3 37 2244492654289 39865886441472 2244492654289 39865886441472 1 &&
    checkRow 3 41 428205199788599 7457987371204608 428205199788599 7457987371204608 1 &&
    checkRow 3 43 392057649050429 7457987371204608 392057649050429 7457987371204608 1) = true := by decide +kernel

theorem neighbors4 : (
    checkRow 4 5 3 16 3 16 1 &&
    checkRow 4 7 7 24 7 24 2 &&
    checkRow 4 11 1703 7680 1703 7680 1 &&
    checkRow 4 13 1589 10240 1589 10240 1 &&
    checkRow 4 17 1296329 9175040 1296329 9175040 1 &&
    checkRow 4 19 13368661 82575360 13368661 82575360 1 &&
    checkRow 4 23 8265071 56770560 8265071 56770560 1 &&
    checkRow 4 29 344893778633 3022918778880 344893778633 3022918778880 1 &&
    checkRow 4 31 46750924771 377864847360 46750924771 377864847360 1 &&
    checkRow 4 37 225055956147431 2192623754280960 225055956147431 2192623754280960 1 &&
    checkRow 4 41 104578926246737081 1066492194082258944 104578926246737081 1066492194082258944 1 &&
    checkRow 4 43 15827760641052053 152356027726036992 15827760641052053 152356027726036992 1) = true := by decide +kernel

theorem neighbors5 : (
    checkRow 5 5 11 16 7 8 1 &&
    checkRow 5 7 7 24 19 48 1 &&
    checkRow 5 11 1703 7680 2081 7680 1 &&
    checkRow 5 13 7967 30720 4561 15360 1 &&
    checkRow 5 17 1923529 9175040 1211657 4587520 1 &&
    checkRow 5 19 19013461 82575360 11371093 41287680 1 &&
    checkRow 5 23 11059247 56770560 206840633 908328960 2 &&
    checkRow 5 29 549008272073 3022918778880 46994145967 215922769920 1 &&
    checkRow 5 31 58058403811 377864847360 20067418541 107961384960 1 &&
    checkRow 5 37 972194403047093 6577871262842880 596949971894389 3288935631421440 1 &&
    checkRow 5 41 2180224609449514711 15997382911233884160 1316980022042166023 7998691455616942080 1 &&
    checkRow 5 43 324779369008417723 2285340415890554880 1346299682006196173 7998691455616942080 1) = true := by decide +kernel

theorem neighbors6 : (
    checkRow 6 5 11 16 7 8 1 &&
    checkRow 6 7 7 24 19 48 1 &&
    checkRow 6 11 3143 7680 2023 3840 1 &&
    checkRow 6 13 7967 30720 5317 15360 2 &&
    checkRow 6 17 8637787 27525120 5586011 13762560 1 &&
    checkRow 6 19 19013461 82575360 12606613 41287680 1 &&
    checkRow 6 23 14940047 56770560 9685919 28385280 1 &&
    checkRow 6 29 697792555721 3022918778880 64727512111 215922769920 1 &&
    checkRow 6 31 72265236451 377864847360 6806832029 26990346240 1 &&
    checkRow 6 37 1169034998175413 6577871262842880 109955449009507 469847947345920 1 &&
    checkRow 6 41 3051637924082587351 15997382911233884160 283581291259223729 1142670207945277440 1 &&
    checkRow 6 43 380878938619988923 2285340415890554880 1753558113776546333 7998691455616942080 1) = true := by decide +kernel

theorem neighbors7 : (
    checkRow 7 5 11 16 7 8 1 &&
    checkRow 7 7 19 24 19 16 1 &&
    checkRow 7 11 3143 7680 553 960 1 &&
    checkRow 7 13 13727 30720 19649 30720 1 &&
    checkRow 7 17 8637787 27525120 13202449 27525120 1 &&
    checkRow 7 19 27615061 82575360 6436861 13762560 1 &&
    checkRow 7 23 14940047 56770560 367023529 908328960 1 &&
    checkRow 7 29 697792555721 3022918778880 1036787872279 3022918778880 1 &&
    checkRow 7 31 90863271907 377864847360 272022662971 755729694720 1 &&
    checkRow 7 37 1416347540772533 6577871262842880 304852794478889 939695894691840 1 &&
    checkRow 7 41 3653102027678783191 15997382911233884160 757585930618867123 2285340415890554880 1 &&
    checkRow 7 43 3144868897691996701 15997382911233884160 4649090474263871191 15997382911233884160 1) = true := by decide +kernel

theorem neighbors8 : (
    checkRow 8 5 11 16 17 16 1 &&
    checkRow 8 7 19 24 19 16 1 &&
    checkRow 8 11 3143 7680 653 960 1 &&
    checkRow 8 13 13727 30720 21161 30720 1 &&
    checkRow 8 17 8637787 27525120 14026129 27525120 1 &&
    checkRow 8 19 27615061 82575360 14904149 27525120 1 &&
    checkRow 8 23 20853647 56770560 171503623 302776320 1 &&
    checkRow 8 29 904437394121 3022918778880 1404460848859 3022918778880 1 &&
    checkRow 8 31 116693876707 377864847360 180697725353 377864847360 1 &&
    checkRow 8 37 1740102141990581 6577871262842880 2707192438486559 6577871262842880 1 &&
    checkRow 8 41 3653102027678783191 15997382911233884160 830778342681222163 2285340415890554880 1 &&
    checkRow 8 43 3746333001288192541 15997382911233884160 5955214276842884791 15997382911233884160 1) = true := by decide +kernel

theorem neighbors9 : (
    checkRow 9 5 11 16 17 16 1 &&
    checkRow 9 7 19 24 19 16 1 &&
    checkRow 9 11 3143 7680 6127 7680 2 &&
    checkRow 9 13 13727 30720 6379 7680 1 &&
    checkRow 9 17 13798747 27525120 5694811 6881280 1 &&
    checkRow 9 19 27615061 82575360 48885187 82575360 1 &&
    checkRow 9 23 20853647 56770560 367130891 605552640 1 &&
    checkRow 9 29 904437394121 3022918778880 7216475393 13495173120 1 &&
    checkRow 9 31 116693876707 377864847360 58701569623 107961384960 1 &&
    checkRow 9 37 1740102141990581 6577871262842880 12087942185326561 26311485051371520 1 &&
    checkRow 9 41 4440473217841075927 15997382911233884160 1854517811119810807 3999345727808471040 1 &&
    checkRow 9 43 4533704191450485277 15997382911233884160 1877990751309717157 3999345727808471040 1) = true := by decide +kernel

theorem neighbors10 : (
    checkRow 10 5 11 16 7 4 1 &&
    checkRow 10 7 19 24 31 24 1 &&
    checkRow 10 11 3143 7680 6127 7680 2 &&
    checkRow 10 13 13727 30720 863 960 1 &&
    checkRow 10 17 13798747 27525120 5900731 6881280 1 &&
    checkRow 10 19 43097941 82575360 18786133 20643840 1 &&
    checkRow 10 23 20853647 56770560 212863027 302776320 1 &&
    checkRow 10 29 1219324766921 3022918778880 25570610213 35987128320 1 &&
    checkRow 10 31 116693876707 377864847360 61890891649 107961384960 1 &&
    checkRow 10 37 2189761310348981 6577871262842880 960588614396821 1644467815710720 1 &&
    checkRow 10 41 4440473217841075927 15997382911233884160 2045912020689620207 3999345727808471040 1 &&
    checkRow 10 43 4533704191450485277 15997382911233884160 2107187337476339957 3999345727808471040 1) = true := by decide +kernel

-- Binary splitting. A block stores the ratio of its last endpoint
-- to its first, and the sum excluding its right endpoint, both scaled by D.
structure Block where
  num : Nat
  den : Nat
  pos : Nat
  neg : Nat

def join (a b : Block) : Block :=
  ⟨a.num*b.num, a.den*b.den, a.pos*b.den + a.num*b.pos, a.neg*b.den + a.num*b.neg⟩

def rising (s x : Nat) : Nat := Nat.rec 1 (fun i a => a*(x+i+1)) s

def block (s n upper fuel : Nat) : Nat → Nat → Block :=
  Nat.rec (motive := fun _ => Nat → Nat → Block)
    (fun _ _ => ⟨1,1,0,0⟩)
    (fun _ recB i j =>
      if i+1 == j then
        let d := 2*(i+1)*(i+1)*rising s (s*i)
        let a := (n-i)*(2*i+1)*rising s (upper+s*i)
        if i%2 == n%2 then ⟨a,d,d,0⟩ else ⟨a,d,0,d⟩
      else
        let mid := (i+j)/2
        join (recB i mid) (recB mid j)) fuel

-- All lengths below have n+1 ≤ 2^20.
def exactResidue (q s upper n : Nat) :=
  let a := block s n upper 21 0 (n+1)
  let u := (a.pos - a.neg) * 4^n / a.den
  let v := (a.neg - a.pos) * 4^n / a.den
  (u%q + q - v%q) % q

def tower (q s m n p depth : Nat) :=
  (List.range (depth+1)).map fun r => exactResidue q s (m*(n*p^r)) (n*p^r)

def row3 := [40672,1294926184208401297,315824110494495047,1350262766041370047,
  530903650318713797,1337963647877307547,906490869556995047,378155298267932547,
  1391434259449573172]
def row4 := [241972,973830281520028172,287597957321715672,1333882822337340672,
  486073325267028172,373095572581481297,1330756247630309422,279330313792418797,
  1471423209300231297]
def seven := [6,15014096,3617289602493230,51186375066377284,51882980068758411,
  22878855227771248,58979460361104191]

def differences (q : Nat) (xs : List Nat) :=
  xs.zipWith (fun a b => (b+q-a)%q) xs.tail

def orders (p : Nat) (xs es : List Nat) : Bool :=
  xs.length == es.length &&
  (xs.zip es).all fun (x,e) => x % p^e == 0 && x % p^(e+1) != 0

def liftCheck (xs : List Nat) : Bool :=
  let ds := differences (7^20) xs
  let fs := ds.tail.zipWith (fun x y => x+7^3*y) (0::ds)
  orders 7 ds [2,3,5,6,8,9] && orders 7 fs [3,5,8,10,13]

theorem sevenOrders : liftCheck seven = true := by decide +kernel

theorem jacobsthalRows :
    orders 5 (differences (5^26) row3) [4,7,10,12,15,18,21,24] = true ∧
    orders 5 (differences (5^26) row4) [2,6,9,14,16,19,22,25] = true := by
  decide +kernel

theorem residualFailure :
    diff (5^7) 6 5 1 5 % 125 = 0 ∧ diff (5^7) 6 5 5 5 % 125 = 0 ∧
    diff (5^7) 6 5 5 5 % 625 ≠ 0 ∧ diff (5^7) 6 5 5 5 % (5^6) ≠ 0 := by
  decide +kernel

theorem initialSeven : tower (7^20) 4 1 1 7 3 = seven.take 4 := by decide +kernel
theorem initialThree : tower (5^26) 5 3 2 5 4 = row3.take 5 := by decide +kernel
theorem initialFour : tower (5^26) 5 4 2 5 4 = row4.take 5 := by decide +kernel

def scaled3 := [40672, 1233629045824807547, 378834986773791922, 778370572926135672, 1174012231861682547, 1035770959889026297, 146889276539416922, 795387811695666922]
def scaled4 := [35672, 70946831547653172, 1324775704583434422, 554032635569762547, 1109773429026793797, 968684256663512547, 1213931143870543797, 577353537669371922]

def collapseCheck (xs ys : List Nat) :=
  ((xs.tail.zip ys).zip [3,6,9,12,15,18,21,24]).all fun ((x,y),e) =>
    x % 5^e == y % 5^e

theorem collapseOrders :
    collapseCheck row3 scaled3 = true ∧ collapseCheck row4 scaled4 = true := by
  decide +kernel

def inertTrial (s p : Nat) :=
  let xs := tower (p^8) s 1 1 p 3
  orders p (differences (p^8) xs) (if p == 7 then [2,3,5] else [1,3,4])

def scaledTower (m : Nat) :=
  (List.range 8).map fun i =>
    let n := 2*5^(i+1)
    exactResidue (5^26) 1 (m*n/5) n

def replay : Bool :=
  scaledTower 3 == scaled3 && scaledTower 4 == scaled4 &&
  tower (7^20) 4 1 1 7 6 == seven &&
  tower (5^26) 5 3 2 5 8 == row3 &&
  tower (5^26) 5 4 2 5 8 == row4 &&
  [5,11,17,23,29,41].all (inertTrial 3) &&
  [7,11,19,23,31,43].all (inertTrial 4)

#eval show IO Unit from do
  unless replay do throw (IO.userError "residue replay failed")

-- With A = X^5, B = σX, Z = (A/B-1)/5, write H = Z - 5Z²/2
-- modulo 25. Twice (1+5Z)(H-5H²/2) has coefficients 2 and 0.
-- The surviving extraction is CT G B Z = (V(5)-V(1))/5.
def truncatedCT (second : Nat) : Nat :=
  let linear := 2
  let moment := diff 125 3 1 1 5 / 5
  let quadratic := 2*5 - (5+5)
  ((linear * moment + quadratic * second) * 13) % 25

theorem quadraticCancellation (second : Nat) : truncatedCT second = 17 := by
  unfold truncatedCT
  change ((2 * (diff 125 3 1 1 5 / 5) + 0 * second) * 13) % 25 = 17
  rw [Nat.zero_mul]
  decide +kernel

theorem modularObstruction :
    2*5 = 5+5 ∧ value 100000 3 1 5 = 18464 ∧ value 100000 3 1 1 = 4 ∧
    diff 125 3 1 1 5 = 85 ∧ (∀ second, truncatedCT second % 5 ≠ 0 ∧
    truncatedCT second % 25 ≠ 0) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro second
  rw [quadraticCancellation]
  decide +kernel

theorem cancelTail (a b : Nat) : a+b-b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub, ih]

theorem cubicGuard (r v : Nat) (h : 3*r ≤ v) : 2*r ≤ v-r := by
  rw [Nat.succ_mul 2] at h
  have t := Nat.sub_le_sub_right h r
  rw [cancelTail] at t
  exact t

theorem guardExamples :
    diff 625 3 0 1 5 % 125 = 0 ∧ diff 625 4 0 1 5 % 125 = 0 ∧
    diff 625 1 1 1 5 % 125 = 0 ∧ diff 625 2 1 1 5 % 125 = 0 := by
  decide +kernel

theorem sharpFromThree (v : Nat → Nat) (h3 : v 3 = 5) (h4 : v 4 = 8)
    (strict : ∀ r, 5 ≤ r → v (r-2)+5 < 3*r-4 → v r = v (r-2)+5)
    (n : Nat) : v (n+3) = floorBound (n+3) := by
  refine pairs (fun k => v (k+3) = floorBound (k+3)) h3 h4 ?_ n
  intro k ih
  rw [floorStep _ (Nat.le_add_left 2 (k+1))]
  apply Eq.trans (strict _ (Nat.le_add_left 5 k) ?_) (congrArg (· + 5) ih)
  change v (k+3)+5 < 3*(k+5)-4
  rw [ih, ← floorStep _ (Nat.le_add_left 2 (k+1))]
  suffices ∀ i, floorBound (i+5) < 3*(i+5)-4 from this k
  intro i
  refine pairs (fun j => floorBound (j+5) < 3*(j+5)-4) (by decide) (by decide) ?_ i
  intro j hj
  rw [floorStep _ (Nat.le_add_left 2 (j+3))]
  exact Nat.le_trans (Nat.add_le_add_right hj 5) (by
    repeat rw [Nat.mul_succ]
    exact Nat.le_succ _)
#print axioms collapseOrders
#print axioms quadraticCancellation
#print axioms fuel
#print axioms halfStep
#print axioms pairs
#print axioms floorStep
#print axioms extraDigits
#print axioms errorBudget
#print axioms inertFloor
#print axioms oddBudget
#print axioms oddLift
#print axioms oddExact
#print axioms harmonicSeven
#print axioms neighbors3
#print axioms neighbors4
#print axioms neighbors5
#print axioms neighbors6
#print axioms neighbors7
#print axioms neighbors8
#print axioms neighbors9
#print axioms neighbors10
#print axioms sevenOrders
#print axioms jacobsthalRows
#print axioms residualFailure
#print axioms initialSeven
#print axioms initialThree
#print axioms initialFour
#print axioms modularObstruction
#print axioms cancelTail
#print axioms cubicGuard
#print axioms guardExamples
#print axioms sharpFromThree
end BalaInert
