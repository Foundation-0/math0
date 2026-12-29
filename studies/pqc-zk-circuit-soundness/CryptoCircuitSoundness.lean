import Init

/- Integer lane contracts and exact polynomial identities. A doubling is one
   addition. All unqualified divisions of integers use Euclidean division. -/
set_option autoImplicit false
open Lean.Grind
namespace Circuit

section Linear
variable {R : Type} [CommRing R]
abbrev Quad (A : Type) := A × A × A × A

def blockB (a b c d : R) : Quad R :=
  let u := a+b
  let v := c+d
  let s := u+v
  (s+(u+b), s+(b+(c+c)), s+(v+d), s+(d+(a+a)))

def blockH (a b c d : R) : Quad R :=
  let u := a+b
  let v := c+d
  let r := v+(b+b)
  let s := u+(d+d)
  let t := r+s
  let f := (u+u)+(u+u)
  let g := (v+v)+(v+v)
  (f+t, f+r, g+t, g+s)

theorem circulant (a b c d : R) :
    blockB a b c d = (2*a+3*b+c+d, a+2*b+3*c+d, a+b+2*c+3*d, 3*a+b+c+2*d) := by
  simp only [blockB, Prod.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

theorem four_rows (a b c d : R) :
    blockH a b c d = (5*a+7*b+c+3*d, 4*a+6*b+c+d, a+3*b+5*c+7*d, a+b+4*c+6*d) := by
  simp only [blockH, Prod.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

def total {I : Type} (v : I → R) : List I → R
  | [] => 0
  | i :: is => v i + total v is

-- The distinguished block is listed once, followed by all other blocks.
theorem external_row {I : Type} (block dense : I → R) (h : ∀ i, block i = dense i)
    (i : I) (rest : List I) :
    block i + total block (i :: rest) = 2*dense i + total dense rest := by
  rw [funext h, total]
  grind

theorem mix_three (x y z : R) : (x+y)+(x+z) = 2*x+y+z := by grind

theorem mix_six (a b c d e f x : R) :
    ((a+b)+(c+d))+((e+f)+x) = (a+b+c+d+e+f)+x := by grind

theorem internal_row {I : Type} (v : I → R) (d : R) (i : I) (rest : List I) :
    total v (i :: rest) + d*v i = (1+d)*v i + total v rest := by
  rw [total]
  grind

theorem negative_two (x tail : R) :
    (tail-x, tail+x) = ((tail+x) + (-2)*x, x+tail) := by
  simp only [Prod.mk.injEq]
  exact ⟨by grind, by grind⟩

def butterfly (z a b : R) : R × R :=
  let t := z*b
  (a+t,a-t)

theorem radix_two (z a b : R) :
    butterfly z a b = (1*a+z*b, 1*a+(-z)*b) := by
  simp only [butterfly, Prod.mk.injEq]
  exact ⟨by grind, by grind⟩

def radixFour (z u v a b c d : R) : Quad R :=
  let l := butterfly z a c
  let h := butterfly z b d
  let p := butterfly u l.1 h.1
  let q := butterfly v l.2 h.2
  (p.1,p.2,q.1,q.2)

theorem radix_four (z u v a b c d : R) :
    radixFour z u v a b c d =
      (a+u*b+z*c+(z*u)*d, a-u*b+z*c-(z*u)*d,
       a+v*b-z*c-(z*v)*d, a-v*b-z*c+(z*v)*d) := by
  simp only [radixFour, butterfly, Prod.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

theorem inverse_pair (z a b : R) :
    (a+b, z*(b-a)) = (a+b, (-z)*a+z*b) := by
  simp only [Prod.mk.injEq]
  exact ⟨True.intro, by grind⟩

-- Binary shifts represented as repeated doubling in the ring.
def sh (x : R) : Nat → R
  | 0 => x
  | k+1 => sh x k + sh x k

theorem shift_exact (x : R) (k : Nat) : sh x k = (2:R)^k*x := by
  induction k with
  | zero => rw [sh, Semiring.pow_zero, Semiring.one_mul]
  | succ n ih => rw [sh, ih, Semiring.pow_succ]; grind

theorem fused_four (z u v a b c d : R) :
    let t := z*c
    let r := u*b+(z*u)*d
    let s := v*b-(z*v)*d
    (a+t+r, a+t-r, a-t+s, a-t-s) = radixFour z u v a b c d := by
  simp only [radix_four, Prod.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩
end Linear

namespace Reduction

def limb (x inv h : Int) := (x*inv + h) % (2*h) - h
def redc (x q inv h : Int) := (x - limb x inv h * q) / (2*h)

theorem limb_range (x inv h : Int) (hh : 0 < h) :
    -h ≤ limb x inv h ∧ limb x inv h < h := by
  have a := Int.emod_nonneg (x*inv+h) (b := 2*h) (by omega)
  have b := Int.emod_lt_of_pos (x*inv+h) (b := 2*h) (by omega)
  unfold limb
  omega

theorem cancellation (x q inv h k : Int) (hi : inv*q = 1+k*(2*h)) :
    2*h ∣ x - limb x inv h * q := by
  let s := (x*inv+h)/(2*h)
  have e : limb x inv h = x*inv - s*(2*h) := by
    have t := Int.ediv_mul_add_emod (x*inv+h) (2*h)
    unfold limb s
    omega
  refine ⟨s*q-x*k, ?_⟩
  rw [e, Int.sub_mul, Int.mul_assoc x inv q, hi]
  grind

theorem montgomery_congruence (x q inv h k : Int) (hi : inv*q = 1+k*(2*h)) :
    redc x q inv h * (2*h) % q = x % q := by
  unfold redc
  rw [Int.ediv_mul_cancel (cancellation x q inv h k hi), Int.sub_mul_emod_self_right]

theorem montgomery (x q inv h k : Int) (hh : 0 < h) (hq : 0 < q)
    (hi : inv*q = 1+k*(2*h)) (hx : -h*q ≤ x ∧ x < h*q) :
    redc x q inv h * (2*h) % q = x % q ∧
    -q < redc x q inv h ∧ redc x q inv h < q := by
  have e : redc x q inv h * (2*h) = x - limb x inv h * q :=
    Int.ediv_mul_cancel (cancellation x q inv h k hi)
  have a := limb_range x inv h hh
  have b := Int.mul_lt_mul_of_pos_right a.2 hq
  have c := Int.mul_le_mul_of_nonneg_right a.1 (Int.le_of_lt hq)
  refine ⟨by rw [e, Int.sub_mul_emod_self_right], ?_, ?_⟩
  · apply Int.lt_of_mul_lt_mul_right (a := 2*h) _ (by omega)
    rw [e]
    have f : -q*(2*h) = -2*(h*q) := by grind
    rw [f]
    rw [Int.neg_mul] at hx
    omega
  · apply Int.lt_of_mul_lt_mul_right (a := 2*h) _ (by omega)
    rw [e]
    have f : q*(2*h) = 2*(h*q) := by grind
    rw [f]
    rw [Int.neg_mul] at c
    omega

def barrett (x q mu r : Int) := x - (x*mu/r)*q

theorem reciprocal (x q mu r : Int) (hq : 0 < q) (hr : 0 < r)
    (hx : 0 ≤ x ∧ x < r) (hm : mu = r/q) :
    barrett x q mu r % q = x % q ∧
    0 ≤ barrett x q mu r ∧ barrett x q mu r < 2*q := by
  let s := (x*mu)%r
  let d := r%q
  have hs : 0 ≤ s ∧ s < r :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hr⟩
  have hd : 0 ≤ d ∧ d < q :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hq⟩
  have e : barrett x q mu r * r = s*q + d*x := by
    have a : s = x*mu - (x*mu/r)*r := by
      have t := Int.ediv_mul_add_emod (x*mu) r
      unfold s
      omega
    have b : d = r - mu*q := by
      have t := Int.ediv_mul_add_emod r q
      unfold d
      rw [hm]
      omega
    rw [a,b]
    unfold barrett
    grind
  have u := Int.mul_nonneg hs.1 (Int.le_of_lt hq)
  have v := Int.mul_nonneg hd.1 hx.1
  have w := Int.mul_lt_mul_of_pos_right hs.2 hq
  have y := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hd.2) hx.1
  have z := Int.mul_lt_mul_of_pos_left hx.2 hq
  refine ⟨Int.sub_mul_emod_self_right _ _ _, ?_, ?_⟩
  · apply Int.le_of_mul_le_mul_right _ hr
    rw [Int.zero_mul, e]
    omega
  · apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt hr)
    rw [e, Int.mul_assoc]
    rw [Int.mul_comm r q] at w
    omega

def rounded (x : Int) := x - ((20159*x + 33554432)/67108864)*3329
theorem centered (x : Int) (hx : -32768 ≤ x ∧ x < 32768) :
    rounded x % 3329 = x % 3329 ∧ -1664 ≤ rounded x ∧ rounded x ≤ 1664 := by
  unfold rounded
  exact ⟨Int.sub_mul_emod_self_right _ _ _, by omega⟩

def reduce32 (x : Int) := x - ((x + 4194304)/8388608)*8380417
theorem rounded32 (x : Int) (hx : -2147483648 ≤ x ∧ x ≤ 2143289343) :
    reduce32 x % 8380417 = x % 8380417 ∧ -6283009 ≤ reduce32 x ∧ reduce32 x ≤ 6283008 := by
  unfold reduce32
  refine ⟨Int.sub_mul_emod_self_right _ _ _, ?_⟩
  by_cases h : (x + 4194304)/8388608 = -256 <;> omega
end Reduction
namespace Lane
structure Box where
  lo : Int
  hi : Int

def Box.mem (b : Box) (x : Int) := b.lo ≤ x ∧ x ≤ b.hi
def Box.plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Box.minus (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def Box.inside (a b : Box) := b.lo ≤ a.lo ∧ a.hi ≤ b.hi

theorem pair {a b : Box} {x y : Int} (hx : a.mem x) (hy : b.mem y) :
    (a.plus b).mem (x+y) ∧ (a.minus b).mem (x-y) := by
  simp only [Box.mem,Box.plus,Box.minus] at *
  omega

-- A trace follows either output through arbitrarily many butterfly stages.
-- The other input can depend on the entire preceding execution.
inductive Trace (lane : Box) : Box → Int → List Int → Prop where
  | stop (a : Box) (x : Int) : Trace lane a x []
  | step {a b : Box} {x y z : Int} {zs : List Int}
      (hy : b.mem y) (choose : Bool)
      (safeP : (a.plus b).inside lane) (safeM : (a.minus b).inside lane)
      (out : z = if choose then x+y else x-y)
      (tail : Trace lane (if choose then a.plus b else a.minus b) z zs) :
      Trace lane a x (z :: zs)

theorem every_stage {lane a : Box} {x : Int} {zs : List Int}
    (run : Trace lane a x zs) (hx : a.mem x) :
    ∀ v ∈ zs, lane.mem v := by
  induction run with
  | stop => simp
  | @step a b x y z zs hy choose hp hm out tail ih =>
    have p := pair hx hy
    have hz : (if choose then a.plus b else a.minus b).mem z := by
      rw [out]
      cases choose
      · exact p.2
      · exact p.1
    intro v hv
    rcases List.mem_cons.mp hv with e | h
    · subst v
      cases choose <;> simp only [Bool.false_eq_true, ite_false, ite_true,
        Box.mem, Box.inside] at * <;> omega
    · exact ih hz v h

def band (r x : Int) := -r ≤ x ∧ x ≤ r

theorem band_mul {r s x y : Int} (hx : band r x) (hy : band s y) :
    band (r*s) (x*y) := by
  unfold band at *
  have hr : 0 ≤ r := by omega
  have hs : 0 ≤ s := by omega
  have a := Int.mul_le_mul_of_nonneg_left hy.1 hr
  have b := Int.mul_le_mul_of_nonneg_left hy.2 hr
  rw [Int.mul_neg] at a
  by_cases h : 0 ≤ y
  · have c := Int.mul_le_mul_of_nonneg_right hx.1 h
    have d := Int.mul_le_mul_of_nonneg_right hx.2 h
    rw [Int.neg_mul] at c
    omega
  · have c := Int.mul_le_mul_of_nonneg_right hx.1 (show 0 ≤ -y by omega)
    have d := Int.mul_le_mul_of_nonneg_right hx.2 (show 0 ≤ -y by omega)
    rw [Int.neg_mul, Int.mul_neg r, Int.mul_neg x] at c
    rw [Int.mul_neg x, Int.mul_neg r] at d
    omega

theorem capacity (limit m n : Int) (hm : 0 < m) :
    n ≤ limit/m ↔ n*m ≤ limit := Int.le_ediv_iff_mul_le hm

theorem exact_end (limit m : Int) (hm : 0 < m) :
    (limit/m)*m ≤ limit ∧ limit < (limit/m+1)*m := by
  have a := (capacity limit m (limit/m) hm).mp (Int.le_refl _)
  have b := (Int.ediv_lt_iff_lt_mul (a := limit) (b := limit/m+1) hm).mp (by omega)
  exact ⟨a,b⟩

def acc : List Int → Int
  | [] => 0
  | x :: xs => x + acc xs

theorem acc_bound (m : Int) (xs : List Int) (h : ∀ x ∈ xs, band m x) :
    band (xs.length * m) (acc xs) := by
  induction xs with
  | nil => simp [acc, band]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [acc, List.length_cons, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul, band] at *
    omega

theorem sharp (m : Int) (n : Nat) :
    acc (List.replicate n m) = n*m := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    rw [List.replicate_succ, acc, ih, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

-- Exact rational relaxation, including nonintegral intermediate radii.
def contains (a b x : Rat) := a ≤ x ∧ x ≤ b
theorem rational_pair {l u v w x y : Rat} (hx : contains l u x) (hy : contains v w y) :
    contains (l+v) (u+w) (x+y) ∧ contains (l-w) (u-v) (x-y) := by
  have plus {a b c d : Rat} (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d :=
    Rat.le_trans ((Rat.add_le_add_right (c := c)).mpr h)
      ((Rat.add_le_add_left (c := b)).mpr k)
  simp only [contains, Rat.sub_eq_add_neg]
  exact ⟨⟨plus hx.1 hy.1, plus hx.2 hy.2⟩,
    ⟨plus hx.1 (Rat.neg_le_neg hy.2), plus hx.2 (Rat.neg_le_neg hy.1)⟩⟩

open Reduction

theorem kem_redc (x : Int) (hx : -109084672 ≤ x ∧ x < 109084672) :
    redc x 3329 (-3327) 32768 * 65536 % 3329 = x % 3329 ∧
    -3329 < redc x 3329 (-3327) 32768 ∧ redc x 3329 (-3327) 32768 < 3329 :=
  montgomery x 3329 (-3327) 32768 (-169) (by decide) (by decide) (by decide) hx

theorem dsa_redc (x : Int) (hx : -2147483648*8380417 ≤ x ∧ x < 2147483648*8380417) :
    redc x 8380417 58728449 2147483648 * 4294967296 % 8380417 = x % 8380417 ∧
    -8380417 < redc x 8380417 58728449 2147483648 ∧
      redc x 8380417 58728449 2147483648 < 8380417 :=
  montgomery x 8380417 58728449 2147483648 114592 (by decide) (by decide) (by decide) hx

def diffRadius (w : Int) := (1664*w+109084672)/65536

theorem product_step (d z w : Int) (hd : band w d) (hz : band 1664 z)
    (hw : w ≤ 32767) :
    band 2147483647 (d*z - limb (d*z) (-3327) 32768 * 3329) ∧
    band (diffRadius w) (redc (d*z) 3329 (-3327) 32768) ∧
    redc (d*z) 3329 (-3327) 32768 * 65536 % 3329 = d*z % 3329 := by
  have t := band_mul hd hz
  unfold band at t
  have b := limb_range (d*z) (-3327) 32768 (by decide)
  have c := kem_redc (d*z) (by omega)
  have e := Int.ediv_mul_cancel (cancellation (d*z) 3329 (-3327) 32768 (-169) (by decide))
  refine ⟨?_, ?_, c.1⟩
  · unfold band
    omega
  · unfold band diffRadius redc
    omega

-- Both operands have the same radius along each branch of the
-- uniform inverse plan. A reset is needed only before another stage.
def sumRadius (r : Int) := if 2*r > 16383 then 1664 else 2*r
def sumStep (r x : Int) := if 2*r > 16383 then rounded x else x

theorem safe_pair (a b r z : Int) (ha : band r a) (hb : band r b)
    (hr : r ≤ 16383) (hz : band 1664 z) :
    band 32767 (a+b) ∧ band 32767 (b-a) ∧
    band (sumRadius r) (sumStep r (a+b)) ∧
    sumStep r (a+b) % 3329 = (a+b) % 3329 ∧
    band (diffRadius (2*r)) (redc ((b-a)*z) 3329 (-3327) 32768) ∧
    sumRadius r ≤ 16383 ∧ diffRadius (2*r) ≤ 16383 := by
  unfold band at ha hb
  have g := product_step (b-a) z (2*r) (by unfold band; omega) hz (by omega)
  have h := centered (a+b) (by omega)
  refine ⟨by unfold band; omega, by unfold band; omega, ?_, ?_, g.2.1, ?_, ?_⟩
  · unfold band sumRadius sumStep
    split <;> omega
  · unfold sumStep
    split
    · exact h.1
    · rfl
  · unfold sumRadius
    split <;> omega
  · unfold diffRadius
    omega

-- Count the resets below a node whose multiplicity is m. Each history
-- splits equally between the sum and difference branches at the next level.
def resets : Nat → Nat → Int → Nat
  | 0, _, _ => 0
  | n+1, m, r =>
    (if 2*r > 16383 then m else 0) +
    resets n (m/2) (sumRadius r) + resets n (m/2) (diffRadius (2*r))

theorem reset_count : resets 6 128 3328 = 52 := by decide +kernel

theorem last_sum (a b r : Int) (ha : band r a) (hb : band r b) (hr : r ≤ 16383) :
    band 32767 (a+b) ∧ band 32767 (b-a) := by
  unfold band at *
  omega

-- For the widened inverse, no reset is required. This bound covers
-- every input to the final factor as well as all twiddle products.
theorem wide_step (a b z r : Int) (ha : band r a) (hb : band r b)
    (hr : 3328 ≤ r ∧ r ≤ 212992) (hz : band 1664 z) :
    band (2*r) (a+b) ∧ band (2*r) (b-a) ∧
    band 2147483647 ((b-a)*z - limb ((b-a)*z) (-3327) 32768 * 3329) ∧
    band (2*r) (redc ((b-a)*z) 3329 (-3327) 32768) := by
  unfold band at ha hb
  have d : band (2*r) (b-a) := by unfold band; omega
  have t := band_mul d hz
  have l := limb_range ((b-a)*z) (-3327) 32768 (by decide)
  unfold band at t
  refine ⟨by unfold band; omega, d, ?_, ?_⟩
  · unfold band
    omega
  · unfold band redc
    omega

theorem dsa_inverse_step (a b z r : Int) (ha : band r a) (hb : band r b)
    (hr : 8380416 ≤ r ∧ r ≤ 1072693248) (hz : band 4190208 z) :
    band (2*r) (a+b) ∧ band (2*r) (b-a) ∧ 2*r ≤ 2147483647 ∧
    band 8380416 (redc ((b-a)*z) 8380417 58728449 2147483648) := by
  unfold band at ha hb
  have d : band (2*r) (b-a) := by unfold band; omega
  have t := band_mul d hz
  unfold band at t
  have g := dsa_redc ((b-a)*z) (by omega)
  refine ⟨by unfold band; omega, d, by omega, ?_⟩
  unfold band
  omega

theorem wide_final (x : Int) (hx : band 425984 x) :
    band 2147483647 (x*1441 - limb (x*1441) (-3327) 32768 * 3329) ∧
    band 11031 (redc (x*1441) 3329 (-3327) 32768) ∧
    redc (x*1441) 3329 (-3327) 32768 * 65536 % 3329 = x*1441 % 3329 := by
  have l := limb_range (x*1441) (-3327) 32768 (by decide)
  refine ⟨?_, ?_, montgomery_congruence _ _ _ _ (-169) (by decide)⟩
  · unfold band at *
    omega
  · unfold band at *
    unfold redc
    omega

-- Uniform branch propagation for an arbitrary number of pre-final levels.
-- A branch list records false for the sum and true for the twiddled difference.
def nextRadius (r : Int) (branch : Bool) :=
  if branch then diffRadius (2*r) else sumRadius r

theorem repeated (path : List Bool) (r : Int) (hr : 0 ≤ r ∧ r ≤ 16383) :
    0 ≤ path.foldl nextRadius r ∧ path.foldl nextRadius r ≤ 16383 := by
  induction path generalizing r with
  | nil => exact hr
  | cons b bs ih =>
    rw [List.foldl_cons]
    apply ih
    unfold nextRadius sumRadius diffRadius
    split
    · omega
    · split <;> omega

theorem terminal_pair (path : List Bool) (a b : Int)
    (ha : band (path.foldl nextRadius 3328) a)
    (hb : band (path.foldl nextRadius 3328) b) :
    band 32767 (a+b) ∧ band 32767 (b-a) :=
  last_sum a b _ ha hb (repeated path 3328 (by decide)).2

def capacities (p : Int) : Int × Int × Int × Int × Int × Int :=
  let m := p-1
  let h := m/2
  (2147483647/m, 2147483647/h, 4294967295/m,
   9223372036854775807/m, 9223372036854775807/h, 18446744073709551615/m)

theorem all_capacities :
    capacities 18446744069414584321 = (0,0,0,0,1,1) ∧
    capacities 2013265921 = (1,2,2,4581298449,9162596898,9162596898) ∧
    capacities 2130706433 = (1,2,2,4328785936,8657571872,8657571872) ∧
    capacities 2147483647 = (1,2,2,4294967300,8589934600,8589934600) ∧
    capacities 3329 = (645277,1290555,1290555,2771445924535689,5542891849071379,5542891849071379) ∧
    capacities 8380417 = (256,512,512,1100586419201,2201172838402,2201172838402) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Equal radii for raw sum/difference layers. The all-plus path from
-- identical maximal leaves attains every stated radius.
def growth (m : Int) : Nat → Int
  | 0 => m
  | n+1 => growth m n + growth m n

theorem growth_exact (m : Int) (n : Nat) : growth m n = 2^n*m := by
  induction n with
  | zero => simp [growth]
  | succ n ih =>
    rw [growth, ih, Int.pow_succ]
    grind

theorem raw_pair (m x y : Int) (n : Nat) (a : band (growth m n) x)
    (b : band (growth m n) y) :
    band (growth m (n+1)) (x+y) ∧ band (growth m (n+1)) (x-y) := by
  rw [growth]
  unfold band at *
  omega

theorem canonicalize (x q : Int) (hq : 0 < q) :
    0 ≤ x%q ∧ x%q < q :=
  ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hq⟩

-- Two limbs permit a whole external layer on Goldilocks inputs.
-- Every node is a positive sum of at most 112 source limbs.
def foldGold (l h : Int) :=
  let b : Int := 4294967296
  let high := h + l/b
  l%b + (high%b)*b + high/b*4294967295

theorem gold_bounds (l h : Int) (a : 0 ≤ l ∧ l ≤ 112*4294967295)
    (b : 0 ≤ h ∧ h ≤ 112*4294967295) :
    0 ≤ foldGold l h ∧ foldGold l h < 2*18446744069414584321 ∧
    foldGold l h % 18446744069414584321 =
      (l + 4294967296*h) % 18446744069414584321 := by
  let t := h+l/4294967296
  have e : foldGold l h =
      l+4294967296*h - t/4294967296*18446744069414584321 := by
    simp only [foldGold, t]
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [foldGold]
    omega
  · simp only [foldGold]
    omega
  · rw [e, Int.sub_mul_emod_self_right]

theorem corrected (x p : Int) (hx : 0 ≤ x ∧ x < 2*p) :
    (if p ≤ x then x-p else x) = x%p := by
  split
  · rename_i h
    have a := Int.emod_eq_of_lt (a := x-p) (b := p) (by omega) (by omega)
    rw [Int.sub_emod_right] at a
    exact a.symm
  · exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

end Lane
end Circuit
