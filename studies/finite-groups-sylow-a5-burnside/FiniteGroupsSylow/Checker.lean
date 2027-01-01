import FiniteGroupsSylow.Necklace

/-!
# The certificate checker

A certificate is a kind and a list of lists of natural numbers. `check` accepts it or names one
fault. `Soundness.lean` proves what an accepted certificate means. The Python program
`src/verify_independent.py` implements the same rules a second time.
-/

namespace FiniteGroupsSylow

/-- A raw certificate. -/
structure CertPkg where
  /-- The kind, from 1 to 13. -/
  kind : Nat
  /-- The data. -/
  fields : List (List Nat)

/-- The reasons for refusing a certificate. -/
inductive FaultCode where
  | unknownKind | badArity | badShape | outOfRange | duplicateEntry
  | identityFails | inverseFails | notAssociative | abelianMismatch
  | identityMissing | notClosed | indexMismatch | notTransversal
  | notHomomorphism | notSurjective | kernelMismatch
  | actionIdentityFails | actionProductFails | notOrbitTransversal | fixedSumMismatch
  | cycleCountMismatch | colouringCountMismatch
  | notPrime | notFullPower | orderMismatch | notConjugate | normalizerMismatch | sylowCountMismatch
  | notNormal | trivialSubgroup
  | notPrimePower | factorizationMismatch | candidateSurvives | powerIsOne
  | labelNotInvariant | notConjugateToRep | classSizeMismatch | representativeMismatch
  | classSumMismatch | divisorSumExists
  | notHalf | notSquare | tooFewSquares
  | spectrumMismatch | spectraEqual
  | towerBaseFails | levelNotClosed | commutatorTooHigh
  deriving DecidableEq

/-- The numeric codes shared with the Python program. -/
def FaultCode.code : FaultCode → Nat
  | unknownKind => 1 | badArity => 2 | badShape => 3 | outOfRange => 4 | duplicateEntry => 5
  | identityFails => 10 | inverseFails => 11 | notAssociative => 12 | abelianMismatch => 13
  | identityMissing => 20 | notClosed => 21 | indexMismatch => 22 | notTransversal => 23
  | notHomomorphism => 30 | notSurjective => 31 | kernelMismatch => 32
  | actionIdentityFails => 40 | actionProductFails => 41 | notOrbitTransversal => 42
  | fixedSumMismatch => 43
  | cycleCountMismatch => 50 | colouringCountMismatch => 51
  | notPrime => 60 | notFullPower => 61 | orderMismatch => 62 | notConjugate => 63
  | normalizerMismatch => 64 | sylowCountMismatch => 65
  | notNormal => 70 | trivialSubgroup => 71
  | notPrimePower => 80 | factorizationMismatch => 81 | candidateSurvives => 82 | powerIsOne => 83
  | labelNotInvariant => 90 | notConjugateToRep => 91 | classSizeMismatch => 92
  | representativeMismatch => 93
  | classSumMismatch => 100 | divisorSumExists => 101
  | notHalf => 110 | notSquare => 111 | tooFewSquares => 112
  | spectrumMismatch => 120 | spectraEqual => 121
  | towerBaseFails => 130 | levelNotClosed => 131 | commutatorTooHigh => 132

/-- All faults. -/
def allFaults : List FaultCode :=
    [.unknownKind, .badArity, .badShape, .outOfRange, .duplicateEntry, .identityFails,
    .inverseFails, .notAssociative, .abelianMismatch, .identityMissing, .notClosed, .indexMismatch,
    .notTransversal, .notHomomorphism, .notSurjective, .kernelMismatch, .actionIdentityFails,
    .actionProductFails, .notOrbitTransversal, .fixedSumMismatch, .cycleCountMismatch,
    .colouringCountMismatch, .notPrime, .notFullPower, .orderMismatch, .notConjugate,
    .normalizerMismatch, .sylowCountMismatch, .notNormal, .trivialSubgroup, .notPrimePower,
    .factorizationMismatch, .candidateSurvives, .powerIsOne, .labelNotInvariant,
    .notConjugateToRep, .classSizeMismatch, .representativeMismatch, .classSumMismatch,
    .divisorSumExists, .notHalf, .notSquare, .tooFewSquares, .spectrumMismatch, .spectraEqual,
    .towerBaseFails, .levelNotClosed, .commutatorTooHigh]

/-- The verdict of the checker. -/
inductive CheckResult where
  | ok
  | fault (c : FaultCode)
  deriving DecidableEq

/-- The verdict as a number; zero means accepted. -/
def CheckResult.code : CheckResult → Nat
  | .ok => 0
  | .fault c => c.code

/-- Continue when the test succeeds, stop with the given fault otherwise. -/
def ensure (b : Bool) (c : FaultCode) (k : CheckResult) : CheckResult :=
  match b with
  | true => k
  | false => .fault c

/-! ## Tests on numbers and lists -/

/-- The test holds for all numbers below `n`. -/
def allB (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

/-- The test holds for some number below `n`. -/
def anyB (n : Nat) (p : Nat → Bool) : Bool := (List.range n).any p

/-- Implication of truth values. -/
def imp (a b : Bool) : Bool := !a || b

/-- How many numbers below `n` pass the test. -/
def countB (n : Nat) (p : Nat → Bool) : Nat := ((List.range n).filter p).length

/-- Entry `i` of a list. -/
def at0 (l : List Nat) (i : Nat) : Nat := l.getD i 0

/-- Entry `(i, j)` of a table with rows of length `w`, stored as one list. -/
def entry (w : Nat) (t : List Nat) (i j : Nat) : Nat := t.getD (i * w + j) 0

/-- A list as the digits of one number in base `w`, the first entry last. -/
def pack (w : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => a + w * pack w l

/-- Entry `(i, j)` read from the packed table. For tables with entries below `w` this is `entry`, see
`look_eq`. The kernel evaluates it with a few operations on large numbers. -/
def look (w : Nat) (t : List Nat) (i j : Nat) : Nat := pack w t / w ^ (i * w + j) % w

/-- All members are below the bound. -/
def allLt (b : Nat) (l : List Nat) : Bool := l.all fun x => decide (x < b)

/-- No member occurs twice. -/
def nodupB : List Nat → Bool
  | [] => true
  | a :: l => !l.contains a && nodupB l

/-- The largest group order accepted in a table, and the largest number of points or colours. -/
def maxSize : Nat := 32

/-- The largest order accepted by the certificates that hold no table. -/
def maxOrder : Nat := 700

/-! ## Groups and subgroups in tables -/

/-- The table has a left identity `e`, left inverses `v`, and is associative. -/
def withGroup (n e : Nat) (t v : List Nat) (k : CheckResult) : CheckResult :=
  ensure (allB n fun a => look n t e a == a) .identityFails <|
  ensure (allB n fun a => look n t (at0 v a) a == e) .inverseFails <|
  ensure (allB n fun a => allB n fun b => allB n fun c =>
    look n t (look n t a b) c == look n t a (look n t b c)) .notAssociative k

/-- The table and the list of inverses have the right length. -/
def tableShape (n : Nat) (t v : List Nat) : Bool := t.length == n * n && v.length == n

/-- The listed elements are different, contain `e`, and are closed under products. -/
def withSubgroup (n e : Nat) (t h : List Nat) (k : CheckResult) : CheckResult :=
  ensure (nodupB h) .duplicateEntry <|
  ensure (h.contains e) .identityMissing <|
  ensure (h.all fun a => h.all fun b => h.contains (look n t a b)) .notClosed k

/-- The conjugate `g x g⁻¹`. -/
def conjB (n : Nat) (t v : List Nat) (g x : Nat) : Nat := look n t (look n t g x) (at0 v g)

/-! ## One checker for each kind -/

/-- Kind 1: a group table, and whether the group is abelian. -/
def checkGroup (n e ab : Nat) (t v : List Nat) : CheckResult :=
  ensure (tableShape n t v) .badShape <|
  ensure (allLt n [e] && allLt 2 [ab] && allLt n t && allLt n v) .outOfRange <|
  withGroup n e t v <|
  ensure ((allB n fun a => allB n fun b => look n t a b == look n t b a) == (ab == 1))
    .abelianMismatch .ok

/-- Kind 2: a subgroup, and representatives of its left cosets. -/
def checkLagrange (n e k : Nat) (t v h r : List Nat) : CheckResult :=
  ensure (tableShape n t v) .badShape <|
  ensure (allLt n [e] && allLt n t && allLt n v && allLt n h && allLt n r) .outOfRange <|
  withGroup n e t v <| withSubgroup n e t h <|
  ensure (r.length == k) .indexMismatch <|
  ensure (allB n fun g => (r.filter fun a => h.contains (look n t (at0 v a) g)).length == 1)
    .notTransversal .ok

/-- Kind 3: a homomorphism `f` onto a second group, and its kernel. -/
def checkQuotient (n e m d : Nat) (t v q w f h : List Nat) : CheckResult :=
  ensure (tableShape n t v && tableShape m q w && f.length == n) .badShape <|
  ensure (allLt n [e] && allLt m [d] && allLt n t && allLt n v && allLt m q && allLt m w &&
    allLt m f && allLt n h) .outOfRange <|
  withGroup n e t v <| withGroup m d q w <|
  ensure (allB n fun a => allB n fun b => at0 f (look n t a b) == look m q (at0 f a) (at0 f b))
    .notHomomorphism <|
  ensure (allB m fun y => f.contains y) .notSurjective <|
  ensure (allB n fun a => h.contains a == (at0 f a == d)) .kernelMismatch .ok

/-- Kind 4: an action on `m` points, one point of each orbit, and the sum `s` of the numbers of
fixed points. -/
def checkBurnside (n e m k s : Nat) (t v a r : List Nat) : CheckResult :=
  ensure (tableShape n t v && a.length == n * m) .badShape <|
  ensure (allLt n [e] && allLt n t && allLt n v && allLt m a && allLt m r) .outOfRange <|
  withGroup n e t v <|
  ensure (allB m fun x => look m a e x == x) .actionIdentityFails <|
  ensure (allB n fun g => allB n fun h => allB m fun x =>
    look m a (look n t g h) x == look m a g (look m a h x)) .actionProductFails <|
  ensure (r.length == k) .indexMismatch <|
  ensure (allB m fun x => (r.filter fun y => anyB n fun g => look m a g y == x).length == 1)
    .notOrbitTransversal <|
  ensure (((List.range n).map fun g => countB m fun x => look m a g x == x).sum == s)
    .fixedSumMismatch .ok

/-- The number of cycles of `x ↦ a - x` on the integers modulo `n`. -/
def reflectionCycles (n a : Nat) : Nat :=
  if n % 2 == 1 then n / 2 + 1 else if a % 2 == 0 then n / 2 + 1 else n / 2

/-- The numbers of cycles of all rotations, followed by those of all reflections when `d = 1`. -/
def cycleList (n d : Nat) : List Nat :=
  (List.range n).map (Nat.gcd n) ++ if d == 1 then (List.range n).map (reflectionCycles n) else []

/-- Kind 5: the number `s` of necklaces (`d = 0`) or bracelets (`d = 1`) of length `n` with `k`
colours, and the numbers of cycles. -/
def checkNecklace (n k d s : Nat) (c : List Nat) : CheckResult :=
  ensure (decide (0 < n) && allLt (maxSize + 1) [n, k] && allLt 2 [d]) .outOfRange <|
  ensure (c == cycleList n d) .cycleCountMismatch <|
  ensure ((c.map (k ^ ·)).sum == s * c.length) .colouringCountMismatch .ok

/-- Kind 6: two Sylow `p`-subgroups, an element `g` with `h' = g h g⁻¹`, the normalizer of the first
one, and the number `s` of Sylow `p`-subgroups. -/
def checkSylow (n e p a m s g : Nat) (t v h h' z : List Nat) : CheckResult :=
  ensure (tableShape n t v) .badShape <|
  ensure (allLt n [e, g] && allLt (maxSize + 1) [p, a] && allLt n t && allLt n v && allLt n h &&
    allLt n h' && allLt n z) .outOfRange <|
  withGroup n e t v <|
  ensure (decide (IsPrime p)) .notPrime <|
  ensure (n == p ^ a * m && m % p != 0) .notFullPower <|
  withSubgroup n e t h <| withSubgroup n e t h' <|
  ensure (h.length == p ^ a && h'.length == p ^ a) .orderMismatch <|
  ensure (h.all fun x => h'.contains (conjB n t v g x)) .notConjugate <|
  ensure (nodupB z) .duplicateEntry <|
  ensure (allB n fun x => z.contains x == h.all fun y => h.contains (conjB n t v x y))
    .normalizerMismatch <|
  ensure (s * z.length == n) .sylowCountMismatch .ok

/-- Kind 7: a normal subgroup that is neither trivial nor everything. -/
def checkNormal (n e : Nat) (t v h : List Nat) : CheckResult :=
  ensure (tableShape n t v) .badShape <|
  ensure (allLt n [e] && allLt n t && allLt n v && allLt n h) .outOfRange <|
  withGroup n e t v <| withSubgroup n e t h <|
  ensure (allB n fun g => h.all fun x => h.contains (conjB n t v g x)) .notNormal <|
  ensure (h.length != 1 && h.length != n) .trivialSubgroup .ok

/-- Kind 8: a reason why no group of order `n` is simple. Method 0 is the Sylow test for `p` with a
second prime `q`; method 1 is `n = p ^ a`; method 2 is `n = p ^ a * q` with no smaller power of `p`
equal to `1` modulo `q`; method 3 is `n = p q a` for three primes. -/
def checkOrder (n method p q a : Nat) : CheckResult :=
  ensure (allLt (maxOrder + 1) [n, p, q, a] && allLt 4 [method]) .outOfRange <|
  ensure (decide (IsPrime p) && (method == 1 || decide (IsPrime q)) && (method != 3 || decide (IsPrime a)))
    .notPrime <|
  if method == 0 then
    ensure (q != p && n % p == 0 && n % q == 0) .factorizationMismatch <|
    ensure (allB (n + 1) fun d => imp (n % d == 0 && d % p == 1 && factorial d % n == 0) (d == 1))
      .candidateSurvives .ok
  else if method == 1 then
    ensure (decide (2 ≤ a) && n == p ^ a) .notPrimePower .ok
  else if method == 2 then
    ensure (p != q && a != 0 && n == p ^ a * q) .factorizationMismatch <|
    ensure (allB a fun j => j == 0 || p ^ j % q != 1) .powerIsOne .ok
  else
    ensure (decide (p < q) && decide (q < a) && n == p * q * a) .factorizationMismatch .ok

/-- Kind 9: the conjugacy classes, as a label for each element, a representative and the size of
each class. -/
def checkClasses (n e k : Nat) (t v l r s : List Nat) : CheckResult :=
  ensure (tableShape n t v && l.length == n && r.length == k && s.length == k) .badShape <|
  ensure (allLt n [e] && allLt n t && allLt n v && allLt k l && allLt n r) .outOfRange <|
  withGroup n e t v <|
  ensure (allB k fun i => at0 l (at0 r i) == i) .representativeMismatch <|
  ensure (allB n fun g => allB n fun x => at0 l (conjB n t v g x) == at0 l x) .labelNotInvariant <|
  ensure (allB n fun x => anyB n fun g => conjB n t v g (at0 r (at0 l x)) == x) .notConjugateToRep <|
  ensure (allB k fun i => countB n (fun x => at0 l x == i) == at0 s i) .classSizeMismatch .ok

/-- Kind 10: class sizes that force a group of order `n` to be simple. -/
def checkSimple (n : Nat) (s : List Nat) : CheckResult :=
  ensure (decide (1 < n) && allLt (maxOrder + 1) [n] && decide (s.length ≤ 8)) .outOfRange <|
  ensure (1 + s.sum == n) .classSumMismatch <|
  ensure ((subsums s).all fun x => imp (n % (1 + x) == 0) (x == 0 || 1 + x == n)) .divisorSumExists .ok

/-- Kind 11: more than `d` squares in a group of order `2 d`, given with their roots. -/
def checkNoSubgroup (n e d : Nat) (t v r s : List Nat) : CheckResult :=
  ensure (tableShape n t v && r.length == s.length) .badShape <|
  ensure (allLt n [e] && allLt n t && allLt n v && allLt n r && allLt n s) .outOfRange <|
  withGroup n e t v <|
  ensure (n == 2 * d) .notHalf <|
  ensure (allB r.length fun i => look n t (at0 r i) (at0 r i) == at0 s i) .notSquare <|
  ensure (nodupB s) .duplicateEntry <|
  ensure (decide (d < s.length)) .tooFewSquares .ok

/-- The power `x ^ k` in a table. -/
def powB (n e : Nat) (t : List Nat) (x : Nat) : Nat → Nat
  | 0 => e
  | k + 1 => look n t (powB n e t x k) x

/-- `x` has order `k`. -/
def hasOrderB (n e : Nat) (t : List Nat) (k x : Nat) : Bool :=
  powB n e t x k == e && allB k fun j => j == 0 || powB n e t x j != e

/-- Kind 12: two groups with different numbers of elements of order `k`. -/
def checkSpectrum (n e d k a b : Nat) (t v t' v' : List Nat) : CheckResult :=
  ensure (tableShape n t v && tableShape n t' v') .badShape <|
  ensure (allLt n [e, d] && decide (0 < k) && allLt (maxSize + 1) [k] && allLt n t && allLt n v &&
    allLt n t' && allLt n v') .outOfRange <|
  withGroup n e t v <| withGroup n d t' v' <|
  ensure (countB n (hasOrderB n e t k) == a && countB n (hasOrderB n d t' k) == b) .spectrumMismatch <|
  ensure (a != b) .spectraEqual .ok

/-- Kind 13: a level for each element. The elements of level at most `i` form a subgroup, and
commutators have a smaller level, so the group is solvable. -/
def checkTower (n e k : Nat) (t v l : List Nat) : CheckResult :=
  ensure (tableShape n t v && l.length == n) .badShape <|
  ensure (allLt n [e] && allLt n t && allLt n v && allLt (k + 1) l) .outOfRange <|
  withGroup n e t v <|
  ensure (allB n fun x => (at0 l x == 0) == (x == e)) .towerBaseFails <|
  ensure (allB n fun x => allB n fun y => decide (at0 l (look n t x y) ≤ max (at0 l x) (at0 l y)))
    .levelNotClosed <|
  ensure (allB n fun x => allB n fun y =>
    decide (at0 l (look n t (conjB n t v x y) (at0 v y)) ≤ max (at0 l x) (at0 l y) - 1))
    .commutatorTooHigh .ok

/-- The given orders are within `maxSize`. -/
def sizes (l : List Nat) (k : CheckResult) : CheckResult := ensure (allLt (maxSize + 1) l) .outOfRange k

/-- The checker. It looks at the kind, then at the number of fields, then at their contents. -/
def check (pkg : CertPkg) : CheckResult :=
  match pkg.kind with
  | 1 => match pkg.fields with
    | [h, t, v] => match h with
      | [n, e, ab] => sizes [n] (checkGroup n e ab t v)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 2 => match pkg.fields with
    | [h, t, v, s, r] => match h with
      | [n, e, k] => sizes [n] (checkLagrange n e k t v s r)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 3 => match pkg.fields with
    | [h, t, v, q, w, f, s] => match h with
      | [n, e, m, d] => sizes [n, m] (checkQuotient n e m d t v q w f s)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 4 => match pkg.fields with
    | [h, t, v, a, r] => match h with
      | [n, e, m, k, s] => sizes [n, m] (checkBurnside n e m k s t v a r)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 5 => match pkg.fields with
    | [h, c] => match h with
      | [n, k, d, s] => checkNecklace n k d s c
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 6 => match pkg.fields with
    | [h, t, v, s, s', z] => match h with
      | [n, e, p, a, m, c, g] => sizes [n] (checkSylow n e p a m c g t v s s' z)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 7 => match pkg.fields with
    | [h, t, v, s] => match h with
      | [n, e] => sizes [n] (checkNormal n e t v s)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 8 => match pkg.fields with
    | [h] => match h with
      | [n, method, p, q, a] => checkOrder n method p q a
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 9 => match pkg.fields with
    | [h, t, v, l, r, s] => match h with
      | [n, e, k] => sizes [n, k] (checkClasses n e k t v l r s)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 10 => match pkg.fields with
    | [h, s] => match h with
      | [n] => checkSimple n s
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 11 => match pkg.fields with
    | [h, t, v, r, s] => match h with
      | [n, e, d] => sizes [n] (checkNoSubgroup n e d t v r s)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 12 => match pkg.fields with
    | [h, t, v, t', v'] => match h with
      | [n, e, d, k, a, b] => sizes [n] (checkSpectrum n e d k a b t v t' v')
      | _ => .fault .badShape
    | _ => .fault .badArity
  | 13 => match pkg.fields with
    | [h, t, v, l] => match h with
      | [n, e, k] => sizes [n, k] (checkTower n e k t v l)
      | _ => .fault .badShape
    | _ => .fault .badArity
  | _ => .fault .unknownKind

end FiniteGroupsSylow
