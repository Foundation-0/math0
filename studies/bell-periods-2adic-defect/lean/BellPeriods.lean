import Init

/-!
# Bell Number Periods Modulo Prime Powers

Pure `Init` formalization of Bell number periods mod 2, 3, 4, 8 and the
2-adic defect law.  All certificates are proved by `decide` via kernel
reduction on the Bell triangle computed directly over `Nat`.
-/

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

/-- One step of the Bell triangle modulo `m`.
    If `row` is `[a₀, …, aₖ]` then the next row is
    `[aₖ, aₖ+a₀, aₖ+a₀+a₁, …]` with every entry reduced mod `m`. -/
def nextRow (m : Nat) (row : List Nat) : List Nat :=
  match row.reverse with
  | [] => []
  | last :: _ => scanl (fun acc x => (acc + x) % m) last row
where
  scanl (f : Nat → Nat → Nat) (init : Nat) : List Nat → List Nat
    | [] => [init]
    | x :: xs => init :: scanl f (f init x) xs

/-- `[B₀ mod m, …, B_{n-1} mod m]` computed via the Bell triangle in O(n²). -/
def bellModList (m : Nat) (n : Nat) : List Nat :=
  go n [1 % m]
where
  go (k : Nat) (row : List Nat) : List Nat :=
    match k with
    | 0 => []
    | k + 1 =>
      match row with
      | [] => []
      | h :: _ => h :: go k (nextRow m row)

/-- `B_n mod m` as a `Nat`, indexing into `bellModList`. -/
def bellMod (m : Nat) (n : Nat) : Nat :=
  (bellModList m (n + 1)).getD n 0

/-- `true` iff `p i` holds for all `i < n`. -/
def allRange (n : Nat) (p : Nat → Bool) : Bool :=
  (List.range n).foldl (fun acc i => acc && p i) true

/-! ## Period certificates -/

/-- Minimal period mod 2 is 3: `B(n+3) ≡ B(n)` for `n < 9`, and `d=1` fails. -/
theorem bell_period_mod_2 :
    allRange 9 (fun n => bellMod 2 (n + 3) == bellMod 2 n) = true ∧
    (bellMod 2 2 == bellMod 2 1) = false := by
  decide

/-- Minimal period mod 3 is 13: `B(n+13) ≡ B(n)` for `n < 13`, and `d=1` fails. -/
theorem bell_period_mod_3 :
    allRange 13 (fun n => bellMod 3 (n + 13) == bellMod 3 n) = true ∧
    (bellMod 3 2 == bellMod 3 1) = false := by
  decide

/-- Minimal period mod 4 is 12: `B(n+12) ≡ B(n)` for `n < 12`, and no proper
    divisor `d ∈ {1,2,3,4,6}` is a period.  This certifies the exceptional
    4× jump `a(2)=3 → a(4)=12`. -/
theorem bell_period_mod_4 :
    allRange 12 (fun n => bellMod 4 (n + 12) == bellMod 4 n) = true ∧
    allRange 24 (fun n => bellMod 4 (n + 1) == bellMod 4 n) = false ∧
    allRange 24 (fun n => bellMod 4 (n + 2) == bellMod 4 n) = false ∧
    allRange 24 (fun n => bellMod 4 (n + 3) == bellMod 4 n) = false ∧
    allRange 24 (fun n => bellMod 4 (n + 4) == bellMod 4 n) = false ∧
    allRange 24 (fun n => bellMod 4 (n + 6) == bellMod 4 n) = false := by
  decide

/-- Minimal period mod 8 is 24: `B(n+24) ≡ B(n)` for `n < 24`, and the maximal
    proper divisors `d ∈ {8,12}` both fail. -/
theorem bell_period_mod_8 :
    allRange 24 (fun n => bellMod 8 (n + 24) == bellMod 8 n) = true ∧
    allRange 40 (fun n => bellMod 8 (n + 8) == bellMod 8 n) = false ∧
    allRange 40 (fun n => bellMod 8 (n + 12) == bellMod 8 n) = false := by
  decide

/-! ## 2-adic defect law -/

/-- At `s=2`: `B(n+12) ≡ B(n) (mod 4)` for `n < 12`, and the mod-8 lift
    holds exactly when `n ≡ 2 (mod 3)`. -/
theorem bell_2adic_defect_s2 :
    allRange 12 (fun n => bellMod 4 (n + 12) == bellMod 4 n) = true ∧
    allRange 12 (fun n => (bellMod 8 (n + 12) == bellMod 8 n) == (n % 3 == 2)) = true := by
  decide

/-- At `s=3`: `B(n+24) ≡ B(n) (mod 8)` for `n < 24`, and the mod-16 lift
    holds exactly when `n ≡ 2 (mod 3)`. -/
theorem bell_2adic_defect_s3 :
    allRange 24 (fun n => bellMod 8 (n + 24) == bellMod 8 n) = true ∧
    allRange 24 (fun n => (bellMod 16 (n + 24) == bellMod 16 n) == (n % 3 == 2)) = true := by
  decide

#print axioms bell_period_mod_2
#print axioms bell_period_mod_3
#print axioms bell_period_mod_4
#print axioms bell_period_mod_8
#print axioms bell_2adic_defect_s2
#print axioms bell_2adic_defect_s3
