/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import Init

namespace LoopedCircuitExact
namespace Binary24

/-- Spacing on positive integer inputs, in units of 2^(-23). -/
def ulpUnits (x : Nat) := 2 ^ x.log2

/-- Round a nonnegative dyadic numerator to 24 significant bits.
The power-of-two denominator is unchanged. Only normal values and zero
occur here. Below 2^24 the numerator is already representable. -/
def rn (n : Nat) : Nat :=
  let step := 2 ^ (n.log2 - 23)
  let q := n / step
  let r := 2 * (n % step)
  if r < step then q * step
  else if step < r then (q+1) * step
  else (q + q % 2) * step

def lift (r c : Nat) := r*r + c*c

/-- The linear coefficient and reciprocal head scale as binary32 dyadics,
4634095 / 8192 and 11863283 / 33554432. We carry 14 fractional bits
through the dot product, then 39 after multiplication by the scale. -/
def score (s i j : Nat) : Nat :=
  let a := 2 * 4634095
  let q := rn (a * (s-1))
  let x := rn (q * i)
  let y := rn (rn (q-a) * j)
  let z := rn (4634095 * rn (rn (i*i) + rn (j*j)))
  rn (rn (rn (x+y) - z) * 11863283)

def target (s : Nat) := score s (s-1) (s-2)

def ties (s : Nat) : Bool :=
  let t := target s
  score s (s-1) (s-1) == t || score s (s-1) (s-3) == t ||
  score s (s-2) (s-2) == t || score s s (s-2) == t

def allTie (s : Nat) : Bool :=
  let t := target s
  score s (s-1) (s-1) == t && score s (s-1) (s-3) == t &&
  score s (s-2) (s-2) == t && score s s (s-2) == t

/-- Subtracting in the naturals is exact on this stencil if the score
is positive. Check all five positions as part of the finite proof. -/
def positive (s : Nat) : Bool :=
  0 < target s && 0 < score s (s-1) (s-1) && 0 < score s (s-1) (s-3) &&
  0 < score s (s-2) (s-2) && 0 < score s s (s-2)

def check (s : Nat) : Bool :=
  positive s && (if s < 1388 then !ties s else !allTie s)

def block (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => check (a+n) && block a n

theorem block_ok (a n : Nat) (h : block a n = true) (s : Nat)
    (lo : a ≤ s) (hi : s < a+n) : check s = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [block, Bool.and_eq_true] at h
    by_cases e : s = a+n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

-- Bound the size of each independent kernel reduction.
section
set_option maxHeartbeats 0
private theorem b3 : block 3 128 = true := by decide +kernel
private theorem b131 : block 131 128 = true := by decide +kernel
private theorem b259 : block 259 128 = true := by decide +kernel
private theorem b387 : block 387 128 = true := by decide +kernel
private theorem b515 : block 515 128 = true := by decide +kernel
private theorem b643 : block 643 128 = true := by decide +kernel
private theorem b771 : block 771 128 = true := by decide +kernel
private theorem b899 : block 899 128 = true := by decide +kernel
private theorem b1027 : block 1027 128 = true := by decide +kernel
private theorem b1155 : block 1155 128 = true := by decide +kernel
private theorem b1283 : block 1283 128 = true := by decide +kernel
private theorem b1411 : block 1411 128 = true := by decide +kernel
private theorem b1539 : block 1539 109 = true := by decide +kernel

theorem checked (s : Nat) (lo : 3 ≤ s) (hi : s < 1648) : check s = true := by
  by_cases h3 : s < 131
  · exact block_ok _ _ b3 s (by omega) h3
  by_cases h131 : s < 259
  · exact block_ok _ _ b131 s (by omega) h131
  by_cases h259 : s < 387
  · exact block_ok _ _ b259 s (by omega) h259
  by_cases h387 : s < 515
  · exact block_ok _ _ b387 s (by omega) h387
  by_cases h515 : s < 643
  · exact block_ok _ _ b515 s (by omega) h515
  by_cases h643 : s < 771
  · exact block_ok _ _ b643 s (by omega) h643
  by_cases h771 : s < 899
  · exact block_ok _ _ b771 s (by omega) h771
  by_cases h899 : s < 1027
  · exact block_ok _ _ b899 s (by omega) h899
  by_cases h1027 : s < 1155
  · exact block_ok _ _ b1027 s (by omega) h1027
  by_cases h1155 : s < 1283
  · exact block_ok _ _ b1155 s (by omega) h1155
  by_cases h1283 : s < 1411
  · exact block_ok _ _ b1283 s (by omega) h1283
  by_cases h1411 : s < 1539
  · exact block_ok _ _ b1411 s (by omega) h1411
  exact block_ok _ _ b1539 s (by omega) hi

end
end Binary24
end LoopedCircuitExact
