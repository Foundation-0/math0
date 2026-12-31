import Eim1Cert.Digits
import Eim1Cert.Lucas
import Eim1Cert.TagMenu
import Eim1Cert.Windows
/-!
# Exact numbers for the archive

Counts, bit lengths and small ciphers. Each line is a finite computation or a short general fact.
-/
namespace Eim1.Archive
open Eim1 Digits Lucas

/-! ### Widths on the golden clock

A word of total age `n` leaves `φ^(-n)` of a day. For even `n` this number is the small root of
`w^2 - L w + 1`, where `L` is the Lucas number. -/

theorem width_equation (f g : Int) (h : f * g = 1) : g * g - (f + g) * g + 1 = 0 := by
  have : g * g - (f + g) * g = -(f * g) := by ring_int [f, g]
  rw [this, h]; rfl
/-- The polynomial `w^2 - L w + 1` at `w = a / (86400 k)`, cleared of fractions. -/
def atWidth (L a k : Int) : Int := a * a - L * a * (86400 * k) + (86400 * k) * (86400 * k)
/-- **Thirty letters in 44 years leave `55.0881` microseconds.** The bounds are half a unit in the last place. -/
theorem russell_width : V 1 44 = 1568397607 ∧ 0 < atWidth 1568397607 5508805 (10 ^ 11) ∧
    atWidth 1568397607 5508815 (10 ^ 11) < 0 := by decide +kernel
/-- Twenty-one letters in 32 years leave `0.0177382` seconds. -/
theorem hooke_width : V 1 32 = 4870847 ∧ 0 < atWidth 4870847 177381 (10 ^ 7) ∧ atWidth 4870847 177383 (10 ^ 7) < 0 := by
  decide +kernel

/-! ### The almost empty picture -/

/-- `n (n-1) ... (n-k+1)`. -/
def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => falling n k * (n - k)
/-- **Naming one picture with 1,038 dots in 20,640 places takes 5,931 bits.** The number of pictures is
`falling 20640 1038 / falling 1038 1038`. -/
theorem picture_bits : 2 ^ 5930 * falling 1038 1038 < falling 20640 1038 ∧
    falling 20640 1038 ≤ 2 ^ 5931 * falling 1038 1038 := by decide +kernel
/-- Independent dots cost between `5.7193` and `5.7194` bits each. -/
theorem picture_entropy :
    LogAbove (20640 ^ 20640) (1038 ^ 1038 * 19602 ^ 19602) (57193 * 1038) (10 ^ 4) ∧
    LogBelow (20640 ^ 20640) (1038 ^ 1038 * 19602 ^ 19602) (57194 * 1038) (10 ^ 4) :=
  ⟨above 128 40 5936 (by decide +kernel), below 128 40 5936 (by decide +kernel)⟩

/-- **The exact average of the two-level code over all pictures with 1,038 dots is `9689.81...` bits.**
A block of `k` places is empty with chance `falling 19602 k / falling 20640 k`. There are 129 lines
of 160 places and 2,580 characters of 8. The real picture takes 7,737 bits and saves `20.15` percent. -/
theorem shuffle_mean :
    let line := falling 20640 160; let char := falling 20640 8
    let bits := 129 * (line * char) + 2580 * ((line - falling 19602 160) * char) + 20640 * (line * (char - falling 19602 8))
    968981 * (line * char) ≤ 100 * bits ∧ 100 * bits < 968982 * (line * char) ∧
    2015 * bits < 10000 * (bits - 7737 * (line * char)) ∧ 10000 * (bits - 7737 * (line * char)) < 2016 * bits := by decide +kernel

/-! ### Small codes -/

/-- "I hear her through the winter wool": odd word lengths are 1. -/
theorem winter_wool : (([['I'],
    ['h', 'e', 'a', 'r'],
    ['h', 'e', 'r'],
    ['t', 'h', 'r', 'o', 'u', 'g', 'h'],
    ['t', 'h', 'e'],
    ['w', 'i', 'n', 't', 'e', 'r'],
    ['w', 'o', 'o', 'l']] : List (List Char)).map fun s => s.length % 2) = [1, 0, 1, 1, 1, 0, 0] := by
  decide +kernel

/-- Places at which two texts differ. -/
def misses : List Char → List Char → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => (if a = b then 0 else 1) + misses as bs
/-- The diagonal read from the top right differs from the announced one in one character of eight. -/
theorem darwin_diagonal : misses ['衣', '春', '梳', '秋', '雪', '成', '將', '春'] ['穿', '春', '梳', '秋', '雪', '成', '將', '春'] = 1 ∧
    ['衣', '春', '梳', '秋', '雪', '成', '將', '春'].length = 8 := by decide +kernel

open Windows in
theorem bin_top : ∀ n k, bin n (n + k + 1) = 0
  | 0, _ => rfl
  | n + 1, k => by
    have e : n + 1 + k + 1 = (n + k + 1) + 1 := by rw [Nat.add_right_comm n 1 k]
    rw [e]; show bin n (n + k + 1) + bin n (n + k + 1 + 1) = 0
    rw [bin_top n k]; exact (Nat.zero_add _).trans (bin_top n (k + 1))
open Windows in
/-- No binomial coefficient is more than half of its row. -/
theorem bin_half : ∀ n k, bin (n + 1) k ≤ 2 ^ n
  | n, 0 => Nat.pow_pos (by decide)
  | 0, 1 => Nat.le_refl 1
  | 0, _ + 2 => Nat.zero_le _
  | n + 1, k + 1 => by
    show bin (n + 1) k + bin (n + 1) (k + 1) ≤ _
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add (bin_half n k) (bin_half n (k + 1))
open Windows in
/-- **One or two.** For `2s` fair coins per word, half heads in each of 93 words, then all heads, then
all tails, has chance at most `2^(-97)`. -/
theorem one_or_two (s : Nat) (hs : 0 < s) : bin (2 * s) s ^ 93 * 2 ^ 97 ≤ (4 ^ s) ^ 93 * 2 ^ (4 * s) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * s = n + 1 := ⟨2 * s - 1, (Nat.succ_pred_eq_of_pos (Nat.mul_pos (by decide) hs)).symm⟩
  have h : bin (2 * s) s * 2 ≤ 4 ^ s := by
    have e : (4 : Nat) ^ s = 2 ^ n * 2 := by
      rw [← Nat.pow_succ, show n.succ = 2 * s from hn.symm, Nat.pow_mul]
    rw [e, hn]; exact Nat.mul_le_mul_right 2 (bin_half n s)
  have a := Nat.pow_le_pow_left h 93
  rw [Nat.mul_pow] at a
  have b : 2 ^ 4 ≤ 2 ^ (4 * s) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 hs)
  have c := Nat.mul_le_mul a b
  rw [Nat.mul_assoc, ← Nat.pow_add] at c; exact c
open Windows in
/-- Two voices reach the bound. -/
theorem one_or_two_met : bin 2 1 ^ 93 * 2 ^ 97 = (4 ^ 1) ^ 93 * 2 ^ (4 * 1) := by decide +kernel

/-- **The rhythm game.** 44 bits fit eleven choices from sixteen, and also other menus. -/
theorem rhythm_game : 16 ^ 11 = 2 ^ 44 ∧ 8 * 32 * 16 ^ 9 = 2 ^ 44 ∧ 21 * 440 < 100 * (440 - 345) ∧ 100 * (440 - 345) < 22 * 440 := by
  decide +kernel
/-- **Rings and kisses.** The 136 pairs of 17 agents, split by what they exchanged. -/
theorem ring_pairs : 17 * 16 = 2 * 136 ∧ 45 + 7 + 26 + 58 = 136 ∧ 45 + 26 = 71 := by decide +kernel

/-- Days in a year and in its months. -/
def leap (y : Nat) : Bool := (Nat.beq (y % 4) 0 && !(Nat.beq (y % 100) 0)) || Nat.beq (y % 400) 0
def yearDays (y : Nat) : Nat := bif leap y then 366 else 365
/-- Days from the start of 1970 to the start of year `1970 + n`. -/
def daysTo (n : Nat) : Nat := sum n fun i => yearDays (1970 + i)
/-- **The timetable.** `1797659605644434` microseconds after the start of 1970 is 05:53:25.644434 on
day 353 of 2026, which is 19 December. -/
theorem timetable : 1797659605644434 = ((daysTo 56 + 352) * 86400 + (5 * 3600 + 53 * 60 + 25)) * 10 ^ 6 + 644434 ∧
    31 + 28 + 31 + 30 + 31 + 30 + 31 + 31 + 30 + 31 + 30 + 19 = 353 ∧ leap 2026 = false := by decide +kernel

/-! ### Two lists of themes -/

def passages : List Nat := [419, 300, 250, 179, 164, 154, 94, 32, 27, 20, 20, 16, 14, 0, 0]
def conversations : List Nat :=
  [300169, 115076, 135613, 94324, 116558, 93969, 36697, 21028, 5491, 23551, 6136, 10563, 18311, 63174, 7916]
def addUp : List Nat → Nat
  | [] => 0
  | a :: l => a + addUp l
/-- The sum of the positive differences `n b - m a`. -/
def excess (n m : Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => (n * b - m * a) + excess n m as bs
/-- **The two lists differ by `125340995/885522432`.** -/
theorem themes : addUp passages = 1689 ∧ addUp conversations = 2 ^ 20 ∧
    excess 1689 (2 ^ 20) passages conversations * 885522432 = 125340995 * (1689 * 2 ^ 20) ∧
    excess (2 ^ 20) 1689 conversations passages = excess 1689 (2 ^ 20) passages conversations := by decide +kernel

end Eim1.Archive
