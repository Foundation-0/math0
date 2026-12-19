import Mathlib.Tactic.NormNum.Prime

/- A single cover of the integers with q >= 3 and 2q+1 prime.
   This certifies only one half of the parity reduction. -/
set_option maxRecDepth 4000
set_option maxHeartbeats 8000000
namespace Half273
def rows : List (ℕ × ℕ) := [
  (3,1),
  (5,2),
  (6,2),
  (8,3),
  (9,0),
  (14,13),
  (15,8),
  (18,6),
  (20,5),
  (21,3),
  (30,29),
  (35,1),
  (36,33),
  (48,15),
  (50,41),
  (54,12),
  (56,47),
  (63,30),
  (75,11),
  (81,30),
  (90,84),
  (96,87),
  (98,29),
  (105,81),
  (120,95),
  (125,76),
  (128,103),
  (135,48),
  (140,61),
  (168,105),
  (189,138),
  (200,71),
  (210,161),
  (216,93),
  (224,89),
  (243,165),
  (245,239),
  (270,210),
  (288,231),
  (300,221),
  (315,21),
  (320,149),
  (336,33),
  (350,31),
  (375,176),
  (378,264),
  (384,39),
  (405,138),
  (441,57),
  (504,417),
  (525,431),
  (576,327),
  (600,551),
  (648,408),
  (735,414),
  (800,308),
  (810,300),
  (900,701),
  (1008,525),
  (1080,678),
  (1125,776),
  (1134,300),
  (1260,426),
  (1296,732),
  (1344,837),
  (1400,1031),
  (1500,1001),
  (1680,669),
  (1728,516),
  (1764,1065),
  (2025,3),
  (2100,2081),
  (2240,1589),
  (2400,2388),
  (2430,2190),
  (2940,1569),
  (3150,401),
  (3240,1218),
  (3500,2901),
  (3780,2316),
  (3840,756),
  (3920,1993),
  (4050,1623),
  (4320,3909),
  (4410,309),
  (4500,101),
  (4800,4596),
  (4860,570),
  (5184,1380),
  (5376,2805),
  (6048,1029),
  (6300,4001),
  (6720,1509),
  (7560,7113),
  (8960,7669),
  (10080,6249),
  (10500,101),
  (10584,6249),
  (10800,948),
  (11520,2676),
  (13440,9909),
  (14175,6483),
  (15120,4989),
  (16128,5493),
  (16200,5268),
  (21168,18345),
  (21600,2676),
  (22680,13773),
  (23520,21033),
  (28350,813),
  (28800,11316),
  (34020,813),
  (36288,26004),
  (38880,7860),
  (42336,201),
  (50400,24213),
  (57600,34356),
  (70560,54633),
  (75600,64533),
  (80640,3189),
  (85050,80193),
  (105840,24393),
  (120960,57909),
  (129600,80436),
  (172800,63156),
  (226800,185493)]

def Hit (x : ℤ) := ∃ q a : ℕ, (q,a) ∈ rows ∧ x % (q : ℤ) = (a : ℤ)
def Cell (b k : ℕ) := ∀ t : ℤ, Hit (↑b + ↑k * t)

theorem leaf (b k q a : ℕ) (hr : (q,a) ∈ rows)
    (hk : k % q = 0) (hb : b % q = a) : Cell b k := by
  intro t
  refine ⟨q,a,hr,?_⟩
  rw [Int.add_emod, Int.mul_emod, ← Int.natCast_emod k, hk, Int.natCast_zero,
      zero_mul, Int.zero_emod, add_zero, Int.emod_emod, ← Int.natCast_emod, hb]

theorem step (b k j p : ℕ) (x t : ℤ) (e : x = ↑j + ↑p * t)
    (h : Cell (b+k*j) (k*p)) : Hit (↑b + ↑k*x) := by
  have h' := h t
  rw [e, mul_add, ← add_assoc, ← mul_assoc]
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at h'
  exact h'

theorem sp2 (b k : ℕ)
    (h0 : Cell (b+k*0) (k*2))
    (h1 : Cell (b+k*1) (k*2))
    : Cell b k := by
  intro x
  have e : x = 0 + 2 * (x/2) ∨ x = 1 + 2 * (x/2) := by omega
  rcases e with e | e
  · exact step b k 0 2 x (x/2) e h0
  · exact step b k 1 2 x (x/2) e h1
theorem sp3 (b k : ℕ)
    (h0 : Cell (b+k*0) (k*3))
    (h1 : Cell (b+k*1) (k*3))
    (h2 : Cell (b+k*2) (k*3))
    : Cell b k := by
  intro x
  have e : x = 0 + 3 * (x/3) ∨ x = 1 + 3 * (x/3) ∨ x = 2 + 3 * (x/3) := by omega
  rcases e with e | e | e
  · exact step b k 0 3 x (x/3) e h0
  · exact step b k 1 3 x (x/3) e h1
  · exact step b k 2 3 x (x/3) e h2
theorem sp5 (b k : ℕ)
    (h0 : Cell (b+k*0) (k*5))
    (h1 : Cell (b+k*1) (k*5))
    (h2 : Cell (b+k*2) (k*5))
    (h3 : Cell (b+k*3) (k*5))
    (h4 : Cell (b+k*4) (k*5))
    : Cell b k := by
  intro x
  have e : x = 0 + 5 * (x/5) ∨ x = 1 + 5 * (x/5) ∨ x = 2 + 5 * (x/5) ∨ x = 3 + 5 * (x/5) ∨ x = 4 + 5 * (x/5) := by omega
  rcases e with e | e | e | e | e
  · exact step b k 0 5 x (x/5) e h0
  · exact step b k 1 5 x (x/5) e h1
  · exact step b k 2 5 x (x/5) e h2
  · exact step b k 3 5 x (x/5) e h3
  · exact step b k 4 5 x (x/5) e h4
theorem sp7 (b k : ℕ)
    (h0 : Cell (b+k*0) (k*7))
    (h1 : Cell (b+k*1) (k*7))
    (h2 : Cell (b+k*2) (k*7))
    (h3 : Cell (b+k*3) (k*7))
    (h4 : Cell (b+k*4) (k*7))
    (h5 : Cell (b+k*5) (k*7))
    (h6 : Cell (b+k*6) (k*7))
    : Cell b k := by
  intro x
  have e : x = 0 + 7 * (x/7) ∨ x = 1 + 7 * (x/7) ∨ x = 2 + 7 * (x/7) ∨ x = 3 + 7 * (x/7) ∨ x = 4 + 7 * (x/7) ∨ x = 5 + 7 * (x/7) ∨ x = 6 + 7 * (x/7) := by omega
  rcases e with e | e | e | e | e | e | e
  · exact step b k 0 7 x (x/7) e h0
  · exact step b k 1 7 x (x/7) e h1
  · exact step b k 2 7 x (x/7) e h2
  · exact step b k 3 7 x (x/7) e h3
  · exact step b k 4 7 x (x/7) e h4
  · exact step b k 5 7 x (x/7) e h5
  · exact step b k 6 7 x (x/7) e h6
theorem mem3 : (3,1) ∈ rows := by decide
theorem mem5 : (5,2) ∈ rows := by decide
theorem mem6 : (6,2) ∈ rows := by decide
theorem mem8 : (8,3) ∈ rows := by decide
theorem mem9 : (9,0) ∈ rows := by decide
theorem mem14 : (14,13) ∈ rows := by decide
theorem mem15 : (15,8) ∈ rows := by decide
theorem mem18 : (18,6) ∈ rows := by decide
theorem mem20 : (20,5) ∈ rows := by decide
theorem mem21 : (21,3) ∈ rows := by decide
theorem mem30 : (30,29) ∈ rows := by decide
theorem mem35 : (35,1) ∈ rows := by decide
theorem mem36 : (36,33) ∈ rows := by decide
theorem mem48 : (48,15) ∈ rows := by decide
theorem mem50 : (50,41) ∈ rows := by decide
theorem mem54 : (54,12) ∈ rows := by decide
theorem mem56 : (56,47) ∈ rows := by decide
theorem mem63 : (63,30) ∈ rows := by decide
theorem mem75 : (75,11) ∈ rows := by decide
theorem mem81 : (81,30) ∈ rows := by decide
theorem mem90 : (90,84) ∈ rows := by decide
theorem mem96 : (96,87) ∈ rows := by decide
theorem mem98 : (98,29) ∈ rows := by decide
theorem mem105 : (105,81) ∈ rows := by decide
theorem mem120 : (120,95) ∈ rows := by decide
theorem mem125 : (125,76) ∈ rows := by decide
theorem mem128 : (128,103) ∈ rows := by decide
theorem mem135 : (135,48) ∈ rows := by decide
theorem mem140 : (140,61) ∈ rows := by decide
theorem mem168 : (168,105) ∈ rows := by decide
theorem mem189 : (189,138) ∈ rows := by decide
theorem mem200 : (200,71) ∈ rows := by decide
theorem mem210 : (210,161) ∈ rows := by decide
theorem mem216 : (216,93) ∈ rows := by decide
theorem mem224 : (224,89) ∈ rows := by decide
theorem mem243 : (243,165) ∈ rows := by decide
theorem mem245 : (245,239) ∈ rows := by decide
theorem mem270 : (270,210) ∈ rows := by decide
theorem mem288 : (288,231) ∈ rows := by decide
theorem mem300 : (300,221) ∈ rows := by decide
theorem mem315 : (315,21) ∈ rows := by decide
theorem mem320 : (320,149) ∈ rows := by decide
theorem mem336 : (336,33) ∈ rows := by decide
theorem mem350 : (350,31) ∈ rows := by decide
theorem mem375 : (375,176) ∈ rows := by decide
theorem mem378 : (378,264) ∈ rows := by decide
theorem mem384 : (384,39) ∈ rows := by decide
theorem mem405 : (405,138) ∈ rows := by decide
theorem mem441 : (441,57) ∈ rows := by decide
theorem mem504 : (504,417) ∈ rows := by decide
theorem mem525 : (525,431) ∈ rows := by decide
theorem mem576 : (576,327) ∈ rows := by decide
theorem mem600 : (600,551) ∈ rows := by decide
theorem mem648 : (648,408) ∈ rows := by decide
theorem mem735 : (735,414) ∈ rows := by decide
theorem mem800 : (800,308) ∈ rows := by decide
theorem mem810 : (810,300) ∈ rows := by decide
theorem mem900 : (900,701) ∈ rows := by decide
theorem mem1008 : (1008,525) ∈ rows := by decide
theorem mem1080 : (1080,678) ∈ rows := by decide
theorem mem1125 : (1125,776) ∈ rows := by decide
theorem mem1134 : (1134,300) ∈ rows := by decide
theorem mem1260 : (1260,426) ∈ rows := by decide
theorem mem1296 : (1296,732) ∈ rows := by decide
theorem mem1344 : (1344,837) ∈ rows := by decide
theorem mem1400 : (1400,1031) ∈ rows := by decide
theorem mem1500 : (1500,1001) ∈ rows := by decide
theorem mem1680 : (1680,669) ∈ rows := by decide
theorem mem1728 : (1728,516) ∈ rows := by decide
theorem mem1764 : (1764,1065) ∈ rows := by decide
theorem mem2025 : (2025,3) ∈ rows := by decide
theorem mem2100 : (2100,2081) ∈ rows := by decide
theorem mem2240 : (2240,1589) ∈ rows := by decide
theorem mem2400 : (2400,2388) ∈ rows := by decide
theorem mem2430 : (2430,2190) ∈ rows := by decide
theorem mem2940 : (2940,1569) ∈ rows := by decide
theorem mem3150 : (3150,401) ∈ rows := by decide
theorem mem3240 : (3240,1218) ∈ rows := by decide
theorem mem3500 : (3500,2901) ∈ rows := by decide
theorem mem3780 : (3780,2316) ∈ rows := by decide
theorem mem3840 : (3840,756) ∈ rows := by decide
theorem mem3920 : (3920,1993) ∈ rows := by decide
theorem mem4050 : (4050,1623) ∈ rows := by decide
theorem mem4320 : (4320,3909) ∈ rows := by decide
theorem mem4410 : (4410,309) ∈ rows := by decide
theorem mem4500 : (4500,101) ∈ rows := by decide
theorem mem4800 : (4800,4596) ∈ rows := by decide
theorem mem4860 : (4860,570) ∈ rows := by decide
theorem mem5184 : (5184,1380) ∈ rows := by decide
theorem mem5376 : (5376,2805) ∈ rows := by decide
theorem mem6048 : (6048,1029) ∈ rows := by decide
theorem mem6300 : (6300,4001) ∈ rows := by decide
theorem mem6720 : (6720,1509) ∈ rows := by decide
theorem mem7560 : (7560,7113) ∈ rows := by decide
theorem mem8960 : (8960,7669) ∈ rows := by decide
theorem mem10080 : (10080,6249) ∈ rows := by decide
theorem mem10500 : (10500,101) ∈ rows := by decide
theorem mem10584 : (10584,6249) ∈ rows := by decide
theorem mem10800 : (10800,948) ∈ rows := by decide
theorem mem11520 : (11520,2676) ∈ rows := by decide
theorem mem13440 : (13440,9909) ∈ rows := by decide
theorem mem14175 : (14175,6483) ∈ rows := by decide
theorem mem15120 : (15120,4989) ∈ rows := by decide
theorem mem16128 : (16128,5493) ∈ rows := by decide
theorem mem16200 : (16200,5268) ∈ rows := by decide
theorem mem21168 : (21168,18345) ∈ rows := by decide
theorem mem21600 : (21600,2676) ∈ rows := by decide
theorem mem22680 : (22680,13773) ∈ rows := by decide
theorem mem23520 : (23520,21033) ∈ rows := by decide
theorem mem28350 : (28350,813) ∈ rows := by decide
theorem mem28800 : (28800,11316) ∈ rows := by decide
theorem mem34020 : (34020,813) ∈ rows := by decide
theorem mem36288 : (36288,26004) ∈ rows := by decide
theorem mem38880 : (38880,7860) ∈ rows := by decide
theorem mem42336 : (42336,201) ∈ rows := by decide
theorem mem50400 : (50400,24213) ∈ rows := by decide
theorem mem57600 : (57600,34356) ∈ rows := by decide
theorem mem70560 : (70560,54633) ∈ rows := by decide
theorem mem75600 : (75600,64533) ∈ rows := by decide
theorem mem80640 : (80640,3189) ∈ rows := by decide
theorem mem85050 : (85050,80193) ∈ rows := by decide
theorem mem105840 : (105840,24393) ∈ rows := by decide
theorem mem120960 : (120960,57909) ∈ rows := by decide
theorem mem129600 : (129600,80436) ∈ rows := by decide
theorem mem172800 : (172800,63156) ∈ rows := by decide
theorem mem226800 : (226800,185493) ∈ rows := by decide
theorem covered : Cell 0 1 :=
(sp3 0 1
 (sp3 0 3
 (leaf 0 9 9 0 mem9 rfl rfl) (sp5 3 9
 (sp3 3 45
 (sp3 3 135
 (sp3 3 405
 (sp5 3 1215
 (leaf 3 6075 2025 3 mem2025 rfl rfl) (sp7 1218 6075
 (sp2 1218 42525
 (sp2 1218 85050
 (sp2 1218 170100
 (leaf 1218 340200 3240 1218 mem3240 rfl rfl) (leaf 171318 340200 1080 678 mem1080 rfl rfl)) (sp2 86268 170100
 (leaf 86268 340200 16200 5268 mem16200 rfl rfl) (leaf 256368 340200 648 408 mem648 rfl rfl))) (sp2 43743 85050
 (sp2 43743 170100
 (sp2 43743 340200
 (leaf 43743 680400 48 15 mem48 rfl rfl) (sp2 383943 680400
 (sp2 383943 1360800
 (leaf 383943 2721600 576 327 mem576 rfl rfl) (sp2 1744743 2721600
 (leaf 1744743 5443200 128 103 mem128 rfl rfl) (leaf 4466343 5443200 384 39 mem384 rfl rfl))) (leaf 1064343 1360800 96 87 mem96 rfl rfl))) (leaf 213843 340200 8 3 mem8 rfl rfl)) (sp2 128793 170100
 (leaf 128793 340200 168 105 mem168 rfl rfl) (sp2 298893 340200
 (leaf 298893 680400 1008 525 mem1008 rfl rfl) (leaf 639093 680400 226800 185493 mem226800 rfl rfl))))) (sp2 7293 42525
 (leaf 7293 85050 14 13 mem14 rfl rfl) (sp2 49818 85050
 (sp2 49818 170100
 (leaf 49818 340200 3240 1218 mem3240 rfl rfl) (leaf 219918 340200 1080 678 mem1080 rfl rfl)) (sp2 134868 170100
 (leaf 134868 340200 16200 5268 mem16200 rfl rfl) (leaf 304968 340200 648 408 mem648 rfl rfl)))) (leaf 13368 42525 189 138 mem189 rfl rfl) (sp2 19443 42525
 (sp2 19443 85050
 (sp2 19443 170100
 (leaf 19443 340200 8 3 mem8 rfl rfl) (sp2 189543 340200
 (sp2 189543 680400
 (sp2 189543 1360800
 (sp2 189543 2721600
 (leaf 189543 5443200 128 103 mem128 rfl rfl) (leaf 2911143 5443200 384 39 mem384 rfl rfl)) (leaf 1550343 2721600 576 327 mem576 rfl rfl)) (leaf 869943 1360800 96 87 mem96 rfl rfl)) (leaf 529743 680400 48 15 mem48 rfl rfl))) (sp2 104493 170100
 (leaf 104493 340200 22680 13773 mem22680 rfl rfl) (leaf 274593 340200 504 417 mem504 rfl rfl))) (sp2 61968 85050
 (sp2 61968 170100
 (leaf 61968 340200 648 408 mem648 rfl rfl) (leaf 232068 340200 16200 5268 mem16200 rfl rfl)) (sp2 147018 170100
 (leaf 147018 340200 3240 1218 mem3240 rfl rfl) (leaf 317118 340200 1080 678 mem1080 rfl rfl)))) (leaf 25518 42525 21 3 mem21 rfl rfl) (leaf 31593 42525 63 30 mem63 rfl rfl) (sp2 37668 42525
 (sp2 37668 85050
 (sp2 37668 170100
 (leaf 37668 340200 16200 5268 mem16200 rfl rfl) (leaf 207768 340200 648 408 mem648 rfl rfl)) (sp2 122718 170100
 (leaf 122718 340200 1080 678 mem1080 rfl rfl) (leaf 292818 340200 3240 1218 mem3240 rfl rfl))) (leaf 80193 85050 85050 80193 mem85050 rfl rfl))) (sp7 2433 6075
 (sp2 2433 42525
 (sp2 2433 85050
 (sp2 2433 170100
 (leaf 2433 340200 504 417 mem504 rfl rfl) (leaf 172533 340200 22680 13773 mem22680 rfl rfl)) (sp2 87483 170100
 (leaf 87483 340200 8 3 mem8 rfl rfl) (sp2 257583 340200
 (leaf 257583 680400 48 15 mem48 rfl rfl) (sp2 597783 680400
 (leaf 597783 1360800 96 87 mem96 rfl rfl) (sp2 1278183 1360800
 (sp2 1278183 2721600
 (leaf 1278183 5443200 128 103 mem128 rfl rfl) (leaf 3999783 5443200 384 39 mem384 rfl rfl)) (leaf 2638983 2721600 576 327 mem576 rfl rfl)))))) (sp2 44958 85050
 (sp2 44958 170100
 (leaf 44958 340200 1080 678 mem1080 rfl rfl) (leaf 215058 340200 3240 1218 mem3240 rfl rfl)) (sp2 130008 170100
 (leaf 130008 340200 648 408 mem648 rfl rfl) (sp2 300108 340200
 (leaf 300108 680400 1296 732 mem1296 rfl rfl) (sp2 640308 680400
 (leaf 640308 1360800 800 308 mem800 rfl rfl) (sp2 1320708 1360800
 (leaf 1320708 2721600 1728 516 mem1728 rfl rfl) (leaf 2681508 2721600 5184 1380 mem5184 rfl rfl))))))) (leaf 8508 42525 21 3 mem21 rfl rfl) (leaf 14583 42525 63 30 mem63 rfl rfl) (leaf 20658 42525 14175 6483 mem14175 rfl rfl) (sp2 26733 42525
 (sp2 26733 85050
 (sp2 26733 170100
 (sp2 26733 340200
 (leaf 26733 680400 1008 525 mem1008 rfl rfl) (leaf 366933 680400 75600 64533 mem75600 rfl rfl)) (leaf 196833 340200 168 105 mem168 rfl rfl)) (sp2 111783 170100
 (sp2 111783 340200
 (sp2 111783 680400
 (sp2 111783 1360800
 (sp2 111783 2721600
 (leaf 111783 5443200 384 39 mem384 rfl rfl) (leaf 2833383 5443200 128 103 mem128 rfl rfl)) (leaf 1472583 2721600 576 327 mem576 rfl rfl)) (leaf 792183 1360800 96 87 mem96 rfl rfl)) (leaf 451983 680400 48 15 mem48 rfl rfl)) (leaf 281883 340200 8 3 mem8 rfl rfl))) (sp2 69258 85050
 (sp2 69258 170100
 (leaf 69258 340200 3240 1218 mem3240 rfl rfl) (leaf 239358 340200 1080 678 mem1080 rfl rfl)) (sp2 154308 170100
 (sp2 154308 340200
 (sp2 154308 680400
 (sp2 154308 1360800
 (leaf 154308 2721600 1728 516 mem1728 rfl rfl) (leaf 1515108 2721600 5184 1380 mem5184 rfl rfl)) (leaf 834708 1360800 800 308 mem800 rfl rfl)) (leaf 494508 680400 1296 732 mem1296 rfl rfl)) (leaf 324408 340200 648 408 mem648 rfl rfl)))) (sp2 32808 42525
 (sp2 32808 85050
 (sp2 32808 170100
 (leaf 32808 340200 648 408 mem648 rfl rfl) (sp2 202908 340200
 (leaf 202908 680400 1296 732 mem1296 rfl rfl) (sp2 543108 680400
 (sp2 543108 1360800
 (leaf 543108 2721600 1728 516 mem1728 rfl rfl) (leaf 1903908 2721600 5184 1380 mem5184 rfl rfl)) (leaf 1223508 1360800 800 308 mem800 rfl rfl)))) (sp2 117858 170100
 (leaf 117858 340200 3240 1218 mem3240 rfl rfl) (leaf 287958 340200 1080 678 mem1080 rfl rfl))) (leaf 75333 85050 14 13 mem14 rfl rfl)) (leaf 38883 42525 189 138 mem189 rfl rfl)) (sp2 3648 6075
 (sp2 3648 12150
 (sp2 3648 24300
 (leaf 3648 48600 648 408 mem648 rfl rfl) (sp2 27948 48600
 (leaf 27948 97200 1296 732 mem1296 rfl rfl) (leaf 76548 97200 10800 948 mem10800 rfl rfl))) (sp2 15798 24300
 (leaf 15798 48600 1080 678 mem1080 rfl rfl) (leaf 40098 48600 3240 1218 mem3240 rfl rfl))) (leaf 9723 12150 4050 1623 mem4050 rfl rfl)) (sp7 4863 6075
 (leaf 4863 42525 189 138 mem189 rfl rfl) (sp2 10938 42525
 (sp2 10938 85050
 (sp2 10938 170100
 (leaf 10938 340200 3240 1218 mem3240 rfl rfl) (leaf 181038 340200 1080 678 mem1080 rfl rfl)) (sp2 95988 170100
 (sp2 95988 340200
 (sp2 95988 680400
 (leaf 95988 1360800 2400 2388 mem2400 rfl rfl) (sp2 776388 1360800
 (leaf 776388 2721600 1728 516 mem1728 rfl rfl) (leaf 2137188 2721600 5184 1380 mem5184 rfl rfl))) (leaf 436188 680400 1296 732 mem1296 rfl rfl)) (leaf 266088 340200 648 408 mem648 rfl rfl))) (sp2 53463 85050
 (sp2 53463 170100
 (sp2 53463 340200
 (sp2 53463 680400
 (leaf 53463 1360800 96 87 mem96 rfl rfl) (sp2 733863 1360800
 (sp2 733863 2721600
 (leaf 733863 5443200 384 39 mem384 rfl rfl) (leaf 3455463 5443200 128 103 mem128 rfl rfl)) (leaf 2094663 2721600 576 327 mem576 rfl rfl))) (leaf 393663 680400 48 15 mem48 rfl rfl)) (leaf 223563 340200 8 3 mem8 rfl rfl)) (sp2 138513 170100
 (leaf 138513 340200 504 417 mem504 rfl rfl) (leaf 308613 340200 22680 13773 mem22680 rfl rfl)))) (leaf 17013 42525 21 3 mem21 rfl rfl) (leaf 23088 42525 63 30 mem63 rfl rfl) (sp2 29163 42525
 (leaf 29163 85050 28350 813 mem28350 rfl rfl) (sp2 71688 85050
 (sp2 71688 170100
 (leaf 71688 340200 648 408 mem648 rfl rfl) (sp2 241788 340200
 (leaf 241788 680400 1296 732 mem1296 rfl rfl) (sp2 581988 680400
 (sp2 581988 1360800
 (leaf 581988 2721600 5184 1380 mem5184 rfl rfl) (leaf 1942788 2721600 1728 516 mem1728 rfl rfl)) (leaf 1262388 1360800 2400 2388 mem2400 rfl rfl)))) (sp2 156738 170100
 (leaf 156738 340200 3240 1218 mem3240 rfl rfl) (leaf 326838 340200 1080 678 mem1080 rfl rfl)))) (sp2 35238 42525
 (sp2 35238 85050
 (sp2 35238 170100
 (leaf 35238 340200 1080 678 mem1080 rfl rfl) (leaf 205338 340200 3240 1218 mem3240 rfl rfl)) (sp2 120288 170100
 (leaf 120288 340200 648 408 mem648 rfl rfl) (sp2 290388 340200
 (sp2 290388 680400
 (leaf 290388 1360800 2400 2388 mem2400 rfl rfl) (sp2 970788 1360800
 (leaf 970788 2721600 5184 1380 mem5184 rfl rfl) (leaf 2331588 2721600 1728 516 mem1728 rfl rfl))) (leaf 630588 680400 1296 732 mem1296 rfl rfl)))) (sp2 77763 85050
 (sp2 77763 170100
 (leaf 77763 340200 8 3 mem8 rfl rfl) (sp2 247863 340200
 (sp2 247863 680400
 (leaf 247863 1360800 96 87 mem96 rfl rfl) (sp2 928263 1360800
 (leaf 928263 2721600 576 327 mem576 rfl rfl) (sp2 2289063 2721600
 (leaf 2289063 5443200 384 39 mem384 rfl rfl) (leaf 5010663 5443200 128 103 mem128 rfl rfl)))) (leaf 588063 680400 48 15 mem48 rfl rfl))) (sp2 162813 170100
 (sp2 162813 340200
 (leaf 162813 680400 1008 525 mem1008 rfl rfl) (sp2 503013 680400
 (leaf 503013 1360800 6048 1029 mem6048 rfl rfl) (leaf 1183413 1360800 50400 24213 mem50400 rfl rfl))) (leaf 332913 340200 168 105 mem168 rfl rfl)))) (sp2 41313 42525
 (leaf 41313 85050 14 13 mem14 rfl rfl) (sp2 83838 85050
 (sp2 83838 170100
 (leaf 83838 340200 1080 678 mem1080 rfl rfl) (leaf 253938 340200 3240 1218 mem3240 rfl rfl)) (sp2 168888 170100
 (leaf 168888 340200 648 408 mem648 rfl rfl) (sp2 338988 340200
 (leaf 338988 680400 1296 732 mem1296 rfl rfl) (sp2 679188 680400
 (leaf 679188 1360800 2400 2388 mem2400 rfl rfl) (sp2 1359588 1360800
 (leaf 1359588 2721600 5184 1380 mem5184 rfl rfl) (leaf 2720388 2721600 1728 516 mem1728 rfl rfl))))))))) (leaf 408 1215 243 165 mem243 rfl rfl) (sp5 813 1215
 (sp7 813 6075
 (sp2 813 42525
 (leaf 813 85050 28350 813 mem28350 rfl rfl) (sp2 43338 85050
 (sp2 43338 170100
 (leaf 43338 340200 3240 1218 mem3240 rfl rfl) (leaf 213438 340200 1080 678 mem1080 rfl rfl)) (sp2 128388 170100
 (sp2 128388 340200
 (sp2 128388 680400
 (sp2 128388 1360800
 (leaf 128388 2721600 1728 516 mem1728 rfl rfl) (leaf 1489188 2721600 5184 1380 mem5184 rfl rfl)) (leaf 808788 1360800 2400 2388 mem2400 rfl rfl)) (leaf 468588 680400 1296 732 mem1296 rfl rfl)) (leaf 298488 340200 648 408 mem648 rfl rfl)))) (sp2 6888 42525
 (sp2 6888 85050
 (sp2 6888 170100
 (leaf 6888 340200 648 408 mem648 rfl rfl) (sp2 176988 340200
 (leaf 176988 680400 1296 732 mem1296 rfl rfl) (sp2 517188 680400
 (sp2 517188 1360800
 (leaf 517188 2721600 1728 516 mem1728 rfl rfl) (leaf 1877988 2721600 5184 1380 mem5184 rfl rfl)) (leaf 1197588 1360800 2400 2388 mem2400 rfl rfl)))) (sp2 91938 170100
 (leaf 91938 340200 3240 1218 mem3240 rfl rfl) (leaf 262038 340200 1080 678 mem1080 rfl rfl))) (sp2 49413 85050
 (sp2 49413 170100
 (sp2 49413 340200
 (sp2 49413 680400
 (leaf 49413 1360800 6048 1029 mem6048 rfl rfl) (leaf 729813 1360800 50400 24213 mem50400 rfl rfl)) (leaf 389613 680400 1008 525 mem1008 rfl rfl)) (leaf 219513 340200 168 105 mem168 rfl rfl)) (sp2 134463 170100
 (sp2 134463 340200
 (leaf 134463 680400 48 15 mem48 rfl rfl) (sp2 474663 680400
 (sp2 474663 1360800
 (sp2 474663 2721600
 (leaf 474663 5443200 384 39 mem384 rfl rfl) (leaf 3196263 5443200 128 103 mem128 rfl rfl)) (leaf 1835463 2721600 576 327 mem576 rfl rfl)) (leaf 1155063 1360800 96 87 mem96 rfl rfl))) (leaf 304563 340200 8 3 mem8 rfl rfl)))) (sp2 12963 42525
 (leaf 12963 85050 14 13 mem14 rfl rfl) (sp2 55488 85050
 (sp2 55488 170100
 (leaf 55488 340200 648 408 mem648 rfl rfl) (sp2 225588 340200
 (sp2 225588 680400
 (leaf 225588 1360800 2400 2388 mem2400 rfl rfl) (sp2 905988 1360800
 (leaf 905988 2721600 1728 516 mem1728 rfl rfl) (leaf 2266788 2721600 5184 1380 mem5184 rfl rfl))) (leaf 565788 680400 1296 732 mem1296 rfl rfl))) (sp2 140538 170100
 (leaf 140538 340200 3240 1218 mem3240 rfl rfl) (leaf 310638 340200 1080 678 mem1080 rfl rfl)))) (leaf 19038 42525 189 138 mem189 rfl rfl) (sp2 25113 42525
 (sp2 25113 85050
 (sp2 25113 170100
 (leaf 25113 340200 504 417 mem504 rfl rfl) (leaf 195213 340200 22680 13773 mem22680 rfl rfl)) (sp2 110163 170100
 (leaf 110163 340200 8 3 mem8 rfl rfl) (sp2 280263 340200
 (sp2 280263 680400
 (sp2 280263 1360800
 (leaf 280263 2721600 576 327 mem576 rfl rfl) (sp2 1641063 2721600
 (leaf 1641063 5443200 128 103 mem128 rfl rfl) (leaf 4362663 5443200 384 39 mem384 rfl rfl))) (leaf 960663 1360800 96 87 mem96 rfl rfl)) (leaf 620463 680400 48 15 mem48 rfl rfl)))) (sp2 67638 85050
 (sp2 67638 170100
 (leaf 67638 340200 1080 678 mem1080 rfl rfl) (leaf 237738 340200 3240 1218 mem3240 rfl rfl)) (sp2 152688 170100
 (leaf 152688 340200 648 408 mem648 rfl rfl) (sp2 322788 340200
 (sp2 322788 680400
 (sp2 322788 1360800
 (leaf 322788 2721600 5184 1380 mem5184 rfl rfl) (leaf 1683588 2721600 1728 516 mem1728 rfl rfl)) (leaf 1003188 1360800 2400 2388 mem2400 rfl rfl)) (leaf 662988 680400 1296 732 mem1296 rfl rfl))))) (leaf 31188 42525 21 3 mem21 rfl rfl) (leaf 37263 42525 63 30 mem63 rfl rfl)) (leaf 2028 6075 2025 3 mem2025 rfl rfl) (sp7 3243 6075
 (leaf 3243 42525 63 30 mem63 rfl rfl) (sp2 9318 42525
 (sp2 9318 85050
 (sp2 9318 170100
 (leaf 9318 340200 1080 678 mem1080 rfl rfl) (leaf 179418 340200 3240 1218 mem3240 rfl rfl)) (sp2 94368 170100
 (leaf 94368 340200 648 408 mem648 rfl rfl) (leaf 264468 340200 16200 5268 mem16200 rfl rfl))) (sp2 51843 85050
 (sp2 51843 170100
 (leaf 51843 340200 8 3 mem8 rfl rfl) (sp2 221943 340200
 (sp2 221943 680400
 (leaf 221943 1360800 96 87 mem96 rfl rfl) (sp2 902343 1360800
 (leaf 902343 2721600 576 327 mem576 rfl rfl) (sp2 2263143 2721600
 (leaf 2263143 5443200 128 103 mem128 rfl rfl) (leaf 4984743 5443200 384 39 mem384 rfl rfl)))) (leaf 562143 680400 48 15 mem48 rfl rfl))) (leaf 136893 170100 34020 813 mem34020 rfl rfl))) (sp2 15393 42525
 (sp2 15393 85050
 (sp2 15393 170100
 (leaf 15393 340200 168 105 mem168 rfl rfl) (sp2 185493 340200
 (leaf 185493 680400 226800 185493 mem226800 rfl rfl) (leaf 525693 680400 1008 525 mem1008 rfl rfl))) (sp2 100443 170100
 (leaf 100443 340200 8 3 mem8 rfl rfl) (sp2 270543 340200
 (leaf 270543 680400 48 15 mem48 rfl rfl) (sp2 610743 680400
 (leaf 610743 1360800 96 87 mem96 rfl rfl) (sp2 1291143 1360800
 (leaf 1291143 2721600 576 327 mem576 rfl rfl) (sp2 2651943 2721600
 (leaf 2651943 5443200 384 39 mem384 rfl rfl) (leaf 5373543 5443200 128 103 mem128 rfl rfl))))))) (sp2 57918 85050
 (sp2 57918 170100
 (leaf 57918 340200 1080 678 mem1080 rfl rfl) (leaf 228018 340200 3240 1218 mem3240 rfl rfl)) (sp2 142968 170100
 (leaf 142968 340200 648 408 mem648 rfl rfl) (leaf 313068 340200 16200 5268 mem16200 rfl rfl)))) (sp2 21468 42525
 (sp2 21468 85050
 (sp2 21468 170100
 (leaf 21468 340200 16200 5268 mem16200 rfl rfl) (leaf 191568 340200 648 408 mem648 rfl rfl)) (sp2 106518 170100
 (leaf 106518 340200 1080 678 mem1080 rfl rfl) (leaf 276618 340200 3240 1218 mem3240 rfl rfl))) (leaf 63993 85050 14 13 mem14 rfl rfl)) (leaf 27543 42525 189 138 mem189 rfl rfl) (sp2 33618 42525
 (sp2 33618 85050
 (sp2 33618 170100
 (leaf 33618 340200 3240 1218 mem3240 rfl rfl) (leaf 203718 340200 1080 678 mem1080 rfl rfl)) (sp2 118668 170100
 (leaf 118668 340200 16200 5268 mem16200 rfl rfl) (leaf 288768 340200 648 408 mem648 rfl rfl))) (sp2 76143 85050
 (sp2 76143 170100
 (sp2 76143 340200
 (leaf 76143 680400 48 15 mem48 rfl rfl) (sp2 416343 680400
 (leaf 416343 1360800 96 87 mem96 rfl rfl) (sp2 1096743 1360800
 (sp2 1096743 2721600
 (leaf 1096743 5443200 384 39 mem384 rfl rfl) (leaf 3818343 5443200 128 103 mem128 rfl rfl)) (leaf 2457543 2721600 576 327 mem576 rfl rfl)))) (leaf 246243 340200 8 3 mem8 rfl rfl)) (sp2 161193 170100
 (leaf 161193 340200 504 417 mem504 rfl rfl) (leaf 331293 340200 22680 13773 mem22680 rfl rfl)))) (leaf 39693 42525 21 3 mem21 rfl rfl)) (sp7 4458 6075
 (sp2 4458 42525
 (sp2 4458 85050
 (sp2 4458 170100
 (leaf 4458 340200 3240 1218 mem3240 rfl rfl) (leaf 174558 340200 1080 678 mem1080 rfl rfl)) (sp2 89508 170100
 (sp2 89508 340200
 (sp2 89508 680400
 (sp2 89508 1360800
 (leaf 89508 2721600 5184 1380 mem5184 rfl rfl) (leaf 1450308 2721600 1728 516 mem1728 rfl rfl)) (leaf 769908 1360800 800 308 mem800 rfl rfl)) (leaf 429708 680400 1296 732 mem1296 rfl rfl)) (leaf 259608 340200 648 408 mem648 rfl rfl))) (leaf 46983 85050 14 13 mem14 rfl rfl)) (leaf 10533 42525 189 138 mem189 rfl rfl) (sp2 16608 42525
 (sp2 16608 85050
 (sp2 16608 170100
 (leaf 16608 340200 648 408 mem648 rfl rfl) (sp2 186708 340200
 (sp2 186708 680400
 (leaf 186708 1360800 800 308 mem800 rfl rfl) (sp2 867108 1360800
 (leaf 867108 2721600 5184 1380 mem5184 rfl rfl) (leaf 2227908 2721600 1728 516 mem1728 rfl rfl))) (leaf 526908 680400 1296 732 mem1296 rfl rfl))) (sp2 101658 170100
 (leaf 101658 340200 3240 1218 mem3240 rfl rfl) (leaf 271758 340200 1080 678 mem1080 rfl rfl))) (sp2 59133 85050
 (sp2 59133 170100
 (leaf 59133 340200 22680 13773 mem22680 rfl rfl) (leaf 229233 340200 504 417 mem504 rfl rfl)) (sp2 144183 170100
 (sp2 144183 340200
 (sp2 144183 680400
 (leaf 144183 1360800 96 87 mem96 rfl rfl) (sp2 824583 1360800
 (leaf 824583 2721600 576 327 mem576 rfl rfl) (sp2 2185383 2721600
 (leaf 2185383 5443200 384 39 mem384 rfl rfl) (leaf 4906983 5443200 128 103 mem128 rfl rfl)))) (leaf 484383 680400 48 15 mem48 rfl rfl)) (leaf 314283 340200 8 3 mem8 rfl rfl)))) (leaf 22683 42525 21 3 mem21 rfl rfl) (leaf 28758 42525 63 30 mem63 rfl rfl) (leaf 34833 42525 14175 6483 mem14175 rfl rfl) (sp2 40908 42525
 (sp2 40908 85050
 (sp2 40908 170100
 (sp2 40908 340200
 (leaf 40908 680400 1296 732 mem1296 rfl rfl) (sp2 381108 680400
 (leaf 381108 1360800 800 308 mem800 rfl rfl) (sp2 1061508 1360800
 (leaf 1061508 2721600 1728 516 mem1728 rfl rfl) (leaf 2422308 2721600 5184 1380 mem5184 rfl rfl)))) (leaf 211008 340200 648 408 mem648 rfl rfl)) (sp2 125958 170100
 (leaf 125958 340200 1080 678 mem1080 rfl rfl) (leaf 296058 340200 3240 1218 mem3240 rfl rfl))) (sp2 83433 85050
 (sp2 83433 170100
 (leaf 83433 340200 168 105 mem168 rfl rfl) (sp2 253533 340200
 (leaf 253533 680400 1008 525 mem1008 rfl rfl) (leaf 593733 680400 75600 64533 mem75600 rfl rfl))) (sp2 168483 170100
 (leaf 168483 340200 8 3 mem8 rfl rfl) (sp2 338583 340200
 (sp2 338583 680400
 (leaf 338583 1360800 96 87 mem96 rfl rfl) (sp2 1018983 1360800
 (sp2 1018983 2721600
 (leaf 1018983 5443200 128 103 mem128 rfl rfl) (leaf 3740583 5443200 384 39 mem384 rfl rfl)) (leaf 2379783 2721600 576 327 mem576 rfl rfl))) (leaf 678783 680400 48 15 mem48 rfl rfl)))))) (sp2 5673 6075
 (leaf 5673 12150 4050 1623 mem4050 rfl rfl) (sp2 11748 12150
 (sp2 11748 24300
 (sp2 11748 48600
 (leaf 11748 97200 10800 948 mem10800 rfl rfl) (leaf 60348 97200 1296 732 mem1296 rfl rfl)) (leaf 36048 48600 648 408 mem648 rfl rfl)) (sp2 23898 24300
 (leaf 23898 48600 3240 1218 mem3240 rfl rfl) (leaf 48198 48600 1080 678 mem1080 rfl rfl)))))) (leaf 138 405 405 138 mem405 rfl rfl) (leaf 273 405 81 30 mem81 rfl rfl)) (leaf 48 135 135 48 mem135 rfl rfl) (sp2 93 135
 (sp2 93 270
 (sp2 93 540
 (leaf 93 1080 216 93 mem216 rfl rfl) (sp7 633 1080
 (leaf 633 7560 21 3 mem21 rfl rfl) (sp2 1713 7560
 (leaf 1713 15120 336 33 mem336 rfl rfl) (sp2 9273 15120
 (leaf 9273 30240 224 89 mem224 rfl rfl) (sp7 24393 30240
 (leaf 24393 211680 105840 24393 mem105840 rfl rfl) (leaf 54633 211680 70560 54633 mem70560 rfl rfl) (leaf 84873 211680 42336 201 mem42336 rfl rfl) (leaf 115113 211680 23520 21033 mem23520 rfl rfl) (leaf 145353 211680 21168 18345 mem21168 rfl rfl) (leaf 175593 211680 10584 6249 mem10584 rfl rfl) (leaf 205833 211680 3920 1993 mem3920 rfl rfl)))) (leaf 2793 7560 168 105 mem168 rfl rfl) (leaf 3873 7560 63 30 mem63 rfl rfl) (leaf 4953 7560 504 417 mem504 rfl rfl) (leaf 6033 7560 14 13 mem14 rfl rfl) (leaf 7113 7560 7560 7113 mem7560 rfl rfl))) (sp2 363 540
 (leaf 363 1080 8 3 mem8 rfl rfl) (sp2 903 1080
 (sp2 903 2160
 (sp2 903 4320
 (leaf 903 8640 576 327 mem576 rfl rfl) (sp2 5223 8640
 (leaf 5223 17280 128 103 mem128 rfl rfl) (leaf 13863 17280 384 39 mem384 rfl rfl))) (leaf 3063 4320 96 87 mem96 rfl rfl)) (leaf 1983 2160 48 15 mem48 rfl rfl)))) (leaf 228 270 54 12 mem54 rfl rfl))) (leaf 12 45 5 2 mem5 rfl rfl) (sp2 21 45
 (sp2 21 90
 (sp5 21 180
 (sp2 21 900
 (sp3 21 1800
 (sp7 21 5400
 (leaf 21 37800 315 21 mem315 rfl rfl) (leaf 5421 37800 21 3 mem21 rfl rfl) (leaf 10821 37800 14 13 mem14 rfl rfl) (leaf 16221 37800 63 30 mem63 rfl rfl) (leaf 21621 37800 140 61 mem140 rfl rfl) (leaf 27021 37800 35 1 mem35 rfl rfl) (leaf 32421 37800 105 81 mem105 rfl rfl)) (leaf 1821 5400 216 93 mem216 rfl rfl) (sp3 3621 5400
 (sp7 3621 16200
 (leaf 3621 113400 63 30 mem63 rfl rfl) (leaf 19821 113400 105 81 mem105 rfl rfl) (leaf 36021 113400 14 13 mem14 rfl rfl) (leaf 52221 113400 35 1 mem35 rfl rfl) (leaf 68421 113400 21 3 mem21 rfl rfl) (leaf 84621 113400 140 61 mem140 rfl rfl) (leaf 100821 113400 315 21 mem315 rfl rfl)) (leaf 9021 16200 81 30 mem81 rfl rfl) (sp3 14421 16200
 (sp7 14421 48600
 (leaf 14421 340200 35 1 mem35 rfl rfl) (leaf 63021 340200 315 21 mem315 rfl rfl) (leaf 111621 340200 14 13 mem14 rfl rfl) (leaf 160221 340200 140 61 mem140 rfl rfl) (leaf 208821 340200 105 81 mem105 rfl rfl) (leaf 257421 340200 21 3 mem21 rfl rfl) (leaf 306021 340200 63 30 mem63 rfl rfl)) (sp7 30621 48600
 (leaf 30621 340200 21 3 mem21 rfl rfl) (leaf 79221 340200 63 30 mem63 rfl rfl) (leaf 127821 340200 35 1 mem35 rfl rfl) (leaf 176421 340200 315 21 mem315 rfl rfl) (leaf 225021 340200 14 13 mem14 rfl rfl) (leaf 273621 340200 140 61 mem140 rfl rfl) (leaf 322221 340200 105 81 mem105 rfl rfl)) (leaf 46821 48600 243 165 mem243 rfl rfl)))) (sp7 921 1800
 (leaf 921 12600 105 81 mem105 rfl rfl) (leaf 2721 12600 140 61 mem140 rfl rfl) (leaf 4521 12600 14 13 mem14 rfl rfl) (leaf 6321 12600 168 105 mem168 rfl rfl) (leaf 8121 12600 35 1 mem35 rfl rfl) (leaf 9921 12600 63 30 mem63 rfl rfl) (leaf 11721 12600 21 3 mem21 rfl rfl))) (sp5 201 900
 (leaf 201 4500 125 76 mem125 rfl rfl) (sp2 1101 4500
 (sp3 1101 9000
 (sp7 1101 27000
 (leaf 1101 189000 63 30 mem63 rfl rfl) (leaf 28101 189000 21 3 mem21 rfl rfl) (leaf 55101 189000 105 81 mem105 rfl rfl) (leaf 82101 189000 140 61 mem140 rfl rfl) (leaf 109101 189000 14 13 mem14 rfl rfl) (leaf 136101 189000 315 21 mem315 rfl rfl) (leaf 163101 189000 35 1 mem35 rfl rfl)) (sp3 10101 27000
 (sp7 10101 81000
 (leaf 10101 567000 315 21 mem315 rfl rfl) (leaf 91101 567000 21 3 mem21 rfl rfl) (leaf 172101 567000 14 13 mem14 rfl rfl) (leaf 253101 567000 63 30 mem63 rfl rfl) (leaf 334101 567000 140 61 mem140 rfl rfl) (leaf 415101 567000 35 1 mem35 rfl rfl) (leaf 496101 567000 105 81 mem105 rfl rfl)) (sp3 37101 81000
 (leaf 37101 243000 243 165 mem243 rfl rfl) (sp7 118101 243000
 (leaf 118101 1701000 105 81 mem105 rfl rfl) (leaf 361101 1701000 14 13 mem14 rfl rfl) (leaf 604101 1701000 35 1 mem35 rfl rfl) (leaf 847101 1701000 21 3 mem21 rfl rfl) (leaf 1090101 1701000 140 61 mem140 rfl rfl) (leaf 1333101 1701000 315 21 mem315 rfl rfl) (leaf 1576101 1701000 63 30 mem63 rfl rfl)) (sp7 199101 243000
 (leaf 199101 1701000 315 21 mem315 rfl rfl) (leaf 442101 1701000 63 30 mem63 rfl rfl) (leaf 685101 1701000 105 81 mem105 rfl rfl) (leaf 928101 1701000 14 13 mem14 rfl rfl) (leaf 1171101 1701000 35 1 mem35 rfl rfl) (leaf 1414101 1701000 21 3 mem21 rfl rfl) (leaf 1657101 1701000 140 61 mem140 rfl rfl))) (leaf 64101 81000 81 30 mem81 rfl rfl)) (leaf 19101 27000 216 93 mem216 rfl rfl)) (sp7 5601 9000
 (leaf 5601 63000 35 1 mem35 rfl rfl) (leaf 14601 63000 14 13 mem14 rfl rfl) (leaf 23601 63000 105 81 mem105 rfl rfl) (leaf 32601 63000 63 30 mem63 rfl rfl) (leaf 41601 63000 168 105 mem168 rfl rfl) (leaf 50601 63000 140 61 mem140 rfl rfl) (leaf 59601 63000 21 3 mem21 rfl rfl))) (sp2 2001 4500
 (sp7 2001 9000
 (leaf 2001 63000 14 13 mem14 rfl rfl) (leaf 11001 63000 105 81 mem105 rfl rfl) (leaf 20001 63000 63 30 mem63 rfl rfl) (leaf 29001 63000 168 105 mem168 rfl rfl) (leaf 38001 63000 140 61 mem140 rfl rfl) (leaf 47001 63000 21 3 mem21 rfl rfl) (leaf 56001 63000 35 1 mem35 rfl rfl)) (sp3 6501 9000
 (sp7 6501 27000
 (leaf 6501 189000 140 61 mem140 rfl rfl) (leaf 33501 189000 14 13 mem14 rfl rfl) (leaf 60501 189000 315 21 mem315 rfl rfl) (leaf 87501 189000 35 1 mem35 rfl rfl) (leaf 114501 189000 63 30 mem63 rfl rfl) (leaf 141501 189000 21 3 mem21 rfl rfl) (leaf 168501 189000 105 81 mem105 rfl rfl)) (sp3 15501 27000
 (leaf 15501 81000 81 30 mem81 rfl rfl) (sp7 42501 81000
 (leaf 42501 567000 105 81 mem105 rfl rfl) (leaf 123501 567000 315 21 mem315 rfl rfl) (leaf 204501 567000 21 3 mem21 rfl rfl) (leaf 285501 567000 14 13 mem14 rfl rfl) (leaf 366501 567000 63 30 mem63 rfl rfl) (leaf 447501 567000 140 61 mem140 rfl rfl) (leaf 528501 567000 35 1 mem35 rfl rfl)) (sp3 69501 81000
 (sp7 69501 243000
 (leaf 69501 1701000 140 61 mem140 rfl rfl) (leaf 312501 1701000 315 21 mem315 rfl rfl) (leaf 555501 1701000 63 30 mem63 rfl rfl) (leaf 798501 1701000 105 81 mem105 rfl rfl) (leaf 1041501 1701000 14 13 mem14 rfl rfl) (leaf 1284501 1701000 35 1 mem35 rfl rfl) (leaf 1527501 1701000 21 3 mem21 rfl rfl)) (sp7 150501 243000
 (leaf 150501 1701000 35 1 mem35 rfl rfl) (leaf 393501 1701000 21 3 mem21 rfl rfl) (leaf 636501 1701000 140 61 mem140 rfl rfl) (leaf 879501 1701000 315 21 mem315 rfl rfl) (leaf 1122501 1701000 63 30 mem63 rfl rfl) (leaf 1365501 1701000 105 81 mem105 rfl rfl) (leaf 1608501 1701000 14 13 mem14 rfl rfl)) (leaf 231501 243000 243 165 mem243 rfl rfl))) (leaf 24501 27000 216 93 mem216 rfl rfl))) (sp2 2901 4500
 (sp3 2901 9000
 (leaf 2901 27000 216 93 mem216 rfl rfl) (sp7 11901 27000
 (leaf 11901 189000 35 1 mem35 rfl rfl) (leaf 38901 189000 63 30 mem63 rfl rfl) (leaf 65901 189000 21 3 mem21 rfl rfl) (leaf 92901 189000 105 81 mem105 rfl rfl) (leaf 119901 189000 140 61 mem140 rfl rfl) (leaf 146901 189000 14 13 mem14 rfl rfl) (leaf 173901 189000 315 21 mem315 rfl rfl)) (sp3 20901 27000
 (sp3 20901 81000
 (sp7 20901 243000
 (leaf 20901 1701000 14 13 mem14 rfl rfl) (leaf 263901 1701000 35 1 mem35 rfl rfl) (leaf 506901 1701000 21 3 mem21 rfl rfl) (leaf 749901 1701000 140 61 mem140 rfl rfl) (leaf 992901 1701000 315 21 mem315 rfl rfl) (leaf 1235901 1701000 63 30 mem63 rfl rfl) (leaf 1478901 1701000 105 81 mem105 rfl rfl)) (sp7 101901 243000
 (leaf 101901 1701000 63 30 mem63 rfl rfl) (leaf 344901 1701000 105 81 mem105 rfl rfl) (leaf 587901 1701000 14 13 mem14 rfl rfl) (leaf 830901 1701000 35 1 mem35 rfl rfl) (leaf 1073901 1701000 21 3 mem21 rfl rfl) (leaf 1316901 1701000 140 61 mem140 rfl rfl) (leaf 1559901 1701000 315 21 mem315 rfl rfl)) (leaf 182901 243000 243 165 mem243 rfl rfl)) (leaf 47901 81000 81 30 mem81 rfl rfl) (sp7 74901 81000
 (leaf 74901 567000 35 1 mem35 rfl rfl) (leaf 155901 567000 105 81 mem105 rfl rfl) (leaf 236901 567000 315 21 mem315 rfl rfl) (leaf 317901 567000 21 3 mem21 rfl rfl) (leaf 398901 567000 14 13 mem14 rfl rfl) (leaf 479901 567000 63 30 mem63 rfl rfl) (leaf 560901 567000 140 61 mem140 rfl rfl)))) (sp7 7401 9000
 (leaf 7401 63000 63 30 mem63 rfl rfl) (leaf 16401 63000 168 105 mem168 rfl rfl) (leaf 25401 63000 140 61 mem140 rfl rfl) (leaf 34401 63000 21 3 mem21 rfl rfl) (leaf 43401 63000 35 1 mem35 rfl rfl) (leaf 52401 63000 14 13 mem14 rfl rfl) (leaf 61401 63000 105 81 mem105 rfl rfl))) (sp2 3801 4500
 (sp7 3801 9000
 (leaf 3801 63000 168 105 mem168 rfl rfl) (leaf 12801 63000 140 61 mem140 rfl rfl) (leaf 21801 63000 21 3 mem21 rfl rfl) (leaf 30801 63000 35 1 mem35 rfl rfl) (leaf 39801 63000 14 13 mem14 rfl rfl) (leaf 48801 63000 105 81 mem105 rfl rfl) (leaf 57801 63000 63 30 mem63 rfl rfl)) (sp3 8301 9000
 (leaf 8301 27000 216 93 mem216 rfl rfl) (sp7 17301 27000
 (leaf 17301 189000 105 81 mem105 rfl rfl) (leaf 44301 189000 140 61 mem140 rfl rfl) (leaf 71301 189000 14 13 mem14 rfl rfl) (leaf 98301 189000 315 21 mem315 rfl rfl) (leaf 125301 189000 35 1 mem35 rfl rfl) (leaf 152301 189000 63 30 mem63 rfl rfl) (leaf 179301 189000 21 3 mem21 rfl rfl)) (sp3 26301 27000
 (sp7 26301 81000
 (leaf 26301 567000 63 30 mem63 rfl rfl) (leaf 107301 567000 140 61 mem140 rfl rfl) (leaf 188301 567000 35 1 mem35 rfl rfl) (leaf 269301 567000 105 81 mem105 rfl rfl) (leaf 350301 567000 315 21 mem315 rfl rfl) (leaf 431301 567000 21 3 mem21 rfl rfl) (leaf 512301 567000 14 13 mem14 rfl rfl)) (sp3 53301 81000
 (sp7 53301 243000
 (leaf 53301 1701000 21 3 mem21 rfl rfl) (leaf 296301 1701000 140 61 mem140 rfl rfl) (leaf 539301 1701000 315 21 mem315 rfl rfl) (leaf 782301 1701000 63 30 mem63 rfl rfl) (leaf 1025301 1701000 105 81 mem105 rfl rfl) (leaf 1268301 1701000 14 13 mem14 rfl rfl) (leaf 1511301 1701000 35 1 mem35 rfl rfl)) (leaf 134301 243000 243 165 mem243 rfl rfl) (sp7 215301 243000
 (leaf 215301 1701000 63 30 mem63 rfl rfl) (leaf 458301 1701000 105 81 mem105 rfl rfl) (leaf 701301 1701000 14 13 mem14 rfl rfl) (leaf 944301 1701000 35 1 mem35 rfl rfl) (leaf 1187301 1701000 21 3 mem21 rfl rfl) (leaf 1430301 1701000 140 61 mem140 rfl rfl) (leaf 1673301 1701000 315 21 mem315 rfl rfl))) (leaf 80301 81000 81 30 mem81 rfl rfl))))) (sp2 381 900
 (sp3 381 1800
 (sp3 381 5400
 (sp7 381 16200
 (leaf 381 113400 21 3 mem21 rfl rfl) (leaf 16581 113400 140 61 mem140 rfl rfl) (leaf 32781 113400 315 21 mem315 rfl rfl) (leaf 48981 113400 63 30 mem63 rfl rfl) (leaf 65181 113400 105 81 mem105 rfl rfl) (leaf 81381 113400 14 13 mem14 rfl rfl) (leaf 97581 113400 35 1 mem35 rfl rfl)) (leaf 5781 16200 81 30 mem81 rfl rfl) (sp3 11181 16200
 (sp7 11181 48600
 (leaf 11181 340200 63 30 mem63 rfl rfl) (leaf 59781 340200 35 1 mem35 rfl rfl) (leaf 108381 340200 315 21 mem315 rfl rfl) (leaf 156981 340200 14 13 mem14 rfl rfl) (leaf 205581 340200 140 61 mem140 rfl rfl) (leaf 254181 340200 105 81 mem105 rfl rfl) (leaf 302781 340200 21 3 mem21 rfl rfl)) (leaf 27381 48600 243 165 mem243 rfl rfl) (sp7 43581 48600
 (leaf 43581 340200 14 13 mem14 rfl rfl) (leaf 92181 340200 140 61 mem140 rfl rfl) (leaf 140781 340200 105 81 mem105 rfl rfl) (leaf 189381 340200 21 3 mem21 rfl rfl) (leaf 237981 340200 63 30 mem63 rfl rfl) (leaf 286581 340200 35 1 mem35 rfl rfl) (leaf 335181 340200 315 21 mem315 rfl rfl)))) (sp7 2181 5400
 (leaf 2181 37800 105 81 mem105 rfl rfl) (leaf 7581 37800 315 21 mem315 rfl rfl) (leaf 12981 37800 21 3 mem21 rfl rfl) (leaf 18381 37800 14 13 mem14 rfl rfl) (leaf 23781 37800 63 30 mem63 rfl rfl) (leaf 29181 37800 140 61 mem140 rfl rfl) (leaf 34581 37800 35 1 mem35 rfl rfl)) (leaf 3981 5400 216 93 mem216 rfl rfl)) (sp7 1281 1800
 (leaf 1281 12600 168 105 mem168 rfl rfl) (leaf 3081 12600 35 1 mem35 rfl rfl) (leaf 4881 12600 63 30 mem63 rfl rfl) (leaf 6681 12600 21 3 mem21 rfl rfl) (leaf 8481 12600 105 81 mem105 rfl rfl) (leaf 10281 12600 140 61 mem140 rfl rfl) (leaf 12081 12600 14 13 mem14 rfl rfl))) (sp2 561 900
 (sp7 561 1800
 (leaf 561 12600 35 1 mem35 rfl rfl) (leaf 2361 12600 63 30 mem63 rfl rfl) (leaf 4161 12600 21 3 mem21 rfl rfl) (leaf 5961 12600 105 81 mem105 rfl rfl) (leaf 7761 12600 140 61 mem140 rfl rfl) (leaf 9561 12600 14 13 mem14 rfl rfl) (leaf 11361 12600 168 105 mem168 rfl rfl)) (sp3 1461 1800
 (sp3 1461 5400
 (sp3 1461 16200
 (sp7 1461 48600
 (leaf 1461 340200 140 61 mem140 rfl rfl) (leaf 50061 340200 105 81 mem105 rfl rfl) (leaf 98661 340200 21 3 mem21 rfl rfl) (leaf 147261 340200 63 30 mem63 rfl rfl) (leaf 195861 340200 35 1 mem35 rfl rfl) (leaf 244461 340200 315 21 mem315 rfl rfl) (leaf 293061 340200 14 13 mem14 rfl rfl)) (leaf 17661 48600 243 165 mem243 rfl rfl) (sp7 33861 48600
 (leaf 33861 340200 63 30 mem63 rfl rfl) (leaf 82461 340200 35 1 mem35 rfl rfl) (leaf 131061 340200 315 21 mem315 rfl rfl) (leaf 179661 340200 14 13 mem14 rfl rfl) (leaf 228261 340200 140 61 mem140 rfl rfl) (leaf 276861 340200 105 81 mem105 rfl rfl) (leaf 325461 340200 21 3 mem21 rfl rfl))) (sp7 6861 16200
 (leaf 6861 113400 35 1 mem35 rfl rfl) (leaf 23061 113400 21 3 mem21 rfl rfl) (leaf 39261 113400 140 61 mem140 rfl rfl) (leaf 55461 113400 315 21 mem315 rfl rfl) (leaf 71661 113400 63 30 mem63 rfl rfl) (leaf 87861 113400 105 81 mem105 rfl rfl) (leaf 104061 113400 14 13 mem14 rfl rfl)) (leaf 12261 16200 81 30 mem81 rfl rfl)) (sp7 3261 5400
 (leaf 3261 37800 14 13 mem14 rfl rfl) (leaf 8661 37800 63 30 mem63 rfl rfl) (leaf 14061 37800 140 61 mem140 rfl rfl) (leaf 19461 37800 35 1 mem35 rfl rfl) (leaf 24861 37800 105 81 mem105 rfl rfl) (leaf 30261 37800 315 21 mem315 rfl rfl) (leaf 35661 37800 21 3 mem21 rfl rfl)) (leaf 5061 5400 216 93 mem216 rfl rfl))) (leaf 741 900 50 41 mem50 rfl rfl)) (sp2 111 180
 (sp2 111 360
 (leaf 111 720 48 15 mem48 rfl rfl) (sp2 471 720
 (leaf 471 1440 96 87 mem96 rfl rfl) (sp2 1191 1440
 (sp2 1191 2880
 (leaf 1191 5760 384 39 mem384 rfl rfl) (leaf 4071 5760 128 103 mem128 rfl rfl)) (leaf 2631 2880 576 327 mem576 rfl rfl)))) (leaf 291 360 8 3 mem8 rfl rfl))) (sp3 66 90
 (leaf 66 270 54 12 mem54 rfl rfl) (sp7 156 270
 (leaf 156 1890 63 30 mem63 rfl rfl) (sp2 426 1890
 (leaf 426 3780 1260 426 mem1260 rfl rfl) (leaf 2316 3780 3780 2316 mem3780 rfl rfl)) (leaf 696 1890 21 3 mem21 rfl rfl) (leaf 966 1890 315 21 mem315 rfl rfl) (leaf 1236 1890 105 81 mem105 rfl rfl) (leaf 1506 1890 35 1 mem35 rfl rfl) (leaf 1776 1890 378 264 mem378 rfl rfl)) (sp3 246 270
 (sp3 246 810
 (sp2 246 2430
 (sp7 246 4860
 (leaf 246 34020 35 1 mem35 rfl rfl) (leaf 5106 34020 21 3 mem21 rfl rfl) (leaf 9966 34020 189 138 mem189 rfl rfl) (leaf 14826 34020 315 21 mem315 rfl rfl) (leaf 19686 34020 63 30 mem63 rfl rfl) (leaf 24546 34020 105 81 mem105 rfl rfl) (leaf 29406 34020 1260 426 mem1260 rfl rfl)) (sp2 2676 4860
 (sp2 2676 9720
 (sp2 2676 19440
 (sp5 2676 38880
 (leaf 2676 194400 21600 2676 mem21600 rfl rfl) (sp7 41556 194400
 (leaf 41556 1360800 105 81 mem105 rfl rfl) (leaf 235956 1360800 315 21 mem315 rfl rfl) (leaf 430356 1360800 21 3 mem21 rfl rfl) (sp2 624756 1360800
 (sp2 624756 2721600
 (sp2 624756 5443200
 (leaf 624756 10886400 11520 2676 mem11520 rfl rfl) (leaf 6067956 10886400 3840 756 mem3840 rfl rfl)) (sp2 3346356 5443200
 (leaf 3346356 10886400 172800 63156 mem172800 rfl rfl) (leaf 8789556 10886400 57600 34356 mem57600 rfl rfl))) (leaf 1985556 2721600 36288 26004 mem36288 rfl rfl)) (leaf 819156 1360800 63 30 mem63 rfl rfl) (leaf 1013556 1360800 189 138 mem189 rfl rfl) (leaf 1207956 1360800 35 1 mem35 rfl rfl)) (sp2 80436 194400
 (leaf 80436 388800 129600 80436 mem129600 rfl rfl) (sp7 274836 388800
 (leaf 274836 2721600 63 30 mem63 rfl rfl) (leaf 663636 2721600 35 1 mem35 rfl rfl) (leaf 1052436 2721600 315 21 mem315 rfl rfl) (leaf 1441236 2721600 36288 26004 mem36288 rfl rfl) (leaf 1830036 2721600 189 138 mem189 rfl rfl) (leaf 2218836 2721600 105 81 mem105 rfl rfl) (leaf 2607636 2721600 21 3 mem21 rfl rfl))) (sp2 119316 194400
 (sp7 119316 388800
 (leaf 119316 2721600 35 1 mem35 rfl rfl) (leaf 508116 2721600 315 21 mem315 rfl rfl) (leaf 896916 2721600 36288 26004 mem36288 rfl rfl) (leaf 1285716 2721600 189 138 mem189 rfl rfl) (leaf 1674516 2721600 105 81 mem105 rfl rfl) (leaf 2063316 2721600 21 3 mem21 rfl rfl) (leaf 2452116 2721600 63 30 mem63 rfl rfl)) (sp2 313716 388800
 (sp2 313716 777600
 (leaf 313716 1555200 11520 2676 mem11520 rfl rfl) (leaf 1091316 1555200 3840 756 mem3840 rfl rfl)) (leaf 702516 777600 28800 11316 mem28800 rfl rfl))) (sp2 158196 194400
 (leaf 158196 388800 4800 4596 mem4800 rfl rfl) (sp7 352596 388800
 (leaf 352596 2721600 36288 26004 mem36288 rfl rfl) (leaf 741396 2721600 189 138 mem189 rfl rfl) (leaf 1130196 2721600 105 81 mem105 rfl rfl) (leaf 1518996 2721600 21 3 mem21 rfl rfl) (leaf 1907796 2721600 63 30 mem63 rfl rfl) (leaf 2296596 2721600 35 1 mem35 rfl rfl) (leaf 2685396 2721600 315 21 mem315 rfl rfl)))) (sp2 22116 38880
 (leaf 22116 77760 5184 1380 mem5184 rfl rfl) (leaf 60996 77760 1728 516 mem1728 rfl rfl))) (leaf 12396 19440 1296 732 mem1296 rfl rfl)) (leaf 7536 9720 648 408 mem648 rfl rfl))) (sp2 1056 2430
 (sp2 1056 4860
 (leaf 1056 9720 648 408 mem648 rfl rfl) (sp2 5916 9720
 (leaf 5916 19440 1296 732 mem1296 rfl rfl) (sp2 15636 19440
 (sp5 15636 38880
 (sp2 15636 194400
 (sp7 15636 388800
 (leaf 15636 2721600 189 138 mem189 rfl rfl) (leaf 404436 2721600 105 81 mem105 rfl rfl) (leaf 793236 2721600 21 3 mem21 rfl rfl) (leaf 1182036 2721600 63 30 mem63 rfl rfl) (leaf 1570836 2721600 35 1 mem35 rfl rfl) (leaf 1959636 2721600 315 21 mem315 rfl rfl) (leaf 2348436 2721600 36288 26004 mem36288 rfl rfl)) (leaf 210036 388800 129600 80436 mem129600 rfl rfl)) (sp2 54516 194400
 (sp2 54516 388800
 (sp2 54516 777600
 (leaf 54516 1555200 3840 756 mem3840 rfl rfl) (leaf 832116 1555200 11520 2676 mem11520 rfl rfl)) (leaf 443316 777600 28800 11316 mem28800 rfl rfl)) (sp7 248916 388800
 (leaf 248916 2721600 21 3 mem21 rfl rfl) (leaf 637716 2721600 63 30 mem63 rfl rfl) (leaf 1026516 2721600 35 1 mem35 rfl rfl) (leaf 1415316 2721600 315 21 mem315 rfl rfl) (leaf 1804116 2721600 36288 26004 mem36288 rfl rfl) (leaf 2192916 2721600 189 138 mem189 rfl rfl) (leaf 2581716 2721600 105 81 mem105 rfl rfl))) (sp2 93396 194400
 (sp7 93396 388800
 (leaf 93396 2721600 63 30 mem63 rfl rfl) (leaf 482196 2721600 35 1 mem35 rfl rfl) (leaf 870996 2721600 315 21 mem315 rfl rfl) (leaf 1259796 2721600 36288 26004 mem36288 rfl rfl) (leaf 1648596 2721600 189 138 mem189 rfl rfl) (leaf 2037396 2721600 105 81 mem105 rfl rfl) (leaf 2426196 2721600 21 3 mem21 rfl rfl)) (leaf 287796 388800 4800 4596 mem4800 rfl rfl)) (leaf 132276 194400 21600 2676 mem21600 rfl rfl) (sp7 171156 194400
 (sp2 171156 1360800
 (leaf 171156 2721600 36288 26004 mem36288 rfl rfl) (sp2 1531956 2721600
 (sp2 1531956 5443200
 (leaf 1531956 10886400 57600 34356 mem57600 rfl rfl) (leaf 6975156 10886400 172800 63156 mem172800 rfl rfl)) (sp2 4253556 5443200
 (leaf 4253556 10886400 11520 2676 mem11520 rfl rfl) (leaf 9696756 10886400 3840 756 mem3840 rfl rfl)))) (leaf 365556 1360800 63 30 mem63 rfl rfl) (leaf 559956 1360800 189 138 mem189 rfl rfl) (leaf 754356 1360800 35 1 mem35 rfl rfl) (leaf 948756 1360800 105 81 mem105 rfl rfl) (leaf 1143156 1360800 315 21 mem315 rfl rfl) (leaf 1337556 1360800 21 3 mem21 rfl rfl))) (sp2 35076 38880
 (leaf 35076 77760 1728 516 mem1728 rfl rfl) (leaf 73956 77760 5184 1380 mem5184 rfl rfl))))) (sp7 3486 4860
 (leaf 3486 34020 315 21 mem315 rfl rfl) (leaf 8346 34020 63 30 mem63 rfl rfl) (leaf 13206 34020 105 81 mem105 rfl rfl) (leaf 18066 34020 1260 426 mem1260 rfl rfl) (leaf 22926 34020 35 1 mem35 rfl rfl) (leaf 27786 34020 21 3 mem21 rfl rfl) (leaf 32646 34020 189 138 mem189 rfl rfl))) (leaf 1866 2430 243 165 mem243 rfl rfl)) (leaf 516 810 81 30 mem81 rfl rfl) (sp7 786 810
 (leaf 786 5670 63 30 mem63 rfl rfl) (leaf 1596 5670 315 21 mem315 rfl rfl) (leaf 2406 5670 189 138 mem189 rfl rfl) (leaf 3216 5670 21 3 mem21 rfl rfl) (leaf 4026 5670 35 1 mem35 rfl rfl) (leaf 4836 5670 1134 300 mem1134 rfl rfl) (leaf 5646 5670 105 81 mem105 rfl rfl))))) (sp2 30 45
 (sp3 30 90
 (sp3 30 270
 (leaf 30 810 81 30 mem81 rfl rfl) (leaf 300 810 810 300 mem810 rfl rfl) (sp3 570 810
 (sp2 570 2430
 (leaf 570 4860 4860 570 mem4860 rfl rfl) (sp2 3000 4860
 (leaf 3000 9720 648 408 mem648 rfl rfl) (sp2 7860 9720
 (sp2 7860 19440
 (leaf 7860 38880 38880 7860 mem38880 rfl rfl) (sp2 27300 38880
 (leaf 27300 77760 5184 1380 mem5184 rfl rfl) (leaf 66180 77760 1728 516 mem1728 rfl rfl))) (leaf 17580 19440 1296 732 mem1296 rfl rfl)))) (leaf 1380 2430 243 165 mem243 rfl rfl) (leaf 2190 2430 2430 2190 mem2430 rfl rfl))) (leaf 120 270 54 12 mem54 rfl rfl) (leaf 210 270 270 210 mem270 rfl rfl)) (sp2 75 90
 (sp2 75 180
 (leaf 75 360 8 3 mem8 rfl rfl) (sp2 255 360
 (leaf 255 720 48 15 mem48 rfl rfl) (sp2 615 720
 (sp2 615 1440
 (sp2 615 2880
 (leaf 615 5760 128 103 mem128 rfl rfl) (leaf 3495 5760 384 39 mem384 rfl rfl)) (leaf 2055 2880 576 327 mem576 rfl rfl)) (leaf 1335 1440 96 87 mem96 rfl rfl)))) (leaf 165 180 20 5 mem20 rfl rfl))) (sp2 39 45
 (sp2 39 90
 (sp2 39 180
 (sp2 39 360
 (sp2 39 720
 (sp2 39 1440
 (sp2 39 2880
 (leaf 39 5760 384 39 mem384 rfl rfl) (leaf 2919 5760 128 103 mem128 rfl rfl)) (leaf 1479 2880 576 327 mem576 rfl rfl)) (leaf 759 1440 96 87 mem96 rfl rfl)) (leaf 399 720 48 15 mem48 rfl rfl)) (leaf 219 360 8 3 mem8 rfl rfl)) (sp2 129 180
 (sp7 129 360
 (leaf 129 2520 21 3 mem21 rfl rfl) (leaf 489 2520 14 13 mem14 rfl rfl) (leaf 849 2520 63 30 mem63 rfl rfl) (sp2 1209 2520
 (sp2 1209 5040
 (leaf 1209 10080 224 89 mem224 rfl rfl) (leaf 6249 10080 10080 6249 mem10080 rfl rfl)) (leaf 3729 5040 336 33 mem336 rfl rfl)) (sp7 1569 2520
 (leaf 1569 17640 2940 1569 mem2940 rfl rfl) (leaf 4089 17640 735 414 mem735 rfl rfl) (leaf 6609 17640 245 239 mem245 rfl rfl) (leaf 9129 17640 4410 309 mem4410 rfl rfl) (leaf 11649 17640 1764 1065 mem1764 rfl rfl) (leaf 14169 17640 441 57 mem441 rfl rfl) (leaf 16689 17640 98 29 mem98 rfl rfl)) (leaf 1929 2520 504 417 mem504 rfl rfl) (leaf 2289 2520 168 105 mem168 rfl rfl)) (sp3 309 360
 (leaf 309 1080 216 93 mem216 rfl rfl) (sp2 669 1080
 (sp7 669 2160
 (leaf 669 15120 1680 669 mem1680 rfl rfl) (sp7 2829 15120
 (leaf 2829 105840 1764 1065 mem1764 rfl rfl) (leaf 17949 105840 4410 309 mem4410 rfl rfl) (leaf 33069 105840 245 239 mem245 rfl rfl) (leaf 48189 105840 735 414 mem735 rfl rfl) (leaf 63309 105840 2940 1569 mem2940 rfl rfl) (leaf 78429 105840 98 29 mem98 rfl rfl) (leaf 93549 105840 441 57 mem441 rfl rfl)) (leaf 4989 15120 15120 4989 mem15120 rfl rfl) (leaf 7149 15120 63 30 mem63 rfl rfl) (leaf 9309 15120 14 13 mem14 rfl rfl) (leaf 11469 15120 21 3 mem21 rfl rfl) (leaf 13629 15120 1008 525 mem1008 rfl rfl)) (sp2 1749 2160
 (sp2 1749 4320
 (leaf 1749 8640 320 149 mem320 rfl rfl) (sp7 6069 8640
 (leaf 6069 60480 2240 1589 mem2240 rfl rfl) (leaf 14709 60480 63 30 mem63 rfl rfl) (sp2 23349 60480
 (leaf 23349 120960 13440 9909 mem13440 rfl rfl) (sp2 83829 120960
 (leaf 83829 241920 80640 3189 mem80640 rfl rfl) (leaf 204789 241920 8960 7669 mem8960 rfl rfl))) (leaf 31989 60480 14 13 mem14 rfl rfl) (sp7 40629 60480
 (leaf 40629 423360 441 57 mem441 rfl rfl) (leaf 101109 423360 735 414 mem735 rfl rfl) (leaf 161589 423360 1764 1065 mem1764 rfl rfl) (leaf 222069 423360 2940 1569 mem2940 rfl rfl) (leaf 282549 423360 4410 309 mem4410 rfl rfl) (leaf 343029 423360 98 29 mem98 rfl rfl) (leaf 403509 423360 245 239 mem245 rfl rfl)) (leaf 49269 60480 21 3 mem21 rfl rfl) (sp2 57909 60480
 (leaf 57909 120960 120960 57909 mem120960 rfl rfl) (sp2 118389 120960
 (leaf 118389 241920 16128 5493 mem16128 rfl rfl) (leaf 239349 241920 5376 2805 mem5376 rfl rfl))))) (leaf 3909 4320 4320 3909 mem4320 rfl rfl))) (sp3 1029 1080
 (sp7 1029 3240
 (sp2 1029 22680
 (sp2 1029 45360
 (leaf 1029 90720 6048 1029 mem6048 rfl rfl) (sp2 46389 90720
 (leaf 46389 181440 2240 1589 mem2240 rfl rfl) (leaf 137109 181440 320 149 mem320 rfl rfl))) (leaf 23709 45360 1008 525 mem1008 rfl rfl)) (leaf 4269 22680 14 13 mem14 rfl rfl) (leaf 7509 22680 189 138 mem189 rfl rfl) (sp2 10749 22680
 (leaf 10749 45360 1680 669 mem1680 rfl rfl) (sp2 33429 45360
 (sp2 33429 90720
 (leaf 33429 181440 320 149 mem320 rfl rfl) (sp2 124149 181440
 (sp2 124149 362880
 (leaf 124149 725760 8960 7669 mem8960 rfl rfl) (leaf 487029 725760 80640 3189 mem80640 rfl rfl)) (leaf 305589 362880 13440 9909 mem13440 rfl rfl))) (sp2 78789 90720
 (leaf 78789 181440 1344 837 mem1344 rfl rfl) (leaf 169509 181440 6720 1509 mem6720 rfl rfl)))) (leaf 13989 22680 21 3 mem21 rfl rfl) (leaf 17229 22680 63 30 mem63 rfl rfl) (sp7 20469 22680
 (leaf 20469 158760 1764 1065 mem1764 rfl rfl) (leaf 43149 158760 98 29 mem98 rfl rfl) (leaf 65829 158760 735 414 mem735 rfl rfl) (leaf 88509 158760 4410 309 mem4410 rfl rfl) (leaf 111189 158760 441 57 mem441 rfl rfl) (leaf 133869 158760 2940 1569 mem2940 rfl rfl) (leaf 156549 158760 245 239 mem245 rfl rfl))) (sp3 2109 3240
 (leaf 2109 9720 243 165 mem243 rfl rfl) (sp7 5349 9720
 (sp7 5349 68040
 (leaf 5349 476280 441 57 mem441 rfl rfl) (leaf 73389 476280 1764 1065 mem1764 rfl rfl) (leaf 141429 476280 4410 309 mem4410 rfl rfl) (leaf 209469 476280 245 239 mem245 rfl rfl) (leaf 277509 476280 735 414 mem735 rfl rfl) (leaf 345549 476280 2940 1569 mem2940 rfl rfl) (leaf 413589 476280 98 29 mem98 rfl rfl)) (leaf 15069 68040 189 138 mem189 rfl rfl) (leaf 24789 68040 63 30 mem63 rfl rfl) (leaf 34509 68040 14 13 mem14 rfl rfl) (leaf 44229 68040 21 3 mem21 rfl rfl) (sp2 53949 68040
 (leaf 53949 136080 1008 525 mem1008 rfl rfl) (sp2 121989 136080
 (leaf 121989 272160 6048 1029 mem6048 rfl rfl) (sp2 258069 272160
 (leaf 258069 544320 320 149 mem320 rfl rfl) (leaf 530229 544320 2240 1589 mem2240 rfl rfl)))) (sp2 63669 68040
 (sp2 63669 136080
 (sp2 63669 272160
 (sp2 63669 544320
 (leaf 63669 1088640 13440 9909 mem13440 rfl rfl) (sp2 607989 1088640
 (leaf 607989 2177280 8960 7669 mem8960 rfl rfl) (leaf 1696629 2177280 80640 3189 mem80640 rfl rfl))) (leaf 335829 544320 320 149 mem320 rfl rfl)) (sp2 199749 272160
 (leaf 199749 544320 1344 837 mem1344 rfl rfl) (leaf 471909 544320 6720 1509 mem6720 rfl rfl))) (leaf 131709 136080 1680 669 mem1680 rfl rfl))) (sp7 8589 9720
 (sp2 8589 68040
 (leaf 8589 136080 1008 525 mem1008 rfl rfl) (sp2 76629 136080
 (sp2 76629 272160
 (leaf 76629 544320 320 149 mem320 rfl rfl) (leaf 348789 544320 2240 1589 mem2240 rfl rfl)) (leaf 212709 272160 6048 1029 mem6048 rfl rfl))) (sp2 18309 68040
 (sp2 18309 136080
 (sp2 18309 272160
 (leaf 18309 544320 1344 837 mem1344 rfl rfl) (leaf 290469 544320 6720 1509 mem6720 rfl rfl)) (sp2 154389 272160
 (leaf 154389 544320 320 149 mem320 rfl rfl) (sp2 426549 544320
 (leaf 426549 1088640 13440 9909 mem13440 rfl rfl) (sp2 970869 1088640
 (leaf 970869 2177280 80640 3189 mem80640 rfl rfl) (leaf 2059509 2177280 8960 7669 mem8960 rfl rfl))))) (leaf 86349 136080 1680 669 mem1680 rfl rfl)) (sp7 28029 68040
 (leaf 28029 476280 2940 1569 mem2940 rfl rfl) (leaf 96069 476280 98 29 mem98 rfl rfl) (leaf 164109 476280 441 57 mem441 rfl rfl) (leaf 232149 476280 1764 1065 mem1764 rfl rfl) (leaf 300189 476280 4410 309 mem4410 rfl rfl) (leaf 368229 476280 245 239 mem245 rfl rfl) (leaf 436269 476280 735 414 mem735 rfl rfl)) (leaf 37749 68040 189 138 mem189 rfl rfl) (leaf 47469 68040 63 30 mem63 rfl rfl) (leaf 57189 68040 14 13 mem14 rfl rfl) (leaf 66909 68040 21 3 mem21 rfl rfl))) (leaf 3189 3240 81 30 mem81 rfl rfl))))) (leaf 84 90 90 84 mem90 rfl rfl))) (sp2 6 9
 (leaf 6 18 18 6 mem18 rfl rfl) (sp2 15 18
 (sp2 15 36
 (sp2 15 72
 (leaf 15 144 48 15 mem48 rfl rfl) (sp2 87 144
 (leaf 87 288 96 87 mem96 rfl rfl) (leaf 231 288 288 231 mem288 rfl rfl))) (leaf 51 72 8 3 mem8 rfl rfl)) (leaf 33 36 36 33 mem36 rfl rfl)))) (leaf 1 3 3 1 mem3 rfl rfl) (sp2 2 3
 (leaf 2 6 6 2 mem6 rfl rfl) (sp2 5 6
 (sp5 5 12
 (leaf 5 60 20 5 mem20 rfl rfl) (leaf 17 60 5 2 mem5 rfl rfl) (leaf 29 60 30 29 mem30 rfl rfl) (sp5 41 60
 (leaf 41 300 50 41 mem50 rfl rfl) (sp3 101 300
 (sp5 101 900
 (leaf 101 4500 4500 101 mem4500 rfl rfl) (leaf 1001 4500 1500 1001 mem1500 rfl rfl) (leaf 1901 4500 1125 776 mem1125 rfl rfl) (leaf 2801 4500 375 176 mem375 rfl rfl) (leaf 3701 4500 125 76 mem125 rfl rfl)) (sp5 401 900
 (sp7 401 4500
 (leaf 401 31500 3150 401 mem3150 rfl rfl) (leaf 4901 31500 35 1 mem35 rfl rfl) (leaf 9401 31500 210 161 mem210 rfl rfl) (leaf 13901 31500 14 13 mem14 rfl rfl) (leaf 18401 31500 140 61 mem140 rfl rfl) (leaf 22901 31500 6300 4001 mem6300 rfl rfl) (leaf 27401 31500 3500 2901 mem3500 rfl rfl)) (leaf 1301 4500 375 176 mem375 rfl rfl) (leaf 2201 4500 125 76 mem125 rfl rfl) (sp7 3101 4500
 (leaf 3101 31500 210 161 mem210 rfl rfl) (leaf 7601 31500 14 13 mem14 rfl rfl) (leaf 12101 31500 140 61 mem140 rfl rfl) (leaf 16601 31500 6300 4001 mem6300 rfl rfl) (leaf 21101 31500 10500 101 mem10500 rfl rfl) (leaf 25601 31500 3150 401 mem3150 rfl rfl) (leaf 30101 31500 35 1 mem35 rfl rfl)) (leaf 4001 4500 1500 1001 mem1500 rfl rfl)) (leaf 701 900 900 701 mem900 rfl rfl)) (leaf 161 300 75 11 mem75 rfl rfl) (leaf 221 300 300 221 mem300 rfl rfl) (sp7 281 300
 (leaf 281 2100 35 1 mem35 rfl rfl) (leaf 581 2100 210 161 mem210 rfl rfl) (leaf 881 2100 14 13 mem14 rfl rfl) (leaf 1181 2100 140 61 mem140 rfl rfl) (leaf 1481 2100 525 431 mem525 rfl rfl) (leaf 1781 2100 350 31 mem350 rfl rfl) (leaf 2081 2100 2100 2081 mem2100 rfl rfl))) (leaf 53 60 15 8 mem15 rfl rfl)) (sp2 11 12
 (leaf 11 24 8 3 mem8 rfl rfl) (sp5 23 24
 (leaf 23 120 15 8 mem15 rfl rfl) (leaf 47 120 5 2 mem5 rfl rfl) (sp5 71 120
 (leaf 71 600 200 71 mem200 rfl rfl) (leaf 191 600 50 41 mem50 rfl rfl) (leaf 311 600 75 11 mem75 rfl rfl) (sp7 431 600
 (leaf 431 4200 525 431 mem525 rfl rfl) (leaf 1031 4200 1400 1031 mem1400 rfl rfl) (leaf 1631 4200 210 161 mem210 rfl rfl) (leaf 2231 4200 56 47 mem56 rfl rfl) (leaf 2831 4200 350 31 mem350 rfl rfl) (leaf 3431 4200 35 1 mem35 rfl rfl) (leaf 4031 4200 14 13 mem14 rfl rfl)) (leaf 551 600 600 551 mem600 rfl rfl)) (leaf 95 120 120 95 mem120 rfl rfl) (leaf 119 120 30 29 mem30 rfl rfl))))))

def Sound (r : ℕ × ℕ) := 3 ≤ r.1 ∧ r.2 < r.1 ∧ Nat.Prime (2*r.1+1)

theorem goodCons {xs : List (ℕ × ℕ)} {q a : ℕ}
    (lo : 3 ≤ q) (sm : a < q) (pr : Nat.Prime (2*q+1))
    (tail : ∀ r ∈ xs, Sound r) : ∀ r ∈ (q,a)::xs, Sound r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | h
  · exact ⟨lo,sm,pr⟩
  · exact tail r h

theorem valid : ∀ r ∈ rows, Sound r := by
  unfold rows
  refine goodCons (q := 3) (a := 1) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 5) (a := 2) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 6) (a := 2) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 8) (a := 3) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 9) (a := 0) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 14) (a := 13) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 15) (a := 8) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 18) (a := 6) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 20) (a := 5) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 21) (a := 3) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 30) (a := 29) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 35) (a := 1) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 36) (a := 33) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 48) (a := 15) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 50) (a := 41) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 54) (a := 12) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 56) (a := 47) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 63) (a := 30) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 75) (a := 11) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 81) (a := 30) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 90) (a := 84) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 96) (a := 87) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 98) (a := 29) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 105) (a := 81) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 120) (a := 95) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 125) (a := 76) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 128) (a := 103) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 135) (a := 48) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 140) (a := 61) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 168) (a := 105) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 189) (a := 138) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 200) (a := 71) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 210) (a := 161) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 216) (a := 93) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 224) (a := 89) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 243) (a := 165) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 245) (a := 239) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 270) (a := 210) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 288) (a := 231) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 300) (a := 221) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 315) (a := 21) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 320) (a := 149) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 336) (a := 33) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 350) (a := 31) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 375) (a := 176) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 378) (a := 264) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 384) (a := 39) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 405) (a := 138) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 441) (a := 57) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 504) (a := 417) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 525) (a := 431) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 576) (a := 327) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 600) (a := 551) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 648) (a := 408) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 735) (a := 414) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 800) (a := 308) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 810) (a := 300) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 900) (a := 701) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 1008) (a := 525) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 1080) (a := 678) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 1125) (a := 776) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 1134) (a := 300) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 1260) (a := 426) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 1296) (a := 732) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 1344) (a := 837) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 1400) (a := 1031) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 1500) (a := 1001) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 1680) (a := 669) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 1728) (a := 516) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 1764) (a := 1065) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 2025) (a := 3) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 2100) (a := 2081) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 2240) (a := 1589) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 2400) (a := 2388) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 2430) (a := 2190) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 2940) (a := 1569) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 3150) (a := 401) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 3240) (a := 1218) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 3500) (a := 2901) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 3780) (a := 2316) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 3840) (a := 756) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 3920) (a := 1993) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 4050) (a := 1623) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 4320) (a := 3909) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 4410) (a := 309) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 4500) (a := 101) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 4800) (a := 4596) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 4860) (a := 570) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 5184) (a := 1380) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 5376) (a := 2805) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 6048) (a := 1029) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 6300) (a := 4001) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 6720) (a := 1509) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 7560) (a := 7113) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 8960) (a := 7669) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 10080) (a := 6249) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 10500) (a := 101) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 10584) (a := 6249) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 10800) (a := 948) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 11520) (a := 2676) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 13440) (a := 9909) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 14175) (a := 6483) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 15120) (a := 4989) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 16128) (a := 5493) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 16200) (a := 5268) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 21168) (a := 18345) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 21600) (a := 2676) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 22680) (a := 13773) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 23520) (a := 21033) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 28350) (a := 813) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 28800) (a := 11316) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 34020) (a := 813) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 36288) (a := 26004) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 38880) (a := 7860) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 42336) (a := 201) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 50400) (a := 24213) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 57600) (a := 34356) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 70560) (a := 54633) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 75600) (a := 64533) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 80640) (a := 3189) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 85050) (a := 80193) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 105840) (a := 24393) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 120960) (a := 57909) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 129600) (a := 80436) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 172800) (a := 63156) (by decide) (by decide) (by norm_num) ?_
  refine goodCons (q := 226800) (a := 185493) (by decide) (by decide) (by norm_num) ?_
  simp

theorem parity_cover :
    (rows.map Prod.fst).Nodup ∧
    (∀ r ∈ rows, 3 ≤ r.1 ∧ r.2 < r.1 ∧ Nat.Prime (2*r.1+1)) ∧
    (∀ x : ℤ, ∃ q a : ℕ, (q,a) ∈ rows ∧ x % (q : ℤ) = (a : ℤ)) := by
  refine ⟨by decide, valid, ?_⟩
  intro x
  have h : Hit (↑(0 : ℕ) + ↑(1 : ℕ)*x) := covered x
  simpa [Hit] using h
#print axioms parity_cover
end Half273
