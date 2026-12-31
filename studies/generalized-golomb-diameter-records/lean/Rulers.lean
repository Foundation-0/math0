import Init

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Thin

/-- The number of occurrences of y in the target list. -/
def copies (y : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => bif x == y then (copies y xs).succ else copies y xs

/-- Each starting mark x contributes the number of targets at x + d. -/
def total (f : Nat → Nat) (d : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f (x + d) + total f d xs

def reps (a : List Nat) (d : Nat) := total (fun y => copies y a) d a

/-- Check every index from 1 through m, inclusive. -/
def scan (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | m+1 => p (m+1) && scan p m

private theorem splitAnd {b c : Bool} (h : (b && c) = true) :
    b = true ∧ c = true := by
  cases b <;> cases c <;> first | contradiction | exact ⟨rfl, rfl⟩

theorem checked {p : Nat → Bool} {m d : Nat} (h : scan p m = true)
    (hd : 0 < d) (hle : d ≤ m) : p d = true := by
  induction m with
  | zero => exact False.elim (Nat.not_le_of_gt hd hle)
  | succ m ih =>
    have z := splitAnd (b := p (m+1)) (c := scan p m) h
    cases Nat.eq_or_lt_of_le hle with
    | inl e => cases e; exact z.1
    | inr s => exact ih z.2 (Nat.le_of_lt_succ s)

private theorem noCopies {a : List Nat} {m y : Nat} (hy : m < y)
    (h : ∀ x ∈ a, x ≤ m) : copies y a = 0 := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have hn := Nat.ne_of_lt (Nat.lt_of_le_of_lt (h x (.head _)) hy)
    have he : (x == y) = false := by
      cases e : x == y with
      | false => rfl
      | true => exact False.elim (hn (Nat.eq_of_beq_eq_true e))
    change (bif x == y then (copies y xs).succ else copies y xs) = 0
    rw [he]
    exact ih (fun z hz => h z (.tail x hz))

private theorem isMark {a : List Nat} {z : Nat} (h : copies z a = 1) : z ∈ a := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    cases e : x == z with
    | true =>
      have eq := Nat.eq_of_beq_eq_true e
      exact eq ▸ List.Mem.head xs
    | false =>
      change (bif x == z then (copies z xs).succ else copies z xs) = 1 at h
      rw [e] at h
      exact .tail x (ih h)

private theorem outside {a : List Nat} {m d : Nat} (h : ∀ x ∈ a, x ≤ m)
    (hd : m < d) (l : List Nat) : total (fun y => copies y a) d l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change copies (x+d) a + total (fun y => copies y a) d xs = 0
    rw [noCopies (Nat.lt_of_lt_of_le hd (Nat.le_add_left d x)) h, ih]

-- The numeral is an untrusted lookup table. Only positive indices are needed.
def entry (bits y : Nat) := (Nat.shiftRight bits y) % 2

def tableOK (a : List Nat) (bits m : Nat) :=
  scan (fun y => copies y a == entry bits y) (m+m)

private theorem agrees {f t : Nat → Nat} {m d : Nat}
    (ht : ∀ y, 0 < y → y ≤ m+m → f y = t y) (hd : 0 < d) (hle : d ≤ m)
    (l : List Nat) (hl : ∀ x ∈ l, x ≤ m) :
    total f d l = total t d l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hp := Nat.lt_of_lt_of_le hd (Nat.le_add_left d x)
    have hu := Nat.add_le_add (hl x (.head _)) hle
    change f (x+d) + total f d xs = t (x+d) + total t d xs
    rw [ht _ hp hu, ih (fun z hz => hl z (.tail x hz))]

private theorem same {a : List Nat} {bits m : Nat}
    (ht : tableOK a bits m = true) : ∀ y, 0 < y → y ≤ m+m → copies y a = entry bits y :=
  fun _ hy hu => Nat.eq_of_beq_eq_true (checked
    (p := fun y => copies y a == entry bits y) ht hy hu)

def within (a : List Nat) (g bits d : Nat) :=
  (total (entry bits) d a).ble g

theorem cover {a : List Nat} {m g bits : Nat}
    (hm : ∀ x ∈ a, x ≤ m) (ht : tableOK a bits m = true)
    (h : scan (within a g bits) m = true) :
    ∀ d, 0 < d → reps a d ≤ g := by
  intro d hd
  change total (fun y => copies y a) d a ≤ g
  cases Nat.lt_or_ge m d with
  | inl s =>
    rw [outside hm s]
    exact Nat.zero_le _
  | inr l =>
    rw [agrees (same ht) hd l a hm]
    exact Nat.le_of_ble_eq_true (checked (p := within a g bits) h hd l)

/-- An insertion at any vacant position would violate the bound. -/
def Maximal (g m : Nat) (a : List Nat) :=
  ∀ z, z ≤ m → z ∉ a → ∃ d, 0 < d ∧ g < reps (z :: a) d

-- Byte z of code supplies a proposed excess distance for position z.
def proposed (code z : Nat) := (Nat.shiftRight code (8*z)) % 256

def augmented (bits z y : Nat) :=
  bif z == y then (entry bits y).succ else entry bits y

def blocked (a : List Nat) (g m bits code z : Nat) : Bool :=
  let d := proposed code z
  bif entry bits z == 1 then true else
    (1 : Nat).ble d && (d.ble m && (g+1).ble (total (augmented bits z) d (z :: a)))

theorem maximal {a : List Nat} {g m bits : Nat} (code : Nat)
    (hm : ∀ x ∈ a, x ≤ m) (hz : 0 ∈ a) (ht : tableOK a bits m = true)
    (h : scan (blocked a g m bits code) m = true) : Maximal g m a := by
  intro z hu fresh
  have pos : 0 < z := by
    cases z with
    | zero => exact False.elim (fresh hz)
    | succ _ => exact Nat.succ_pos _
  have test := checked h pos hu
  unfold blocked at test
  cases e : entry bits z == 1 with
  | true =>
    have one := (same ht z pos (Nat.le_trans hu (Nat.le_add_right m m))).trans
      (Nat.eq_of_beq_eq_true e)
    exact False.elim (fresh (isMark one))
  | false =>
    dsimp only at test
    rw [e] at test
    let d := proposed code z
    have check : ((1 : Nat).ble d && (d.ble m &&
        (g+1).ble (total (augmented bits z) d (z :: a)))) = true := test
    have hd : 0 < d := Nat.le_of_ble_eq_true (splitAnd check).1
    have rest := splitAnd (splitAnd check).2
    have le := Nat.le_of_ble_eq_true rest.1
    have he : ∀ y, 0 < y → y ≤ m+m → copies y (z :: a) = augmented bits z y := by
      intro y hp hy
      change (bif z == y then (copies y a).succ else copies y a) = _
      rw [same ht y hp hy]
      rfl
    have lim : ∀ x ∈ z :: a, x ≤ m := by
      intro x hx
      cases hx with
      | head => exact hu
      | tail _ hmem => exact hm x hmem
    refine ⟨d, hd, ?_⟩
    unfold reps
    rw [agrees (f := fun y => copies y (z :: a)) he hd le _ lim]
    exact Nat.le_of_ble_eq_true rest.2

structure Ruler (g n m : Nat) (a : List Nat) : Prop where
  size : a.length = n
  ordered : a.Pairwise (· < ·)
  lower : 0 ∈ a
  upper : m ∈ a
  bounded : ∀ x ∈ a, x ≤ m
  capacity : ∀ d, 0 < d → reps a d ≤ g
  maximality : Maximal g m a
  attained : ∃ d, 0 < d ∧ reps a d = g

theorem Ruler.distinct {g n m : Nat} {a : List Nat} (h : Ruler g n m a) :
    a.Nodup := h.ordered.imp (fun hlt => Nat.ne_of_lt hlt)

/-- Existence of n distinct marks in the one-based interval [1,N]. -/
def Packs (g n N : Nat) : Prop :=
  ∃ a : List Nat, a.length = n ∧ a.Nodup ∧ (∀ x ∈ a, 1 ≤ x ∧ x ≤ N) ∧
    ∀ d, 0 < d → reps a d ≤ g

private theorem shiftCopies (a : List Nat) (x : Nat) :
    copies x.succ (a.map Nat.succ) = copies x a := by
  induction a with
  | nil => rfl
  | cons y ys ih =>
    change (bif y.succ == x.succ then (copies x.succ (ys.map Nat.succ)).succ
            else copies x.succ (ys.map Nat.succ)) = _
    rw [ih]
    rfl

private theorem shiftTotal (a : List Nat) (d : Nat) (l : List Nat) :
    total (fun y => copies y (a.map Nat.succ)) d (l.map Nat.succ) =
    total (fun y => copies y a) d l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change copies (x.succ + d) (a.map Nat.succ) +
      total (fun y => copies y (a.map Nat.succ)) d (xs.map Nat.succ) = _
    rw [Nat.succ_add, shiftCopies, ih]
    rfl

private theorem liftAll {p : Nat → Prop} {a : List Nat} (h : ∀ x ∈ a, p x.succ) :
    ∀ y ∈ a.map Nat.succ, p y := by
  induction a with
  | nil => intro y hy; cases hy
  | cons x xs ih =>
    intro y hy
    cases hy with
    | head => exact h x (.head _)
    | tail _ ht => exact ih (fun z hz => h z (.tail x hz)) y ht

private theorem shiftOrder {a : List Nat} (h : a.Pairwise (· < ·)) :
    (a.map Nat.succ).Pairwise (· < ·) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (liftAll (fun x hx => Nat.succ_lt_succ (h x hx))) ih

theorem Ruler.interval {g n m : Nat} {a : List Nat} (h : Ruler g n m a) :
    Packs g n (m+1) := by
  have len : ∀ l : List Nat, (l.map Nat.succ).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  refine ⟨a.map Nat.succ, (len a).trans h.size, (shiftOrder h.ordered).imp
    (fun lt => Nat.ne_of_lt lt), ?_, ?_⟩
  · exact liftAll (p := fun y => 1 ≤ y ∧ y ≤ m+1)
      (fun x hx => ⟨Nat.succ_pos _, Nat.succ_le_succ (h.bounded x hx)⟩)
  · intro d hd
    unfold reps
    rw [shiftTotal]
    exact h.capacity d hd

#print axioms Ruler.distinct
#print axioms Ruler.interval

def a2_20 : List Nat := [0, 1, 3, 7, 18, 27, 33, 49, 56, 61, 77, 91, 100, 108, 113, 127, 137, 145, 147, 148]

theorem bound2_20 : Ruler 2 20 148 a2_20 ∧ 148 < 162 ∧ 148 < 156 := by
  have hm : ∀ x ∈ a2_20, x ≤ 148 := by decide
  have ht : tableOK a2_20 579993769885553565039813161465087766120628363 148 = true := by decide +kernel
  have hz : 0 ∈ a2_20 := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨1, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x9100906e56405b7078003b567f82638282497f00634c5b7849787870646e3c705100706e6e5b006463385664636400635b5a2f585b5a5b005a5858565654544c5151494c47004c3949494747462a32403b40403c3b003c3b3a390036363434323200302f2e2c2c2a2a222727252524232200201f1e1d1c001a181817161514120011100f0e0a0b0b0a09080006050300020000
      hm hz ht (by decide +kernel)

#print axioms bound2_20

theorem interval2_20 : Packs 2 20 149 :=
  bound2_20.1.interval

#print axioms interval2_20

def a2_21 : List Nat := [0, 6, 10, 11, 14, 27, 36, 54, 56, 82, 89, 94, 101, 114, 125, 133, 142, 148, 163, 164, 166]

theorem bound2_21 : Ruler 2 21 166 a2_21 ∧ 166 < 174 ∧ 166 < 174 := by
  have hm : ∀ x ∈ a2_21, x ≤ 166 := by decide
  have ht : tableOK a2_21 128612506483160524733628629559334295759434748546113 166 = true := by decide +kernel
  have hz : 0 ∈ a2_21 := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨1, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x530000984f6a99984b8e807f999889883c008988596c89007f54808089886c80004e4d7777807f7300727070737277706a6e73004d70546e526c476a5e5e5958005e59585752590057524d540058574b4f5453004b4a4f4e4d414b4a3e48473c453e353c413a353e323c353a2f002d00352e2d322b302f2e2d2c2b24292827261f00191c21201f1e131c001a191811161514131211100f000d0c000009080700050403020100
      hm hz ht (by decide +kernel)

#print axioms bound2_21

theorem interval2_21 : Packs 2 21 167 :=
  bound2_21.1.interval

#print axioms interval2_21

def a3_19 : List Nat := [0, 1, 3, 10, 16, 21, 29, 33, 43, 45, 53, 60, 64, 69, 75, 78, 81, 82, 83]

theorem bound3_19 : Ruler 3 19 83 a3_19 ∧ 83 < 87 ∧ 83 < 87 := by
  have hm : ∀ x ∈ a3_19, x ≤ 83 := by decide
  have ht : tableOK a3_19 17265581765898548772144139 83 = true := by decide +kernel
  have hz : 0 ∈ a3_19 := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨1, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x3b3200302b0035282b3236002318322000353b28003b3036353636002a32323030122b002b002a28281d231523232100201e1e00121810181816160013131211000f0e0d0c0b0009080706050400020000
      hm hz ht (by decide +kernel)

#print axioms bound3_19

theorem interval3_19 : Packs 3 19 84 :=
  bound3_19.1.interval

#print axioms interval3_19

def a3_20 : List Nat := [0, 3, 5, 7, 11, 21, 28, 29, 38, 43, 49, 58, 61, 68, 77, 80, 88, 92, 93, 94]

theorem bound3_20 : Ruler 3 20 94 a3_20 ∧ 94 < 116 ∧ 94 < 116 := by
  have hm : ∀ x ∈ a3_20, x ≤ 94 := by decide
  have ht : tableOK a3_20 34973166449101609810171791529 94 = true := by decide +kernel
  have hz : 0 ∈ a3_20 := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨1, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x212033003141384d284d260033320041201f1e41324128003826411538330031380032383233323133320014282728270027262827002021201f21201f1e00001615191514160014131211100f0e0a0c000a09080006000400020100
      hm hz ht (by decide +kernel)

#print axioms bound3_20

theorem interval3_20 : Packs 3 20 95 :=
  bound3_20.1.interval

#print axioms interval3_20

def a3_21 : List Nat := [0, 1, 2, 7, 14, 18, 29, 37, 46, 51, 54, 70, 72, 74, 80, 85, 92, 95, 101, 104, 105]

theorem bound3_21 : Ruler 3 21 105 a3_21 ∧ 105 < 122 ∧ 105 < 119 := by
  have hm : ∀ x ∈ a3_21, x ≤ 105 := by decide
  have ht : tableOK a3_21 63427135772170235419264974864519 105 = true := by decide +kernel
  have hz : 0 ∈ a3_21 := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨1, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x213800361d2c334e00163800364823333a480021361f43004e4e1f3a1d0048002200434343253a32382c363a3a3a3838360033330032232921002c2c29292921252500232322211f1f1d001c1919191717161514130011100f000d0c0b0a09080006050403000000
      hm hz ht (by decide +kernel)

#print axioms bound3_21

theorem interval3_21 : Packs 3 21 106 :=
  bound3_21.1.interval

#print axioms interval3_21

def a3_22 : List Nat := [0, 2, 6, 12, 17, 20, 29, 35, 42, 51, 61, 66, 75, 77, 88, 89, 96, 109, 113, 114, 116, 117]

theorem bound3_22 : Ruler 3 22 117 a3_22 ∧ 117 < 129 ∧ 117 < 129 := by
  have hm : ∀ x ∈ a3_22, x ≤ 117 := by decide
  have ht : tableOK a3_22 281033147625004059876976236155768901 117 = true := by decide +kernel
  have hz : 0 ∈ a3_22 := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨1, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x3600002e3c4b00602e47364b61602847616061004b1c2a4b473700004b23183747284b3c253100190036473c47233130370030232e3c003c2a2e37363736182e00303130232e272a25002728271a2518001c1b1a1d1c001c1b1a1918171615001112000e0f0e0d000b0809080700050403000100
      hm hz ht (by decide +kernel)

#print axioms bound3_22

theorem interval3_22 : Packs 3 22 118 :=
  bound3_22.1.interval

#print axioms interval3_22

def a3_23 : List Nat := [0, 4, 9, 12, 16, 29, 32, 42, 47, 51, 53, 66, 68, 78, 89, 96, 97, 107, 121, 123, 124, 129, 130]

theorem bound3_23 : Ruler 3 23 130 a3_23 ∧ 130 < 144 ∧ 130 < 144 := by
  have hm : ∀ x ∈ a3_23, x ≤ 130 := by decide
  have ht : tableOK a3_23 2076254291913619182851946911924909838865 130 = true := by decide +kernel
  have hz : 0 ∈ a3_23 := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨1, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x4d311d4e000038004e4d1d4026442e3e2e404e4d5c004d365c38375c44393800002a4e4d5c3e4e00384e4d3844364e4d442f004d402e3e40443e36390037003840363e3938373639383736002b002e3127002e29232b00292427262124232221001f1a001c1b1a191817121510131211000f0a0d000b0a00080706050003020100
      hm hz ht (by decide +kernel)

#print axioms bound3_23

theorem interval3_23 : Packs 3 23 131 :=
  bound3_23.1.interval

#print axioms interval3_23

def a3_24 : List Nat := [0, 1, 3, 10, 18, 22, 34, 48, 59, 64, 74, 82, 87, 101, 103, 107, 110, 125, 131, 132, 136, 142, 144, 145]

theorem bound3_24 : Ruler 3 24 145 a3_24 ∧ 145 < 150 ∧ 145 < 150 := by
  have hm : ∀ x ∈ a3_24, x ≤ 145 := by decide
  have ht : tableOK a3_24 72572743494731263254131081441102015905399819 145 = true := by decide +kernel
  have hz : 0 ∈ a3_24 := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨1, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x2a006b7a264049003064550000306b6e1a3e002a7a7a496e61646b2a610d6e406e00236b0048531e002b00645161613e5548533a51482955005555535300514d0f4d4d49480049483130233a403040003e3e3a2a003a2726252c2b31303131002c2b2c2c2b2a2927272625232300211d1e1e1d1c1a1a191817001513130010100f0e0d0c0b0009080706050400020000
      hm hz ht (by decide +kernel)

#print axioms bound3_24

theorem interval3_24 : Packs 3 24 146 :=
  bound3_24.1.interval

#print axioms interval3_24

def a3_25 : List Nat := [0, 1, 3, 10, 16, 20, 28, 40, 45, 50, 61, 66, 89, 93, 102, 114, 116, 122, 125, 140, 144, 151, 157, 158, 159]

theorem bound3_25 : Ruler 3 25 159 a3_25 ∧ 159 < 161 ∧ 159 < 161 := by
  have hm : ∀ x ∈ a3_25, x ≤ 159 := by decide
  have ht : tableOK a3_25 1281692122639681470843981241566356305264050766859 159 = true := by decide +kernel
  have hz : 0 ∈ a3_25 := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨1, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x6a5e41717c003d3837566a3800328d8d005e315c565a7c7170565a71707c6a007c7100375c4a5a380070007170425e6a5c6a6a415e2a003d5a31255e565e5e005c5a5a002b5656454a3742414045324a424a4a2d453d454541420041402b3d003238373838373332333300312d2c2d002c2b2a290024252524232121201e1e1d001b1a191717151500131211000f0d0d0c0b0009080706050400020000
      hm hz ht (by decide +kernel)

#print axioms bound3_25

theorem interval3_25 : Packs 3 25 160 :=
  bound3_25.1.interval

#print axioms interval3_25

def a3_26 : List Nat := [0, 1, 5, 7, 21, 24, 27, 33, 52, 66, 71, 73, 81, 82, 105, 109, 117, 119, 135, 142, 146, 159, 164, 167, 176, 177]

theorem bound3_26 : Ruler 3 26 177 a3_26 ∧ 177 < 189 ∧ 177 < 189 := by
  have hm : ∀ x ∈ a3_26, x ≤ 177 := by decide
  have ht : tableOK a3_26 287554100993770200482048627823222601418029141982183587 177 = true := by decide +kernel
  have hz : 0 ∈ a3_26 := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨1, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x685d4035628f6287005f5e0052875f5e004c5687525152562e8f4c8f5f00708f8f003c877056688700527042684060685e5d684860625e60005e005f5e5d70706856005156520068625f605f626260605f5e5d47564252515656403c5200003b48474c4c363500480041403d420041403a3d3d3c3b3a392036363500323230302f2e2d252a2a11212626251d1e2100201e1e1d1c001a190017150013131211100e0e0c0c0a0a09080006000403020000
      hm hz ht (by decide +kernel)

#print axioms bound3_26

theorem interval3_26 : Packs 3 26 178 :=
  bound3_26.1.interval

#print axioms interval3_26

def a3_27 : List Nat := [0, 2, 7, 12, 15, 29, 37, 57, 61, 68, 77, 91, 92, 100, 109, 110, 121, 126, 137, 147, 160, 166, 173, 185, 187, 188, 191]

theorem bound3_27 : Ruler 3 27 191 a3_27 ∧ 191 < 197 ∧ 191 < 197 := by
  have hm : ∀ x ∈ a3_27, x ≤ 191 := by decide
  have ht : tableOK a3_27 3776081080312748168534253787337855935828725651456764448901 191 = true := by decide +kernel
  have hz : 0 ∈ a3_27 := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨1, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x626200006d005c5c7259ad4f6e6d77ad610051729e6c6482009e603f556400829e64776261604b72595c77006d824c7282504f6e6d004f627760827782723c62006e6d6c6e006c77596e726c72626e6d00006c644d62616064590061626160505c5100004b5951554f554d515051504f4c004c4b3e424645464500414241403f3e003c1e38003837363532313231302d272d251f282728271f002223221f201f1e001c1b1a19161716151213121110000e0d000b0a09080001050303000100
      hm hz ht (by decide +kernel)

#print axioms bound3_27

theorem interval3_27 : Packs 3 27 192 :=
  bound3_27.1.interval

#print axioms interval3_27

def a3_28 : List Nat := [0, 3, 4, 7, 23, 32, 49, 57, 58, 70, 72, 83, 94, 99, 113, 118, 135, 141, 156, 162, 172, 174, 192, 194, 201, 202, 206, 209]

theorem bound3_28 : Ruler 3 28 209 a3_28 ∧ 209 < 216 ∧ 209 < 216 := by
  have hm : ∀ x ∈ a3_28, x ≤ 209 := by decide
  have ht : tableOK a3_28 935269327297346764655010814883063795164996993146687955948011673 209 = true := by decide +kernel
  have hz : 0 ∈ a3_28 := .head _
  refine ⟨⟨rfl, by decide, hz, isMark (by decide), hm, ?_, ?_,
    ⟨1, by decide, by decide⟩⟩, by decide, by decide⟩
  · exact cover hm ht (by decide +kernel)
  · exact maximal
      0x6d9500ca866d000041569554668900250086765f7673897398865395566d5f6ba99800a900354ca94576866b735b005b89986d8600985495986676955b734c3389565400896b86894f0086546d3d6b474f5f45765c5b7676477300446d736b006d6b6b6d4c6b66662f47664544005f5a5c5f005a5c5b5a565454563554004f314c4f47364c4747450047004544433f413d3f1e3d3c24000035333635313332002d2f2e2d29242a29252426252423221e001c1e1d1c1b1a191500161514130f11100f0e090c080709080003050000020100
      hm hz ht (by decide +kernel)

#print axioms bound3_28

theorem interval3_28 : Packs 3 28 210 :=
  bound3_28.1.interval

#print axioms interval3_28

end Thin
