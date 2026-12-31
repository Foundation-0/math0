import Init

/- A column is a natural number. Its bit at a row label is the entry.
   The list of columns permits repetitions. Only the indicated rows matter. -/
namespace Blitz
abbrev L := List Nat
def bit (c i : Nat) := (c.testBit i).toNat
def S (xs : L) (f : Nat → Nat) := (xs.map f).sum
def deg (R : L) (c : Nat) := S R (bit c)
def ones (R C : L) := S C (deg R)
def hits (C : L) (x y z : Nat) :=
  S C fun c => bit c x * (bit c y * bit c z)
def Free (R C : L) (b : Nat) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R.erase x, ∀ z ∈ (R.erase x).erase y, hits C x y z ≤ b
def Exact (m n t e : Nat) : Prop :=
  (∃ C : L, C.length = n ∧ Free (List.range m) C (t-1) ∧ ones (List.range m) C = e) ∧
  (∀ C : L, C.length = n → Free (List.range m) C (t-1) → ones (List.range m) C ≤ e)

variable {X R C : L} {f g : Nat → Nat} {b : Nat}
@[simp] theorem snil : S [] f = 0 := rfl
@[simp] theorem scons (x : Nat) : S (x::X) f = f x + S X f := rfl

theorem sapp (A B : L) (f : Nat → Nat) : S (A++B) f = S A f + S B f := by
  simp [S]
theorem scon (X : L) (n : Nat) : S X (fun _ => n) = X.length * n := by
  induction X with
  | nil => simp
  | cons a X ih => simp [ih, Nat.succ_mul, Nat.add_comm]
theorem sadd (X : L) (f g : Nat → Nat) :
    S X (fun a => f a + g a) = S X f + S X g := by
  induction X with
  | nil => simp
  | cons a X ih => simp only [scons, ih]; omega
theorem smul (X : L) (n : Nat) (f : Nat → Nat) :
    S X (fun a => n * f a) = n * S X f := by
  induction X with
  | nil => simp
  | cons a X ih => simp [ih, Nat.mul_add]
theorem smulR (X : L) (n : Nat) (f : Nat → Nat) :
    S X (fun a => f a * n) = S X f * n := by
  simp only [Nat.mul_comm _ n, smul]
theorem swap (X Y : L) (F : Nat → Nat → Nat) :
    S X (fun x => S Y (F x)) = S Y (fun y => S X (fun x => F x y)) := by
  induction X with
  | nil => simp [scon]
  | cons a X ih => simp only [scons, ih, sadd]
theorem mono (X : L) (h : ∀ x ∈ X, f x ≤ g x) : S X f ≤ S X g := by
  induction X with
  | nil => simp
  | cons x X ih =>
    exact Nat.add_le_add (h x (by simp)) (ih fun a ha => h a (by simp [ha]))
theorem seqn (X : L) (h : ∀ x ∈ X, f x = g x) : S X f = S X g :=
  Nat.le_antisymm (mono X fun x hx => Nat.le_of_eq (h x hx)) (mono X fun x hx => Nat.le_of_eq (h x hx).symm)
theorem cap (X : L) {n : Nat} (h : ∀ x ∈ X, f x ≤ n) : S X f ≤ X.length * n :=
  Nat.le_trans (mono (g := fun _ => n) X h) (Nat.le_of_eq (scon X n))
theorem erase_sum {x : Nat} (hx : x ∈ X) (f : Nat → Nat) :
    S (X.erase x) f + f x = S X f := by
  induction X with
  | nil => simp at hx
  | cons y X ih =>
    by_cases eq : y = x
    · subst y; simp [Nat.add_comm]
    · rw [List.erase_cons_tail (by simpa using eq), scons, Nat.add_assoc,
        ih ((List.mem_cons.mp hx).resolve_left (Ne.symm eq)), scons]
theorem deg_le (R : L) (c : Nat) : deg R c ≤ R.length := by
  have h : ∀ x ∈ R, bit c x ≤ 1 := by
    intro x _; unfold bit; cases c.testBit x <;> decide
  simpa [deg] using cap R h

theorem takeOne (R : L) (c : Nat) (F : Nat → Nat) :
    S R (fun x => bit c x * F (deg (R.erase x) c)) = deg R c * F (deg R c - 1) := by
  rw [← show S R (bit c) = deg R c from rfl] -- also rewrites the argument of F
  rw [← smulR]
  apply seqn
  intro i hi
  have h := erase_sum hi (bit c)
  rcases show bit c i = 0 ∨ bit c i = 1 by
    unfold bit; cases c.testBit i <;> decide with h0 | h1
  · simp [h0]
  · rw [h1] at h
    rw [show deg (R.erase i) c = S R (bit c) - 1 by unfold deg; omega]

def raw (d : Nat) := (d-1)*(d-2)
def rowCost (d : Nat) := raw d / 6

theorem rowCount (H : Free R C b) {x : Nat} (hx : x ∈ R) :
    S C (fun c => bit c x * raw (deg R c)) ≤ (R.length-1)*(R.length-2)*b := by
  have h : ∀ y ∈ R.erase x,
      S ((R.erase x).erase y) (hits C x y) ≤ (R.length-2)*b := by
    intro y hy
    have a := cap _ (H x hx y hy)
    rwa [List.length_erase_of_mem hy, List.length_erase_of_mem hx, Nat.sub_sub] at a
  have a := cap _ h
  rw [List.length_erase_of_mem hx, ← Nat.mul_assoc] at a
  unfold hits at a
  simp only [swap _ C, smul, ← Nat.mul_assoc] at a
  apply Nat.le_trans _ a
  apply mono
  intro c _
  have hdeg := erase_sum hx (bit c)
  change deg (R.erase x) c + bit c x = deg R c at hdeg
  simp only [Nat.mul_assoc, ← show ∀ Y : L, deg Y c = S Y (bit c) from fun _ => rfl]
  rw [smul, takeOne (R.erase x) c (fun n => n)]
  rcases show bit c x = 0 ∨ bit c x = 1 by
    unfold bit; cases c.testBit x <;> decide with h0 | h1
  · simp [h0]
  · rw [h1] at hdeg
    simp [raw, ← hdeg]

theorem byRows (R C : L) (F : Nat → Nat) :
    S R (fun x => S C (fun c => bit c x * F (deg R c))) =
    S C (fun c => deg R c * F (deg R c)) := by
  simp only [swap R C, smulR, deg]

theorem tripleBound (H : Free R C b) :
    S C (fun c => deg R c * raw (deg R c)) ≤ R.length*((R.length-1)*(R.length-2)*b) := by
  rw [← byRows]
  exact cap R (fun _ hx => rowCount H hx)

theorem line (d : Nat) : 6*d ≤ 20 + d*rowCost d := by
  by_cases h : d < 8
  · match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | _+8 => omega
  · have w : 6 ≤ rowCost d := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr
      exact Nat.le_trans (by decide : 6*6 ≤ 7*6)
        (Nat.mul_le_mul (by omega : 7 ≤ d-1) (by omega : 6 ≤ d-2))
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left d w) (Nat.le_add_left _ _)

def bound (m n b : Nat) := (20*n + m * (((m-1)*(m-2)*b)/6))/6

/-- Count ordered pairs through a row, rounding within the row. -/
theorem universal (H : Free R C b) : ones R C ≤ bound R.length C.length b := by
  have h : ∀ x ∈ R, S C (fun c => bit c x * rowCost (deg R c)) ≤
      ((R.length-1)*(R.length-2)*b)/6 := by
    intro x hx
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr
    rw [← smulR]
    apply Nat.le_trans _ (rowCount H hx)
    apply mono
    intro c _
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have a := cap _ h
  rw [byRows] at a
  have z := mono C fun c _ => line (deg R c)
  rw [smul, sadd, scon, Nat.mul_comm C.length] at z
  unfold bound
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans z (Nat.add_le_add_left a _)

theorem restrictFree (H : Free R C b) (nd : R.Nodup) (i : Nat) : Free (R.erase i) C b := by
  intro x hx y hy z hz
  have he := nd.erase i
  have hxy : y ≠ x := by intro eq; subst y; exact he.not_mem_erase hy
  have hzy : z ≠ y := by intro eq; subst z; exact (he.erase x).not_mem_erase hz
  have hzx : z ≠ x := by intro eq; subst z; exact he.not_mem_erase (List.mem_of_mem_erase hz)
  apply H x (List.mem_of_mem_erase hx) y ((List.mem_erase_of_ne hxy).mpr
      (List.mem_of_mem_erase (List.mem_of_mem_erase hy))) z
  exact (List.mem_erase_of_ne hzy).mpr ((List.mem_erase_of_ne hzx).mpr
    (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hz))))

theorem projected (H : Free R C b) (nd : R.Nodup) :
    (R.length-1)*ones R C ≤ R.length*bound (R.length-1) C.length b := by
  have a : ∀ i ∈ R, ones (R.erase i) C ≤ bound (R.length-1) C.length b := by
    intro i hi
    simpa only [List.length_erase_of_mem hi] using universal (restrictFree H nd i)
  have v := cap _ a
  have w : S R (fun i => ones (R.erase i) C + S C (fun c => bit c i)) = R.length*ones R C := by
    rw [← scon]
    apply seqn
    intro i hi
    unfold ones
    rw [← sadd]
    exact seqn C (fun c _ => erase_sum hi (bit c))
  rw [sadd, swap R C (fun i c => bit c i)] at w
  change S R (fun i => ones (R.erase i) C) + ones R C = _ at w
  rw [Nat.sub_mul, Nat.one_mul]
  omega

def atRow (R C : L) (x : Nat) (F : Nat → Nat) :=
  S C fun c => bit c x * F (deg R c)
def atPair (R C : L) (x y : Nat) (F : Nat → Nat) :=
  S C fun c => bit c x * bit c y * F (deg R c)
def total (R C : L) (F : Nat → Nat) := S C fun c => F (deg R c)
theorem bit_le (c i : Nat) : bit c i ≤ 1 := by
  unfold bit; cases c.testBit i <;> decide

theorem pairCount (H : Free R C b) {x y : Nat} (hx : x ∈ R) (hy : y ∈ R.erase x) :
    atPair R C x y (fun d => d-2) ≤ (R.length-2)*b := by
  have a := cap _ (H x hx y hy)
  rw [List.length_erase_of_mem hy, List.length_erase_of_mem hx, Nat.sub_sub] at a
  unfold hits at a
  simp only [swap _ C, ← Nat.mul_assoc, smul] at a
  apply Nat.le_trans _ a
  apply mono
  intro c _
  have u := erase_sum hx (bit c)
  have v := erase_sum hy (bit c)
  by_cases p : bit c x * bit c y = 0
  · simp [p]
  · have q := bit_le c x
    have r := bit_le c y
    have px : bit c x ≠ 0 := by intro he; simp [he] at p
    have py : bit c y ≠ 0 := by intro he; simp [he] at p
    apply Nat.mul_le_mul_left
    unfold deg
    dsimp only
    omega

theorem pairRow (R C : L) (F : Nat → Nat) {x : Nat} (hx : x ∈ R) :
    S (R.erase x) (fun y => atPair R C x y F) =
    atRow R C x (fun d => (d-1)*F d) := by
  unfold atPair atRow
  rw [swap]
  apply seqn
  intro c _
  rw [smulR, smul, Nat.mul_assoc]
  have h := erase_sum hx (bit c)
  by_cases he : bit c x = 0
  · simp [he]
  · have a := bit_le c x
    rw [show S (R.erase x) (bit c) = deg R c - 1 by unfold deg; omega]

/-- Round first on a pair and then on a row. The total error budget
    can charge one exceptional column at both levels. -/
theorem cascade (H : Free R C b) (P W D : Nat → Nat) {k l p r e : Nat}
    (err : total R C D ≤ e)
    (hP : ∀ d, k * P d ≤ d-2 + D d)
    (hW : ∀ d, l * W d ≤ (d-1)*P d + D d)
    (roundP : ∀ n, k*n ≤ (R.length-2)*b + e → n ≤ p)
    (roundW : ∀ n, l*n ≤ (R.length-1)*p + e → n ≤ r) :
    total R C (fun d => d * W d) ≤ R.length*r := by
  unfold total
  rw [← byRows]
  apply cap
  intro x hx
  apply roundW
  have pairs : ∀ y ∈ R.erase x, atPair R C x y P ≤ p := by
    intro y hy
    apply roundP
    apply Nat.le_trans _ (Nat.add_le_add (pairCount H hx hy) err)
    unfold atPair total
    rw [← smul, ← sadd]
    apply mono
    intro c _
    rw [Nat.mul_left_comm]
    have z := Nat.mul_le_mul_left (bit c x * bit c y) (hP (deg R c))
    rw [Nat.mul_add] at z
    apply Nat.le_trans z
    apply Nat.add_le_add_left
    have v := Nat.mul_le_mul (bit_le c x) (bit_le c y)
    simpa using Nat.mul_le_mul_right (D (deg R c)) v
  have a := cap _ pairs
  rw [pairRow R C P hx, List.length_erase_of_mem hx] at a
  apply Nat.le_trans _ (Nat.add_le_add a err)
  unfold atRow total
  rw [← smul, ← sadd]
  apply mono
  intro c _
  rw [Nat.mul_left_comm]
  have z := Nat.mul_le_mul_left (bit c x) (hW (deg R c))
  rw [Nat.mul_add] at z
  apply Nat.le_trans z
  apply Nat.add_le_add_left
  simpa using Nat.mul_le_mul_right (D (deg R c)) (bit_le c x)

def flag (k d : Nat) := if d = k then 1 else 0
def big (d : Nat) := d-5
theorem excess {d : Nat} (h : d ≤ 6) :
    18*d + 18*flag 5 d + 36*big d ≤ d*raw d + 48 := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | _+7 => omega

theorem marked (H : Free R C (4+3*b)) (m : R.length = 6) (j w v : Nat)
    (hj : (j = 3 ∧ w = 1 ∧ v = 1) ∨ (j = 5 ∧ w = 2 ∧ v = 3))
    (err : total R C (flag j) ≤ 1) :
    4 * total R C (flag 4) + j*v * total R C (flag j) ≤ 78+60*b := by
  let P := fun d => flag 4 d + w * flag j d
  let W := fun d => flag 4 d + v * flag j d
  have hP : ∀ d, 2 * P d ≤ d-2 + flag j d := by
    intro d
    rcases hj with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp only [P, flag] <;> split <;> split <;> omega
  have hW : ∀ d, 3 * W d ≤ (d-1)*P d + flag j d := by
    intro d
    rcases hj with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp only [P, W, flag] <;> split <;> split <;> simp <;> omega
  have h := cascade H P W (flag j) (k := 2) (l := 3) (p := 8+6*b) (r := 13+10*b)
    err hP hW (by rw [m]; intro; dsimp; omega) (by rw [m]; intro; dsimp; omega)
  have iden : ∀ d, d*W d = 4*flag 4 d + j*v*flag j d := by
    intro d
    unfold W flag
    split <;> split <;> simp_all only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]
    all_goals first | rfl | omega
  unfold total at *
  simp only [iden, sadd, smul, m] at h
  omega

theorem sixUpper (q : Nat) (h : Free R C (4+3*q)) (m : R.length = 6)
    (n : C.length = 20+15*q) : ones R C ≤ 78+60*q := by
  have a := tripleBound h
  rw [m] at a
  have z := mono C fun c _ => excess (d := deg R c) (by rw [← m]; exact deg_le R c)
  simp only [sadd, smul, scon, n] at z
  have u := mono C fun c _ => show deg R c ≤ 3 + flag 4 (deg R c) +
      2 * flag 5 (deg R c) + 3 * big (deg R c) by
    unfold flag big; split <;> split <;> omega
  have v := mono C fun c _ => show deg R c + flag 3 (deg R c) ≤ 4 +
      flag 5 (deg R c) + 2 * big (deg R c) by
    unfold flag big; split <;> split <;> omega
  have u2 := mono C fun c _ => show deg R c ≤ 2 + 2 * flag 4 (deg R c) +
      flag 3 (deg R c) + 3 * flag 5 (deg R c) + 4 * big (deg R c) by
    unfold flag big; split <;> split <;> split <;> omega
  simp only [sadd, smul, scon, n] at u2
  simp only [sadd, smul, scon, n] at u v
  apply Decidable.byContradiction
  intro hbad
  unfold ones at hbad
  have one : total R C (flag 5) ≤ 1 := by unfold total; omega
  by_cases b5 : total R C (flag 5) = 0
  · have one3 : total R C (flag 3) ≤ 1 := by unfold total at *; omega
    have y := marked h m 3 1 1 (by decide) one3
    unfold total at *
    omega
  · have y := marked h m 5 2 3 (by decide) one
    unfold total at *
    omega

def heavy (d : Nat) := if 5 ≤ d then 1 else 0
theorem line7 {d : Nat} (h : d ≤ 7) : 60*d ≤ d*raw d + 216 + 24*heavy d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | _+8 => omega

theorem seven15 (q : Nat) (h : Free R C (4+6*q)) (m : R.length = 7)
    (n : C.length = 15+21*q) : ones R C ≤ 72+105*q := by
  have a := tripleBound h
  rw [m] at a
  have z := mono C fun c _ => line7 (d := deg R c) (by rw [← m]; exact deg_le R c)
  simp only [sadd, smul, scon, n] at z
  have w := cascade h heavy heavy (fun _ => 0) (k := 3) (l := 4)
      (p := 6+10*q) (r := 9+15*q) (e := 0) (by simp [total, scon])
      (by intro d; unfold heavy; split <;> omega)
      (by intro d; unfold heavy; split <;> simp <;> omega)
      (by rw [m]; intro; dsimp; omega) (by rw [m]; intro; dsimp; omega)
  rw [m] at w
  have y := mono C fun c _ => show 5*heavy (deg R c) ≤ deg R c * heavy (deg R c) by
    unfold heavy; split <;> simp_all only [Nat.mul_one, Nat.mul_zero, Nat.le_refl]
  rw [smul] at y
  dsimp only [total] at w
  unfold ones
  omega

theorem sevenSmall (q i e : Nat) (h : Free R C (4+6*q)) (m : R.length = 7)
    (nd : R.Nodup) (n : C.length = i+21*q)
    (tab : (i = 12 ∧ e = 61) ∨ (i = 13 ∧ e = 65) ∨ (i = 14 ∧ e = 68)) :
    ones R C ≤ e+105*q := by
  have w := projected h nd
  rw [m, n] at w
  unfold bound at w
  dsimp at w
  rcases tab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/- Closed certificates use kernel reduction on the actual column lists. -/
def check (R C : L) (b : Nat) :=
  R.all fun x => (R.erase x).all fun y =>
    ((R.erase x).erase y).all fun z => decide (hits C x y z ≤ b)
theorem checked (h : check R C b = true) : Free R C b := by
  simpa only [check, List.all_eq_true, decide_eq_true_eq, Free] using h

def a20 : L := [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,15,51,60,21,22]
def a12 : L := [63,63,79,87,91,109,110,117,118,121,122,92]
def a13 : L := [63,63,79,87,91,109,110,117,118,121,122,92,99]
def a14 : L := [31,47,55,59,93,94,109,110,117,118,121,122,60,71]
def a15 : L := [31,47,55,59,93,94,109,110,117,118,121,122,60,71,75]
def add6 : L := [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60]
def add7 : L := [31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124]

def cert (m : Nat) (A : L) (n b e : Nat) : Prop :=
  A.length = n ∧ Free (List.range m) A b ∧ ones (List.range m) A = e
set_option maxRecDepth 2500
set_option maxHeartbeats 1000000
theorem c20 : cert 6 a20 20 4 78 :=
  ⟨rfl, checked (by decide +kernel), by decide +kernel⟩
theorem c12 : cert 7 a12 12 4 61 :=
  ⟨rfl, checked (by decide +kernel), by decide +kernel⟩
theorem c13 : cert 7 a13 13 4 65 :=
  ⟨rfl, checked (by decide +kernel), by decide +kernel⟩
theorem c14 : cert 7 a14 14 4 68 :=
  ⟨rfl, checked (by decide +kernel), by decide +kernel⟩
theorem c15 : cert 7 a15 15 4 72 :=
  ⟨rfl, checked (by decide +kernel), by decide +kernel⟩
theorem c6plus : cert 6 add6 15 3 60 :=
  ⟨rfl, checked (by decide +kernel), by decide +kernel⟩
theorem c7plus : cert 7 add7 21 6 105 :=
  ⟨rfl, checked (by decide +kernel), by decide +kernel⟩

/-- Arbitrary Boolean matrices admit the mask representation. -/
def pack : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m+1, f => 2 * pack m (fun i => f i.succ) + (f 0).toNat

theorem unpack (m : Nat) (f : Fin m → Bool) (i : Fin m) :
    (pack m f).testBit i.val = f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [pack]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero, Nat.testBit_zero]
      cases f 0 <;> simp <;> omega
    | succ i =>
      rw [Fin.val_succ, Nat.testBit_succ]
      have h : ∀ x : Nat, (2*x + (f 0).toNat)/2 = x := by
        intro x; cases f 0 <;> simp <;> omega
      rw [h]
      exact ih _ i

theorem represent {m n : Nat} (M : Fin m → Fin n → Bool) :
    ∃ C : L, ∃ h : C.length = n, ∀ i j,
      Nat.testBit (C[j.val]'(by rw [h]; exact j.isLt)) i.val = M i j := by
  refine ⟨List.ofFn (fun j => pack m (fun i => M i j)), List.length_ofFn, ?_⟩
  intro i j
  rw [List.getElem_ofFn]
  exact unpack _ (fun x => M x j) i

theorem joinCert {m n b e n' b' e' : Nat} {A B : L}
    (u : cert m A n b e) (v : cert m B n' b' e') :
    cert m (A++B) (n+n') (b+b') (e+e') := by
  obtain ⟨un, uf, ue⟩ := u
  obtain ⟨vn, vf, ve⟩ := v
  refine ⟨by simp [un, vn], ?_, ?_⟩
  · intro x hx y hy z hz
    unfold hits
    rw [sapp]
    exact Nat.add_le_add (uf x hx y hy z hz) (vf x hx y hy z hz)
  · unfold ones at *
    rw [sapp, ue, ve]

theorem extend {m n b e n' b' e' : Nat} {A B : L}
    (u : cert m A n b e) (v : cert m B n' b' e') (q : Nat) :
    ∃ C, cert m C (n+n'*q) (b+b'*q) (e+e'*q) := by
  induction q with
  | zero => exact ⟨A, by simpa using u⟩
  | succ q ih =>
    obtain ⟨C, hc⟩ := ih
    exact ⟨C++B, by simpa only [Nat.mul_succ, Nat.add_assoc] using joinCert hc v⟩

theorem family6 (q : Nat) : Exact 6 (20+15*q) (5+3*q) (78+60*q) := by
  unfold Exact
  rw [show 5+3*q-1 = 4+3*q by omega]
  exact ⟨extend c20 c6plus q, fun _ n h => sixUpper q h (by decide) n⟩

theorem family7 (q i e : Nat) {A : L} (u : cert 7 A i 4 e)
    (tab : (i = 12 ∧ e = 61) ∨ (i = 13 ∧ e = 65) ∨ (i = 14 ∧ e = 68)) :
    Exact 7 (i+21*q) (5+6*q) (e+105*q) := by
  unfold Exact
  rw [show 5+6*q-1 = 4+6*q by omega]
  exact ⟨extend u c7plus q, fun _ n h => sevenSmall q i e h (by decide) List.nodup_range n tab⟩

theorem family12 (q : Nat) : Exact 7 (12+21*q) (5+6*q) (61+105*q) :=
  family7 q 12 61 c12 (by decide)
theorem family13 (q : Nat) : Exact 7 (13+21*q) (5+6*q) (65+105*q) :=
  family7 q 13 65 c13 (by decide)
theorem family14 (q : Nat) : Exact 7 (14+21*q) (5+6*q) (68+105*q) :=
  family7 q 14 68 c14 (by decide)
theorem family15 (q : Nat) : Exact 7 (15+21*q) (5+6*q) (72+105*q) := by
  unfold Exact
  rw [show 5+6*q-1 = 4+6*q by omega]
  exact ⟨extend c15 c7plus q, fun _ n h => seven15 q h (by decide) n⟩

theorem exact620 : Exact 6 20 5 78 := family6 0
theorem exact714 : Exact 7 14 5 68 := family14 0
theorem neighbours : Exact 7 12 5 61 ∧ Exact 7 13 5 65 ∧ Exact 7 15 5 72 :=
  ⟨family12 0, family13 0, family15 0⟩

#print axioms represent
#print axioms universal
#print axioms projected
#print axioms cascade
#print axioms family6
#print axioms family12
#print axioms family13
#print axioms family14
#print axioms family15
#print axioms exact620
#print axioms exact714
#print axioms neighbours
end Blitz
