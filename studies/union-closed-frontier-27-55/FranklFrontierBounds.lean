/-
Sharp local abundance constant for the configuration {123, 124}.
No imports, no sorry, no axiom declarations, no native evaluation.
A set is a pair (trace on points 1..4 as four Bools, exterior trace).
Lower bound: every union-closed F containing {1,2,3} and {1,2,4}, on 4+k points for every k,
has a point x in {1,2,3,4} with 55 * freq x >= 27 * |F|.
Sharpness: families F_m with |F_m| = 55m+20 and frequencies 27m+11, 27m+11, 27m+10, 27m+10.
-/
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 100000
namespace FranklFrontier

def n : Bool → Nat
  | true => 1
  | false => 0
abbrev Fib := Bool → Bool → Bool → Bool → Bool
def s1 (f : Bool → Nat) : Nat := f false + f true
def S (f : Bool → Bool → Bool → Bool → Nat) : Nat :=
  s1 fun a => s1 fun b => s1 fun c => s1 fun d => f a b c d
def card (g : Fib) : Nat := S fun a b c d => n (g a b c d)
def fr1 (g : Fib) : Nat := S fun a b c d => n (a && g a b c d)
def fr2 (g : Fib) : Nat := S fun a b c d => n (b && g a b c d)
def fr3 (g : Fib) : Nat := S fun a b c d => n (c && g a b c d)
def fr4 (g : Fib) : Nat := S fun a b c d => n (d && g a b c d)

/-! ## Local integer certificate (weights 31,31,24,24; constant 54), all closed fibres -/
theorem check :
  ∀ x15 : Bool,
  ∀ x14 : Bool,
  (x14 && !x15) = false →
  (x14 && !x15) = false →
  ∀ x13 : Bool,
  (x13 && !x15) = false →
  (x13 && !x15) = false →
  (x13 && (x14 && !x15)) = false →
  ∀ x12 : Bool,
  (x12 && !x15) = false →
  (x12 && !x15) = false →
  ∀ x11 : Bool,
  (x11 && !x15) = false →
  (x11 && (x14 && !x15)) = false →
  (x11 && (x13 && !x15)) = false →
  (x11 && (x12 && !x15)) = false →
  ∀ x10 : Bool,
  (x10 && !x15) = false →
  (x10 && !x11) = false →
  (x10 && (x13 && !x15)) = false →
  (x10 && (x12 && !x14)) = false →
  ∀ x9 : Bool,
  (x9 && !x15) = false →
  (x9 && !x11) = false →
  (x9 && (x14 && !x15)) = false →
  (x9 && (x12 && !x13)) = false →
  (x9 && (x10 && !x11)) = false →
  ∀ x8 : Bool,
  (x8 && !x15) = false →
  (x8 && !x11) = false →
  ∀ x7 : Bool,
  (x7 && !x15) = false →
  (x7 && (x14 && !x15)) = false →
  (x7 && (x13 && !x15)) = false →
  (x7 && (x12 && !x15)) = false →
  (x7 && (x11 && !x15)) = false →
  (x7 && (x10 && !x15)) = false →
  (x7 && (x9 && !x15)) = false →
  (x7 && (x8 && !x15)) = false →
  ∀ x6 : Bool,
  (x6 && !x7) = false →
  (x6 && !x15) = false →
  (x6 && (x13 && !x15)) = false →
  (x6 && (x12 && !x14)) = false →
  (x6 && (x11 && !x15)) = false →
  (x6 && (x10 && !x14)) = false →
  (x6 && (x9 && !x15)) = false →
  (x6 && (x8 && !x14)) = false →
  ∀ x5 : Bool,
  (x5 && !x7) = false →
  (x5 && !x15) = false →
  (x5 && (x14 && !x15)) = false →
  (x5 && (x12 && !x13)) = false →
  (x5 && (x11 && !x15)) = false →
  (x5 && (x10 && !x15)) = false →
  (x5 && (x9 && !x13)) = false →
  (x5 && (x8 && !x13)) = false →
  (x5 && (x6 && !x7)) = false →
  ∀ x4 : Bool,
  (x4 && !x7) = false →
  (x4 && !x15) = false →
  (x4 && (x11 && !x15)) = false →
  (x4 && (x10 && !x14)) = false →
  (x4 && (x9 && !x13)) = false →
  (x4 && (x8 && !x12)) = false →
  ∀ x3 : Bool,
  (x3 && !x7) = false →
  (x3 && !x11) = false →
  (x3 && (x14 && !x15)) = false →
  (x3 && (x13 && !x15)) = false →
  (x3 && (x12 && !x15)) = false →
  (x3 && (x10 && !x11)) = false →
  (x3 && (x9 && !x11)) = false →
  (x3 && (x8 && !x11)) = false →
  (x3 && (x6 && !x7)) = false →
  (x3 && (x5 && !x7)) = false →
  (x3 && (x4 && !x7)) = false →
  ∀ x2 : Bool,
  (x2 && !x7) = false →
  (x2 && !x11) = false →
  (x2 && (x13 && !x15)) = false →
  (x2 && (x12 && !x14)) = false →
  (x2 && (x9 && !x11)) = false →
  (x2 && (x8 && !x10)) = false →
  (x2 && (x5 && !x7)) = false →
  (x2 && (x4 && !x6)) = false →
  ∀ x1 : Bool,
  (x1 && !x7) = false →
  (x1 && !x11) = false →
  (x1 && (x14 && !x15)) = false →
  (x1 && (x12 && !x13)) = false →
  (x1 && (x10 && !x11)) = false →
  (x1 && (x8 && !x9)) = false →
  (x1 && (x6 && !x7)) = false →
  (x1 && (x4 && !x5)) = false →
  (x1 && (x2 && !x3)) = false →
  ∀ x0 : Bool,
  (x0 && !x7) = false →
  (x0 && !x11) = false →
  54 * (n x0 + n x1 + n x2 + n x3 + n x4 + n x5 + n x6 + n x7 + n x8 + n x9 + n x10 + n x11 + n x12 + n x13 + n x14 + n x15) ≤ 31 * ((n x1 + n x3 + n x5 + n x7 + n x9 + n x11 + n x13 + n x15) + (n x2 + n x3 + n x6 + n x7 + n x10 + n x11 + n x14 + n x15)) + 24 * ((n x4 + n x5 + n x6 + n x7 + n x12 + n x13 + n x14 + n x15) + (n x8 + n x9 + n x10 + n x11 + n x12 + n x13 + n x14 + n x15)) := by decide

theorem cl (p q : Bool) (h : p = true → q = true) : (p && !q) = false := by
  cases p <;> cases q <;> first | rfl | exact absurd (h rfl) (by decide)
theorem cl2 (p q r : Bool) (h : p = true → q = true → r = true) : (p && (q && !r)) = false := by
  cases p <;> cases q <;> cases r <;> first | rfl | exact absurd (h rfl rfl) (by decide)

theorem local_ineq (g : Fib)
    (h1 : ∀ a b c d, g a b c d = true → g (a || true) (b || true) (c || true) (d || false) = true)
    (h2 : ∀ a b c d, g a b c d = true → g (a || true) (b || true) (c || false) (d || true) = true)
    (hu : ∀ a b c d a' b' c' d', g a b c d = true → g a' b' c' d' = true →
      g (a || a') (b || b') (c || c') (d || d') = true) :
    54 * card g ≤ 31 * (fr1 g + fr2 g) + 24 * (fr3 g + fr4 g) := by
  have h := check
    (g true true true true)
    (g false true true true)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
    (g true false true true)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (g false false true true)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
    (g true true false true)
    (cl _ _ (h1 _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (g false true false true)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (g true false false true)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (g false false false true)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
    (g true true true false)
    (cl _ _ (h2 _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (g false true true false)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (g true false true false)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (g false false true false)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (g true true false false)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (g false true false false)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (g true false false false)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (cl2 _ _ _ (hu _ _ _ _ _ _ _ _))
    (g false false false false)
    (cl _ _ (h1 _ _ _ _))
    (cl _ _ (h2 _ _ _ _))
  simp only [card, fr1, fr2, fr3, fr4, S, s1, Bool.false_and, Bool.true_and, n] at h ⊢
  omega

/-! ## Exterior points: subsets of a k-point set -/
inductive Bits : Nat → Type
  | nil : Bits 0
  | cons {k : Nat} : Bool → Bits k → Bits (k+1)
def Bits.empty : (k : Nat) → Bits k
  | 0 => .nil
  | k+1 => .cons false (Bits.empty k)
def Bits.union : {k : Nat} → Bits k → Bits k → Bits k
  | _, .nil, .nil => .nil
  | _, .cons a s, .cons b t => .cons (a || b) (Bits.union s t)
theorem union_self : {k : Nat} → (s : Bits k) → s.union s = s
  | _, .nil => rfl
  | _, .cons a s => by show Bits.cons (a || a) _ = _; rw [union_self s, Bool.or_self]
theorem union_empty : {k : Nat} → (s : Bits k) → s.union (Bits.empty k) = s
  | _, .nil => rfl
  | _, .cons a s => by show Bits.cons (a || false) _ = _; rw [union_empty s, Bool.or_false]
/-- Sum over all subsets of a k-point set. -/
def cube : (k : Nat) → (Bits k → Nat) → Nat
  | 0, f => f .nil
  | k+1, f => cube k (fun s => f (.cons false s)) + cube k (fun s => f (.cons true s))

theorem cube_ineq : (k : Nat) → (c f1 f2 f3 f4 : Bits k → Nat) →
    (∀ s, 54 * c s ≤ 31 * (f1 s + f2 s) + 24 * (f3 s + f4 s)) →
    54 * cube k c ≤ 31 * (cube k f1 + cube k f2) + 24 * (cube k f3 + cube k f4)
  | 0, _, _, _, _, _, h => h _
  | k+1, c, f1, f2, f3, f4, h => by
    have h0 := cube_ineq k _ _ _ _ _ (fun s => h (.cons false s))
    have h1 := cube_ineq k _ _ _ _ _ (fun s => h (.cons true s))
    simp only [cube]; omega

/-- Global lower bound, for every number k of exterior points. -/
theorem lower_bound (k : Nat) (F : Bits k → Fib)
    (uc : ∀ s t a b c d a' b' c' d', F s a b c d = true → F t a' b' c' d' = true →
      F (s.union t) (a || a') (b || b') (c || c') (d || d') = true)
    (m123 : F (Bits.empty k) true true true false = true)
    (m124 : F (Bits.empty k) true true false true = true) :
    27 * cube k (fun s => card (F s)) ≤ 55 * cube k (fun s => fr1 (F s)) ∨
    27 * cube k (fun s => card (F s)) ≤ 55 * cube k (fun s => fr2 (F s)) ∨
    27 * cube k (fun s => card (F s)) ≤ 55 * cube k (fun s => fr3 (F s)) ∨
    27 * cube k (fun s => card (F s)) ≤ 55 * cube k (fun s => fr4 (F s)) := by
  have h := cube_ineq k (fun s => card (F s)) (fun s => fr1 (F s)) (fun s => fr2 (F s))
    (fun s => fr3 (F s)) (fun s => fr4 (F s)) (fun s => local_ineq (F s)
      (fun a b c d h => by have := uc s _ a b c d _ _ _ _ h m123; rw [union_empty] at this; exact this)
      (fun a b c d h => by have := uc s _ a b c d _ _ _ _ h m124; rw [union_empty] at this; exact this)
      (fun a b c d a' b' c' d' h h' => by
        have := uc s s a b c d a' b' c' d' h h'; rw [union_self] at this; exact this))
  omega

/-! ## Sharp families -/
def mk (l : List Nat) : Fib := fun a b c d => l.any (Nat.beq (n a + 2 * n b + 4 * n c + 8 * n d))
def A0 : Fib := mk [0, 1, 2, 3, 7, 8, 9, 10, 11, 15]
def A1 : Fib := mk [0, 1, 2, 3, 4, 5, 6, 7, 11, 15]
def A2 : Fib := mk [0, 4, 7, 8, 11, 12, 15]
def Bot : Fib := mk [0, 7, 11, 15]
def Top : Fib := fun _ _ _ _ => true
def ty : Nat → Fib
  | 0 => A0
  | 1 => A1
  | _ => A2

/-- Exterior traces used: empty, U minus point j, and U. -/
inductive Ext
  | bot
  | co (j : Nat)
  | top
def Ext.join : Ext → Ext → Ext
  | .bot, e => e
  | e, .bot => e
  | .co i, .co j => if i = j then .co i else .top
  | _, _ => .top
/-- The actual subset of U = {0,...,N-1}. -/
def Ext.pt (N : Nat) : Ext → Nat → Bool
  | .bot, _ => false
  | .co j, x => decide (x < N) && !decide (x = j)
  | .top, x => decide (x < N)

theorem pt_join (N : Nat) (e e' : Ext) (x : Nat) :
    (e.join e').pt N x = (e.pt N x || e'.pt N x) := by
  cases e <;> cases e' <;> simp only [Ext.join, Ext.pt, Bool.false_or, Bool.or_false, Bool.or_self]
  case co.co i j =>
    by_cases h : i = j
    · subst h; simp
    · by_cases hx : x = i
      · subst hx; simp [h]
      · simp [h, hx]; exact fun a _ => a
  all_goals cases decide (x < N) <;> simp

def Ext.ok (N : Nat) : Ext → Prop
  | .co j => j < N
  | _ => True
/-- Different codes are different subsets, so the counts below count sets once. -/
theorem pt_inj (N : Nat) (hN : 2 ≤ N) (e e' : Ext) (h : e.ok N) (h' : e'.ok N)
    (hp : ∀ x, e.pt N x = e'.pt N x) : e = e' := by
  have other : ∀ j, ∃ x, x < N ∧ x ≠ j := fun j => by
    by_cases h0 : j = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  cases e <;> cases e' <;> simp only [Ext.ok] at h h'
  case bot.bot => rfl
  case top.top => rfl
  case bot.co j => have ⟨x, hx, hj⟩ := other j; have := hp x; simp [Ext.pt, hx, hj] at this
  case co.bot j => have ⟨x, hx, hj⟩ := other j; have := hp x; simp [Ext.pt, hx, hj] at this
  case bot.top => have := hp 0; simp [Ext.pt] at this; omega
  case top.bot => have := hp 0; simp [Ext.pt] at this; omega
  case co.top j => have := hp j; simp [Ext.pt, h] at this
  case top.co j => have := hp j; simp [Ext.pt, h'] at this
  case co.co i j =>
    by_cases hij : i = j
    · rw [hij]
    · have := hp i; simp [Ext.pt, h, hij] at this

def Fam : Ext → Fib
  | .bot => Bot
  | .co j => ty (j % 7)
  | .top => Top

def UC2 (f g h : Fib) : Prop := ∀ a b c d a' b' c' d' : Bool, f a b c d = true →
  g a' b' c' d' = true → h (a || a') (b || b') (c || c') (d || d') = true
theorem ty_self : ∀ i, UC2 (ty i) (ty i) (ty i)
  | 0 => by unfold UC2; decide
  | 1 => by unfold UC2; decide
  | _+2 => by show UC2 A2 A2 A2; unfold UC2; decide
theorem bot_ty : ∀ i, UC2 Bot (ty i) (ty i)
  | 0 => by unfold UC2; decide
  | 1 => by unfold UC2; decide
  | _+2 => by show UC2 Bot A2 A2; unfold UC2; decide
theorem ty_bot : ∀ i, UC2 (ty i) Bot (ty i)
  | 0 => by unfold UC2; decide
  | 1 => by unfold UC2; decide
  | _+2 => by show UC2 A2 Bot A2; unfold UC2; decide
theorem bot_bot : UC2 Bot Bot Bot := by unfold UC2; decide

/-- The sharp family is union-closed (for every number of exterior points). -/
theorem fam_uc : ∀ e e' : Ext, UC2 (Fam e) (Fam e') (Fam (e.join e'))
  | .bot, .bot => bot_bot
  | .bot, .co _ => bot_ty _
  | .bot, .top => fun _ _ _ _ _ _ _ _ _ _ => rfl
  | .co _, .bot => ty_bot _
  | .top, .bot => fun _ _ _ _ _ _ _ _ _ _ => rfl
  | .top, .co _ => fun _ _ _ _ _ _ _ _ _ _ => rfl
  | .top, .top => fun _ _ _ _ _ _ _ _ _ _ => rfl
  | .co _, .top => fun _ _ _ _ _ _ _ _ _ _ => rfl
  | .co i, .co j => by
    by_cases h : i = j
    · subst h; simp only [Ext.join, ite_true]; exact ty_self _
    · simp only [Ext.join, h, ite_false]; exact fun _ _ _ _ _ _ _ _ _ _ => rfl
theorem fam_mem : Fam .bot true true true false = true ∧ Fam .bot true true false true = true := by decide

def sumR (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumR f k + f k
/-- Total of a fibre statistic over all exterior traces of F_m (U has 7m points). -/
def total (st : Fib → Nat) (m : Nat) : Nat :=
  st (Fam .bot) + st (Fam .top) + sumR (fun j => st (Fam (.co j))) (7 * m)

theorem sumR_period (st : Fib → Nat) (p : Nat)
    (hp : st (ty 0) + st (ty 1) + st (ty 2) + st (ty 3) + st (ty 4) + st (ty 5) + st (ty 6) = p) :
    ∀ m, sumR (fun j => st (Fam (.co j))) (7 * m) = p * m
  | 0 => rfl
  | m+1 => by
    have ih := sumR_period st p hp m
    have e : ∀ i, i < 7 → (7 * m + i) % 7 = i := fun i hi => by omega
    have e0 : (7 * m) % 7 = 0 := by omega
    show sumR (fun j => st (ty (j % 7))) (7 * m + 7) = p * (m + 1)
    have ih' : sumR (fun j => st (ty (j % 7))) (7 * m) = p * m := ih
    simp only [sumR, ih', e0, e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
      e 5 (by decide), e 6 (by decide), Nat.mul_succ]
    omega

theorem fam_counts (m : Nat) : total card m = 55 * m + 20 ∧ total fr1 m = 27 * m + 11 ∧
    total fr2 m = 27 * m + 11 ∧ total fr3 m = 27 * m + 10 ∧ total fr4 m = 27 * m + 10 := by
  have hc : card (Fam .bot) + card (Fam .top) = 20 := by decide
  have h1 : fr1 (Fam .bot) + fr1 (Fam .top) = 11 := by decide
  have h2 : fr2 (Fam .bot) + fr2 (Fam .top) = 11 := by decide
  have h3 : fr3 (Fam .bot) + fr3 (Fam .top) = 10 := by decide
  have h4 : fr4 (Fam .bot) + fr4 (Fam .top) = 10 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold total; rw [hc, sumR_period card 55 (by decide)]; omega
  · unfold total; rw [h1, sumR_period fr1 27 (by decide)]; omega
  · unfold total; rw [h2, sumR_period fr2 27 (by decide)]; omega
  · unfold total; rw [h3, sumR_period fr3 27 (by decide)]; omega
  · unfold total; rw [h4, sumR_period fr4 27 (by decide)]; omega

/-- No fraction p/q above 27/55 is a valid bound: F_m with m = 11q beats it at all four points. -/
theorem sharp (p q : Nat) (h : 27 * q < 55 * p) : ∃ m,
    q * total fr1 m < p * total card m ∧ q * total fr2 m < p * total card m ∧
    q * total fr3 m < p * total card m ∧ q * total fr4 m < p * total card m := by
  refine ⟨11 * q, ?_⟩
  have ⟨hc, h1, h2, h3, h4⟩ := fam_counts (11 * q)
  rw [hc, h1, h2, h3, h4]
  have k := Nat.mul_le_mul_right (11 * q) h
  have e1 : (27 * q).succ * (11 * q) = 27 * (q * (11 * q)) + 11 * q := by
    rw [Nat.succ_mul, Nat.mul_assoc]
  have e2 : 55 * p * (11 * q) = 55 * (p * (11 * q)) := Nat.mul_assoc _ _ _
  rw [e1, e2] at k
  have d : ∀ a x c y : Nat, a * (c * x + y) = c * (a * x) + a * y := fun a x c y => by
    rw [Nat.mul_add, Nat.mul_left_comm]
  simp only [d]
  omega

end FranklFrontier
#print axioms FranklFrontier.check
#print axioms FranklFrontier.local_ineq
#print axioms FranklFrontier.lower_bound
#print axioms FranklFrontier.pt_join
#print axioms FranklFrontier.pt_inj
#print axioms FranklFrontier.fam_uc
#print axioms FranklFrontier.fam_mem
#print axioms FranklFrontier.fam_counts
#print axioms FranklFrontier.sharp
