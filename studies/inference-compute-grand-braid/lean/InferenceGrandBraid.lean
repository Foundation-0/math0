import Init

/- Exact identities for a guarded inference pipeline. -/
namespace Inference

abbrev Vec (n : Nat) := Fin n → Rat

def dot : {n : Nat} → Vec n → Vec n → Rat
  | 0, _, _ => 0
  | _+1, u, v => u 0 * v 0 + dot (fun i => u i.succ) (fun i => v i.succ)

variable {n k m : Nat}

theorem dot_zero (v : Vec n) : dot (fun _ => 0) v = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dot, ih, Rat.zero_add]

/- The inclusion of tangent spaces appends a zero velocity.
   Newborn activations themselves need not be zero. -/
def embed (k : Nat) (x : Vec n) : Vec n × Vec k := (x, fun _ => 0)

def pairedDot (x y : Vec n × Vec k) : Rat := dot x.1 y.1 + dot x.2 y.2

theorem isometry (k : Nat) (x y : Vec n) :
    pairedDot (embed k x) (embed k y) = dot x y := by
  simp [pairedDot, embed, dot_zero, Rat.add_zero]

def OutgoingIsolation (w : Fin m → Vec k) := ∀ i j, w i j = 0

def expanded (old : Fin m → Vec n) (w : Fin m → Vec k) (x : Vec n) (z : Vec k) :
    Vec m := fun i => dot (old i) x + dot (w i) z

theorem preservation (old : Fin m → Vec n) (w : Fin m → Vec k)
    (x : Vec n) (z : Vec k) (h : OutgoingIsolation w) :
    expanded old w x z = fun i => dot (old i) x := by
  funext i
  have hi : w i = fun _ => 0 := funext (h i)
  simp [expanded, hi, dot_zero, Rat.add_zero]

theorem delta_output (old : Fin m → Vec n) (w : Fin m → Vec k)
    (x : Vec n) (z : Vec k) (h : OutgoingIsolation w) (i : Fin m) :
    expanded old w x z i - dot (old i) x = 0 := by
  rw [preservation old w x z h, Rat.sub_self]

theorem zero_shock (loss : Vec m → Rat) (old : Fin m → Vec n) (w : Fin m → Vec k)
    (x : Vec n) (z : Vec k) (h : OutgoingIsolation w) :
    loss (expanded old w x z) - loss (fun i => dot (old i) x) = 0 := by
  rw [preservation old w x z h, Rat.sub_self]

/- The old recurrence can be nonlinear. Its only view of the new state
   is through the isolated map. In particular its stopping statistic is fixed. -/
def iterate {α : Type} (step : α → α) (x : α) : Nat → α
  | 0 => x
  | t+1 => step (iterate step x t)

def widenStep (step : Vec n → Vec n) (born : Vec n × Vec k → Vec k)
    (w : Fin n → Vec k) (s : Vec n × Vec k) : Vec n × Vec k :=
  (fun i => step s.1 i + dot (w i) s.2, born s)

theorem trajectory (step : Vec n → Vec n) (born : Vec n × Vec k → Vec k)
    (w : Fin n → Vec k) (h : OutgoingIsolation w)
    (x : Vec n) (z : Vec k) (t : Nat) :
    (iterate (widenStep step born w) (x,z) t).1 = iterate step x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    have hi : w i = fun _ => 0 := funext (h i)
    simp only [iterate, widenStep, hi, dot_zero, Rat.add_zero, ih]

/- Causal one-pole medium. Time zero has no prior state. -/
abbrev Stream := Nat → Rat

def medium (a : Rat) (x : Stream) : Stream
  | 0 => x 0
  | t+1 => x (t+1) + a * medium a x t

def recover (a : Rat) (y : Stream) : Stream
  | 0 => y 0
  | t+1 => y (t+1) - a * y t

theorem inverse (a : Rat) (x : Stream) (t : Nat) :
    recover a (medium a x) t = x t := by
  cases t with
  | zero => rfl
  | succ t => exact Rat.add_sub_cancel

theorem reconstruction (a : Rat) (y : Stream) (t : Nat) :
    medium a (recover a y) t = y t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [medium, recover, ih, Rat.sub_add_cancel]

theorem noise_floor (a : Rat) (x e : Stream) (t : Nat) :
    recover a (fun i => medium a x i + e i) t - x t = recover a e t := by
  cases t <;> simp only [recover, medium] <;> grind

theorem opposite_noise (a : Rat) (x e : Stream) (t : Nat) :
    (recover a (fun i => medium a x i + e i) t +
     recover a (fun i => medium a x i - e i) t) / 2 = x t := by
  cases t <;> simp only [recover, medium] <;> grind

theorem floor_cancellation (x y z : Rat) :
    (x-y)*(x-y) + (x+y-2*z)*(x+y-2*z) =
      2*((x-z)*(x-z)+(y-z)*(y-z)) := by grind

/- A typed circuit grows its wire space by one at each binary gate.
   Index zero is the newest wire. Earlier wires can have arbitrary fanout. -/
inductive Sign where
  | minus | zero | plus

def signed : Sign → Rat → Rat
  | .minus, x => -x
  | .zero, _ => 0
  | .plus, x => x

def combine (s t : Sign) (u v : Vec n) : Vec n := fun j => signed s (u j) + signed t (v j)

theorem dot_combine (s t : Sign) (u v x : Vec n) :
    dot (combine s t u v) x = signed s (dot u x) + signed t (dot v x) := by
  induction n with
  | zero => cases s <;> cases t <;> simp [dot, signed, Rat.zero_add]
  | succ n ih =>
    let a : Vec n := fun j => u j.succ
    let b : Vec n := fun j => v j.succ
    let c : Vec n := fun j => x j.succ
    change (signed s (u 0) + signed t (v 0)) * x 0 + dot (combine s t a b) c =
      signed s (u 0 * x 0 + dot a c) + signed t (v 0 * x 0 + dot b c)
    rw [ih]
    cases s <;> cases t <;> simp only [signed] <;> grind

def unitRow (i : Fin n) : Vec n := fun j => if i = j then 1 else 0

theorem basis (x : Vec n) (i : Fin n) : dot (unitRow i) x = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have h : (fun j : Fin n => unitRow (0 : Fin (n+1)) j.succ) = fun _ => 0 := by
        funext j
        simp [unitRow, Ne.symm (Fin.succ_ne_zero j)]
      rw [dot, h, dot_zero]
      simp [unitRow, Rat.add_zero]
    | succ i =>
      have h : (fun j : Fin n => unitRow i.succ j.succ) = unitRow i := by
        funext j
        simp [unitRow]
      rw [dot, h, ih]
      simp [unitRow, Fin.succ_ne_zero, Rat.zero_add]

inductive Circuit (n : Nat) : Nat → Type where
  | input : Circuit n n
  | gate {k : Nat} (p : Circuit n k) (s t : Sign) (i j : Fin k) : Circuit n (k+1)

def eval (x : Vec n) : {k : Nat} → Circuit n k → Vec k
  | _, .input => x
  | _, .gate p s t i j =>
    let u := eval x p
    Fin.cases (signed s (u i) + signed t (u j)) u

def rows : {k : Nat} → Circuit n k → Fin k → Vec n
  | _, .input => unitRow
  | _, .gate p s t i j =>
    let u := rows p
    Fin.cases (combine s t (u i) (u j)) u

theorem evaluation_sound (p : Circuit n k) (x : Vec n) (i : Fin k) :
    eval x p i = dot (rows p i) x := by
  induction p with
  | input => exact (basis x i).symm
  | gate p s t j l ih =>
    cases i using Fin.cases with
    | zero => simp only [eval, rows, Fin.cases_zero, dot_combine, ih]
    | succ i => exact ih i

def selectRows (p : Circuit n k) (out : Fin m → Fin k) (x : Vec n) : Vec m :=
  fun i => eval x p (out i)

theorem product_sound {r a b c d : Nat}
    (u : Circuit n a) (v : Circuit m b) (w : Circuit r c)
    (l : Fin r → Fin a) (h : Fin r → Fin b) (o : Fin d → Fin c)
    (x : Vec n) (y : Vec m) (i : Fin d) :
    selectRows w o (fun j => selectRows u l x j * selectRows v h y j) i =
    dot (rows w (o i)) (fun j => dot (rows u (l j)) x * dot (rows v (h j)) y) := by
  simp only [selectRows, evaluation_sound]

/- Positive certificates are paths. Negative certificates are closed cuts. -/
abbrev Graph (n : Nat) := Fin n → Fin n → Bool

inductive Reaches (g : Graph n) (s : Fin n) : Fin n → Prop where
  | start : Reaches g s s
  | step {u v} : Reaches g s u → g u v = true → Reaches g s v

def path (g : Graph n) (t : Fin n) (u : Fin n) : List (Fin n) → Bool
  | [] => decide (u = t)
  | v::vs => g u v && path g t v vs

theorem path_sound {g : Graph n} {s u t : Fin n} (vs : List (Fin n))
    (hu : Reaches g s u) (h : path g t u vs = true) : Reaches g s t := by
  induction vs generalizing u with
  | nil =>
    simp [path] at h
    exact h ▸ hu
  | cons v vs ih =>
    simp only [path, Bool.and_eq_true] at h
    exact ih (.step hu h.1) h.2

def ClosedCut (g : Graph n) (s t : Fin n) (c : Fin n → Bool) :=
  c s = true ∧ c t = false ∧ ∀ i j, c i = true → g i j = true → c j = true

theorem cut_sound {g : Graph n} {s t : Fin n} {c : Fin n → Bool}
    (h : ClosedCut g s t c) : ¬ Reaches g s t := by
  have inside : ∀ u, Reaches g s u → c u = true := by
    intro u hu
    induction hu with
    | start => exact h.1
    | step _ e ih => exact h.2.2 _ _ ih e
  intro ht
  have hct := inside t ht
  rw [h.2.1] at hct
  contradiction

inductive Evidence (n : Nat) where
  | yes (vs : List (Fin n))
  | no (c : Fin n → Bool)

def verify (g : Graph n) (s t : Fin n) : Evidence n → Option Bool
  | .yes vs => if path g t s vs then some true else none
  | .no c => if c s = true ∧ c t = false ∧
                 ∀ i j, c i = true → g i j = true → c j = true
             then some false else none

theorem verify_sound {g : Graph n} {s t : Fin n} {b : Bool} {e : Evidence n}
    (h : verify g s t e = some b) : b = true ↔ Reaches g s t := by
  cases e with
  | yes vs =>
    simp only [verify] at h
    split at h
    · next hv =>
      cases h
      exact ⟨fun _ => path_sound vs .start hv, fun _ => rfl⟩
    · contradiction
  | no c =>
    simp only [verify] at h
    split at h
    · next hc =>
      cases h
      exact ⟨fun h' => by contradiction, fun hr => False.elim (cut_sound hc hr)⟩
    · contradiction

def handoff (g : Graph n) (s t : Fin n) (epoch claim : Nat) (lo hi : Rat)
    (e : Evidence n) : Option Bool :=
  if epoch = claim ∧ 0 < lo ∧ lo ≤ hi then verify g s t e else none

theorem handoff_invariant {g : Graph n} {s t : Fin n} {epoch claim : Nat}
    {lo hi score : Rat} {e : Evidence n} {b : Bool}
    (bound : lo ≤ score ∧ score ≤ hi)
    (h : handoff g s t epoch claim lo hi e = some b) :
    epoch = claim ∧ 0 < score ∧ (b = true ↔ Reaches g s t) := by
  unfold handoff at h
  split at h
  · next hv => exact ⟨hv.1, by grind, verify_sound h⟩
  · contradiction

end Inference
