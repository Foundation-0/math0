import Init

namespace C17

structure Domain (R : Type) [Zero R] [Add R] [Mul R] : Prop where
  assoc : ∀ a b c : R, a * (b * c) = a * b * c
  swap : ∀ a b c d : R, a * b * (c * d) = a * c * (b * d)
  dist : ∀ a b c : R, (a + b) * c = a * c + b * c
  cancel : ∀ a b c : R, c ≠ 0 → a * c = b * c → a = b

section
variable {R : Type} [Zero R] [Add R] [Mul R] (D : Domain R)
include D

theorem modal (m J l b p q s u : R) (nz : u ≠ 0) (mode : q*s = p*u) :
    m*(q*s) + q*(J*l)*u = m*(q*b)*u ↔ m*p + q*(J*l) = m*(q*b) := by
  rw [mode, D.assoc m p u, ← D.dist]
  exact ⟨D.cancel _ _ u nz, fun h => congrArg (· * u) h⟩

theorem wave [One R] (chi J l p q u v w : R) (nz : u ≠ 0)
    (mode : q*(v+w) = p*u) :
    chi*(q*(v+w)) + q*(J*l)*u = chi*(q*(1+1))*u ↔
    chi*p + q*(J*l) = chi*(q*(1+1)) :=
  modal D chi J l _ p q _ u nz mode

theorem diffusion [One R] (eta J l p q u v : R) (nz : u ≠ 0)
    (mode : q*v = p*u) :
    eta*(q*v) + q*(J*l)*u = eta*(q*1)*u ↔
    eta*p + q*(J*l) = eta*(q*1) :=
  modal D eta J l _ p q _ u nz mode

theorem speed (chi J p q k : R) (nz : k*k ≠ 0) :
    chi*((p*k)*(p*k)) = J*((q*k)*(q*k)) ↔ chi*(p*p) = J*(q*q) := by
  rw [D.swap p k p k, D.swap q k q k, D.assoc chi, D.assoc J]
  exact ⟨D.cancel _ _ _ nz, fun h => congrArg (· * (k*k)) h⟩
end

def plane {R : Type} [Add R] [Sub R] [Mul R] (a b : R) (x : R × R) :=
  (a*x.1 - b*x.2, b*x.1 + a*x.2)

def power {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => f (power f n x)

theorem ray {X : Type} (f : X → X) (m n : Nat) (x : X) :
    power f (m+n) x = power f n (power f m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem loxo {R : Type} [Add R] [Sub R] [Mul R] (a b : R) (m n : Nat)
    (x : R × R) :
    power (plane a b) (m+n) x = power (plane a b) n (power (plane a b) m x) :=
  ray _ m n x

def rel {I X : Type} (g h : I → X → X) (i j : I) (x : X) := g i (h j x)

theorem signed {I X : Type} (g h : I → X → X) (inv : ∀ i x, h i (g i x) = x)
    (i j k : I) (x : X) : rel g h i j (rel g h j k x) = rel g h i k x :=
  congrArg (g i) (inv j (h k x))

inductive Path {V : Type} (E : V → V → Type) : V → V → Type where
  | stop {i} : Path E i i
  | step {i j k} : E i j → Path E j k → Path E i k

variable {V X Y : Type} {E : V → V → Type} {i j : V}

def run (f : ∀ {a b}, E a b → X → X) {a b : V} (p : Path E a b) (x : X) : X :=
  match p with
  | .stop => x
  | .step e t => run f t (f e x)

theorem sound (f : ∀ {a b}, E a b → X → X) (s : ∀ {a b}, E a b → Y → Y)
    (decode : V → X → Y)
    (ok : ∀ {a b} (e : E a b) x, decode b (f e x) = s e (decode a x))
    (p : Path E i j) (x : X) : decode j (run f p x) = run s p (decode i x) := by
  induction p generalizing x with
  | stop => rfl
  | step e p ih => exact (ih (f e x)).trans (congrArg (run s p) (ok e x))

end C17
