/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GraphRayleigh.Defs
public import GraphRayleigh.Ring

@[expose] public section

/-! Basic bilinearity and scaling identities for the Dirichlet form on finite
undirected conductance multigraphs. -/
open GraphRayleigh.Arith
open GraphRayleigh

namespace GraphRayleigh.Internal

theorem form_append (g h : Graph) (p q : Voltage) :
    form (g ++ h) p q = form g p q + form h p q := by
  induction g with
  | nil => exact (izero_add _).symm
  | cons e es ih =>
    change _ + form (es ++ h) p q = (_ + form es p q) + _
    rw [ih, iadd_assoc]

theorem form_scale (n : Nat) (g : Graph) (p q : Voltage) :
    form (scale n g) p q = (n : Int) * form g p q := by
  induction g with
  | nil => exact (imul_zero _).symm
  | cons e es ih =>
    change (↑(n * e.w) : Int) * drop e p * drop e q + form (scale n es) p q =
      n * (e.w * drop e p * drop e q + form es p q)
    rw [ih, Int.natCast_mul, imul_add, imul_assoc, imul_assoc, imul_assoc]

theorem form_comm (g : Graph) (p q : Voltage) : form g p q = form g q p := by
  induction g with
  | nil => rfl
  | cons e es ih =>
    change _ + form es p q = _ + form es q p
    rw [ih, imul_assoc, imul_assoc, imul_comm (drop e p)]

theorem form_diff (g : Graph) (p q v : Voltage) :
    form g (diff p q) v = form g p v - form g q v := by
  induction g with
  | nil => exact (isub_self _).symm
  | cons e es ih =>
    change _ + form es (diff p q) v = (_ + form es p v) - (_ + form es q v)
    have he : drop e (diff p q) = drop e p - drop e q := by
      unfold drop diff; iring [p e.u, p e.v, q e.u, q e.v]
    rw [ih, he, imul_sub, isub_mul]
    iring [↑e.w * drop e p * drop e v, ↑e.w * drop e q * drop e v, form es p v, form es q v]

theorem form_mul (g : Graph) (a : Int) (p q : Voltage) :
    form g (mul a p) q = a * form g p q := by
  induction g with
  | nil => exact (imul_zero _).symm
  | cons e es ih =>
    change _ + form es (mul a p) q = a * (_ + form es p q)
    have he : drop e (mul a p) = a * drop e p := (imul_sub ..).symm
    rw [ih, he, imul_add]
    iring [↑e.w, a, drop e p, drop e q, form es p q]

end GraphRayleigh.Internal

end
