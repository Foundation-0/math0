import Theorems.Abc
import Erdos936FromAbc

open Nat

namespace Erdos936.erdos_936.variants

theorem two_pow_add_one : EventuallyNotPowerful (2 ^ · + 1) :=
  two_pow_add_one_of_abc (@Theorems.abc)

theorem two_pow_sub_one : EventuallyNotPowerful (2 ^ · - 1) :=
  two_pow_sub_one_of_abc (@Theorems.abc)

theorem factorial_add_one : EventuallyNotPowerful (·! + 1) :=
  factorial_add_one_of_abc (@Theorems.abc)

theorem factorial_sub_one : EventuallyNotPowerful (·! - 1) :=
  factorial_sub_one_of_abc (@Theorems.abc)

end Erdos936.erdos_936.variants

theorem erdos_936_two_pow_add_one : {n : ℕ | Nat.Powerful (2 ^ n + 1)}.Finite :=
  erdos_936_two_pow_add_one_of_abc (@Theorems.abc)

theorem erdos_936_two_pow_sub_one : {n : ℕ | Nat.Powerful (2 ^ n - 1)}.Finite :=
  erdos_936_two_pow_sub_one_of_abc (@Theorems.abc)

theorem erdos_936_factorial_add_one : {n : ℕ | Nat.Powerful (n.factorial + 1)}.Finite :=
  erdos_936_factorial_add_one_of_abc (@Theorems.abc)

theorem erdos_936_factorial_sub_one : {n : ℕ | Nat.Powerful (n.factorial - 1)}.Finite :=
  erdos_936_factorial_sub_one_of_abc (@Theorems.abc)
