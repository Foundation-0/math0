"""Reconstruct the tested proof edits in memory. Line numbers refer to pinned sources."""
EDITS = {
    "EquiangularFrames": {
        244: ("if_pos rfl", "eq_self, ite_true"),
        345: ("Int.neg_mul]", "Int.neg_mul] <;> omega"),
    },
    "RationalAbsIntSoundness": {38: ("hx b hb", "hx _ hb")},
    "TensorLowerBounds": {
        40: ("simpa only [plus, ", "unfold plus\n    simpa only ["),
        43: ("simpa only [plus, Semiring.add_assoc] using CP.step a b c ih",
             "have h := CP.step a b c ih\n    unfold plus at h ⊢\n    simpa only [Semiring.add_assoc] using h"),
        67: ("simpa only [ordinary, pureTerm, plus, Semiring.mul_one, Semiring.mul_assoc]",
             "have h := CP.step a (fun p : B × C => b p.1 * c p.2) (fun _ : Unit => (1 : K)) ih"),
        68: ("  using CP.step a (fun p : B × C => b p.1 * c p.2) (fun _ : Unit => (1 : K)) ih",
             "unfold ordinary plus pureTerm at h ⊢\n    simpa only [Semiring.mul_one, Semiring.mul_assoc] using h"),
        92: ("simp only [shear, ", "unfold shear\n    simp only ["),
        122: ("simpa only [plus, pureTerm, ", "unfold plus pureTerm\n      simpa only ["),
        262: ("Semiring.mul_one, ", ""),
    },
    "OrthogonalDesigns": {
        158: ("simp [shift]", "unfold shift\n            simp"),
        323: ("have tm (f : Word) : total n (minus f) = -total n f := total_neg n f", ""),
        327: ("tm, ", ""), 330: ("tm, ", ""), 336: ("dot_minus_r, ", ""), 346: ("tm, ", ""),
    },
    "RadiiPolynomial": {
        39: ("by decide", "by grind"),
        58: ("Rat.add_assoc, ", ""),
        143: ("Rat.add_left_comm, ", ""),
    },
    "SubspaceCoveringBounds": {},
    "FastMatMulCert": {
        480: ("set_option", """private theorem allThree {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) :
    ∀ i, P i := by
  intro i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> assumption

set_option"""),
        484: ("decide +kernel", "apply allThree <;> apply allThree <;> apply allThree <;> decide +kernel"),
    },
}


def revised(name, source):
    if name not in EDITS:
        return source
    lines = source.splitlines(keepends=True)
    for n, (before, after) in EDITS[name].items():
        if lines[n - 1].count(before) != 1:
            raise ValueError(f"{name} at line {n} has changed")
        lines[n - 1] = lines[n - 1].replace(before, after)
    if name == "SubspaceCoveringBounds":
        for i in range(701, 738):
            lines[i] = lines[i].replace(":= by omega;", ":= (by omega);")
    return ("".join(lines).replace("if_pos", "ite_eq_left").replace("if_neg", "ite_eq_right")
            .replace("Int.ofNat_zero_le", "Int.natCast_nonneg"))
