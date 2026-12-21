import AbcImproved.Rational
import AbcImproved.Comparison
import AbcImproved.Tuned

/-!
# AbcImproved: sharpened explicit `abc` bound

Root facade re-exporting the sharpened explicit `abc` theorem from
`AbcImproved.Rational`, the strict constant comparison from
`AbcImproved.Comparison`, and the certificate-driven constants from
`AbcImproved.Tuned` under the `AbcImproved` namespace.

The nine `AbcImproved.*` proof modules are modified copies of upstream files and
reuse upstream names such as `Abc.abc_explicit_sharp`. Do not import an
`AbcImproved` module and the matching upstream module in the same file.
`AbcImproved.Tuned` is new: it has no upstream counterpart and lives in
`Abc.Tuned`, apart from one lemma it adds to `Abc.FormBounds`.
-/

namespace AbcImproved

export Abc (abc_explicit_sharp log_le_of_add_eq sharp_rat)
export Abc.Tuned (abc_explicit_tuned abc_quadratic sharp_rat_of_certificate)

end AbcImproved
