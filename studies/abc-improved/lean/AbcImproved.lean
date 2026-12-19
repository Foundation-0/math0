import AbcImproved.Rational
import AbcImproved.Comparison

/-!
# AbcImproved: sharpened explicit `abc` bound

Root facade re-exporting the sharpened explicit `abc` theorem from
`AbcImproved.Rational` and the strict constant comparison from
`AbcImproved.Comparison` under the `AbcImproved` namespace.

The nine `AbcImproved.*` proof modules are modified copies of upstream files and
reuse upstream names such as `Abc.abc_explicit_sharp`. Do not import an
`AbcImproved` module and the matching upstream module in the same file.
-/

namespace AbcImproved

export Abc (abc_explicit_sharp log_le_of_add_eq sharp_rat)

end AbcImproved
