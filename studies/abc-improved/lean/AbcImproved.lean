import AbcImproved.Rational
import AbcImproved.Comparison
import AbcImproved.Tuned
import AbcImproved.StableLevel
import AbcImproved.PlainCount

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
`AbcImproved.StableLevel` is new as well and lives in `Abc.StableLevel`. It
proves no bound for `abc`; it shows that the level `j p ^ j` of the upstream
count is the least one that Witt multiplication keeps, which is why the
auxiliary degree grows like `log m`.
`AbcImproved.PlainCount` is new and lives in `Abc.PlainCount`. It proves the
quadratic `abc` inequality with the inner exponent `59`
(`Abc.PlainCount.abc_quadratic`) from a count in two Witt coordinates, without
`Abc.exists_aux`. Two of its lemmas are copied from upstream `Abc.SlopeTwo`.
-/

namespace AbcImproved

export Abc (abc_explicit_sharp log_le_of_add_eq sharp_rat)
export Abc.Tuned (abc_explicit_tuned abc_quadratic sharp_rat_of_certificate)
export Abc.StableLevel (IsStable isStable_levelWeight)
export Abc.PlainCount (sharp_rat_two exists_plain)

end AbcImproved
