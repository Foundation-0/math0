# The effective cone of an Albert cubic

A study of smooth projective threefolds whose cubic intersection form is the
norm of a Jordan algebra J₃(K), K = ℝ, ℂ, ℍ, 𝕆, with emphasis on the Albert
algebra J₃(𝕆). It continues the merged studies #531
(`hodge-motives-corpus-bridge`), #533 (`grothendieck-bridge-exceptional-jordan`)
and #536 (`langlands-shtuka-hodge-grothendieck`), and addresses the item left
open in #540: can the obstruction "no K-trivial Albert threefold has nef cone
equal to the whole closed positive cone" be extended to proper cones?

No threefold with the Albert cubic is known. Nothing here proves that none
exists, and nothing here bears on the truth of the Hodge conjecture or of the
standard conjectures.

| Result | Status |
|---|---|
| **A.** Every prime divisor has class in the closed positive cone Ω̄; so Nef ⊆ Eff̄ ⊆ Ω̄, there are no divisorial contractions, and every surface in X has Picard number ≥ 2 + dim K after resolution. Any characteristic, no condition on K_X. | Proved in the text. The Jordan-algebra lemma it rests on is checked exactly. |
| **B.** Over ℂ, a fibration onto a curve has irreducible fibres with irregular general fibre of Picard number ≥ 2 + dim K. For K_X ≡ 0 and K = ℍ, 𝕆 there is none. | Proved in the text. |
| **C.** Over ℂ, for K_X ≡ 0 and K = ℍ, 𝕆 there is no fibration onto a surface. | Proved in the text. |
| **D.** Hence every semiample class is zero or big, and the nef cone contains no semiample class on ∂Ω. With the semiampleness theorem already used in #531, every rational nef class on ∂Ω is killed by c₂. Theorem 4 of #531 is the special case Nef = Ω̄. | First sentence proved; second uses one cited theorem. |
| **E.** The same statements are false for K = ℝ, ℂ (E × E × E) and for K = ℍ in characteristic p. A numerical model with nef cone inside Ω passes every numerical test. | Classical examples; finite exact check; one theorem of Wall quoted from memory. |
| **F–H.** What the Albert cubic and Glennie's identity imply for self-adjoint endomorphisms of polarized motives, separated into general theorems, conditional statements and finite examples. | Known theorems, one cited theorem, exact finite checks. |
| Existence of a K-trivial threefold with the Albert cubic | **Open.** Section 7 of the manuscript gives the remaining cells and the minimal open lemma. |

## Verify

Python 3.11 or later, standard library only.

```sh
python3 -I -B verify_albert_no_fibration.py
sha256sum -c SHA256SUMS.txt
```

The script recomputes 46 groups of exact checks in about two seconds and
compares the result with `albert_no_fibration_certificates.json`. It certifies
the Jordan-algebra identities, inertia tables and ranks that the proofs quote.
The geometric arguments are in the manuscript and are not machine-checked.
This bundle does not use the sealing harness of the earlier bundles; the
manifest covers the five other files.

[Manuscript](MANUSCRIPT.md) ·
[Study report: method, scope, sources that could not be read](STUDY_REPORT.md) ·
[Certificates](albert_no_fibration_certificates.json)
