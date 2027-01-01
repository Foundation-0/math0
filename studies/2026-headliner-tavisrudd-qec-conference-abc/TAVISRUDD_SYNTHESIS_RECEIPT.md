# Verification receipt

The [synthesis](TAVISRUDD_QEC_SPECTRAL_ABC_SYNTHESIS.md) gives the proofs, the [recursive review](RECURSIVE_WHY_PEEL_TAVISRUDD_SYNTHESIS.md) tests their limits and the [adversarial audit](TAVISRUDD_SYNTHESIS_ADVERSARIAL_AUDIT.md) records the independent checks. [SHA256SUMS.txt](SHA256SUMS.txt) covers every delivery file except itself, including [README.md](README.md).

Working notes, reference material and generated output are excluded.

## Reproduction

Both programs ran in separate temporary directories containing just the respective source file. Neither needs an installation step, a network connection, data files or a reference directory. The calculations use only integer and rational arithmetic from the standard library. Checks remain active under optimisation. Each of the six runs exited successfully using Python 3.14.8.

Per program, the three standard outputs were byte-identical. Every run wrote **0 B** to standard error. Both directories finished with **PYCACHE=0**.

| Standalone source | Standard output, bytes | SHA-256 of standard output in each mode |
|---|---:|---|
| [Primary](verify_tavisrudd_synthesis.py) | 2266 | `3461b20c7e75f809d80eca10bd4969d822436fe15f52ef122bdcdcc1483a1c78` |
| [Independent](verify_tavisrudd_synthesis_independent.py) | 3909 | `9a0858365b11bb17ca3b1027be95e4a2e2bf40c90e893c372a437230dab92567` |

Run this shell block from the delivery directory. It keeps the captures outside the source directories. Compare each printed digest with its row above.

```sh
set -eu
sha256sum --check --strict SHA256SUMS.txt
work=$(mktemp -d)
for src in verify_tavisrudd_synthesis.py verify_tavisrudd_synthesis_independent.py
do
    mkdir "$work/$src.run"
    cp "$src" "$work/$src.run/"
    (
        cd "$work/$src.run"
        python3 -I -B "$src" > "../$src.base" 2> "../$src.err1"
        python3 -I -O -B "$src" > "../$src.opt" 2> "../$src.err2"
        python3 -I -B -W error "$src" > "../$src.strict" 2> "../$src.err3"
        cmp "../$src.base" "../$src.opt"
        cmp "../$src.base" "../$src.strict"
        test ! -s "../$src.err1"
        test ! -s "../$src.err2"
        test ! -s "../$src.err3"
        test -z "$(find . -name __pycache__ -o -name '*.pyc')"
        wc -c "../$src.base"
        sha256sum "../$src.base"
    )
done
```

## Results reconciled

*  **Codes.** Both methods exhaust the normalised systematic catalogues through six coordinates over fields of sizes 2, 3, 4, 5, 7, 8 and 9. The two-coordinate case tests algebra only. The longer catalogues have 24 four-coordinate and 1420 six-coordinate matrices. Schur-product elimination and additive maps propagated along systematic edges agree. The exceptional additive images have orders 18, 96 and 51840.

  The two characteristic-two splitting tests, orbit counts and swap bound $80/248589$ agree.

*  **Cuts.** The primary calculation covers 12 normalised matrices and 240 oriented halves. The independent calculation covers 384 labelled matrices and 7680 oriented halves. Every normalised squared spectrum is $\{1/5,4/5,4/5\}$. The alternate order-ten counts agree after pairing complements. Opposite shifts of the order-six matrix yield projective orders 3000, 7776 and 1210 over the fields of sizes 5, 9 and 11.

*  **Radicals.** The sieve and the independent coprime tree with trial division give 16, 1921 and 105006 unordered collisions at inclusive heights 10, 100 and 1000 with no primes omitted. The signed ordered convention gives 1152, 138312 and 7560432 pairs. Both computations recover the gap $16/285$. The asymptotic counting lemmas are inputs. The box counts do not imply the abc conjecture.

## Lean and source provenance

[TransversalConferenceDichotomy.lean](TransversalConferenceDichotomy.lean) is delivered as `uncompiled_source`. The independent reviewer checked the exact source through standard input against existing Lean 4.34.1 and Mathlib libraries, with warnings treated as errors. The [review](TAVISRUDD_SYNTHESIS_ADVERSARIAL_AUDIT.md) gives the command, revision and dependency checks on three definitions and five theorems.

No build or compiled module is part of this delivery. The algebraic results have narrower scope than the complete mathematical arguments.

The synthesis links to fixed public revisions. These digests identify the exact source texts used to check the hypotheses. They are separate from the delivery manifest.

| Text | SHA-256 |
|---|---|
| Transversal groups, `sections/01-introduction.tex` | `ac8d455f977dffa249e25814ba664c0d5ce70a758a461dfc47c23c3a3b99c4de` |
| Transversal groups, `sections/03-diagonal-isoduality.tex` | `af39a721f0f18b51da64c85460548c04ea2ce6824dca044696ef37ee357d3484` |
| Conference cuts, `conference_cut_spectra.tex` | `2e089ce1778477191f8b5328682aefe090a887eb17bb76d40c2de53077b916a8` |
| Assembled chapter, `equal-radicals-of-primitive-triples.tex` | `763a005196a12b1349127e3eea788ffe70abbe9cc1ff3fc62fa97722737ecadf` |
| *Exact marginal purity gaps from swap inequalities*, manuscript | `e15e457051cdbeb8e96e2d07ef0d65b73427eafbb71cb16ea31e764ed86df974` |
