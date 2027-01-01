# What the statements have in common

[Alpöge’s archive](https://alpo.ge/statements_only.tar.gz) and the
[statement directory in #97][source] agree byte for byte across 41 Lean files.
They contain 7,424 lines and one open proof slot per file. Forty files import
Mathlib in full. The Artin file uses public imports of individual modules.
The archive supplies neither a toolchain nor a Mathlib revision.

The 12 December scope notes on [periods][periods], [Diophantine problems][diophantine]
and [zeta functions][zeta]
link to 27 Comparator files containing 63 theorem templates. Their placeholders
identify the statements submitted for comparison. Counting them tells us
nothing about gaps in the separate implementations. The
[manifest][manifest] pins Mathlib and the [toolchain][toolchain] specifies
Lean 4.34.1. The authors of [the packaging PR][packaging] say they did not run
Lean or Comparator while preparing it. This audit checks the text alone.

## Reading the tables

The [ledger](data/ledger.tsv) gives one row per source file in filename order.
Every theorem has the form `theorem statement : Statement := sorry`. The
`statement` and `sorry` columns locate the definition and theorem respectively.
`definition` gives the right hand side of `Statement` with whitespace normalised.
For instance, `EffectiveMordell` defines `JointStatement` after `Statement`.
Only the latter appears in the theorem.

The [release inventory](data/taxonomy.tsv) locates each challenge by family,
path, declaration and line number. In the ledger, `HeckeArtin:102` means the
theorem starting at line 102 in `HeckeArtin.lean`. A dash means no counterpart
was selected. In both tables, a tilde separates pieces of textual evidence,
each prefixed by its line number. Line numbers start at one. The last
inventory row records the PR body as returned by the GitHub API.

Twenty-five source files have a related challenge. The choice of related
declarations and the accompanying readings are editorial judgements. The
classifier checks the marked clauses and assigns the following labels.

| Label | Files | Scope |
| --- | ---: | --- |
| `STRONGER` | 1 | The source excludes poles on a larger domain for the same function. |
| `EQUIVALENT_UP_TO_PARAM` | 1 | The two zero tests agree on the open strip after rescaling the same continuation. |
| `WEAKER_TOWER_HEIGHT` | 1 | The target allows a larger multiplier at the same reciprocal increment. |
| `MISNOMER_DETECTED` | 1 | A pairing interpretation of the filename would identify the wrong predicate. |
| `UNMATCHED_OPEN` | 37 | No ordering is claimed. This includes 22 related statements with unresolved differences. |

### Poles, zeros and the domain of comparison

Fix a nontrivial irreducible representation and retain all Euler factors.
[ArtinHolomorphy][artin] asks for an entire continuation, including at one.
[HeckeArtin][regular] requires analyticity and nonvanishing in the open
critical strip away from the critical line. The [Artin clause][artin-target]
also quantifies over all finite-dimensional representations and all finite
sets of omitted factors.

As conditions on a function, being entire strictly strengthens the
analyticity requirement alone. For example, $1/(s-1/2)$ satisfies the strip
condition away from the line and has a pole on the line. Conversely,
$s-1/4$ is entire and vanishes in the strip off the line.
These examples distinguish the predicates. Neither purports to be an
Artin $L$-function. The comparison therefore gives no implication between
the full arithmetic statements.

For the [Dedekind zero test][erh], fix corresponding continuations.
Inside $0<\Re s<1$, the factor $s-1$ is nonzero, so $(s-1)Z(s)=0$ precisely
when $Z(s)=0$. The [challenge][erh-target] quantifies over continuations
holomorphic away from one. The source asks for an entire continuation
after multiplication and a zero test throughout $\Re s>0$.

### Multipliers and pairing polynomials

[The rational inequality][abc] and [the challenge][cutoff] concern the same
positive coprime triples. The comparison takes the multiplier at a fixed
increment. The [least multiplier and its computation][optimum] are separate
conclusions. The [paper][paper] states a maximum bound first and deduces a
multiplier bound from it.

[FueterPolyaExplicit][explicit] asks when $x^n+3y^n$ is injective on
$\mathbb Q^2$ for odd $n$ at least six iterations of $x\mapsto 2^x$ above
421. [FueterPolyaConjecture][pairing] includes both the uniqueness of
polynomial pairings on $\mathbb N^2$ and a rational injectivity predicate
with another threshold. The filename points to a related question.
It would be a mistake to count the explicit file as another pairing theorem.

## Replay

```sh
python3 -I -B ledger.py
python3 -I -B ledger.py --audit
```

The first command checks the local tables, labels, links and joint SHA-256.
The second also downloads the pinned archive and release files and reads
the packaging note. It checks every archive member against the pinned
commit using local Git objects if available, otherwise the GitHub API and
raw files. It checks the definitions, proof slots, source fragments and
hashes and rebuilds the list of challenges from the scope notes. No Lean
source is extracted to disk or executed. An edited PR body or a replacement
archive will fail the digest check.

The `[source]`, `[artin]`, `[erh]`, `[abc]`, `[explicit]` and `[pairing]` links
above point into #97 at commit `2e8a9f6a9c2e280b448530402d148d9451bfcdba`. They
resolve because that commit, and the `statements_only/` directory it adds,
are in this branch's history (it merges #97). The authority is the archive
`https://alpo.ge/statements_only.tar.gz` with SHA-256
`8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`, which
`ledger.py --audit` checks member by member.

[source]: https://github.com/Foundation-0/math0/tree/2e8a9f6a9c2e280b448530402d148d9451bfcdba/statements_only
[artin]: https://github.com/Foundation-0/math0/blob/2e8a9f6a9c2e280b448530402d148d9451bfcdba/statements_only/ArtinHolomorphy.lean#L42-L51
[erh]: https://github.com/Foundation-0/math0/blob/2e8a9f6a9c2e280b448530402d148d9451bfcdba/statements_only/ExtendedRiemannHypothesis.lean#L8-L12
[abc]: https://github.com/Foundation-0/math0/blob/2e8a9f6a9c2e280b448530402d148d9451bfcdba/statements_only/AbcInequalityRationals.lean#L15-L40
[explicit]: https://github.com/Foundation-0/math0/blob/2e8a9f6a9c2e280b448530402d148d9451bfcdba/statements_only/FueterPolyaExplicit.lean#L11-L17
[pairing]: https://github.com/Foundation-0/math0/blob/2e8a9f6a9c2e280b448530402d148d9451bfcdba/statements_only/FueterPolyaConjecture.lean#L23-L40
[periods]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md
[diophantine]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md
[zeta]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md
[manifest]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lake-manifest.json#L3-L14
[toolchain]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lean-toolchain
[packaging]: https://github.com/openai/math/pull/8
[regular]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/HeckeArtin.lean#L28-L29
[artin-target]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/HeckeArtin.lean#L102-L108
[erh-target]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean#L98-L111
[cutoff]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean#L19-L69
[optimum]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean#L73-L103
[paper]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L125-L136
