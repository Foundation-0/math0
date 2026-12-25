# The prize ladder: what a smaller abc constant would buy

Status: exact arithmetic, checked by `ladder.py` (20 checks, three interpreter
modes, `CERT.json`). The implications from abc are elementary and written out
below; they are not machine-checked except for the Waring one (`lean/`).

The release proves abc with an explicit constant,

    c ≤ K_n · rad(abc)^(1 + 1/(n+1)),   K_n = exp(2^(2^(12n+89))).

Every finiteness statement that follows from abc is therefore effective, and
none is closed by computation: `log K_n` is a double exponential. The study
`abc-erdos-closures` lowers the inner exponent to `⌊23n/2⌋ + 84` (its
`Abc.abc_explicit_sharp`, built locally there and not in CI), which would turn
the Waring threshold below into `2^(2^107 + 6)` and changes nothing at this
scale. Open pull requests (#201, #214) sharpen the constant further.

The best constant I know of at `n = 2` is from pull request #268 (open): its
lemma `projective_abc_of_Bexp` has five arithmetic side conditions, and
`(l, r, B_exp, E) = (13, 1191, 43, 86)` meets them, so abc at exponent 4/3
holds with `log K = 2^(2^86)` and the Waring threshold becomes
`2^(2^86 + 6)`. The witness was supplied in review by that study's author.
Checked here in three ways: `ladder.py` verifies the five conditions in exact
integers, finds by search that 86 is the least exponent the lemma gives at
`n = 2`, and reproduces that study's published table at `n = 0, 1, 3, 5, 11`
with the same search; and `lean/MahlerWaringSub75.lean` composes the lemma
with `waringIdeal_of_doubleExp` (built locally against that study's two
modules, which compiled here unchanged; see `lean/BUILD_RECEIPT.txt`). It
changes the tower from `2^113` to `2^86` and, as the table below shows,
nothing at the scale that matters: the budget is a 24-bit number.
`waringIdeal_of_doubleExp` is stated for every constant `exp(2^2^e)` with
`e ≥ 3`, so each sharpened constant gives its Waring threshold `2^(2^e + 6)` by
one application. The study `effective-abc-bounds` proves the explicit Brocard bound
`n ≤ 2^(2^101)` in Lean from the same upstream theorem. So the useful question is quantitative: for each named
problem that has a published search limit, how small must `log₂ K` be for the
abc bound to meet the search? The answer is a number of bits. I call the list of
those numbers the prize ladder, because each rung is a complete theorem that a
sufficiently good constant buys outright.

| Problem | Exponent used | Search limit (source) | `log₂ K` must be at most | Upstream `log K` |
|---|---|---|---|---|
| Waring's ideal value `g(k) = 2^k + ⌊(3/2)^k⌋ − 2` for every `k` | 4/3 (`n = 2`) | `k ≤ 471,600,000` (Kubina and Wunderlich, Math. Comp. 55, 1990) | 11,819,467 | `2^(2^113)` |
| Fermat's last theorem from abc alone (calibration) | 2 (`n = 0`) | `n < 2^31` via irregular-prime tables | 66,571,992,902 | `2^(2^89)` |
| Brocard–Ramanujan: `n! + 1 = m²` only for `n = 4, 5, 7` | 3/2 (`n = 1`) | `n ≤ 10^15` (Epstein and Glickman, 2020; recall, not re-verified) | 8,853,759,374,399,085 | `2^(2^101)` |

Reading: a proof of abc at exponent 4/3 with `K ≤ 2^(11.8 million)` would settle
Waring's problem for every exponent. The present constant has `log₂ K` of about
`2^(2^113)` bits. The gap is between a 24-bit number and a number with `2^113`
bits.

## Derivations

**Waring.** Write `3^k = q·2^k + r`. The ideal value holds at `k` when
`r + q ≤ 2^k`. If it fails, `s = 2^k − r` satisfies `1 ≤ s < q` and
`3^k + s = (q + 1)·2^k`. Divide by `g = gcd(3^k, s)`, a power of 3 that divides
`q + 1`. The radical of the coprime triple is at most `3 · (s/g) · 2 · ((q+1)/g)`.
With abc in the cubed form `c³ ≤ K³ rad⁴` this gives
`2^(3k) ≤ 1296 K³ q⁴ (q + 1)`, and `(q + 1)·2^k ≤ 2·3^k` turns it into

    256^k ≤ 41472 · K³ · 243^k.

So failure at `k` forces `k · (8 − 5 log₂ 3) ≤ 16 + 3 log₂ K`. The script proves
`50508/31867 < log₂ 3 < 24727/15601` by two integer comparisons and solves for
the largest admissible `log₂ K`. The exponent 4/3 is not far from the limit of
the method: the argument needs `(9/4)^(1+ε) < 3`, that is `ε < 0.3548`.

With the upstream constant the same inequality gives an explicit threshold:
the ideal value holds for every `k ≥ 2^(2^113 + 6)`. That statement is proved in
Lean in `lean/MahlerWaring.lean`, with abc as a hypothesis of exactly the
upstream shape. Mahler's 1957 theorem gave finitely many exceptions with no
bound at all, because it used Ridout's theorem; the upstream file
`Theorems.mahler_waring` is also qualitative ("for all large `k`").

Three remarks from the formalisation. The constant 218 has slack: 205 would do,
since `(256/243)^204 < 41472 < (256/243)^205`. The proof does not need `g` to be
a power of 3, only `g | 3^k`. And it throws away the size of `g`: keeping it
gives `2^(3k) ≤ 1296 · K³ · (s/g)⁴ · (q+1)/g`, so any lower bound on
`gcd(3^k, 2^k − r)`, or any upper bound on `s` better than `s < q`, lowers the
threshold directly. The second of these is where Padé bounds on `‖(3/2)^k‖`
enter (strategy 2 below).

**Brocard.** From `1 + n! = m²`, `rad(n! · m²) ≤ 4^n · m`. abc at exponent 3/2
gives `m² ≤ K (4^n m)^(3/2)`, so `m ≤ K² · 64^n` and `n! < K⁴ · 4096^n`. With
`n! ≥ (n/3)^n` this fails once `n (log₂ n − log₂ 3 − 12) > 4 log₂ K`.

**Fermat.** `x^n + y^n = z^n` coprime gives `z^n ≤ K (xyz)² < K z⁶`. Grünert's
bound `x > n` gives `z ≥ n + 2`, so `(n − 6) log₂(n + 2) < log₂ K`.

## What the ladder says about strategy

1. Improving the general constant inside the double exponential does not move
   any rung. A rung is reached only by a change of kind: from `exp exp` to a
   polynomial in `1/ε`. See `STRATEGIES.md` §1 for why the double exponential is
   structural in the present proof and what would have to change.
2. The cheaper route is not to improve abc at all. Each rung concerns one
   special family of triples, and special families allow special constructions.
   For Waring the family is `3^k + s = (q+1) 2^k`, and the needed statement is
   `‖(3/2)^k‖ > (3/4)^k`. Padé approximation gives `‖(3/2)^k‖ > 0.5803^k`
   effectively for large `k` (Beukers 1981; Habsieger 2003; Zudilin 2007). The
   target is to move 0.5803 to 0.75. `STRATEGIES.md` §2 describes a concrete way
   to try this with the auxiliary-polynomial engine in `studies/stepanov`.
3. A rung can be turned around and used as a test of a claimed constant. Any
   claimed abc constant with `log₂ K` below a rung must survive the known search
   data for that problem.

*Kill:* an arithmetic slip in a derivation (the script recomputes the constants
`41472 = 6⁴ · 2⁵`, `256 = 2⁸`, `243 = 3⁵`, the two bounds on `log₂ 3`, and the
budgets, and tests the Waring condition directly for `k ≤ 4000`); or a wrong
search limit (the Waring limit was confirmed against the literature on
19 December 2026; the Brocard limit is from memory).

## Reproduce

    cd studies/post-abc-frontier-atlas
    sha256sum -c SHA256SUMS
    python3 -I -B ladder.py --check
    python3 -I -O -B ladder.py --check
    python3 -I -B -W error ladder.py --check

Each prints `PASS 20 checks; CERT.json matches`.
