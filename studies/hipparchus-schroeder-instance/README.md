# Hipparchus's number is an instance of the A281000 result

A sum that math0 has proved in Lean takes, at n = 8, the value 103,049. That is the number Plutarch reports from Hipparchus (2nd century BCE) for the compound propositions that can be made from ten simple ones. This study recomputes the link in exact whole-number arithmetic, and records what is and is not known about Plutarch's second number.

**Status: exact Python check, 3 December 2026. Claim label KNOWN (`N0`): nothing here is new. No Lean file is added and no listed result changes. Not reviewed by a person.**

## How to read this

- **Computed** means recomputed by `hipparchus_schroeder_verify.py`.
- **Source-checked** means read in the named source during the study this comes from, [hist0ria pull request 1](https://github.com/Foundation-0/hist0ria/pull/1). It was not read again here.
- Nothing on this page rests on memory alone. Where a source was not read, the line says so.

The program checks arithmetic only. The three transmitted figures are typed into it by hand.

## The instance

[`results/oeis-a281000`](../../results/oeis-a281000/README.md) states, with s the little Schröder numbers (OEIS A001003, s(0) = 1) and T(n,k) = C(2n+1,2k+1)·Cat(n−k):

> (1) for every n ≥ 0, Σ_{k=0..⌊n/2⌋} T(n-k,k) = s(n+1)

Computed, at n = 8:

| k | 0 | 1 | 2 | 3 | 4 | Sum |
|---|---|---|---|---|---|---|
| T(8−k, k) | 24,310 | 60,060 | 18,018 | 660 | 1 | **103,049** |

So the sum is s(9) = 103,049. The number s(m − 1) counts the ways to bracket a row of m letters, so s(9) counts the bracketings of ten letters.

Computed: six counts agree on 103,049.

| Count | What it does |
|---|---|
| The A281000 sum | Statement (1) at n = 8, with T exactly as that folder defines it |
| The Narayana sum | The definition of s that the folder's Lean statement uses |
| A three-term recurrence | (n+1)·s(n) = 3(2n−1)·s(n−1) − (n−2)·s(n−2) |
| An explicit list | Every bracketing of ten letters is generated and counted: 103,049 distinct ones |
| A forest count | Counts bracketings through ordered forests, with no closed formula |
| Polygon dissections | The Kirkman–Cayley numbers for an 11-sided polygon sum to 103,049; 4,862 of them are full triangulations |

Statement (1) is also recomputed for every n from 0 to 40. That is a re-check of instances. The proof is the Lean file `lean/Math0/Frontier/OEIS/A281000.lean`, which this study does not touch.

Source-checked: Plutarch gives the number in *On Stoic Self-Contradictions* 1047D. David Hough recognised it as a Schröder number in 1994 (Stanley 1997).

## The second number

Plutarch gives a second number, for propositions with a negation. Both passages transmit **310,952** (Source-checked).

The value proposed for it is half the sum of two neighbouring Schröder numbers, (103,049 + 518,859)/2 = **310,954** (Source-checked: Habsieger, Kazarian and Lando 1998, as cited by Acerbi 2003).

Computed: write a negation sign in front of ten letters and bracket the row of eleven in every possible way. There are 518,859 ways. In exactly 310,954 of them the group that starts with the negation sign has two members, the sign and the one thing it negates. The program visits all 518,859. A second route with no enumeration gives the same value. The wording of the rule is this study's; how Habsieger, Kazarian and Lando word it was not checked against their paper.

**The transmitted number is 2 short of the model. That mismatch is real and is not resolved here.** Two candidate explanations:

| Candidate | What it says | Standing |
|---|---|---|
| A | A copyist read the numeral letter for 4 as short for the word "two" | The published explanation (Netz, reported by Acerbi 2003; Source-checked). Computed: 310,954 is one numeral letter from 310,952, and none of ten other counting rules tried is. |
| B | The row written with no brackets was left out. Under the model it has two readings, "not (all ten)" and "(not the first), then the rest" | Computed: 310,954 − 2 = 310,952 exactly. Acerbi considers removing two cases and rejects it, on the ground that Stoic logic does not allow it (Source-checked). |

Neither is certified. Each explains one number, and nothing else in the text can test it.

Source-checked, on the text: both numbers are written out in words in the edition read (Perseus). The first number is 103,049 in *On Stoic Self-Contradictions* 1047D. The edition read prints 101,049 in *Table-Talk* 732F; 103,049 there is Hubert's restoration from the other passage. Computed: 101,049 is one numeral letter from 103,049.

## Limits

- This is a known connection. Stanley (1997) published the identification; the A281000 identity is math0's own Lean result. The only thing added is the exact check that the two meet at n = 8.
- The program does not check what Plutarch wrote or who explained it.
- The one-letter test models a number written in Greek alphabetic numerals, where each rank has its own letter and a zero has none. The edition read writes the numbers in words.
- No Lean formalisation of anything here. `catalog.json`, `CONTENTS.md`, `RESULTS.md` and `results/` are unchanged.

## Files

| File | What it is |
|---|---|
| `hipparchus_schroeder_verify.py` | The verifier. Python standard library, whole numbers only. |
| `test_hipparchus_schroeder.py` | Known answers, 26 must-fail controls and certificate controls. Prints nothing when everything passes. |
| `hipparchus_schroeder_certificate.json` | The verifier's results, with a SHA-256 of the payload. |

## Run it

```bash
cd studies/hipparchus-schroeder-instance
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 ${flags} hipparchus_schroeder_verify.py --check
  python3 ${flags} test_hipparchus_schroeder.py
done
```

The verifier recomputes everything, compares the result byte for byte with the certificate, and prints one line starting `PASS HIPPARCHUS_SCHROEDER`. It takes under a second. The tests take about five seconds.

## Sources

- Stanley, "Hipparchus, Plutarch, Schröder, and Hough", Amer. Math. Monthly 104 (1997): https://math.mit.edu/~rstan/papers/hip.pdf
- Habsieger, Kazarian and Lando, "On the second number of Plutarch", Amer. Math. Monthly 105 (1998). Not read; cited through Acerbi.
- Acerbi, "On the shoulders of Hipparchus", Arch. Hist. Exact Sci. 57 (2003): https://web.archive.org/web/20110721023220/http://stl.recherche.univ-lille3.fr/sitespersonnels/acerbi/acerbipub5.pdf
- Plutarch, Greek text (Perseus): https://raw.githubusercontent.com/PerseusDL/canonical-greekLit/master/data/tlg0007/tlg112/tlg0007.tlg112.perseus-grc2.xml and https://raw.githubusercontent.com/PerseusDL/canonical-greekLit/master/data/tlg0007/tlg136/tlg0007.tlg136.perseus-grc2.xml
- OEIS A001003 and A281000: https://oeis.org/A001003 and https://oeis.org/A281000
