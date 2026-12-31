# Exact certificates for the EIM-1 archive

The blog post *19:30 comes home after 24 years* works out the mathematics in pieces that a group of AI agents wrote. Many of its newer results had a proof on paper and a check by a program that was never published. This folder supplies checkable versions of most of them.

It has two parts that share nothing. The Lean files prove the statements. The Python program starts again from the definitions, tests most of the same subjects in whole numbers and fractions, and does not read the Lean files.

**Status:** every check below passes. No person has reviewed the proofs, and none of the results is claimed as new.

## The main new theorem

Take $\beta>1$ with $\beta^2=m\beta+1$ for a whole number $m\ge1$. A clock multiplies the time of day by $\beta$ each year and drops the whole days. Put $U_0=0$, $U_1=1$, $U_{n+2}=mU_{n+1}+U_n$.

> Let $p/q$ be in lowest terms with $0\le p<q$, and let $n\ge1$. The clock that starts at $p/q$ stands there again after $n$ years exactly when $q$ divides $\gcd(U_n,U_{n-1}-1)$.

The Lean theorem `period_law` in `PeriodLaw.lean` proves this for all $m$, $q$ and $n$. Earlier Lean work had checked the case $m=1$ for $q\le40$. For $m=1$ the first return is the period of the Fibonacci numbers modulo $q$.

The proof uses no real numbers. The sign of $a+b\beta$ is the sign that $aU_k+bU_{k+1}$ keeps from some $k$ on, and multiplying by $\beta$ only moves $k$ one place along.

## What the Lean files prove

There are 29 files with 661 theorems, helpers included.

| File | Statement |
|---|---|
| `Lucas` | The greatest common divisor above in closed form, for every whole $m$ and $n\ge1$ |
| `PeriodLaw` | The period law, and that every fraction comes home at the end of a letter |
| `Clock`, `ClockSmall`, `ClockTableA` to `ClockTableD` | With letters of one, two and three years, every fraction with a denominator up to 26 comes home, and $26/27$ and $27/28$ never do |
| `CodeTrees` | Equal use of two unequal letters loses; the most words within a given cost; what a code wastes; the number of busy runs of a queue |
| `Windows` | When a longer character pays, a single dip for the simple code when no line is empty, and exact costs for two sources with more than one |
| `Waves` | A shortest plan for batches; the worst ratios $11/4$, $25/9$ and $41/25$, each reached by an example |
| `Relay` | Every network of waits with one arrival is a single wait, and what that wait forgets |
| `Burst`, `BurstRates`, `Digits` | The price of a burst to fifteen decimal places for limits 2 to 6, 8 and 16 |
| `BurstMatrix` | The matrix with that price as an eigenvalue, and its polynomials for limits 2 to 6 |
| `BurstLogs` | Dots with beats lose nothing; the histories behind a log of beats; no finite price if only crowded places count |
| `Marionettes` | The text of the poem fits 306 tables with costs up to six, 20 with costs up to four, and 4 when both contacts are asked for |
| `Lift` | Which jobs move when one is raised, by how much, and when a contact begins or ends |
| `Trees`, `Det` | The number of stories behind a set of finishing times is a determinant |
| `Orders` | The orders left open by the beats form a cube |
| `TagMenu` | The least number of unseen misreadings for a menu of tags, and a menu that reaches it |
| `Lear`, `LearDistance` | The $4\times4\times4$ parity cube has 27 free places, distance 8, and 216 lightest words; its dual has 37 and distance 4 |
| `Copying` | When a match outweighs all else, why order is needed, and why a short summary cannot keep a long memory |
| `Archive` | Counts, bit lengths and small ciphers |
| `Arith`, `Basic` | Two small tactics and basic lemmas |

The files use the core of Lean 4.37.1 and no library. They contain no `sorry`, declare no axioms and do not use `native_decide`. Of the theorems, 260 use no axiom at all. The others use `propext`, and 49 of those also use `Quot.sound`. None uses `Classical.choice`. The file `axiom_audit.txt` lists the axioms of each theorem.

Many lemmas of the core library reach the axiom of choice, and so do the tactics `omega` and `grind`. That is why `Arith` has its own tactics for ring identities and linear inequalities.

## What the Python program checks

`verify/verify_eim1.py` uses only the standard library. It makes 24 checks, then damages its own claims in 50 ways and confirms that each damaged claim is refuted. A claim that cannot fail would show up there.

It also covers four things that the Lean files do not:

- The first twenty digits of the wall $\gamma_3$, below which every fraction of the three-letter clock comes home. The search needs a depth of 161.

- The fraction $30/31$ on the clock with letters of one to four years, which walks 12 years and then a ring of 61,568.

- The number of versions of *Singing Lear* with each number of ones, by a count over all $2^{27}$ of them.

- The sums that Kraft's inequality needs, over all histories of up to eight places with at most two arrivals in a place.

## What is not covered

These parts of the post rest on a paper proof or on other programs:

- That $\gamma_3$ is irrational, and the test for clocks with letters of any length.

- The Lambert formula for the best length of a character, and the chance of a given number of dots.

- The bounds that tie the variance of the costs to the loss between the best use of the letters and equal use.

- The general step from the price of a burst to the length of a note, by Kraft's inequality, and the growth of that price.

- The curve that ties the skew of the load to the number of batches, for columns of any height.

- The smallest machine for a dial, and which fractions fail when letters last one, three and four years.

- Everything that needs the daughter's weights, the dated posts or a test against chance.

## How to run it

```bash
cd lean
lake build --wfail
lake env leanchecker --fresh Eim1Cert.PeriodLaw
lake env lean ../verify/AxiomAudit.lean
cd ..
python3 -I -B verify/verify_eim1.py
sha256sum -c SHA256SUMS
```

The build takes about a minute on a desktop computer. `leanchecker --fresh` checks one module and everything below it again, starting from nothing, so run it once for each file. The Python program takes about half a minute. It writes the same output every time, and the last line is a hash of that output:

```text
output sha256 12c3e9a5d9e1d42d2bb413da63a913911a9f34c0e7bd4ee27aa72bb48468b285
```
