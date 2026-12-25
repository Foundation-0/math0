# Three bounds for effective $abc$

The three proposed multipliers are strictly ordered at every reciprocal
increment $1/n$, for $n\ge1$. There is a further step between the multiplier
in the four-storey statement and the maximum in the six-storey paper. Taking
the four-storey inequality at $1/(2n)$ suffices to recover that maximum
at $1/n$.

This is a comparison of statements. [The Lean proofs](lean/AlpogeOaiTowerBridge.lean)
establish the inequalities between constants and the implications with
their hypotheses explicit. They leave the underlying $abc$ inequalities open.

**Novelty label: N0.** The ordering of the three towers is new bookkeeping
on public statements. No proof of any $abc$ inequality is claimed or supplied.

**Source statements (#97).** The links labelled "Alpöge" point into the
`statements_only/` directory at commit `2e8a9f6a9c2e280b448530402d148d9451bfcdba`,
the head of #97. That commit and `statements_only/` are in this branch's
history (the branch merges #97), so the links resolve once this branch is on
main, whichever of the two PRs merges first. The 41 files are byte-identical to
the archive `https://alpo.ge/statements_only.tar.gz`, SHA-256
`8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`. They are
the author's public release, redistributed unchanged by decision of the
repository owner (2026-12-19). The Apache-2.0 licence of this repository does
not apply to them; see `statements_only/README.md`.

## What changes when the increment is fixed?

Write $B_0(t)=t$ and $B_{j+1}(t)=2^{B_j(t)}$. The four-storey expression is

$$
F(m)=3^{2^{(2^{(2^m)^{50}})^3}}
    =3^{2^{2^{3\cdot 2^{50m}}}}.
$$

| Source | Parameter at $1/n$ | Multiplier |
|---|---|---|
| [Alpöge, 7 December][three] | The file uses $1/(j+1)$, so $j=n-1$ | $B_3(12(n-1)+90)$ |
| [Comparator, 12 December][four] | $\eta=\delta/(1+2\delta)=1/(n+2)$ | $F(64000(n+2))$ |
| [Manuscript, main theorem][six] | $N=1+\lceil1/\varepsilon\rceil=n+1$ | $B_6(10^{15}(n+1))$ |

At $n=1$ the first top is **90**. It becomes **102** if we use the
same index in each formula. Lean proves both the table's ordering
(`source_dominance`) and the normalised comparison
$B_3(12n+90)<F(64000n)<B_6(10^{15}n)$ (`normalised_dominance`).
For any positive rational $\delta$, [the Python calculation](towers.py)
takes the ceiling of $64000/\eta$ exactly.

The useful estimate is $B_4(50m)<F(m)\le B_4(50m+2)$. For the upper
bound, replacing the outer 3 by 4 doubles its binary exponent. The
inequality $3u+1\le4u$ for $u=2^{50m}$ absorbs that change two layers
further in. Ordinary monotonicity and $x<2^x$ finish the comparisons.

Let $R=\operatorname{rad}(abc)$ and put $K=F(64000(2n+2))$.
Assume $c^{2n}\le K^{2n}R^{2n+1}$. If $R\ge K^{2n}$ we obtain
$c^n\le R^{n+1}$. Otherwise $c\le K^{2n+2}<B_6(10^{15}(n+1))$.
The Lean theorems `paper_maximum` and `three_to_paper` give the two routes
to this disjunction. At a common increment the smaller multiplier gives a
stronger numerical bound. The [least multiplier and primitive recursive
maximisers][optimum] require further arguments.

## Comparing towers without evaluating them

`Tower(b,h,t,m)` has outer base 2 or 3 and height 2 through 6. Begin at
$t\ge0$, apply $h-1$ binary exponentiations and multiply just the first
result by $m\in\{1,3\}$. Raise $b$ to the result. At height two require
$m=1$. The four-storey cutoff is therefore `Tower(3, 4, 50*m, 3)` for
the argument $m$ of $F$ above.

Every value has the form $b^{2^x}$. Its exact integer comparison key is
$(x,b)$, since

$$
2^{2^x}\le b^{2^x}<2^{2^{x+1}}.
$$

Thus $x=\lfloor\log_2\log_2 T\rfloor$. At the first source index it is
already $2^{90}$ for the smallest bound. In general, $B_k(t)$ has key
$(B_{k-2}(t),2)$ for $k\ge2$. Height alone can mislead. For example
$B_2(5)>B_3(2)$ and $B_2(4)=B_3(2)$.

The comparator removes common binary powers. A factor of 3 lies strictly
between one and two extra bits. Against a finite integer the comparison
recurses on its binary length, retaining the exact power-of-two tie.
The tests include 1,936 pairs small enough for direct evaluation.

The negative control evaluates the three normalised expressions at one.
On binary64 the C library returns positive infinity three times, so both
strict comparisons fail. Python catches overflow to reproduce this result.
Modulo $2^{64}$ the residues are **0, 1, 0**. The middle exponent is a
multiple of $2^{63}$ and the other bases are even. The second comparison
therefore reverses. Lean also checks the inversion at $2^{63},2^{64}$.

## What the 41 files say

[The ledger](data/ledger.tsv) maps 41 files and 41 open proof slots to
[the release inventory](data/taxonomy.tsv). Of the 25 files with a related
challenge, 22 retain unresolved differences. [The source audit](LEDGER.md)
explains the other three comparisons, the pairing-polynomial naming issue,
the missing archive pins and the verification scope of the packaging PR.

The distinction is easiest to see for Artin functions. Entireness rules out
poles everywhere. The other condition requires both analyticity and
nonvanishing in the open strip off the critical line. An entire function
can vanish there. The strict comparison concerns pole exclusion alone.

The seven vertices in the order check describe these implications.

* As upper bounds on a common value, the three multipliers give
  $3\to4\to6$, with the numbers denoting storeys.
* On the indicated part of the strip, entireness implies absence of poles.
  Regularity as defined in the challenge implies both absence of poles and
  absence of zeros.

The Python checker enumerates all eight Boolean assignments to analyticity
inside the region, analyticity elsewhere and nonvanishing inside. For the
multipliers it uses the four possible positions of the common value.
Proper inclusion of truth sets gives the strict order within each domain.
The C checker closes the proposed cover relation and rejects cycles,
missing implications and redundant edges. None of these tests decides
entailment between arbitrary Lean statements.

## From a triple to a curve

For $a+b=c$ and $\gcd(a,b)=1$ take $y^2=x(x-a)(x+b)$. The root separations
give $\Delta=16(abc)^2\le c^6$. Write $D$ for the minimal discriminant and
$N$ for the conductor. The [local calculation at 2][local] gives $D\le\Delta$
and $R\le 2N$. Thus $c^n\le K^n R^{n+1}$ implies

$$
D^n\le K^{6n}(2N)^{6(n+1)}.
$$

Lean proves this implication in `szpiro_transfer`. The local reduction
table is an input. Python computes the exponent at 2 from residues and C
reconstructs it from the component count. For $1+3$ and $3+1$ the same
discriminant 2,304 gives conductors 24 and 48 respectively. For the second
row below, minimising removes a factor of $2^{12}$.

The examples follow [Nitaj's Table I][table]. Quality is a ratio of
logarithms, generally irrational. Each endpoint is checked by raising
integers to the cleared exponents. The final column is rational.

| Row | $c$ | $R$ | Open interval for quality | $N$ | $D/N^6$ |
|---|---:|---:|---|---:|---|
| 1, Reyssat | 6,436,343 | 15,042 | $(1.6299,1.6300)$ | 240,672 | $1338470827929/2368240957259776$ |
| 2, de Weger | 48,234,496 | 53,130 | $(1.6259,1.6260)$ | 53,130 | $4194304000000/304746849$ |
| 5, de Weger | 4,375 | 210 | $(1.5678,1.5679)$ | 3,360 | $164025/40282095616$ |
| 9, Nitaj | 5,980,305,573 | 2,526,810 | $(1.5269,1.5270)$ | 20,214,480 | $180362616387244813348352557056/1994736673125625$ |

In particular $2+3^{10}\cdot109=23^5$ and $(23^5)^{10}>15042^{16}$.
For each fixed $c$, [the control](arithmetic.py) draws 64 other distinct
coprime splits using SHA-256 of the sum and a counter. Of 256 controls,
199 have quality at most $1/2$, 53 lie in $(1/2,2/3]$ and 4 in $(2/3,4/5]$.
All four selected examples exceed $3/2$. The selection favours high quality,
so these counts describe the sample only.

## Denominators

For $\sqrt[3]{2}$, Voutier's estimate first beats $q^{-5/2}$ at
$q=830629362$. The inequality for the actual approximation error already
holds for every $q\ge5$. The [crossover calculation](CROSSOVER.md) closes
the gap by checking continued fractions. For $\sqrt[3]{17}$ it gives the
sharp threshold **122,466** for $q^{-7/3}$. Classical Roth supplies no
effective threshold.

At increment $1/6$ the comparison with a specific consequence of an assumed
$abc$ multiplier $K$ gives an exact tie at $q=2^{140}K^{40}$ for Bennett's
bound. The direct estimates win by over $10^{30}$ decimal orders throughout
$1\le q\le10^{10^{30}}$. This comparison concerns the uniform multiplier.
The paper's maximum can do better once the height clears its threshold.

## Reproduce

Use Python 3.11 or later, GCC with 128-bit integers, GNU time and Lean 4.36.0
with `leanchecker`. Run from this directory in the repository. The Padé
checks read [the existing study](../stepanov/) next door.

```sh
./check.sh
python3 -I -B verify.py > verification.json
```

The first command runs three isolated Python modes, both C builds and the
named fresh Lean check in a temporary directory. It checks [the hashes](data/SHA256SUMS),
compares every axiom report with the theorem list and enforces 250 MiB
for each Lean process. It prints the C throughput without enforcing a floor. Set `TIME_BIN` to point to GNU time if needed. The path-scoped workflow
`.github/workflows/alpoge-oai-tower-fidelity-bridge-ci.yml` runs `check.sh` on pull requests.
The second command saves the full report. Two further checks are optional.

```sh
python3 -I -B ledger.py --audit  # recheck the remote sources
python3 -I -B arithmetic.py      # compare 2,523 ordered curves with PARI/GP
```

The [C reader](src/alpoge_oai_tower_cert.c) and Python agree byte for byte
on 48,293 valid records and 391 distinct rejected variants. These include
a missing prime, changed conductor exponent, altered discriminant, cycle,
inverted height, collapsed floating comparison and off-by-one crossings.
[The record format](FORMAT.md) gives the exact domains and benchmark mix.

[three]: https://github.com/Foundation-0/math0/blob/2e8a9f6a9c2e280b448530402d148d9451bfcdba/statements_only/AbcInequalityRationals.lean#L28-L40
[four]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean#L16-L31
[six]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L125-L136
[optimum]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean#L74-L104
[local]: https://github.com/Foundation-0/math0/blob/9773aae747c4e0829056ba8ac6d8d20f198b7d20/certs/number-theory/diophantine/docs/abc.md#the-local-calculation
[table]: https://nitaj.users.lmno.cnrs.fr/abc.html
