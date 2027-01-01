# SKI conservation cube and differential rings over Z/p^2Z

This bundle classifies which weak combinator bases terminate and which can return to a starting tree, and it counts the maps over the ring $\mathbb Z/p^2\mathbb Z$ that admit a first-order derivative. Every finite claim is checked by two Python programs that share no code, plus a mutation suite. The general proofs are in [MANUSCRIPT.md](MANUSCRIPT.md).

## Headline results

| Question | Answer |
|---|---|
| Which cube vertices terminate | Exactly the four with no duplication ($W$ and $S$ absent) |
| Literal leaf order under copying | Fails: $W f(a\,b)\to f(a\,b)(a\,b)$ has frontier $f\,a\,b\,a\,b$ |
| Smallest loop in $W$, $BW$, $BCW$ | Three leaves: $WWW$ returns in one step |
| $SK$ divergence threshold | Seven leaves; exactly 2 of 16,896 seven-leaf trees diverge |
| $SK$ return threshold | Nine leaves; all 109,824 eight-leaf trees are excluded from return |
| Pure-$S$ trees | No return at any size; all 429 eight-leaf trees checked directly |
| Polynomial vs Taylor maps over $\mathbb Z/p^2\mathbb Z$ | Equal for every prime and arity; $p^{(n+2)p^n}$ maps |
| Does the formal derivative descend | No; the residue gradient does |
| Carry-free sums on Teichmüller inputs | Only zero or one Teichmüller-scaled coordinate: $1+s(p-1)$ tuples |

## Reproduce

Run with Python 3 and the standard library only.

```sh
export PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_ski_diff_rings.py
python3 -I -O -B verify_ski_diff_rings.py
python3 -I -B -W error verify_ski_diff_rings.py
python3 -I -B independent_oracle.py
python3 -I -B mutate_ski_diff_rings.py
```

Each program prints `OK` and exits zero only after every check passes. Any failure raises `RuntimeError` instead of using `assert`, so every check stays active under `-O`. Stdout is byte-identical across the three interpreter modes and stderr stays empty.

## Finite checks

| Check | Result |
|---|---|
| Conservation cube | 8 vertices, 64 subsets, row counts 4, 4, 4, 20, 4, 4, 4, 20 |
| Affine subbases | 15 nonempty subbases of $IBCK$, sharp step bounds through size 7 |
| Pure-$S$ direct check | 626 trees of sizes 1 to 8, 286 size-preserving steps, acyclic, deltas $2-\lvert x\rvert$ and $-\lvert x\rvert$ exact |
| Right-edge counterexamples | $S(SS)SS$ has delta $0$ and $S(S(SS)S)SS$ has delta $-2$, against the claim $\lvert y\rvert+2=3$ |
| $SK$ census | $2^n\mathrm{Cat}_{n-1}$ trees to eight leaves; 78,654 distinct trees in the height DAG |
| Seven leaves | 16,894 strongly normalising, max height 42, divergent pair $SSS(SS)SS$ and $S(SS)SSSS$ |
| Eight leaves | 429 pure-$S$ direct, 109,374 head-finite, 21 grammar certificates |
| Nine leaves | $ZZZ$ with $Z=SSK$ returns in three steps; no one-step fixed tree at any size |
| Ring $\mathbb Z/4\mathbb Z$ unary | 256 maps, 64 congruent = 64 Taylor = 64 polynomial, 192 fail congruence, 4,096 jet pairs |
| Ring counts | Six $(p,n)$ rows; unit and valuation-one factor counts match the factorial count |
| Legendre valuations | $v_p(\alpha!)=\lfloor\alpha/p\rfloor$ for $\alpha<p^2$; entries of valuation $\ge2$ vanish mod $p^2$ and contribute zero; total $2m+nm$ confirmed |
| Witt carry | Six $(p,s)$ cases; carry-free counts $1+s(p-1)$ match exhaustive search |
| Mutations | 13 of 13 killed under both `-I -B` and `-I -O -B`; 0 crashes counted as kills, 0 survivors |

## Files

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Definitions, classifications and general proofs |
| `verify_ski_diff_rings.py` | Primary finite verifier |
| `independent_oracle.py` | Independent checker, no shared code |
| `mutate_ski_diff_rings.py` | Mutation suite for the primary verifier |
| `SHA256SUMS.txt` | Integrity manifest for the bundle |

## Scope and status

Every census claim is a finite, exhaustive computation over closed trees or finite rings. The unbounded statements are proved in the manuscript; the programs check finite certificates and are not proof assistants. The finite parts are machine-checked by two independent programs and a mutation suite. The general proofs are written but not formally verified, and the study has not been peer reviewed.
