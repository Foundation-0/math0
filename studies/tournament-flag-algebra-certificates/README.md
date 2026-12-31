# Exact-rational flag-algebra certificates for small tournaments

Twelve JSON certificates prove exact upper and lower bounds on inducibility densities of small tournaments, plus one graph control and one triple-system control. Every bound is a rational number checked by integer arithmetic alone.

Four programs verify the certificates, re-derive them without shared code, mutate them and probe their boundaries. No floating point enters any proof.

**Main result.** $I(G_3) = 7/64$ for the seven-vertex pivot tournament $G_3$ of [Sikora and Kuc](https://arxiv.org/pdf/2612.14000v3), halving the previous $7/32$ upper bound.

Equality holds on precisely the ten locally transitive 7-tournaments, and every asymptotically extremal sequence converges to the carousel limit by [Coregliano, Lemma 3.2](https://arxiv.org/pdf/1503.04124v2#page=13). The [report](REPORT.md) gives the proof architecture; the [prior-art ledger](PRIOR_ART.md) records the comparisons.

## The twelve certificates

For a pattern family $H$, $I(H)$ is the largest limiting probability that a uniform random subset of the host induces a member of $H$. Lower endpoints are exact witness constructions; upper endpoints are exact certificate values. Decimals are rounded up at nine places.

Tags: N2 marks a strict gain over the strongest rigorous comparison located, N1 the first exact certificate at a previously numerical threshold, N0 sharp controls and conservative bounds.

| Certificate | Target | Lower $L$ | Upper $U$ | $U$ decimal | Tight | Tag |
|---|---|---|---|---|---:|---|
| [G3](certificates/G3.json) | pivot tournament, order 7 | $7/64$ | $7/64$ | 0.109375000 | 10 | N2 |
| [E7](certificates/E7.json) | equal in-degree parity, order 7 | $L_7$ | $29677956948497/1008000000000000$ | 0.029442418 | 0 | N2 |
| [P7](certificates/P7.json) | Paley tournament, order 7 | $5/817$ | $30844564081627/5040000000000000$ | 0.006119954 | 0 | N2 |
| [other7](certificates/other7.json) | third regular tournament, order 7 | $5/817$ | $3710977427979/560000000000000$ | 0.006626746 | 0 | N2 |
| [E5](certificates/E5.json) | equal in-degree parity, order 5 | $L_5$ | $493500608922449/5040000000000000$ | 0.097916788 | 0 | N1 |
| [sandwich](certificates/sandwich.json) | source over $C_3$ over sink | $L_S$ | $92820251231759/1008000000000000$ | 0.092083583 | 0 | N0 |
| [twotop](certificates/twotop.json) | two vertices over $C_3$ | $L_T$ | $652060840317319/5040000000000000$ | 0.129377151 | 0 | N0 |
| [cone](certificates/cone.json) | source over $R_4$ | $L_D$ | $1037171102205593/5040000000000000$ | 0.205787918 | 0 | N0 |
| [Reg7](certificates/Reg7.json) | all regular types, order 7 | $1/64$ | $1/64$ | 0.015625000 | 26 | N0 |
| [C3](certificates/C3.json) | cyclic triangle | $1/4$ | $1/4$ | 0.250000000 | 2 | N0 |
| [Mantel](certificates/Mantel.json) | edge in triangle-free graphs | $1/2$ | $1/2$ | 0.500000000 | 2 | N0 |
| [two_triples](certificates/two_triples.json) | exactly two triples on four vertices | $3/4$ | $3/4$ | 0.750000000 | 3 | N0 |

The five long lower witnesses, exact:

| Witness | Value | Decimal |
|---|---|---|
| $L_5$ | $12529952703340036510511/128000000000000000000000$ | 0.097890255495 |
| $L_7$ | $56108202426326324953064665589091669/3200000000000000000000000000000000000$ | 0.017533813258 |
| $L_S$ | $11781140603512632422150921/128000000000000000000000000$ | 0.092040160965 |
| $L_T$ | $369040361812831384245/2852440135683721049728$ | 0.129377075156 |
| $L_D$ | $32010290058005404885595/156250067313584594045762$ | 0.204865768114 |

Here $C_3$ is the cyclic triangle and $R_4$ the unique strong four-vertex tournament. An arrow between parts means every arc goes from the earlier part to the later one.

## Reproduce

Python 3 with the standard library only. No solver, network access or downloaded tables are needed.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_flag_algebras.py
python3 -I -B independent_flag_algebras_recheck.py
python3 -I -B mutate_flag_algebras.py
python3 -I -B check_boundaries.py
```

Each program also runs under `python3 -I -O -B` and `python3 -I -B -W error` with byte-identical stdout and empty stderr; the digests are in [parity.txt](parity.txt).

A correct run prints 12/12 certificates passing in both checkers, 1547/1547 mutants killed and 97/97 boundary tests as expected.

Transcripts: [verification.txt](verification.txt), [independent_recheck.txt](independent_recheck.txt), [mutation_audit.txt](mutation_audit.txt), [boundary_audit.txt](boundary_audit.txt).

## Files

- `certificates/`: the twelve JSON certificates.
- `verify_flag_algebras.py`: standalone exact checker
- `independent_flag_algebras_recheck.py`: independent recheck, no shared code
- `mutate_flag_algebras.py`: mutation suite.
- `check_boundaries.py`: 97 boundary tests.
- `generate_flag_algebras.py`: numerical search, outside verification.
- `audit_flag_algebras.sh`: three-mode driver.
- `SHA256SUMS`: file manifest.

The four checkers need only the Python standard library. The generator needs NumPy and SciPy.
