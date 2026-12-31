# Hodge-Grothendieck frontier

The [manuscript](MANUSCRIPT.md) gives the statements, proofs and cited inputs. The [study report](STUDY_REPORT.md) summarises the exact computations and open questions.

Read the [source map](MANUSCRIPT.md#source-map-and-relation-to-preceding-results) before using the results. The nef-arc obstruction already appears in [#531](https://github.com/Foundation-0/math0/blob/a56f8f2c37e3de350450836a1ba0194efe8df92e/studies/hodge-motives-corpus-bridge/MANUSCRIPT.md); this bundle provides a restatement and finite checks, not a new geometric extension.

Use Python 3 with the standard library. From this directory, run

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
```

The runner hashes the sealed files first, then recomputes the exact certificate in memory. Check mode compares the active interpreter mode with its sealed record. Seal mode runs the verifier, companions, oracle and mutation tests in all three modes and compares their output.

The complete computation includes exact Jacobian interpolation (two copies, in `rank_strike3.py` and `vector1_positivity.py`), finite collision searches and stabilizer ranks at two primes.

For a focused check, run `python3 -I -B verify_hg_frontier.py --group v3_truthtable`. To reseal a deliberate revision, run `python3 -I -B run_r4.py --write --jobs 2`.
