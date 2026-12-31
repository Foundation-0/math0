# A(27,6,11) <= 65719

Every binary code of length 27, weight 11 and minimum Hamming distance 6
has at most 65719 words. The proof combines integer variance bounds for
counts on a single 8-subset and on a disjoint pair of 8-subsets.

The ordinary Delsarte linear program gives 66079. Kang, Kim and Toan
reduced it to 66078 in Theorem 22, the bound listed in Brouwer's table.
The combined bound improves that entry by 359. The single-set calculation
in this package gives 65756.
[Theorem 22](https://arxiv.org/pdf/1108.5104#page=6) ·
[Brouwer's table](https://aeb.win.tue.nl/codes/Andw.html)

## Files

- `MANUSCRIPT.md` proves the bound and gives the scope of each check.

- `verify_a27_6_11.py` verifies the Johnson kernel squares and
  orthogonality, the dual feasibility and moment identities, and the
  multiplier and exclusions. It compares recomputed canonical bytes
  with `a27_6_11_certificates.json`.

- `independent_checks.py` uses integer pairs and derives the eigenvalues,
  dual coefficients, moments and multiplier separately. It shares
  the parameters, the choice of dual support and the expected results,
  and reads neither the primary checker nor its output. It verifies the
  decisive inequality with cleared denominators.

- `mutate_a27_6_11.py` challenges the calculations with 55 mathematical
  mutants plus one bookkeeping mutant that changes only an internal
  counter. It also checks source lint, claim text and argument refusal,
  and tests that unexpected exceptions never count as semantic kills.

- `A27_6_11.lean` proves 15 theorems about the cleared integer core using
  kernel decide. It has no imports. `lean A27_6_11.lean` elaborates and
  kernel-checks the file; the fresh replay below re-checks every proof
  term in a new kernel environment without additional axioms.

- `run_r4.py` verifies interpreter parity, argument refusal and release
  text hygiene. It checks the canonical receipt and covers every file
  except the manifest itself in `SHA256SUMS.txt`.

- `probe_release.py` checks tampering refusal in a disposable copy of the
  sealed bundle. The copy is made owner-writable first, so the probe also
  runs from a read-only release tree.

## Run the checks

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B run_r4.py --check
python3 -I -O -B run_r4.py --check
python3 -I -B -W error run_r4.py --check
sha256sum -c SHA256SUMS.txt
python3 -I -B probe_release.py
lean A27_6_11.lean
```

The three computational scripts refuse all arguments with exit status 2.
The runner accepts check, write and help options. Its default and check
modes are read-only. To regenerate the certificate and seal, run
`python3 -I -B run_r4.py --write`.

`lean A27_6_11.lean` performs ordinary elaboration and kernel checking.
The fresh replay is a separate check: it replays every declaration in a
new kernel environment through Lean.Replay (tested with Lean 4.37.1 and
leanchecker). Run it from the bundle directory:

```sh
work=$(mktemp -d)
cp A27_6_11.lean "$work"/
cd "$work"
printf 'leanprover/lean4:v4.37.1' > lean-toolchain
printf 'name = "A27_6_11"\nversion = "0.1.0"\ndefaultTargets = ["A27_6_11"]\n\n[[lean_lib]]\nname = "A27_6_11"\n' > lakefile.toml
printf '{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "lakeDir": ".lake"}' > lake-manifest.json
lake build
lake env leanchecker --fresh A27_6_11
cd -
rm -rf "$work"
```

The replay exits 0 only when the fresh kernel accepts all 25 declarations,
including the 15 theorems, with no axiom dependencies.

## Result

At size 65720 the necessary variance inequality fails by
531063658125/1156. It fails at every size through 66079 and holds at
65719. The LP ceiling rules out all sizes above 66079.

The multiplier 19/68 uniquely minimizes the maximum ratio H at 800/86411.
The scan through denominator 160 finds 48 ties at 65719. The affine
endpoint check rules out a smaller bound from this condition for all real
multipliers in [0,1].
