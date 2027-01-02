# Circular Costas rigidity and Diwan Question 2 at `k=5`

## Results and attribution

The circular existence condition and Welch classification are prior art: Rubio and Torres, arXiv:2210.16661, Proposition 9, and Muratović-Ribić, Pott, Thomson and Wang, Theorem 3.4. No priority is claimed for those Golomb–Moreno circular Costas results. Diwan, arXiv:2407.01198, Question 2, p. 14, asks for a zero-sum cycle modulo `k` at minimum degree `k+1`.

This study's contributions are:

- A determinant moment proof classifying shorter injective maps on finite abelian groups and yielding Welch rigidity.
- An independent circular Costas enumeration through `p=23`, with zero non-Welch words.
- An exhaustive Diwan Question 2 certificate for `k=5`, every `n <= 10`, and the exact threshold `delta >= 6`: 71 types represent 64,971,795 labeled maximal complements at `n=10`, and every weighting has a zero-sum simple cycle modulo five.
- The exact formula `#PureEdgeStall(A) = (|A|-|A[2]|)(|A|-2|A[2]|)`, with the no-stall characterization checked across 117 finite abelian group types.
- An all-order structural theorem: a smallest counterexample at `delta >= 6` contains no `K_{5,5}`, even as a noninduced subgraph.

The arbitrary-order Diwan question and the unrestricted singly periodic Golomb–Taylor conjecture remain open here. Minimum-degree-five witnesses show sharpness only for the stated finite instances.

## File manifest

- `CIRCULAR_COSTAS_AND_DIWAN_K5_PROOF_AUDIT.md`: full proofs, enumeration-completeness arguments, and structural replacement argument.
- `COSTAS_CHARACTER_AND_DIWAN_N9_NOTES.md`: character checks and the independent `n <= 9` graph certificate.
- `verify_costas_and_diwan_k5_complete.py`: complete standard-library verifier, including order ten and 117 group types.
- `verify_costas_f2_and_diwan_k5.py`: independent character, projective-plane, and `n <= 9` checks with six mutation controls.
- `verify_periodic_costas_characters.py`: periodic Golomb/Lempel, collision-law, and character-barrier checks.
- `SHA256SUMS.txt`: source-file integrity manifest.

All verifiers use exact standard-library arithmetic, CPU execution only, no model weights, and no bare `assert` statements.

## Three-mode replay

Run from this directory. Each command must exit zero with empty stderr; the three stdout files for each script must be byte-identical.

```bash
tmp="$(mktemp -d)"
run_modes() {
  script="$1"
  stem="$2"
  python3 -I -B "$script" > "$tmp/$stem.ib.out" 2> "$tmp/$stem.ib.err"
  python3 -I -O -B "$script" > "$tmp/$stem.iob.out" 2> "$tmp/$stem.iob.err"
  python3 -I -B -W error "$script" > "$tmp/$stem.ibwe.out" 2> "$tmp/$stem.ibwe.err"
}
run_modes verify_costas_and_diwan_k5_complete.py complete
run_modes verify_costas_f2_and_diwan_k5.py character_n9
run_modes verify_periodic_costas_characters.py periodic
sha256sum "$tmp"/*.out
wc -c "$tmp"/*.err
cmp "$tmp/complete.ib.out" "$tmp/complete.iob.out"
cmp "$tmp/complete.ib.out" "$tmp/complete.ibwe.out"
cmp "$tmp/character_n9.ib.out" "$tmp/character_n9.iob.out"
cmp "$tmp/character_n9.ib.out" "$tmp/character_n9.ibwe.out"
cmp "$tmp/periodic.ib.out" "$tmp/periodic.iob.out"
cmp "$tmp/periodic.ib.out" "$tmp/periodic.ibwe.out"
rm -rf "$tmp"
```

Fresh stdout SHA-256 receipts (including the final newline):

| Verifier | `python3 -I -B` | `python3 -I -O -B` | `python3 -I -B -W error` | Stderr bytes |
|---|---|---|---|---:|
| Complete | `fdad933d824306f6270a1bf1df4f385254e27189bdb83d1c464e45aaff534aa8` | `fdad933d824306f6270a1bf1df4f385254e27189bdb83d1c464e45aaff534aa8` | `fdad933d824306f6270a1bf1df4f385254e27189bdb83d1c464e45aaff534aa8` | 0 / 0 / 0 |
| Character and `n <= 9` | `dc929f9fd390f2049f01541f4d1913b2a8e2e0f0c5e3375989e97cf37854f983` | `dc929f9fd390f2049f01541f4d1913b2a8e2e0f0c5e3375989e97cf37854f983` | `dc929f9fd390f2049f01541f4d1913b2a8e2e0f0c5e3375989e97cf37854f983` | 0 / 0 / 0 |
| Periodic characters | `33ba81dfdb94a6b4597cf92bd5f1fedd0bc78070d67052454451c6a60b62349b` | `33ba81dfdb94a6b4597cf92bd5f1fedd0bc78070d67052454451c6a60b62349b` | `33ba81dfdb94a6b4597cf92bd5f1fedd0bc78070d67052454451c6a60b62349b` | 0 / 0 / 0 |

Check source integrity with `sha256sum -c SHA256SUMS.txt`.
