# Generic rigidity of complete multipartite graphs (Jung-Lew problem 3657)

This study decides which complete multipartite graphs $K_{n_1,\dots,n_k}$ are generically rigid in dimension $d$, for every $2\le d\le 8$, every number of parts $k$ and every part size. A framework is rigid when no motion of its joints preserves all bar lengths except the rigid motions of the whole space.

Jung and Lew left the case $k\ge3$ open; this package answers it completely through dimension 8 and certifies exact obstructions in dimensions 9 to 13. The original question is [issue 3657](https://github.com/1337isnot1337/solved-conjectures/issues/3657) on solved-conjectures.

## Results

- **Complete classification for $2\le d\le 8$.** After coning away singleton parts, rigidity is decided by the Maxwell count, every pairwise condition, and one exception. All $91{,}977$ window tuples are decided by exact certificates: $91{,}648$ rigid, $329$ flexible.

- The unique reduced exception is $K_{10,6,4}$ at $d=8$, whose exact rational rank is $123$ against the target $124$.

- **Dimension 9.** The reduced window has exactly four exceptions to Maxwell plus pairs: $K_{12,6,5}$, $K_{13,6,5}$, $K_{14,7,4}$, $K_{15,7,4}$. With singleton parts allowed, $K_{10,6,4,1}$ is a smaller inherited example (exact rank $143$ against $144$).

- **Dimensions 10 to 12.** $K_{15,7,5}$, $K_{13,7,7}$, $K_{21,8,6}$ and $K_{15,6,6,2}$ pass Maxwell and every pair condition yet are flexible, so the $d\le8$ formula does not extend verbatim.

- **Dimension 13.** $K_{17,7,4,4}$ passes every pair condition, has no overlap obstruction and is not Maxwell-tight, yet the split $17+15$ forces $3$ independent stresses against a surplus of $2$; its exact rational rank is $324$ against $325$. Pairwise, overlap and tight-split conditions are jointly insufficient.

- The general criterion for $d\ge10$ remains unresolved; this study does not claim it.

## Files

| File | Content |
|---|---|
| `REPORT.md` | Full proofs, prior-art comparison, novelty accounting and verification receipt |
| `verify_jung_lew_3657.py` | Exact classification check for $2\le d\le8$ (Gale witnesses mod $2^{61}-1$, overlap certificates, closed-formula agreement) |
| `independent_recheck.py` | Independent re-derivation (primal rank mod $2^{31}-1$, coning and pair route); shares no code with the verifier |
| `verify_extensions.py` | Exact rational ranks for the four $d=9$ exceptions, $K_{10,6,4,1}$, $K_{10,6,4}$ and $K_{17,7,4,4}$ at $d=13$ |
| `mutate_jung_lew_3657.py` | Adversarial mutation harness over the verifier and the recheck |
| `R4_PARITY.json` | Receipt of the 3-mode parity runs (exit codes, stderr bytes, stdout hashes) |
| `SHA256SUMS.txt` | SHA-256 manifest of every shipped file |

## Reproduce the checks

Run these commands in a copy of this directory. The programs use only the Python standard library, with integer and exact rational arithmetic throughout.

```bash
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS.txt
for program in verify_jung_lew_3657.py independent_recheck.py verify_extensions.py mutate_jung_lew_3657.py
do
  python3 -I -B "$program"
  python3 -I -O -B "$program"
  python3 -I -B -W error "$program"
done
python3 -I -B verify_jung_lew_3657.py --dmax 2
```

Each program prints a final `PASS` line and exits $0$. The three runs of each program must produce byte-identical output with empty stderr; `R4_PARITY.json` records the hashes. The mutation harness must report $30/30$ mutants killed. All scripts contain zero bare `assert` statements and zero floating-point literals.

## Verification summary

| Script | Key result |
|---|---|
| `verify_jung_lew_3657.py` | 1348 checks, 0 failures, classification-table digest `29d85b31...03703` |
| `independent_recheck.py` | 3803 checks, 0 problems, 76 primal witnesses |
| `verify_extensions.py` | 74 checks, 0 failures; exact ranks $160, 170, 178, 188$ ($d=9$), $123, 143$ (inherited), $324$ ($d=13$) |
| `mutate_jung_lew_3657.py` | 30/30 mutants killed, 0 survivors, 0 crashes |

The two classification scripts share no code: different primes, enumeration orders, certificate types and formula implementations. Flexibility always comes from a structural argument (Maxwell count, pair condition, overlap bound or split stress), never from rank loss at a sample point. Full details and the parity receipt are in `REPORT.md`.
