# Ordinary Laver Inverse Limit and Second-Order Arithmetic

Self-contained exact CPU computation and pure-`Init` Lean 4.37.1 formalization of the ordinary Laver tables, their inverse limit, and selected parameter-free arithmetic predicates in that limit. A fuller interpretation is proposed in prose.

## What this study is

The ordinary Laver tables $A_m$ are finite left-distributive algebras of size $2^m$. Their inverse limit is a profinite left-distributive algebra in which every subset of $\mathbb{N}$ is coded by an element. The Lean certificate formalizes number, order, addition, membership, comprehension, rigidity and the braid law. Multiplication is not formalized: finite decoding through A16 and a prose reconstruction support the proposed fuller interpretation; the full source draft and the prose argument have not been independently verified.

## Key results

1. **Exhaustive finite verification.** The archived C-engine run reports all $78{,}536{,}544{,}840$ left-distributivity triples through $A_{12}$ (including all $4096^3$ at width 12), all $22{,}369{,}620$ ordered mask pairs through that width, and 100% arithmetic decoding through $A_{16}$. The Python LD verifier covers through A10, not A12.

2. **Compressed computation through $A_{32}$.** An interned block dictionary represents every row descriptor through width 32 with $12{,}756$ maximal masks. The period of ordinary row 1 is $16$ from width 9 through 32.

3. **Lean certificate.** `LaverInverseLimitCert.lean` (pure `Init`, zero dependencies) proves 159 theorems covering the finite construction, left distributivity, the absorption and shift formulas, the finite maximal-mask partition lemma, the inverse limit structure, constant-free definitions of number/order/addition/membership, full powerset comprehension, rigidity, and the Yang-Baxter equation. `lake build` exits 0 with 0 warnings. `leanchecker --fresh` exits 0 with 0 warnings. Independent review of the original head reports standard axioms only in 119 inspected theorems. The all-159 axiom transcript is not shipped and is not claimed as replayable evidence.

4. **Quantifier-rank and variable minima.** The prose argues for minimum variable names for number, order, addition, multiplication and membership are respectively 1, 2, 4, 4, 3. The uniform minimum quantifier ranks of addition and multiplication remain unresolved; the proposed intervals over all widths together are $[2,3]$ and $[2,5]$.

## Reproducing all checks

Requires Python 3.11+ (standard library only), GCC with C11, and `leanprover/lean4:v4.37.1` (`lean` / `lake` / `leanchecker`).

```bash
cd studies/ordinary-laver-inverse-limit-soa

# 1. Lean build + kernel replay (full axiom transcript not archived)
lake build
lake env leanchecker --fresh LaverInverseLimitCert

# 2. C11 engine compilation
gcc -O3 -std=c11 -Wall -Wextra -Werror -Wpedantic laver_engine.c -o laver_engine
gcc -O3 -std=c11 -Wall -Wextra -Werror -Wpedantic tower_extension.c -o tower32

# 3. Python verifiers, each in 3 modes (byte-identical output)
python3 -I -B verify_laver_limit.py
python3 -I -O -B verify_laver_limit.py
python3 -I -B -W error verify_laver_limit.py
# (repeat for verify_logic.py, verify_extended.py, verify_tower.py)

# 4. Full sealed replay (regenerates all certificates, compares byte-for-byte)
./reproduce.sh

# 5. Manifest check
sha256sum --check SHA256SUMS
```

## Files

| File | Role |
|---|---|
| `LaverInverseLimitCert.lean` | Pure-`Init` Lean 4.37.1 certificate, 159 theorems |
| `laver_engine.c` | C11 engine: exhaustive LD triples through $A_{12}$, compressed descriptors through $A_{28}$ |
| `tower_extension.c` | C11 interned block dictionary through $A_{32}$ |
| `verify_laver_limit.py` | Independent Python verifier: dense table rebuild, LD, composition, partition, membership |
| `verify_logic.py` | Quantifier-rank audits for addition (rank 3) and multiplication (rank 5) |
| `verify_extended.py` | Compressed oracle and second singletons-based decoder through $A_{16}$ |
| `verify_tower.py` | Interned dictionary audit through $A_{32}$ |
| `measured.py` | Resource receipt wrapper (address-space cap, RSS, wall time) |
| `reproduce.sh` | Full sealed replay: regenerate all data, compare byte-for-byte |
| `run_r4.sh` | Run any verifier in 3 Python modes, confirm byte-identical output |
| `cert/` | Binary certificates (dense tables $A_1$..$A_{12}$, row records, descriptor prefix, tower dictionary) |
| `receipts/` | Recorded stdout from all verification runs |
| `REPORT.md` | Full mathematical report |
| `SHA256SUMS` | SHA-256 manifest over all shipped files |
