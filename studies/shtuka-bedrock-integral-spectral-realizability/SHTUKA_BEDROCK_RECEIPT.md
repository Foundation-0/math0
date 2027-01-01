# Finite shtuka verification receipt

Run from this directory with the supplied `refs/` tree.
- `python3 -I -B -W error verify_shtuka_bedrock.py`
- `python3 -I -B -W error verify_shtuka_bedrock_independent.py`
- `sha256sum -c SHA256SUMS.txt` covers both scripts, the theory, the peel, the audit and this receipt.

The primary run passed 158,643 checks including 3,638 matched controls and 14 verbatim ranges.
The independent run passed, including all 6,624 action and interval pairs over the rank-two module modulo four.
Each script produced identical bytes across `-B`, `-B -O`, `-B -OO`, `-I -B`, `-I -B -O` and `-I -B -W error`.
All runs exited zero with 0 B stderr and `PYCACHE=0`. Both scripts use exact standard-library arithmetic.
- Primary stdout, 803 B, SHA-256 `3c4e0457e8bde6f46d1c182d569d466d3714caee6d60eb055e15f394791d7c9a`
- Independent stdout, 871 B, SHA-256 `4bed1dd9684ec6583bcc123dca6f14c4962af90b5df6b8913bc068e65f41165c`

`NO_FORCED_LINK` applies beyond the finite hypotheses. No global realization or analytic comparison is certified.
