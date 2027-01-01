#!/usr/bin/env python3
"""
verify_spec_families.py: exact verification of every parametric family and
modular obstruction claimed in COMPOSITE_BASE_DIGIT_SUM_REPORT.md.

stdlib only; exact int arithmetic; zero floats; no bare asserts.
Exit code 0 iff all checks pass.
"""
import sys

NCHECK = 0
NPASS = 0
NFAIL = 0

def check(cond, cid, desc):
    global NCHECK, NPASS, NFAIL
    NCHECK += 1
    if cond:
        NPASS += 1
        print("[PASS] %s %s" % (cid, desc))
    else:
        NFAIL += 1
        print("[FAIL] %s %s" % (cid, desc))

def ds(N, b):
    s = 0
    while N:
        N, r = divmod(N, b)
        s += r
    return s

BASES = (6, 10, 12, 14, 15, 18, 20, 24, 30, 36)
cid = 0

def fam(name, ok):
    global cid
    cid += 1
    check(ok, "F%02d" % cid, name)

# --- universal k=2, s=4 families (carry-free: 2 < b and 4 < b) ---
for b in BASES:
    fam("b=%d n=2*b^j, k=2, s=4 (j=0..4)" % b,
        all(ds((2 * b ** j) ** 2, b) == 4 for j in range(5)))
    fam("b=%d n=(b^m+1)*b^j, k=2, s=4 (m=1..5, j=0..2)" % b,
        all(ds(((b ** m + 1) * b ** j) ** 2, b) == 4 for m in range(1, 6) for j in range(3)))
    fam("b=%d n=(b^a+b^c), k=2, s=4 (a=1..6, c<a)" % b,
        all(ds((b ** a + b ** c) ** 2, b) == 4 for a in range(1, 7) for c in range(a)))

# --- base-specific k=2, s=4 extras ---
fam("b=12 n=42*12^j, k=2, s=4", all(ds((42 * 12 ** j) ** 2, 12) == 4 for j in range(5)))
fam("b=15 n=26*15^j, k=2, s=4", all(ds((26 * 15 ** j) ** 2, 15) == 4 for j in range(5)))
fam("b=6 n=3*6^j, k=2, s=4", all(ds((3 * 6 ** j) ** 2, 6) == 4 for j in range(5)))
fam("b=36 n=12*36^j, k=2, s=4", all(ds((12 * 36 ** j) ** 2, 36) == 4 for j in range(5)))

# --- k=2, s=3 families ---
fam("b=12 n=5*12^j, k=2, s=3", all(ds((5 * 12 ** j) ** 2, 12) == 3 for j in range(5)))
fam("b=12 n=6*12^j, k=2, s=3", all(ds((6 * 12 ** j) ** 2, 12) == 3 for j in range(5)))
fam("b=14 n=4*14^j, k=2, s=3", all(ds((4 * 14 ** j) ** 2, 14) == 3 for j in range(5)))
fam("b=24 n=7*24^j, k=2, s=3", all(ds((7 * 24 ** j) ** 2, 24) == 3 for j in range(5)))

# --- k=2, s=2 families ---
fam("b=15 n=4*15^j, k=2, s=2", all(ds((4 * 15 ** j) ** 2, 15) == 2 for j in range(5)))
fam("b=18 n=6*18^j, k=2, s=2", all(ds((6 * 18 ** j) ** 2, 18) == 2 for j in range(5)))
fam("b=24 n=5*24^j, k=2, s=2", all(ds((5 * 24 ** j) ** 2, 24) == 2 for j in range(5)))

# --- k=2, s=5 / s=6 families ---
fam("b=12 n=4*12^j, k=2, s=5", all(ds((4 * 12 ** j) ** 2, 12) == 5 for j in range(5)))
fam("b=12 n=7*12^j, k=2, s=5", all(ds((7 * 12 ** j) ** 2, 12) == 5 for j in range(5)))
fam("b=12 n=(6*12^m+1)*12^j, k=2, s=5",
    all(ds(((6 * 12 ** m + 1) * 12 ** j) ** 2, 12) == 5 for m in range(1, 6) for j in range(3)))
fam("b=12 n=(12^m+6)*12^j, k=2, s=5",
    all(ds(((12 ** m + 6) * 12 ** j) ** 2, 12) == 5 for m in range(1, 6) for j in range(3)))
fam("b=20 n=9*20^j, k=2, s=5", all(ds((9 * 20 ** j) ** 2, 20) == 5 for j in range(5)))
fam("b=20 n=10*20^j, k=2, s=5", all(ds((10 * 20 ** j) ** 2, 20) == 5 for j in range(5)))
fam("b=30 n=11*30^j, k=2, s=5", all(ds((11 * 30 ** j) ** 2, 30) == 5 for j in range(5)))
fam("b=20 n=5*20^j, k=2, s=6", all(ds((5 * 20 ** j) ** 2, 20) == 6 for j in range(5)))
fam("b=30 n=8*30^j, k=2, s=6", all(ds((8 * 30 ** j) ** 2, 30) == 6 for j in range(5)))

# --- k >= 3 families (contrast cases: low digit sums DO occur for k >= 3) ---
fam("b=6 n=2*6^j, k=3, s=3", all(ds((2 * 6 ** j) ** 3, 6) == 3 for j in range(5)))
fam("b=6 n=20*6^j, k=3, s=5", all(ds((20 * 6 ** j) ** 3, 6) == 5 for j in range(4)))
fam("b=6 n=25*6^j, k=3, s=5", all(ds((25 * 6 ** j) ** 3, 6) == 5 for j in range(4)))
fam("b=10 n=2*10^j, k=5, s=5", all(ds((2 * 10 ** j) ** 5, 10) == 5 for j in range(4)))
fam("b=12 n=3*12^j, k=3, s=5", all(ds((3 * 12 ** j) ** 3, 12) == 5 for j in range(5)))
fam("b=12 n=2*12^j, k=4, s=5", all(ds((2 * 12 ** j) ** 4, 12) == 5 for j in range(5)))
fam("b=12 n=6*12^j, k=6, s=5", all(ds((6 * 12 ** j) ** 6, 12) == 5 for j in range(4)))
fam("b=14 n=2*14^j, k=5, s=6", all(ds((2 * 14 ** j) ** 5, 14) == 6 for j in range(4)))
fam("b=15 n=2*15^j, k=4, s=2", all(ds((2 * 15 ** j) ** 4, 15) == 2 for j in range(4)))
fam("b=15 n=4*15^j, k=4, s=4", all(ds((4 * 15 ** j) ** 4, 15) == 4 for j in range(4)))
fam("b=15 n=2*15^j, k=5, s=4", all(ds((2 * 15 ** j) ** 5, 15) == 4 for j in range(4)))
fam("b=15 n=3*15^j, k=5, s=5", all(ds((3 * 15 ** j) ** 5, 15) == 5 for j in range(4)))
fam("b=18 n=7*18^j, k=3, s=3", all(ds((7 * 18 ** j) ** 3, 18) == 3 for j in range(4)))
fam("b=18 n=6*18^j, k=4, s=4", all(ds((6 * 18 ** j) ** 4, 18) == 4 for j in range(4)))
fam("b=20 n=3*20^j, k=4, s=5", all(ds((3 * 20 ** j) ** 4, 20) == 5 for j in range(4)))
fam("b=20 n=10*20^j, k=4, s=6", all(ds((10 * 20 ** j) ** 4, 20) == 6 for j in range(4)))
fam("b=24 n=3*24^j, k=3, s=4", all(ds((3 * 24 ** j) ** 3, 24) == 4 for j in range(5)))
fam("b=24 n=5*24^j, k=4, s=4", all(ds((5 * 24 ** j) ** 4, 24) == 4 for j in range(4)))
fam("b=24 n=12*24^j, k=3, s=3", all(ds((12 * 24 ** j) ** 3, 24) == 3 for j in range(4)))
fam("b=24 n=12*24^j, k=9, s=4", all(ds((12 * 24 ** j) ** 9, 24) == 4 for j in range(3)))
fam("b=30 n=2*30^j, k=5, s=3", all(ds((2 * 30 ** j) ** 5, 30) == 3 for j in range(4)))
fam("b=30 n=4*30^j, k=3, s=6", all(ds((4 * 30 ** j) ** 3, 30) == 6 for j in range(4)))
fam("b=30 n=2*30^j, k=6, s=6", all(ds((2 * 30 ** j) ** 6, 30) == 6 for j in range(4)))
fam("b=36 n=6*36^j, k odd in {3,5,7,9,11,13}, s=6",
    all(ds((6 * 36 ** j) ** k, 36) == 6 for k in (3, 5, 7, 9, 11, 13) for j in range(3)))

# --- proven modular obstructions (necessary condition n^k ≡ s (mod b-1) fails) ---
fam("b=12, k=2: s in {2,6} impossible (mod 11)",
    all(pow(r, 2, 11) not in (2, 6) for r in range(11)))
fam("b=12, 5|k: s in {2..6} impossible (mod 11)",
    all(pow(r, 5, 11) not in (2, 3, 4, 5, 6) for r in range(11)))
fam("b=10, 3|k: s in {2..6} impossible (mod 9)",
    all(pow(r, 3, 9) not in (2, 3, 4, 5, 6) for r in range(9)))
fam("b=20, 3|k: s in {2..6} impossible (mod 19)",
    all(pow(r, 3, 19) not in (2, 3, 4, 5, 6) for r in range(19)))
fam("b=30, k in {4,7,8,12}: s in {2..6} impossible (mod 29)",
    all(pow(r, k, 29) not in (2, 3, 4, 5, 6) for k in (4, 7, 8, 12) for r in range(29)))
fam("b=36, k in {4,6,8,12}: s in {2..6} impossible (mod 35)",
    all(pow(r, k, 35) not in (2, 3, 4, 5, 6) for k in (4, 6, 8, 12) for r in range(35)))
fam("b=14, k in {6,12}: s in {2..6} impossible (mod 13)",
    all(pow(r, k, 13) not in (2, 3, 4, 5, 6) for k in (6, 12) for r in range(13)))
fam("b=15, k in {6,12}: s in {2..6} impossible (mod 14)",
    all(pow(r, k, 14) not in (2, 3, 4, 5, 6) for k in (6, 12) for r in range(14)))
fam("b=24, k=11: s in {2..6} impossible (mod 23)",
    all(pow(r, 11, 23) not in (2, 3, 4, 5, 6) for r in range(23)))
fam("b=18, k=8: s in {2..6} impossible (mod 17)",
    all(pow(r, 8, 17) not in (2, 3, 4, 5, 6) for r in range(17)))

# --- F9 re-verification ---
def ord_mod(a, p):
    x = a % p
    o = 1
    while x != 1:
        x = x * a % p
        o += 1
    return o

check([ord_mod(12, p) for p in (19, 37, 157, 1801, 80749)] == [6, 9, 3, 18, 9],
      "F9a", "ord_p(12) for P3 = [6,9,3,18,9]; ord_157(12)=3 not in paper's {6,9,18}")
check(all(18 % ord_mod(12, p) == 0 for p in (19, 37, 157, 1801, 80749)),
      "F9b", "load-bearing claim ord_p(12) | M=18 holds for all P3 primes")
check([ord_mod(12, p) for p in (5, 13, 29, 89, 233)] == [4, 2, 4, 8, 8],
      "F9c", "ord_p(12) for P4 = [4,2,4,8,8], all in paper's {2,4,8}")

print("== SUMMARY: %d checks, %d pass, %d fail ==" % (NCHECK, NPASS, NFAIL))
sys.exit(0 if NFAIL == 0 else 1)
