"""Survey of pseudo-greedy orbits for Erdos #243 (exact integers only).

State: reduced fraction c/d = tail sum r_n, 0 < c/d.
Step:  e = centred residue of d mod c (|e| <= c/2; tie at c = 2 broken as e = +1),
       a = (d - e)/c + 1, then r' = c/d - 1/a = (c - e)/(d a), reduced.
Termination: c == 1 (then Sylvester forever).

Usage: python3 -B -I orbit_survey.py DMAX STEPCAP [BITCAP]
(an orbit is 'unterminated' if it exceeds STEPCAP steps or its denominator exceeds BITCAP bits)
Reports, over all reduced c/d with 1 <= c < d <= DMAX:
  - number of orbits terminating within STEPCAP steps
  - longest transient and its start
  - longest run of steps with c' = c + 1 and no reduction (the "Delta = p + 1" pattern)
  - check of Lemma 3: such a run starting at a step with multiplier a_N has length < P^-(a_N)
"""
import sys
from math import gcd


def spf(n):
    if n % 2 == 0:
        return 2
    f = 3
    while f * f <= n:
        if n % f == 0:
            return f
        f += 2
    return n


def step(c, d):
    e = d % c
    if 2 * e > c:
        e -= c
    a = (d - e) // c + 1
    num = c - e
    den = d * a
    g = gcd(num, den)
    return a, e, num // g, den // g, g


def main():
    dmax = int(sys.argv[1])
    cap = int(sys.argv[2])
    bitcap = int(sys.argv[3]) if len(sys.argv) > 3 else 1 << 22
    total = 0
    term = 0
    unterminated = []
    longest = (0, None)
    longest_run = (0, None)
    lemma3_violations = 0
    neg_steps = 0
    for d in range(2, dmax + 1):
        for c in range(1, d):
            if gcd(c, d) != 1:
                continue
            total += 1
            cc, dd = c, d
            n = 0
            run = 0
            run_a = None
            while cc != 1 and n < cap and dd.bit_length() <= bitcap:
                a, e, c2, d2, g = step(cc, dd)
                if e < 0:
                    neg_steps += 1
                if e == -1 and g == 1:
                    if run == 0:
                        run_a = a
                    run += 1
                    if run > longest_run[0]:
                        longest_run = (run, (c, d))
                    if run >= spf(run_a):
                        lemma3_violations += 1
                else:
                    run = 0
                cc, dd = c2, d2
                n += 1
            if cc == 1:
                term += 1
                if n > longest[0]:
                    longest = (n, (c, d))
            else:
                unterminated.append((c, d))
    print(f"DMAX={dmax} STEPCAP={cap}")
    print(f"orbits={total} terminated={term} unterminated={len(unterminated)}")
    print(f"longest_transient={longest[0]} start={longest[1]}")
    print(f"longest_plus1_run={longest_run[0]} start={longest_run[1]}")
    print(f"negative_e_steps={neg_steps}")
    print(f"lemma3_violations={lemma3_violations}")
    if unterminated:
        print("first_unterminated=" + " ".join(f"{c}/{d}" for c, d in unterminated[:20]))


if __name__ == "__main__":
    main()
