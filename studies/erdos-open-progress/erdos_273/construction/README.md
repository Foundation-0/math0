# Constructions and an obstruction for problem 273

The two files of residue pairs have different meanings. The original question remains unresolved.

## One parity

Each row of `exp8532.txt` gives q and a. These 126 distinct q are 7-smooth, q ≥ 3, and 2q+1 is prime. Their LCM is 381024000 and the largest is 226800. The rows cover every integer, so 2a modulo 2q covers all even integers collectively. A covering using disjoint q would be required for the odd integers.

A node [g, children] with b children of moduli dividing bg can represent any class a modulo g. Assign the children residues a+jg for 0 ≤ j < b. These cover that class and may cover additional integers. Only the leaf moduli need satisfy the prime condition. The forest groups eligible divisors up to 250000 of the above LCM by projecting out the excess prime powers above 907200. Replay starts with saved residues from larger trials, changes assignments of modulus at least 90, and removes redundant leaves. The Python code also verifies the resulting list directly by splitting recursively on prime factors.

```sh
g++ -O3 -march=native -std=c++20 refine.cpp -o refine
./refine 907200 357 130 30 exp8532.out exp8532.seed 90
python3 -I -B -W error prune.py exp8532 replay.txt
cmp replay.txt exp8532.txt
```

## Direct trial

Rows of `best.txt` are m followed by a. There are 35443 distinct m with m+1 prime, maximum prime 98465401. The integer 32 is uncovered. The exact uncovered fraction N/L is in `best.count`, with floor(10^12 N/L) = 13559902724.

Base B = 9979200 uses all 139 eligible divisors. Greedy placement then coordinate improvements and perturbations used 6 starts of 10 sweeps. Auxiliary moduli are pd for primes 13 through 4999 and even d dividing B with d ≤ 20000 and pd+1 prime, limited to the first p such d for p ≥ 32. The algorithm chooses residues modulo d according to integer weights on base holes and assigns residues modulo p to reduce overlap. Rounding affects only the heuristic. For each base hole x, let c(p,x) count the distinct residues modulo p assigned by rows of modulus pd agreeing with x modulo d. By CRT the hole has exactly the product over p of p−c(p,x) uncovered lifts. Summing gives N, while L equals B times the product of the 664 primes. The counter independently reconstructs these counts and verifies LCM, primality, distinctness and canonical residues.

```sh
g++ -O3 -march=native -std=c++20 base.cpp -o base
g++ -O3 -march=native -std=c++20 attach.cpp -lgmpxx -lgmp -o attach
g++ -O3 -march=native -std=c++20 count.cpp -lgmpxx -lgmp -o count
./base 9979200 2026 6 10 base9979200.txt 2>log9979200
./attach 9979200 base9979200.txt 4999 20000 replay.txt 2>replay.log
cmp replay.txt best.txt
cmp replay.log best.log
./count best.txt >recount
cmp recount best.count
```

## Exact exclusion for a single additional prime per modulus

For each B in {762048000, 9979200}, no solution exists if every modulus divides B or has the form pd with d dividing B and p any prime coprime to B. The first base is twice the LCM of the one-parity solution. The second includes all base divisors of the direct trial. Different external primes may occur across the family.

`orbit.cpp` assigns eligible base moduli in ascending order. At depth k the assigned congruences leave holes H modulo l, their common period dividing B. Write g = gcd(l,d). By CRT the maximum number of these holes lifted to B compatible with one class modulo d is

    U(d) = (B/lcm(l,d)) max_r |{x in H : x = r mod g}|.

Sum U(d) over all unassigned eligible base moduli. For any remaining base point x after all base assignments, coverage requires some p with c(p,x)=p. Otherwise simultaneous avoidance is possible by CRT. For each p consider all even d dividing B with pd+1 prime, sorting their U(d) as v_1 ≥ ... ≥ v_t. Fewer than p choices cannot suffice, so p need never exceed the number of even divisors of B. After removing any j < p choices, each x with c(p,x)=p needs at least p−j compatible choices. Incidence counting bounds the number of such x by

    min_{0 ≤ j < p} floor((v_{j+1}+...+v_t)/(p−j)).

Add these bounds over p to the unassigned base sum. A value smaller than |H| B/l prunes the node.

Adding a missing base modulus cannot spoil a cover. A class missing all current holes may be moved to one meeting a hole, unless U(d)=0, when it is skipped. Translation by multiples of l fixes prior classes and reduces choices to 0 ≤ r < g. For prior assignments a_i modulo m_i record gcd(d,m_i,r−a_i) for each i. Equal vectors give equivalent choices. In each prime coordinate classes are prefixes of the base-prime digits read least significant first. Valuations of this vector give common prefix lengths with the marked prefixes. For two distinct candidate prefixes of equal length with all such lengths equal, at their first divergence neither child subtree can contain a longer marked prefix since it would distinguish them. Exchange the subtrees, aligning the remaining paths by permuting descendants. Shorter marks are preserved. The product of these permutations fixes prior classes and preserves every modulus, extending by the identity on external primes.

Search fails if the requested depth is reached without a pruning inequality. Both recorded runs succeeded. The first number after B is the success flag, followed by node counts by depth. All base periods after gcd cancellation are ≤ B. Prime tests and sums use signed 64-bit integers.

```sh
g++ -O3 -march=native -std=c++20 orbit.cpp -o orbit
./orbit 762048000 14 2>first.log && cmp first.log orbit762.log
./orbit 9979200 17 2>second.log && cmp second.log orbit997.log
```
