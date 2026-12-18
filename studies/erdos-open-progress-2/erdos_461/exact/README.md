# Exact searches

`fmin.c` computes $F(t)$ for one $t$ in the capped-valuation model described in its header: depth-first over residues of $n$ modulo $p^{K_p}$ for primes $p\le t/2$, with primes in $(t/2,t)$ settled exactly at the leaves. It prints the minimum, the node count and one minimising residue vector. `brute.c` scans a full period of $n$ for $2\le t\le13$ with smooth parts computed by trial division, independently of the capped model.

~~~sh
gcc -O2 -o fmin fmin.c && for t in $(seq 5 56); do ./fmin $t; done > fmin_5_56.txt
gcc -O2 -o brute brute.c && ./brute 2 13 > brute_2_13.txt
~~~

The range $5\le t\le44$ takes under 20 seconds; the full range to 56 takes considerably longer (the node count at $t=56$ is about $5.4\times10^7$). Rerunning $5\le t\le44$ and $2\le t\le11$ reproduced the saved lines exactly. [exact_check.py](../exact_check.py) does not trust these programs: it rebuilds an integer $n$ from every saved residue vector, recomputes $f(n,t)$ by trial division and reruns the branch-and-bound in Python for $t\le31$.
