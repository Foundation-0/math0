# Witnesses for $2\le N\le10^4$

[witnesses.json](witnesses.json) lists a representation $F_k(m)=N\,F_k(n)$ with $k\ge2$, $n\ge0$, $m\ge n+k$ for each of the 9,928 values $2\le N\le10^4$ that are covered, with $F_k(t)=(t+1)\cdots(t+k)$:

* all 9,900 non-squares, with $k=2$ from the Pell construction: if $(z,w)$ is the fundamental solution of $z^2-Nw^2=1$ and $(z',w')=(z^2+Nw^2,2zw)$, then $m=(z'+Nw'-3)/2$, $n=(z'+w'-3)/2$;
* 26 squares with a $k=2$ representation, found by the complete divisor test below;
* $9$ and $16$ at $k=3$: $F_3(25)=9F_3(11)$ and $F_3(13)=16F_3(4)$.

For $N=t^2$ and $k=2$, put $X=2m+3$, $Y=2n+3$. The equation is $(tY-X)(tY+X)=t^2-1$, so the representations correspond to factorizations of $t^2-1$ and are decided by a finite divisor test. Of the 99 squares $4\le N\le10^4$, 73 have no $k=2$ representation. The generator then searched $3\le k\le12$, $n\le200{,}000$ for these 73 and found only the two above; the other 71 squares have no witness here. This is a bounded search and decides nothing about them.

[check_a.py](check_a.py) and [check_b.py](check_b.py) share no code. A multiplies the blocks and decides the $k=2$ case for squares by divisor pairs. B compares binomial coefficients $\binom{m+k}{k}=N\binom{n+k}{k}$ and decides the $k=2$ case by scanning $2n+3<t$ with exact integer square roots. Each rejects 27 malformed or perturbed cases, among them overlapping blocks, $k\le1$, negative $n$, and non-integer or Boolean inputs, and both print the digest `cfcd91de…3ea817d5` of the accepted list, the 73 squares and the 71 uncovered values. Both run in [../replay.sh](../replay.sh).

[generate.py](generate.py) regenerated the file:

```sh
gcc -O2 -fopenmp -o /tmp/msearch msearch.c
python3 -I -B generate.py 10000 12 200000 /tmp/msearch
```

This took about one minute on 16 threads. Its output is [generate.txt](generate.txt); the generator digest in it equals the digest quoted above. [bracket.py](bracket.py) supplies the rational bracket for $N^{1/k}$ passed to [msearch.c](msearch.c), which filters candidates modulo two 61-bit primes before an exact recheck in Python.
