# Fresh-prime lifts over a 19-smooth base

## A restricted impossibility result

Write integers as \(2x+e\), with \(e=0,1\). A tree targets one class \(x=a\bmod D\) on that parity, where \(D\) is 19-smooth. Its original modulus is \(2D\).

* Start with any distinct admissible 19-smooth original moduli as ordinary classes. All exponents are unrestricted.
* At each node with period \(H\) in the \(x\) variable, split its target into the residues modulo a prime \(r>19\) outside \(H\). For each residue either use a leaf of half-modulus \(r f\) with \(f\mid H\) and \(2rf+1\) prime, or give that residue its own child with period \(rH\). Each leaf uses its own modulus. No prescribed bound on finite depth is required.
* Within a **single tree**, require distinct labels at each fixed depth. No prime repeats on a path. Each prime may label roots of up to **four** trees total across both parities. Different trees may share descendant labels.

**The ordinary classes and the designated root classes together cannot cover the integers.** This excludes assigning a separate globally fresh prime above 19 to each remaining class after a 19-smooth construction, even with recursive fresh-prime splitting. Increases in exponents of small primes before the first external split can be absorbed in the choice of \(D\).

Individual leaves can hit holes beyond their assigned class. A cover relying on those extra hits might succeed even when its designated classes fail. The result also leaves open other arrangements of labels and bases.

## Bounding the number of child nodes

Consider one tree and put \(t=\tau(D)\). Let \(n_k\) be the number of splitting nodes at depth \(k\), starting with \(n_0=1\). Each current half-period is \(D\) times the product of \(k\) distinct primes. A node labeled \(r\) can use at most \(2^kt\) different leaf half-moduli, even ignoring primality. Hence
\[
 n_{k+1}\ge\sum_{r\text{ at depth }k}(r-2^kt)_+.
\]
In particular \(n_k\le2^kt\) by reverse induction from beyond the last level. At most \(2^kt-1\) odd primes are at most \(2^{k+1}t\). If \(n_k>2^kt\), two labels alone would force more than \(2^{k+1}t\) children.

Start with \(b_6=64t\). For \(5\ge k\ge1\), set \(b_k\) equal to the largest \(j\) such that
\[
 \sum_{i=1}^j (r_i-2^kt)_+\le b_{k+1},
\]
where \(r_i\) is the increasing list of primes above 19. These labels minimize the sum at each cardinality, so \(n_k\le b_k\). This finite computation applies at any finite tree height.

A root prime \(p\) necessarily satisfies \(p\le t+b_1\), and also \(p\le3t\). For \(p\le223\) the checker sharpens the first test. Let \(A(s,D)\) count divisors \(f\mid D\) for which \(2sf+1\) has no prime factor \(\ell\le500\) with \(\ell^2\le 2sf+1\). This upper bounds the number of eligible divisors. The root needs at least \(c=(p-A(p,D))_+\) children, so require \(c\le b_1\). For \(p\le107\) use one more test. A child labeled \(q\ne p\) needs at least
\[
 g_q=(q-A(q,D)-A(pq,D))_+
\]
children since a divisor of \(pD\) has one of these two forms. Only \(q\le 2t+b_2\) can work. There must be at least \(c\) such primes and the sum of the \(c\) smallest gaps must be at most \(b_2\). The checker ensures that the prime table reaches past the needed range.

## Charging all target classes to the base measure

Use the [mod-12 distortion argument](../bellman/README.md) with the 19-smooth retention parameters. After the prefix modulo 12, these are
\[
 (r_2,r_3,r_5,r_7,r_{11},r_{13},r_{17},r_{19})
 =(147/200,1,171/200,1377/2000,62/121,85/169,9/20,7/20).
\]
Here the first two coordinates refer to the remaining binary and ternary digits. For any 19-smooth even modulus \(m\), write
\[
 w(m)=\frac{1}{m}\prod_{s\mid m/\gcd(m,12),\ s\ \mathrm{prime}} r_s^{-1}.
\]
The finite-prefix surviving measure gives mass at most \(w(m)\) to any one class mod \(m\). The uniform mod-12 start gives at most \(1/\gcd(m,12)\) to the corresponding prefix. On each later coordinate, a prescribed prefix of denominator \(h>1\) has conditional mass at most \(1/(r_s h)\), and an unused coordinate contributes at most one. Multiply the bounds by integrating in reverse order. The coordinate lengths can accommodate all relevant periods without changing the baseline costs.

The loss through the 3,745 finite-prefix moduli is at most \(11893284753001/(12\cdot10^{12})\), by [smooth.log](../bellman/smooth.log). The sum of \(w(m)\) over all even 19-smooth integers including 2 is
\[
 (3/4+1/(4r_2))\prod_{s=3,5,7,11,13,17,19}(1+1/(r_s(s-1))).
\]
Subtract all terms through \(10^7\), plus those for \(10^7<m\le 2\cdot10^{10}\) with a prime divisor of \(m+1\) at most 5000. The latter all have composite successors. The remainder bounds the additional ordinary classes.

For a single tree per possible root label \(p\), charge the largest \(w(2D)\) passing the necessary tests. The checker enumerates all 160,626 candidate \(D\le Y=10^{10}\) and labels \(p\le P=10^5\). For \(p>223\) the sole test \(p\le t+b_1\) passes an initial segment of labels for each \(D\), so one descending scan of weights suffices.

For \(p\le P\) with \(D>Y\), charge \((\prod_s 1/r_s)/(2Y)\) per label. For \(p>P\) use
\[
 t^3 w(2D)\le C=\frac12\prod_s\max\left(1,\max_{1\le e\le3}\frac{(e+1)^3}{r_s s^e}\right).
\]
For \(e\ge3\) the next term divided by the current term is at most \((5/4)^3/2<1\). The factor at \(s=2,e=1\) only overestimates the charge. Since \(p\le3t\), the total cost above \(P\) is at most \(27C\sum_{n>P}n^{-3}\le27C/(2P^2)\).

| Cost | Upper bound in units of \(10^{-12}\) |
| --- | ---: |
| Finite 19-smooth baseline | 991107062751 |
| Other ordinary 19-smooth classes | 1428389892 |
| One tree per label, all labels and periods | 1763500004 |
| Four trees per label, all labels and periods | 7054000013 |
| Combined with four trees per label | 999589452654 |

Each displayed ceiling is taken after the exact rational sum it describes. Positive mass remains outside the designated classes. No uniform-density interpretation of this mass is needed.

## A working lift on each parity

[example.py](example.py) finds a balanced partial placement on \(D=360\). It retains up to 128 states after each step, minimizing the larger of the two hole counts and breaking ties by their sum. The two parities have 92 and 95 holes before lifting. At each node, select admissible divisors in increasing order and assign successive residues modulo the fresh prime by CRT. For \(x=a\bmod H\), each chosen divisor \(f\mid H\) automatically fixes \(x\) modulo \(f\). This proves the lift whenever all remaining branches have children that succeed.

* On the even parity, target \(x=4\bmod{60}\). Exactly six admissible divisors for 7 leave one branch \(x=244\bmod{420}\). Exactly eleven admissible divisors for 11 finish it.
* On the odd parity, target \(x=0\bmod{360}\). Eleven divisors for 13 leave two branches. One is finished with 17. The other uses 18 of 19 residues and finishes the last branch with 23.

[example.txt](example.txt) records original pairs \(m,a\). Both local targets are fully covered. The 99-row system as a whole misses 4 and has 867420256 uncovered residues in period 5354228880. This trial illustrates the mechanism with primes starting at 7. It lies outside the restricted theorem and is far from the best density trial. The exact counter conditions on each parent coordinate and multiplies the numbers of missed lifts of child subtrees, since child subtrees use disjoint prime sets. It tests every relevant row even outside its intended target branch.

## Reproduce

Regenerate the 19-smooth finite prefix using the instructions in [bellman](../bellman/README.md). From this directory run

~~~sh
python3 -I -B -W error verify.py | diff -u verify.log -
python3 -I -B -W error example.py | diff -u example.log -
~~~
