# A modular sieve with no partner height limit

## Statement

For every integer \(1\le x\le 10^6\), the only positive integer \(y\) with the same three prime supports in the same order is \(x\) itself.

This is a computer-assisted theorem about **one bounded start**. The offline certificates are [proof1.txt](../proof1.txt) and [proof2.txt](../proof2.txt). Each has 500,000 lines, one per start in increasing order, beginning at 1 and 500,001 respectively. Neither file specifies a maximum for the second start. The two numerical checks are [A](../checks/a.py) and [B](../checks/b.py).

## Why two squares end a branch

We use the [Pell argument in the solved-conjectures research branch](https://github.com/1337isnot1337/solved-conjectures/blob/e5e20a37dff36cd8bd57eb29dbaa24e94d9a3bb6/research/erdos-woods/pell-squareclasses.md), based on [Størmer's lemma as discussed by Lehmer](https://doi.org/10.1215/ijm/1256067456). Here is a proof to fix exactly what the oracles may assume.

Suppose two positive integers \(2\le X<Y\) have \(X^2-1\) and \(Y^2-1\) of the same radical \(R\) and squarefree part \(s\). The latter is the product of primes with odd exponent. It exceeds one because neither value is square. Set \(D=R^2/s\). Then \(X^2-1=Du^2\) and \(Y^2-1=Dw^2\) with positive integers \(u,w\). In fact each prime contributes its smallest positive exponent of the prescribed parity to \(D\). Every prime of \(w\) divides \(D\).

Take the least unit \(\alpha=t+v\sqrt D>1\) with integer coefficients and norm 1. Such a unit exists by the first solution, and among these units increasing real value is equivalent to increasing positive first coefficient. Dividing any such unit by the largest power of \(\alpha\) below or equal to it gives an integral unit in \([1,\alpha)\), necessarily 1. Thus \(Y+w\sqrt D=\alpha^j\) for \(j\ge2\).

Put \(U_k=(\alpha^k-\alpha^{-k})/(\alpha-\alpha^{-1})\). These are integers satisfying \(U_0=0,U_1=1,U_{k+1}=2tU_k-U_{k-1}\), and \(w=vU_j\). For a prime \(l\mid j\), taking the \((j/l)\)-th power of \(\alpha^l\) gives \(U_l\mid U_j\). If \(l=2\), any prime of \(t\) divides \(U_2=2t\) and misses \(t^2-1\). For \(l=2h+1\), the identity
\[
 U_l=(U_{h+1}-U_h)(U_{h+1}+U_h)
\]
follows by expansion. Both factors are odd, coprime, and greater than 1. Indeed consecutive terms alternate parity and are coprime by the recurrence, which gives \(U_{h+1}\ge3U_h\) for \(h\ge1\). At any prime \(p\mid t^2-1\), induction gives \(U_l\equiv l t^{l-1}\pmod p\). At most one of the two factors can have a prime from \(t^2-1\), since that prime would be \(l\). In either case \(w\) has a prime outside \(t^2-1=Dv^2\), impossible.

In a prospective match define \(n_i=x+i\), \(Q_i=(y+i)/n_i\). If two ratios are squares in the positive rationals, the corresponding two-term products on the two sides have identical squarefree parts and radicals. At distance two the product is the square of the middle integer minus one. At distance one use \(4n(n+1)=(2n+1)^2-1\) on both sides. The preceding result gives \(y=x\). This is the only square-class implication required.

## Congruence proof

Write \(S_i=P(n_i)\) and \(S=\bigcup_i S_i\). Starts with some \(|S_i|\le1\) are excluded by the first section of [FIVE.md](FIVE.md). In every other case put
\[
 Q_i=\prod_{p\in S_i}p^{e_{i,p}},\qquad e_{i,p}=v_p(y+i)-v_p(n_i)\in\mathbb Z.
\]
Negative exponents are allowed. No bound on their absolute values is used. Set \(\Delta=y-x\).

For a prime \(r\) and a known residue \(z=\Delta\bmod r\), if \(r\nmid n_i\) we have
\[
 \prod_{p\in S_i} p^{e_{i,p}}\equiv(n_i+z)n_i^{-1}\pmod r. \tag{1}
\]
At the root take \(z=0\) at every \(r\in S\), since these primes divide \(\Delta\). Skip the coordinate in (1) whenever \(r\mid n_i\). At 2 the unit group is trivial.

For a fixed line use
\[
 M_0=2^6 3^3\cdot5\cdot7\cdot11\cdot13\cdot17=147026880,\quad
 M=\operatorname{lcm}(M_0,\{q-1:q\text{ is a split prime on this line}\}).
\]
At each \(r\), apply (1) in the cyclic quotient of order \(m=\gcd(M,r-1)\). Equivalently raise both sides to \((r-1)/m\) and take logarithms in the resulting subgroup. This gives a linear congruence in the exponent differences modulo \(m\). Retaining just this projection can enlarge the set of candidates, which is safe for exclusions.

For a split prime \(q\notin S\) not previously used on the current path, \(q-1\mid M\). Compute the possible residues
\[
 Z_i=\left\{n_i\left(\prod_{p\in S_i}p^{e_{i,p}}-1\right)\bmod q:
              e_i\text{ satisfies the current projected constraints}\right\}.
\]
The same \(\Delta\) works for all three positions, so visit every value in \(Z_0\cap Z_1\cap Z_2\), in increasing order in \([0,q-1]\). In a child impose (1) at \(r=q\) with that value of \(z\). An empty intersection is an immediate contradiction. A singleton still supplies a new equation. This use of auxiliary primes couples the three columns even when none of the corresponding factors divides the original terms. It extends the [support character test](https://github.com/1337isnot1337/solved-conjectures/blob/e5e20a37dff36cd8bd57eb29dbaa24e94d9a3bb6/research/erdos-woods/support-characters.md).

The certificate records only the following instructions in preorder.

* A line containing just \(-1\) invokes the small-support lemma.
* Token \(0\) ends a branch. The verifier must deduce that **every** exponent in each of at least two columns is even, so the Pell argument applies.
* A positive token \(q\) requests the split just described. Its child count is reconstructed and may be zero. No residue list is accepted from the generator.

All lines must be consumed exactly. A putative distinct partner follows a child wherever one is required, and can end at no valid leaf. This proves the certificate implication by induction on the finite tree. It makes no assertion that a successful tree exists for every possible start.

## How the checkers work

**A** uses trial division, primitive roots modulo primes, and a translated subgroup \(s+\sum_j\mathbb Z v_j\) of exponent vectors modulo \(M\). Initially the generators are the coordinate vectors. Substitution in a logarithm equation gives \(\sum a_j u_j=b\pmod m\). For a prime factor \(l\) of \(m\), pivot at an \(a_k\) nonzero modulo \(l\). Add \((b/a_k\bmod l)v_k\) to the shift, subtract \((a_j/a_k\bmod l)v_k\) from each other generator, then replace \(v_k\) by \(lv_k\). This parametrizes the exact solutions modulo \(l\). Divide the transformed equation and modulus by \(l\) and repeat. In the absence of a pivot the right hand side must be divisible by \(l\) and one divides directly. At a split a new log form takes one value plus the subgroup generated by its values on the generators. The gcd of these and \(q-1\) determines the progression to enumerate. A shift and all its generators even certify a square. On lines containing just 0, only the 2-part of the constraints is needed.

**B** builds a prime-divisor sieve. It obtains characters of prime-power order separately by powering and enumerating the resulting small subgroups. It keeps the equations themselves, scaling rows to the common prime-power modulus \(C\). A pivot with smallest gcd \(d\) with \(C\) is normalized to \(d\) by a unit. It clears the column below and retains the pivot row multiplied by \(C/d\) among the later equations. This accounts for pivot annihilators. A linear form reduced to zero by these rows has the value certified by the same combination of right sides. This is sufficient for soundness, even without a completeness theorem for elimination. For a square, B requires each coordinate multiplied by 32 to have certified value 0 modulo 64. For a split, B starts with all residues avoiding zero in each term, then removes residues violating certified character values. It can only discard impossible residues. No source file or arithmetic routine is imported between the two checkers.

## Examples and counts

At \(x=56\) a support-only test leaves nontrivial square classes. The line is `61 5 0`. The three candidate sets modulo 61 have sizes 60, 15 and 10, with intersection \(\{0\}\). After adjoining this equation the sets modulo 5 have sizes 1, 4 and 4, again intersecting only at zero. All three ratios must now be squares.

Two lines use factors outside \(M_0\). At \(103923\) the code is `433 17321 13 0`. Since \(17321-1=40\cdot433\), this also retains the order-433 information from \(25981-1\). Each intersection is \(\{0\}\), and the last two ratios become squares. At \(165487\) the extra prime factor is 23. After the first split at 5, the split at 13 has two children with gap residues 0 and 10. The first forces squares and the other is eliminated later. This is the longest record at 67 tokens.

| Starts | Small support | Two squares directly | Auxiliary primes |
|---|---:|---:|---:|
| 1–500,000 | 120,522 | 341,159 | 38,319 |
| 500,001–1,000,000 | 107,410 | 352,918 | 39,672 |
| Total | 227,932 | 694,077 | 77,991 |

The classes are determined by the first instruction, so the last column includes singleton and empty splits as well as splits with several children.
