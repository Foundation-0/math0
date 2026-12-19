# Certificate format, version 1

A file is ASCII JSON Lines. Each line is one array, followed by one LF,
including the last line. The only values are arrays and decimal integers
of magnitude strictly below $2^{62}$. Integers have no leading zero,
plus sign or negative zero. There is no whitespace within a line.
A line admits at most 1,048,576 bytes including LF, 65,536 nodes counting
arrays and integers, and depth 16 with the outer array at depth zero.

The header is `[1,1,[[tag,count],...]]`. Groups have positive counts and
strictly increasing tags. A file may contain any nonempty subset of the
supported groups. Each group contains precisely its declared count, sorted
by strictly increasing **line bytes**. This excludes duplicates. For example,
a complete one-record certificate for $v_2(3/8)=-3$ is

```jsonl
[1,1,[[10,1]]]
[10,2,[3,8],-3]
```

Use `python3 -I -B python/verify.py file.jsonl` or `build/verify file.jsonl`.
Success prints the lower-case SHA-256 of all input bytes and one LF.
An invalid file produces no digest and a nonzero exit code. The digest
identifies the accepted input. The manifest and regeneration test pin the
reference corpus, including its choice of examples.

## Rational geometry

A rational is `[numerator,denominator]` in lowest terms with positive
denominator. A valuation is an integer, or `[]` for $+\infty$. The Python API
`geometry.v_p(x,p)` accepts an integer or `Fraction` and uses `None` for
infinity. The normalisation is $|p|_p=1/p$ as in
[Sutherland's notes on valuations](https://math.mit.edu/classes/18.782/2023sp/LectureNotes5.pdf).

| Tag and fields | Claim |
| --- | --- |
| `[10,p,x,e]` | $e=v_p(x)$ by exact division on numerator and denominator |
| `[11,p,A,B,C,[u,v,w],mask]` | Side valuations, strong triangle inequality and longest sides |
| `[12,p,A,r,B,s,d,code]` | Closed ball relation from centre distance and integral radius exponents |
| `[13,x,[[p,e],...]]` | Product formula with all nonzero signed exponents in prime order |
| `[14,n,bit]` | Deterministic primality classification |

In a triangle write $x=B-A$, $y=C-B$. The three entries give the
valuations of $x,y,x+y$ in order. Thus $w\ge\min(u,v)$, with equality
if $u\ne v$. The low three bits of `mask` mark all minimum valuations,
starting at the least significant bit. At least two bits must be set.
Coincident vertices and exact cancellation are allowed.

Write $B(A,r)=\{x:v_p(x-A)\ge r\}$, of radius $p^{-r}$. The two balls
are disjoint (code 0) precisely when $d=v_p(A-B)<\min(r,s)$.
Otherwise equal exponents mean equality (1), $r>s$ puts the first ball
strictly inside the second (2), and $s>r$ puts the second inside the first (3).
This follows by applying the strong triangle inequality to a common point
and then to every point of the smaller ball.

For $x=a/b\ne0$, the [product formula](https://math.mit.edu/classes/18.785/2018fa/LectureNotes1.pdf)
becomes the integer identity

$$
|a|\prod_{e<0}p^{-e}=b\prod_{e>0}p^e.
$$

Python checks each $e=v_p(x)$ and the identity. C exhausts the numerator
and denominator separately by exact prime divisions. The empty support
is valid for $\pm1$.

Each verifier tests primes wherever they enter a claim. Miller–Rabin
with the first twelve prime bases is deterministic throughout this domain
by [Sorenson and Webster](https://arxiv.org/abs/1509.00864). C uses trial
division below 10,000. The reference inventory additionally records all
21 primes and 12 nonprimes, including 3825123056546413051, a strong
pseudoprime to several small bases. The Python primality routine supports
inputs below $2^{64}$.

## Other groups

* [Newton polygons and Strassmann bounds](polygons.md) give tags 20 and 21.
* [Lifting and reconstruction](lifting.md) covers tags 30, 31, 32, 50 and 51.
* [Hilbert symbols and diagonal forms](local.md) covers tags 40 and 41.

The C verifier uses checked signed 128-bit operations for potentially wide
arithmetic and checks conversions to 64 bits. Small loops and fixed-width
products use explicit input bounds. Unsigned SHA-256 words wrap modulo
$2^{32}$ as specified. A failed range or overflow check rejects the record.
