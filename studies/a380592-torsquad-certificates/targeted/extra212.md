# Targeted C2 × C12 search at d = −295935

**N1 partial certificate.** The [witness](extra212.json) has rank at least 3 and exact torsion C2 × C12 over Q(√−295935). [Dujella’s table](https://web.math.pmf.unizg.hr/~duje/tors/torsquad.html) reports a lower bound of 5 for this group and cites this field. The search did not establish that this is the same curve. The separate Fisher example over Q(√2947271015) still gives the stronger verified bound of 4.

Put A = s²−1 and B = (2s−1)/(s−1)² in y² = x(x+A)(x+B). The line y = 1 + (AB−3)x/2 meets this cubic three times at P = (1,(AB−1)/2), since the cubic minus the squared line is (x−1)³. Thus P has order 3. To obtain a point of order 4, take s = −(u²+v²)/(2uv), so A is a rational square. Then B has square class −uv(u²+uv+v²). A serial C11 scan tested integers 1 ≤ u < v ≤ 23000 with gcd(u,v) = 1 for which uv(u²+uv+v²)/295935 is an integer square. It returned (27,125) and (240,841).

The first pair gives s = −8177/3375, U = √A = 7448/3375 and V = √B = 15√−295935/11552. The point Q = (UV, UV(U+V)) doubles to (0,0). The stored generators are (−A,0) and P+Q. Reductions at 47, 53 and 67 have orders 48, 48 and 72, bounding torsion by 24. The three rational points have independent reductions modulo 5 using primes above 107, 131 and 227. In the verifier's basis the rows are (1,0,4), (0,0,1) and (1,1,3), of determinant −1.

PARI/GP found the three rational points in the first search below. With z the least common multiple of the denominators, scale back by dividing the abscissas by z² and choosing positive ordinates. The second pass uses the quadratic twist. Its rank interval [0,2] and empty point list did not certify any additional rank. Further searches on isogenous models also found no independent twist points. The exact certificate uses only the stored points, without relying on any GP rank estimate.

```gp
default(nbthreads,1);
s=-8177/3375;
a=s^2-1;
b=(2*s-1)/(s-1)^2;
z=lcm(denominator(a),denominator(b));
for(i=1,2,d=[1,-295935][i];e=ellinit([0,(a+b)*z^2*d,0,a*b*z^4*d^2,0]);print(ellrank(e,3)));
```

Replay the certificate from the repository root with `CUDA_VISIBLE_DEVICES='' python -I -B -W error verify_torsquad_exact.py targeted/extra212.json`.
