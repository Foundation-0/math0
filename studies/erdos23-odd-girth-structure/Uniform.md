# A bound for every odd girth from distances and degrees

Let $G$ be a finite simple graph of odd girth at least $2k+1$. Give its vertices nonnegative weights of total $W$. Write $D_w(G)$ for the minimum total weight of monochromatic edges over two-colorings, with edge weight $w_uw_v$. Unit weights give $D_2(G)$.

**Theorem.** For $k\ge 6$, put
$$
m=\lfloor(k-1)/2\rfloor,\qquad p=k-1-2m,\qquad
U=\arccos(13/200).
$$
Then
$$
D_w(G)\le \frac{W^2}{2}\sin^2\left(
\min\left\{\frac{\pi}{2(2m+2\sqrt{m+p})},\frac{U}{k-4}\right\}\right).
$$

The first bound alone holds for every $k\ge3$. The second gives a leading constant $U^2/2$ (about $1.134$) in units of $W^2/k^2$ as $k$ tends to infinity. The conjectured leading constant is $1/4$. The proof below is a mathematical argument without numerical optimization.

The first estimate uses a root of maximum degree. The second uses every root. A vertex has the same degree regardless of which distance layer it occupies. Counting ordered pairs of vertices in both directions makes this constraint quantitative.

## A cut at each distance

Let $\theta$ be the smaller angle in the theorem, or just the first angle when proving that bound alone. In both cases $0<k\theta\le\pi/2$. Write $s=\sin\theta$. If there is a counterexample for these fixed parameters, choose one with the fewest vertices, delete zero weights and normalize $W=1$. Its cost exceeds $s^2/2$. Every proper induced subgraph of mass $a$ has cost at most $a^2s^2/2$ by minimality.

Fix any root. Let $L_i$ consist of vertices at distance $i$ from it, $x_i$ be their mass, $S_i=\sum_{j=0}^i x_j$ and $e_i$ the weight of the edges joining $L_i$ to $L_{i+1}$. Set $S_{-1}=0$ and
$$
\alpha_i=\arccos(1-S_i).
$$

For $0\le i<k$ the ball of radius $i$ is bipartite by distance parity. An edge within a layer would create an odd closed walk of length at most $2i+1$, hence an odd cycle of at most this length. Color the complement optimally and choose the cheaper of the two orientations of the ball. At most half its boundary weight is charged. Thus
$$
x_ix_{i+1}\ge e_i>s^2(1-(1-S_i)^2)=s^2\sin^2\alpha_i. \tag{1}
$$
This works even if some vertices are unreachable. In particular $S_i<1$ for $i<k$.

For $a=1-S_{i-1}$, $b=1-S_i$, $c=1-S_{i+1}$, put $R=(a-b)(b-c)/(1-b^2)$. The arithmetic and geometric mean inequality gives
$$
\frac{1-ac}{2}-R
=\frac{(1-a)(1-c)(1+b)^2+(1+a)(1+c)(1-b)^2}{4(1-b^2)}
\ge \frac{\sqrt{(1-a^2)(1-c^2)}}{2}.
$$
Consequently $s^2<R\le\sin^2((\alpha_{i+1}-\alpha_{i-1})/2)$. In particular
$$
\alpha_{i+1}>\alpha_{i-1}+2\theta,\qquad
\alpha_j\ge j\theta\quad(0\le j\le k). \tag{2}
$$

## A root of maximum degree

Write $d(v)=\sum_{u\sim v} w_u$. Choose the root to maximize $d(v)$ and put $\beta=\alpha_1$. By (2) and monotonicity of the angles,
$$
\alpha_i\ge \beta + 2\lfloor(i-1)/2\rfloor\theta
\quad(1\le i\le k),\qquad
\beta\le\delta=\pi/2-2m\theta.
$$
The total weighted degree is at most the root degree, which is at most $S_1$. Counting the disjoint sets of edges at successive layer boundaries and applying (1) gives
$$
1-\cos\beta > 2s^2 \sum_{i=1}^{k-1}
\sin^2(\beta+2\lfloor(i-1)/2\rfloor\theta). \tag{3}
$$

For $u\ge0$ the ratio $\sin^2(z+u)/(1-\cos z)$ decreases on $0<z\le\pi/2-u$. Its logarithmic derivative is $2\cot(z+u)-\cot(z/2)\le-\tan(z/2)$. Dividing (3) by its left side therefore preserves the strict inequality when $\beta$ is increased to $\delta$. Equivalently,
$$
1-\cos\delta> 2s^2\left(p+2\sum_{j=1}^m\cos^2(2j\theta)\right).
$$
If $\theta$ is the first angle, $\delta=2\sqrt{m+p}\,\theta$. Since $2(m+1)\theta\le\pi/2$, pairing $j$ with $m+1-j$ gives $\sum_{j=1}^m\cos^2(2j\theta)\ge m/2$. But
$$
1-\cos\delta=2\sin^2(\sqrt{m+p}\,\theta)\le 2(m+p)s^2
$$
by concavity of sine. This contradiction proves the first bound, with $p=0$ for odd $k$ and $p=1$ for even $k$.

## All roots and a common degree

Now suppose $\theta=U/(k-4)$ is the smaller angle. For $h>0$ define
$$
P_h(z)=\min\{1,(h/\sin z-1)^2\}\quad (0<z\le\pi/2),
\qquad P_h(0)=1.
$$
All degrees are positive by (1) at each possible root. For each vertex $v$ set $h_v=d(v)/(2s)$.

Fix a root and $1\le i<k$. Write $x=x_i$, $y=x_{i-1}+x_{i+1}$ and $b=s\sin((i-1)\theta)$. All neighbors of a vertex in $L_i$ lie in the two adjacent layers. Thus $d(v)\le y$ there and (1), (2) give
$$
\sum_{v\in L_i} w_v d(v)=e_{i-1}+e_i\ge 2b^2.
$$
We claim
$$
2\sum_{v\in L_i}w_v P_{h_v}((i-1)\theta)\le y+2x-4b. \tag{4}
$$
If $y\ge4b$, use $P_h\le1$. Otherwise $b>0$ and
$$
\begin{aligned}
4b^2\sum_{v\in L_i} w_v P_{h_v}((i-1)\theta)
&\le \sum_{v\in L_i}w_v(d(v)-2b)^2\\
&\le (y-4b)\sum_{v\in L_i}w_vd(v)+4b^2x\\
&\le (y-4b)2b^2+4b^2x.
\end{aligned}
$$
This proves (4).

Summing (4) gives an upper bound on the sum of the penalties, since each layer's mass occurs at most four times on the right. Average with the root drawn from $w$. Reversing the ordered pair consisting of the root and the sampled vertex preserves both its probability and distance. Write $x_i(v)$ for the layer masses when the new root is $v$. Then
$$
\sum_v w_v\sum_{i=1}^{k-1} x_i(v)P_{h_v}((i-1)\theta)
\le 2\left(1-s\sum_{j=1}^{k-2}\sin(j\theta)\right). \tag{5}
$$
In this form $h_v$ stays fixed as $i$ varies.

For any root $v$ and odd $i$ with $1\le i\le k-2$, (1), (2) imply
$$
x_i(v)+x_{i+1}(v)\ge 2s\sin(i\theta)
=\int_{(i-1)\theta}^{(i+1)\theta}\sin z\,dz.
$$
Multiply by the minimum of $P_{h_v}$ on that interval. The result bounds from below the contribution of these two layers to the inner sum of (5). Replacing the minimum inside the integral by the function increases the integral by at most $2\theta$ times its oscillation on the interval. The consecutive intervals start at zero and reach at least $(k-2)\theta>U$. The sum of their oscillations is at most two, since $P_h$ takes values in $[0,1]$ and first decreases and then increases, allowing constant pieces. Thus the inner sum is at least
$$
J(h_v)-4\theta,\qquad J(h)=\int_0^U P_h(z)\sin z\,dz. \tag{6}
$$

Put $c=\cos U=13/200$. The right side of (5) equals
$$
1-\cos\theta +\cos((k-2)\theta)+\cos((k-1)\theta)
\le \theta^2/2+2c-5\theta\sin U < 2c-4\theta.
$$
Here the equality telescopes, the first inequality uses $U=(k-4)\theta$ and concavity of cosine on $[0,\pi/2]$, and the last follows from $\sin U>99/100$ and $\theta\le\pi/12$. Thus (5) and (6) are incompatible with the scalar estimate $J(h)>2c$ proved next.

## The one-variable estimate

For $h\ge 2\sin U$, $J(h)=1-c$. For $0<h<2\sin U$, put
$$
A=U-\arcsin(h/2),\qquad
B=\log\left(\frac{2+\sqrt{4-h^2}}{h}\sqrt{\frac{1-c}{1+c}}\right).
$$
Integrating on both sides of $\arcsin(h/2)$ gives $J=1-c-2hA+h^2B$. In particular,
$$
J'/2=hB-A,\qquad J''/2=B-1/\sqrt{4-h^2}.
$$
The second expression is strictly decreasing, so $J'/2$ is strictly concave. It starts at $-U$ in the limit, is positive at $h=7/10$ as checked below, and ends at zero. Hence $J$ attains its minimum at the unique interior zero $h_*$ of $J'$, with $0<h_*<7/10$.

Here are rational checks for the constants. At $h=7/10$, use $\pi<22/7$ and $\arcsin x\ge x+x^3/6$ for $0\le x<1$ to obtain
$$
A\le Q=\frac{11}{7}-\frac{13}{200}-\frac7{20}-\frac{(7/20)^3}{6}.
$$
Also
$$
\exp(B)=\frac{20+\sqrt{351}}7\sqrt{\frac{187}{213}}>\frac{419}{81},
\qquad
\frac7{10} B>
\frac75\sum_{j=0}^{6}\frac{(169/250)^{2j+1}}{2j+1}>Q.
$$
The first inequality follows by squaring, or using $\sqrt{351}>1873/100$ and $\sqrt{187/213}>936/1000$. The second uses the positive series for $\log((1+z)/(1-z))$ at $z=169/250$.

Finally $hA$ increases on $0<h\le7/10$ because its derivative is $A-h/\sqrt{4-h^2}>0$ there. For example $U>\pi/3$ and $\arcsin(h/2)<\pi/6$ give $A>\pi/6$, whereas $h/\sqrt{4-h^2}<1/2$. Therefore
$$
J(h_*)=1-c-h_*A(h_*)>1-c-\frac7{10}Q>2c.
$$
This completes the proof.
