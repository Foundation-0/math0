# Adding points to the complete constant-weight layer

Put $D=d+1$, $s=\binom n2-1$, $r=n-3$ and $D>s$. Write $\Pi z=z-(\sum_i z_i)\mathbf1/D$ for projection onto the zero-sum hyperplane. Its dimension is $d$. The starting set is

$$
J_s=\{\Pi\mathbf1_A: A\subseteq[D],\ |A|=s\}.
$$

Its squared distances are $2(s-|A\cap B|)$, hence at most $s$ different values occur. [Eibl](https://github.com/friedrich-eibl/math/tree/45febcc/erdos-1088) adds the centre. How many points can one add if the enlarged set is allowed to determine considerably more distances?

## Four points

For $D\ge7$ take $J_5$ and the two simplices $-v_i,2v_i$ for $v_i=\Pi e_i$, $1\le i\le D$. All are distinct, since a negative vertex could coincide with a weight-five point only for $D=6$, and the positive doubled vertices have coordinate range two. Then

$$
f_d(4)\ge\binom{D}{5}+2D+1.
$$

The two squared distances from $2v_i$ to $J_5$ are $9-9/D$ and $5-9/D$ according as the support misses or contains $i$. They are also exactly the two possibilities from $2v_i$ to the negative simplex, for equal and unequal indices respectively. Thus every quadruple crossing from the doubled simplex to the rest has at least three cross edges with only two possible labels. Within the rest, the negative simplex sees $J_5$ at just $6-36/D$ and $8-36/D$. Each simplex alone is equilateral. This proves the bound. For $D=6$ the 25-point root example embedded in five dimensions already exceeds this count.

For $D=8$ this gives 72 points with eight distances, and for $D=9$ it gives 144 with four. [The extension argument](extensions.md) shows that in high dimension every point one could add must be on one of these simplex lines. [The scale equations](matching.md) bound the total additions by $2D+13$ for all sufficiently large $D$.

## Five or more points

For $n\ge5$ take two signed layers of integer vectors

$$
V_u=\{z\in\mathbb Z^D:\ \|z\|^2=r,\ \sum z_i=u\}.
$$

Use $J_s$, $t\Pi V_a$, $t\Pi V_b$ and the origin, with the following parameters.

| Condition | $a$ | $b$ | $t$ |
|---|---:|---:|---:|
| $D\ne2s$, $r$ even | 0 | 2 | $(2s-D)/2$ |
| $D\ne2s$, $r$ odd | −1 | 3 | $(2s-D)/2$ |
| $D=2s$, $r$ even | −2 | 2 | 1 |
| $D=2s$, $r$ odd | −1 | 1 | 1 |

Each integer vector has support size and sum of absolute values at most $r$. Since $2r<D$, two sparse vectors have a common zero coordinate, so projection cannot identify them or send a nonzero one to the origin. Equality with a projected indicator would require the support to contain either the whole $s$-set or its complement. The $s$-set is too large. If $D-s\le r$, then $|t|\ge(s-r)/2>1$, so differences of coordinates cannot equal one.

Write $S=s-s^2/D$. For $z\in V_u$ the squared cross distance to a projected indicator is

$$
S+t^2(r-u^2/D)+t(2s/D-1)u+t\left(u-2\sum_{i\in A} z_i\right).
$$

The expression in parentheses is between $-r$ and $r$ and congruent to $r$ modulo two because $z_i^2\equiv z_i\pmod2$. The first three terms have the same sum for $u=a,b$ because $t(a+b)=2s-D$. Thus there are at most $r+1=n-2$ cross labels. Any mixed $n$-set has at least $n-1$ cross edges.

Within the sparse union, the squared distances are $t^2(\|z-w\|^2-(u-v)^2/D)$ for $z\in V_u,w\in V_v$. The integer squared norm of the difference is even and between 2 and $4r$ for distinct vectors. The correction takes two values. This gives at most $4r<\binom n2$ labels. The centre sees at most three radii, so it too forces a repetition.

Counting only vectors with entries $0,\pm1$ gives the explicit bound

$$
\boxed{f_d(n)\ge\binom Ds+
\left(\binom r{(r+a)/2}+\binom r{(r+b)/2}\right)\binom Dr+2}.
$$

## A third layer for $n\ge26$

Let $c$ be the unused member of $\{-2,0,2\}$ if $r$ is even or $\{-1,1,3\}$ if it is odd. The largest *permitted* cross label above is

$$
W=S+t^2(r+ab/D)+|t|r>S .
$$

Choose $l$ from $-r,-r+2$ so that $x=|t|$ does not solve

$$
S+x^2(r-c^2/D)+x((2s/D-1)c+l)=W .
$$

At least one choice works, and there is a positive root $x$ because the leading coefficient is positive. Add $x\Pi V_c$. Its possible cross labels and those of the preceding sparse union share $W$ in their permitted lists, giving at most $2n-5$ possibilities in total. Even if some listed values do not occur, this bound holds. There is no coincidence between sparse layers since equality forces the scaled vectors to agree before projection, contradicting $x\ne|t|$ by their norms. Every vector of $V_c$ has both signs since $r\ge23>c^2$. Together with a zero coordinate this gives at least three values, excluding an indicator after projection.

The centre sees at most four radii. Without it, an $n$-set using two to $n-2$ points of $J_s$ has at least $2(n-2)$ cross edges. With $n-1$ such points the remaining point has only $n-2$ possible labels to them. With at most one, distribute the other at least $n-1$ points between the first two sparse layers combined and the third. The sum of the two internal edge counts is at least $(n-1)(n-3)/4>6r$, whereas their internal label counts are at most $4r$ and $2r$. This exhausts the cases. The same lower bound therefore holds with the coefficient of $\binom Dr$ replaced by the sum of the three largest binomial coefficients in row $r$.
