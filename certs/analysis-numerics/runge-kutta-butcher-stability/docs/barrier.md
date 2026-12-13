# Why explicit order five takes at least six stages

Suppose a five-stage explicit Runge–Kutta method has order at least five on
general systems. Write $c=A\mathbf{1}$, $C=\operatorname{diag}(c)$ and
$c^2=Cc$. The argument uses the two rows from
[Hairer, Nørsett and Wanner, *Solving Ordinary Differential Equations I*, §II.5, Theorem 5.1](https://doi.org/10.1007/978-3-540-78862-1).
The [executable proof](../barrier.py) expresses the constant polynomial $1$
as a combination of the order residuals. Its coefficients belong to the
rational polynomial ring on the ten free entries of $A$ and the five weights.
Repeated nodes, negative weights and zero weights are all allowed.

## Order equations

In each word, read `A` as $A$ and `c` as $C$. A word $W$ stands for
$b^\top W\mathbf{1}$. Applying the letters from right to left to a stage
weight either attaches a new root ($A$) or adds a leaf at the root ($C$).
The exact counterpart starts with $1$, integrates from $0$ to $x$ for
each $A$, multiplies by $x$ for each $C$, then integrates from $0$ to $1$.
This gives the reciprocal tree densities used below.

| Order | Words | Required values in the same order |
|---|---|---|
| 2 | `c` | $1/2$ |
| 3 | `Ac`, `cc` | $1/6$, $1/3$ |
| 4 | `AAc`, `Acc`, `cAc`, `ccc` | $1/24$, $1/12$, $1/8$, $1/4$ |
| 5 | `AAAc`, `AAcc`, `AcAc`, `Accc`, `cAAc`, `ccAc`, `cccc` | $1/120$, $1/60$, $1/40$, $1/20$, $1/30$, $1/10$, $1/5$ |

These 14 of the 17 equations suffice. In particular,
$b^\top A(CAc)=1/40$ and $b^\top C A^2 c=1/30$.
The longest chain has one possible path in the strictly lower triangle, so

$$
1/120=b^\top A^3c=b_5a_{54}a_{43}a_{32}c_2.
$$

Thus $c_2$ and $w=b_5a_{54}$ are nonzero. With fewer stages there is
no such path, which already rules out order five.

## Two determinant identities

Set $d=Ac-c^2/2$ and form the rows

$$
\begin{aligned}
r &= b^\top A, & s &= r C,\\
g &= rA-r(I-C)/2, & k &= (r-b^\top(I-C))(C-c_5I).
\end{aligned}
$$

Stack $r,s,u$ into a matrix $T$, taking $u=g$ and then $u=k$.
For either choice the table gives

$$
T [c,\ c^2,\ d]
=
\begin{pmatrix}
1/6 & 1/12 & 0\\
1/12 & 1/20 & 0\\
0 & 0 & 0
\end{pmatrix}.
$$

For example, $s d = 1/40-(1/20)/2=0$. The program checks every
entry by expanding each row into word prefixes. Only stages 2 through 4
contribute because $c_1=d_1=0$ and the last column of $T$ vanishes.

Let $T_j$ denote column $j$ of $T$. Define

$$
X=d_2Tc-c_2Td,\qquad
Y=d_2Tc^2-c_2^2Td,\qquad Z=T_4.
$$

Subtracting the multiples of $Td$ removes stage 2. All three columns
belong to the span of $T_3,T_4$, hence $\det[X,Y,Z]=0$. Substituting
the displayed matrix yields

$$
0=d_2^2\left(\frac1{6\cdot20}-\frac1{12^2}\right)u_4
  =\frac{c_2^4}{2880}u_4,
$$

since $d_2=-c_2^2/2$. Thus both $g_4$ and $k_4$ vanish.
The first gives $0=-w(1-c_4)/2$, so $c_4=1$. The second now gives
$0=w(1-c_5)$, so $c_5=1$.

## Contradiction and polynomial verification

The first three entries of $A^2 c$ vanish by strict triangularity. The
last two meet $1-c_4=1-c_5=0$. The order equations therefore imply

$$
0=b^\top(I-C)A^2 c=1/24-1/30=1/120.
$$

Run `python3 -I -B barrier.py` to check the proof. Each of 33 steps
expands a claimed polynomial as a sum of polynomial multiples of
previously established zeros. The determinant steps replace columns
one at a time using cofactors. Cancellation uses only polynomial arithmetic.
For instance, set $a=120a_{32}a_{43}$ and $t=awc_2$. The chain gives $t-1=0$,
and the following identity eliminates the pivot from the determinant.

$$
u_4=2880(aw)^4\left(\frac{c_2^4}{2880}u_4\right)
      -(t-1)(1+t+t^2+t^3)u_4.
$$

The last step scales the contradiction to $1$. The verifier then
perturbs each of the 14 order targets and each of the 33 proof lines
separately and requires rejection of all 47 corruptions.

## Replay format

Run `python3 -I -B barrier.py --output data` to regenerate
[`barrier.jsonl`](../data/barrier.jsonl) or use `--check` for a byte comparison.
The first 14 rows assign each `key` the residual $\Phi(t)-1/\gamma(t)$ for
its `tree`, with the same parentheses as [`trees.jsonl`](../data/trees.jsonl).
The next 33 rows assign a fresh `key` the sum of earlier polynomials
times their respective `multipliers`. An empty map yields zero.
Each multiplier lists nonzero terms as a rational string paired with a
sorted list of variables. Repeated variables encode powers and an empty
list gives a constant. For example, `["-1/2",["a21","a21"]]` represents
$-a_{21}^2/2$. Replaying the rows must give exactly $1$ at `contradiction`.
