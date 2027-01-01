# Why each row settles by step $L-1$

On a finite abelian group let $Ev=v+e$ and $Cv=v+c$, where $e$ has order $L$. Thus $EC=CE$ and $E^L$ is the identity. A row is an orbit of $E$. Write $x_t=G^t x_0$ and put $s_t(v)=1$ if $x_t(Cv)>0$ and 0 otherwise. Applying the copy rule at $v$ and at $Cv$ gives

$$
x_{t+1}(v)=x_t(E^{s_t(v)}v),\qquad
s_{t+1}(v)=s_t(E^{s_t(Cv)}v).
$$

The second equality uses commutation to read the test at $ECv=CEv$.

## Following unequal neighbours backwards

Call $v$ a wall at time $t$ if $x_t(v)\ne x_t(Ev)$. At a wall with bit $d=s_t(v)$ we claim

$$
s_{t-k}(E^{kd}v)=d \quad (0\le k\le t).
$$

This holds at time zero. For a wall at time $t+1$, consider the bits at $v,Ev$ at time $t$.

* With $10$ both sites read $Ev$, so no wall can form.
* With $00$ or $11$ both bits equal some $d$. The new bit is $d$ and the old wall at $E^d v$ supplies the rest of the history by induction.
* With $01$ the tests at $Cv$ and $CEv=ECv$ differ. Thus $Cv$ was a wall. Put $d=s_t(Cv)$. Both the new bit at $v$ and the old bit at $E^d v$ equal $d$.

In the last case induction at $Cv$ gives $s_{t-k}(CE^{kd}v)=d$ for $1\le k\le t$. The second update equality then gives
$s_{t-k+1}(E^{kd}v)=s_{t-k}(E^{(k+1)d}v)$.
Starting with $s_t(E^d v)=d$ proves the claim.

## One speed for all later times

At time $t\ge L-1$, suppose a row has walls with bit 1 at $u$ and bit 0 at $v$. Choose $0\le k<L$ with $E^k u=v$. The histories give opposite bits at $v$ at time $t-k$. Hence all walls agree on a bit $d$. Elsewhere both choices give the same value, so the entire row reads from $E^d$. A constant row can use either bit.

A wall at $v$ one step later comes from a wall at $E^d v$. If its new bit were $1-d$, its history would give that bit at $E^{1-d}v$ at time $t$. Together the histories would give a 0 at $v$ and a 1 at $Ev$. They meet after $L-1$ backwards steps since $E^L v=v$. Thus the row keeps its speed.

Writing $T=L-1$, iteration gives $x_{T+n}(v)=x_T(E^{nd}v)$ for every $n\ge0$. Taking $n=L$ on each row proves $G^{2L-1}=G^{L-1}$ for every input.

## Sharpness

For $L\ge2$ take $\mathbb Z/L\mathbb Z\times\mathbb Z/2\mathbb Z$. Let $E$ subtract one from the column and $C$ swap the rows. Both rows start with zero in column 0. Every other entry is 1 in the controlling row and $-1$ in the target row.

The target stays nonpositive, so the controlling row never changes. Target column 0 keeps its zero and each other column copies its predecessor. At time $t$ the zero columns are therefore precisely those with $i\le t$ among $0,\ldots,L-1$. Column $L-1$ is still $-1$ at $L-2$ and is zero at $2L-2$. Thus the comparison fails one step earlier. For $L=1$ the rule is the identity.

## Failure on the alternating group $A_4$

Number the even permutations of four letters by $4j+u$, where $0\le j<3$ and $0\le u<4$. Code $4j+u$ maps $x$ to $r^j(x)$ combined with $u$ by bitwise XOR, with $r=(1\ 2\ 3)$ fixing 0. Bit $i$ of a binary mask gives the value at site $i$.

Let $a,b$ be right multiplication by $r$ and $(0\ 1)(2\ 3)$ respectively. Take $C=a^2$ and $E=b\circ C$. Both have order three, but $E(C(0))=6$ and $C(E(0))=7$. Lean verifies the successive masks for $G$.

    431  3070  4061  1999  1022  4060  2015  2046  4062  2015

At times 2 and 5 the masks are 4061 and 4060, so $G^5\ne G^2$. The first repeat at 9 returns to time 6. The transient, meaning the number of steps before entering the cycle, is 6.

### Maximum transient for direct transport

Of the eight elements of order three, each commutes only with itself and its inverse among those eight. The Python verifier checks all 48 ordered noncommuting pairs of right translations and all 4,096 sign masks per pair. Site $i$ gets the tag $i+1$ on a set bit and $-(i+1)$ otherwise.

Replacing each tag by its initial real value preserves every copy decision, including zero on the nonpositive branch. A repeated tagged state therefore forces a repeat for every input with that mask. The tags themselves are real inputs. The maximum over the 196,608 tagged starts is thus exact and equals $8>5$.

For a witness take right multiplication by codes 4 and 9 for $E$ and $C$ respectively, with mask 862. At time 7 site 2 still holds 7. At time 8 the state is

    (9, -6, 3, 4, 9, 2, 3, 4, 9, -6, 3, 4)

The value 7 has disappeared and cannot return. Only sites 1, 5 and 9 change from then on, cycling through $(-6,2,-6)$, $(2,-6,-6)$ and $(-6,-6,2)$. The first repeat is at time 11, returning to time 8.

### The original two shifts

The rule $F$ reads $b(v)$ if the value at $v$ is positive and $a(v)$ otherwise. Lean verifies this orbit.

    330  2580  1185  490  2740  1195  3043  2495  4015  4095  4095

For $C=a^2$ and $E=b\circ C$, the moving frame reads $F^t(x_0)(C^t v)$. Its copying branch reads from $EC^t v$, whereas applying $G$ to the frame reads from $C^t E v$. These need not agree. Since $C^3$ is the identity, the frame preserves comparisons three steps apart. Mask 330 first satisfies that comparison at time 9, when all sites are 1.
