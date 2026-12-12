# Sparse rational proofs

The variable priority is $x>y>z$. Lex compares exponent triples from the
left. Grlex compares total degree first and breaks ties by lex. Grevlex
compares degree first and takes the smaller exponent at the last difference
as the larger monomial.

A polynomial is a list of terms `[i,j,k,n,d]` representing
$(n/d)x^iy^jz^k$. Terms have distinct exponent triples in descending lex
order for storage, regardless of the order used by division. The numerator
is nonzero and the fraction is reduced with positive denominator. The empty
list represents zero.

## What a row proves

[The constructor](multi_generate.py) maintains each new polynomial as a
combination of the original generators. It reduces every critical pair,
inserts nonzero monic remainders, removes redundant leading monomials and
reduces the remaining tails. [The checker](multi_verify.py) works from
immutable term lists and cancels terms in a separate pending coefficient
map. It never calls the constructor.

For input column $F$ and candidate basis $G$, the matrices `forward` and
`backward` must give $G=AF$ and $F=BG$. Multiplication checks every
coefficient. The checker requires monic basis elements and excludes every
term divisible by the leading monomial of another basis element.

For each unordered pair, let $m_i$ denote the leading monomial of $g_i$
and $L$ the least common multiple of $m_i,m_j$. The checker reconstructs

$$
S_{ij}=(L/m_i)g_i-(L/m_j)g_j=\sum_k q_{ijk} g_k.
$$

Every monomial of $q_{ijk}$ times $m_k$ must be strictly below $L$.
This excludes the tautological representation on the left. The checker
also divides each S-polynomial by $G$ and requires zero remainder.
Buchberger's criterion then gives the Gröbner property.

For any two completed divisions of a polynomial by this basis, the
difference of the remainders lies in the ideal. If nonzero, its leading
monomial must be divisible by some $m_i$. Both remainders contain only
irreducible monomials, which makes this impossible. This proves uniqueness
for any dividend at the fixed order. The 834 permutation divisions also
test the implementation on one ideal member and two further polynomials
per basis. All pair and probe lists are stored in the JSONL records.

## Lex elimination

If a pure $z$ polynomial belongs to the ideal, its leading monomial is
divisible by the leading monomial of a basis element. Under lex, that
element can contain only $z$. Repeated reduction proves that the pure
$z$ subset generates the intersection with $\mathbb Q[z]$.

The checker forms Sylvester matrices over the remaining polynomial ring
and expands their determinants by permutations. These specific systems
give the following raw determinants. Dividing by the stated leading
coefficient yields exactly the monic lex generator.

| System | Sylvester calculation | Determinant |
| --- | --- | --- |
| Circle and hyperbola | Eliminate $y$ from $y^2+z^2-5,yz-2$ | $z^4-5z^2+4$ |
| Twisted cubic cut by $x+y+z=1$ | Substitute $y=x^2$, eliminate $x$ from $z-x^3,x^2+x+z-1$ | $z^3-5z^2+7z-1$ |
| Viviani curve cut by $y=x$ | Eliminate $x$ from $2x^2+z^2-4,2x^2-2x$ | $4(z^4-6z^2+8)$ |
| Stewart platform with fixed orientation | Eliminate $x$ then $y$ with two leg differences | $16(z^2-5)$ |

The uncut twisted cubic has the parametrization $(t,t^2,t^3)$. A polynomial
in $z$ vanishing on it must vanish identically after $z=t^3$. Its lex
intersection is the zero ideal. These calculations impose no general
assumption that every resultant generates an elimination ideal.

The fixed-orientation example uses six constraints
$(x-a)^2+(y-b)^2+z^2-d=0$. The triples $(a,b,d)$ are $(0,0,18)$,
$(1,0,15)$, $(0,1,13)$, $(2,1,9)$, $(2,0,14)$ and $(1,2,7)$.
Subtracting the first equation from the next two gives $4-2x$ and
$6-2y$. The two ideal maps verify all six equations.

## Inconsistent systems

The unit basis has one row in `forward`. Each identity below rules out
a simultaneous zero over any field extension of the rationals.

$$
z(xy-1)-x(yz-1)-(x-z-1)=1,
$$

$$
-\tfrac12(x^2+y^2-1)+\tfrac{x+y+1}{2}(x+y-1)-(xy-1)=1.
$$

## Order dependence

For $f_1=xy-z,f_2=xz-y$, the member $2zf_1-yf_2$ gives $y^2-z^2$ in
the listed order and $2(y^2-z^2)$ in reverse. Both are nonzero. A second
example in the [README](README.md) has one zero remainder. All three
monomial orders exhibit both failures. Every permutation of each
certified basis yields zero on these members.

The following sizes are (maximum total degree, maximum coefficient bits).
For a reduced coefficient $n/d$ the bit measure is the larger of the
unsigned bit lengths of its numerator magnitude and denominator.

| Inputs | Grevlex | Lex |
| --- | --- | --- |
| $x^2-2,y^2-3,z^2+x+y-5$ | (2, 3) | (8, 9) |
| $x^2-3,y^2-2,z^2-2x-3y-1$ | (2, 2) | (8, 7) |

For example, the first lex basis contains
$z^8-20z^6+140z^4-400z^2+376$. The checker reduces every source basis
element by each target basis in the target order. The strict size
inequalities are witnesses for these inputs.
