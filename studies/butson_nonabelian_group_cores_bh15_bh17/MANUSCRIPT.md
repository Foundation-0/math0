# Exhaustive exclusion of bordered group cores for BH(15, 12) and BH(17, 12)

A Butson Hadamard matrix $BH(N,12)$ has entries in the twelfth roots of unity and satisfies $HH^*=NI_N$, where the matrix star denotes conjugate transpose. There is no such matrix at $N=15$ or $17$ whose core inside a border of ones is developed over a group of order $N-1$. This study covers abelian and nonabelian groups alike at these orders. Existence outside the bordered group form is a separate question.

The abelian exclusions at matrix orders 15 and 17 were already established in [Math0 #491, bordered abelian-core search](https://github.com/Foundation-0/math0/blob/40a10548c18cd642cb32278be8815a2fcca40434/studies/butson-bh12-abelian-cores/README.md). They are replicated here; the increment relative to that study is coverage of the dihedral group of order 14 and the nine nonabelian isomorphism classes of order 16. Neither study rules out all Butson matrices of these orders. Global priority is not asserted.

The **primary verifier** ([source](verify_butson_nonabelian.py)) runs the exhaustive search with packed integers. The **independent oracle** ([source](independent_oracle.py)) uses four coefficients and reconstructs the same finite search with separate code. Both compute the counts, classify the groups, and verify the positive control by multiplying a full matrix by its conjugate transpose.

## 1. The bordered equation

Write $z=\zeta_{12}$ and $A=\mathbb Z[z]$. Since $\Phi_{12}(z)=z^4-z^2+1=0$, the integral basis is $1,z,z^2,z^3$. Each $c_x$ is one of $1,z,\ldots,z^{11}$.

Let $G$ have order $N-1$. Index the rows and columns of the core by $G$ and set the entry in position $(u,v)$ to $c_{uv^{-1}}$. In $A[G]$ write $c=\sum_x c_x x$, with $c^*=\sum_x\overline{c_x}x^{-1}$. The row sum of the core is $\sum_x c_x$.

For rows $u,w$, the inner product of their core portions is the coefficient of $uw^{-1}$ in $cc^*$. Indeed $x=uv^{-1}$ and $y=wv^{-1}$ run through all pairs with $xy^{-1}=uw^{-1}$ as $v$ varies.

The border adds one to each row sum and to each inner product of two core rows. Hence orthogonality holds precisely when

$$
\sum_x c_x=-1,\qquad cc^*=N\,1_G-\sum_{x\in G}x.
$$

The coefficient at $1_G$ is automatically $N-1$. Inverting the row and column labels changes $uv^{-1}$ to $u^{-1}v$, and replacing $c_x$ by $c_{x^{-1}}$ reverses the quotient. These operations preserve the family and cover the left and right quotient conventions. The product form $c_{uv}$ follows by relabelling each column $v$ as $v^{-1}$, and transposition is valid because $HH^*=NI_N$ implies $H^*H=NI_N$.

## 2. Abelian subgroups of index two

At order 14, the number of Sylow seven-subgroups divides two and is one modulo seven, so there is a unique $K\cong C_7$. The same argument gives $C_3$ at order six. At either order a Sylow two-subgroup supplies an element $g$ of order two outside $K$. Its action on $K$ is multiplication by $1$ or $-1$.

This gives $C_{14}$ and $D_{14}$ at order 14, and $C_6$ and $S_3$ at order six. Here $D_m$ denotes the dihedral group of order $m$.

At order 16 an abelian group has an index-two subgroup by reducing a nontrivial cyclic factor modulo two. For a nonabelian group $G$, put $Z=Z(G)$. A finite two-group has nontrivial centre by the class equation. If $G/Z$ were cyclic, every element would be a power of one lift times a central element, so $G$ would be abelian. Thus $|Z|$ is either two or four.

If $|Z|=4$, take an order-two subgroup in $G/Z$ and its inverse image $K$. It has order eight and $K/Z$ is cyclic, so $K$ is abelian. If $|Z|=2$, choose $x\notin Z$ whose image is central in $G/Z$. Its conjugacy class is contained in $xZ$ and has size two. The centraliser $K=C_G(x)$ has index two. Its centre contains $\langle x,Z\rangle$, of order at least four. Therefore $K/Z(K)$ is cyclic and $K$ is abelian.

Each such subgroup of order eight is maximal and normal, since its index is two. The structure theorem for finite abelian groups gives the types $C_8$, $C_4\times C_2$ and $C_2^3$.

## 3. The half equations

Use additive notation on $K$, and pick $g\in G\setminus K$. Write $c=e+og$ with $e,o\in A[K]$. Define $\alpha(x)=gxg^{-1}$ and $h=g^2\in K$. Conjugation by $h$ acts trivially on $K$, so $\alpha^2=\mathrm{id}$. Also $\alpha(h)=h$. Write $s_e=\sum_x e_x$ and $s_o=\sum_x o_x$. Applying the character that is $1$ on $K$ and $-1$ on $Kg$ gives

$$
s_e+s_o=-1,\qquad |s_e-s_o|^2=|2s_e+1|^2=N .
$$

The part of $cc^*$ on $K$ is $ee^*+oo^*$. At $0$ its coefficient is $2|K|=N-1$. At each nonzero $j\in K$ the condition is

$$
(ee^*+oo^*)_j=-1.
$$

With $S=o\alpha(e^*)$, the remaining part of $cc^*$ is $Sg+(Sg)^*$. Since $(jg)^{-1}=(-\alpha(j)-h)g$, the coset equation is

$$
S_j+\overline{S_{-\alpha(j)-h}}=-1\qquad(j\in K).
$$

The primary verifier instead takes $R=e\alpha(o^*)$. The coset terms are then $Rg^{-1}+(Rg^{-1})^*$. The coefficient at $jg$ is $R_{j+h}+\overline{R_{-\alpha(j)}}$. Relabel the index by $j+h$ to get

$$
R_j+\overline{R_{-\alpha(j)+h}}=-1\qquad(j\in K).
$$

Thus the sign of $h$ depends on the choice of cross term. The minus sign belongs to $S$ with $h=g^2$, or to $R$ if the stored twist is $g^{-2}$. Both implementations check their formula by direct multiplication in a group with $h$ of order four.

The sum condition and the tests on the two cosets account for every coefficient of the bordered equation. They are sufficient, and that equation implies them together with the quotient norm. Every pair $(\alpha,h)$ with the stated properties defines an extension on $K\times\{0,1\}$ by

$$
(x,i)(y,j)=(x+\alpha^i(y)+ijh,\ i+j\bmod 2).
$$

The action squares to the identity and fixes $h$. These facts make the two parenthesisations agree because $ij+(i+j\bmod 2)k=jk+i(j+k\bmod 2)$. The identity is $(0,0)$ and each element has an inverse.

## 4. Why the finite search is exhaustive

Enumerate every vector $(m_0,\ldots,m_{11})$ of nonnegative integers with sum $|K|$. Its coefficient sum is $s=\sum_a m_a z^a$. Retain the vector if $(2s+1)\overline{(2s+1)}=N$. Add $|K|!/\prod_a m_a!$ to the ordered pool. Each valid pair has both halves in this pool, since $s_o=-1-s_e$ gives $2s_o+1=-(2s_e+1)$.

For each composition, choose a least frequent symbol among those present, breaking ties by exponent. Generate all distinct words with that symbol at $0$. Left multiplication of $c$ by an element of $K$ can put the symbol of $e$ at $0$. This preserves $cc^*$ because its required value is central.

Next replace $g$ by $yg$ for some $y\in K$. This translates the index of $o$ independently, keeps $\alpha$ fixed and changes the twist to $h+y+\alpha(y)$. Testing every fixed $h$ covers that change.

A bucket key stores $s$ and the autocorrelation at one lag from each nonzero pair $\{j,-j\}$. The omitted lag is the conjugate of the retained one. The two keys must add coordinatewise to $-1$, including their sum coordinate. This tests the whole within-$K$ condition. The search compares each word with earlier entries at the complementary key, counting each unordered pair once.

The order of the halves in a pair can be chosen freely. Replacing $c$ by $cg^{-1}=o+eg^{-1}$ preserves $cc^*$ and the sum. It swaps the halves and replaces $h$ by $-h$. Both twists are tested. A pair with identical halves would require $s_e=-1/2$, which is outside $A$.

The primary verifier forms automorphisms by assigning images to cyclic generators and checking that the map respects their orders and squares to the identity. It evaluates root products through exponent subtraction.

In signed radix 1024, every coefficient difference in a search equality is at most $4\cdot8^2+4\cdot8+1+17=306$ in magnitude. Reduction modulo the radix and induction prove that a packed zero in such an equality is a zero coefficient vector.

The independent oracle enumerates multiplicity vectors recursively, advances each pinned tail in lexicographic order, and uses polynomial multiplication and conjugation on four integer coefficients. It enumerates permutations of the nonidentity elements of $K$ and tests preservation of addition and the involution equation. Both engines test all twists fixed by each action.

## 5. The counts and the group census

| $N$ | $K$ | Ordered halves | Pinned halves | Actions | Pairs | Hits |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| 7 | $C_3$ | 78 | 26 | 2 | 4 | 4 |
| 15 | $C_7$ | 282,240 | 40,320 | 2 | 0 | 0 |
| 17 | $C_8$ | 2,657,032 | 336,952 | 4 | 624 | 0 |
| 17 | $C_4\times C_2$ | 2,657,032 | 336,952 | 6 | 832 | 0 |
| 17 | $C_2^3$ | 2,657,032 | 336,952 | 22 | 2,688 | 0 |

An action may be the identity. Pinned words can represent the same translation orbit more than once. A hit counts one pair and one tested $(\alpha,h)$ for which all coset coefficients equal $-1$.

The engines build the multiplication table for every tested extension, check the group laws and classify the tables up to isomorphism. The primary verifier filters by element orders and central element orders. It then tries all compatible images of a generating tuple, deriving the map on all elements and checking every product.

The oracle filters by element orders and centraliser sizes. It searches for a bijection by assigning one element at a time. Each assignment forces the images of products with assigned elements, so it can discard that branch at the first conflict. Every isomorphism must survive these constraints.

The [certificate](CERTIFICATES.json) maps each tested triple to its class in first-appearance order for its group order. It contains 4 triples at order six, 8 at order 14 and 136 at order 16. The two representatives at order 14 have $h=0$ and $\alpha(x)=x$ or $-x$ on the generator of $C_7$.

The table gives one tested triple for each class at order 16, in certificate order. For a cyclic $K$ write $x$ for its generator. For $C_4\times C_2$ take $x$ of order four and $y$ of order two. All unlisted generator images are fixed. The relations of $K$, the listed conjugation and $g^2=h$ specify the group even where names vary.

| Class | $K$ | Action $\alpha$ | $h$ | Group |
| ---: | :--- | :--- | :--- | :--- |
| 1 | $C_8$ | identity | $0$ | $C_8\times C_2$ |
| 2 | $C_8$ | identity | $x$ | $C_{16}$ |
| 3 | $C_8$ | $x\mapsto3x$ | $0$ | semidihedral |
| 4 | $C_8$ | $x\mapsto5x$ | $0$ | modular |
| 5 | $C_8$ | $x\mapsto-x$ | $0$ | $D_{16}$ |
| 6 | $C_8$ | $x\mapsto-x$ | $4x$ | $Q_{16}$ |
| 7 | $C_4\times C_2$ | identity | $0$ | $C_4\times C_2^2$ |
| 8 | $C_4\times C_2$ | identity | $y$ | $C_4\times C_4$ |
| 9 | $C_4\times C_2$ | $x\mapsto x+y$ | $0$ | $C_2^2\rtimes C_4$ with nontrivial action |
| 10 | $C_4\times C_2$ | $x\mapsto x+y$ | $y$ | $C_4\rtimes C_4$ with inversion |
| 11 | $C_4\times C_2$ | $x\mapsto-x$ | $0$ | $D_8\times C_2$ |
| 12 | $C_4\times C_2$ | $x\mapsto-x$ | $2x$ | $Q_8\times C_2$ |
| 13 | $C_4\times C_2$ | $y\mapsto 2x+y$ | $0$ | central product of $D_8$ and $C_4$ |
| 14 | $C_2^3$ | identity | $0$ | $C_2^4$ |

In class 9, conjugation by $x$ acts nontrivially on $\langle y,g\rangle\cong C_2^2$. In class 10, $y=g^2$ and conjugation by $x$ inverts $g$. In class 13, $g$ and $y$ generate a dihedral group of order eight with central involution $2x$. The central cyclic subgroup generated by $x$ meets it in that involution.

The index-two subgroup proof shows that these table checks exhaust all possible groups. There are five abelian and nine nonabelian classes of order 16. Every class has a tested triple. The zero hit counts at $N=15$ and $N=17$ therefore prove the exclusion.

## 6. A full positive control

At order seven, the halves with exponent words $(2,6,6)$ and $(4,10,10)$ pass for both actions on $C_3$ with $h=0$. Taking the identity action gives $C_6$. In the order of indices consisting of the border, $K$, then $Kg$, the following entries are exponents of $z$.

```text
0   0   0   0   0   0   0
0   2   6   6   4  10  10
0   6   2   6  10   4  10
0   6   6   2  10  10   4
0   4  10  10   2   6   6
0  10   4  10   6   2   6
0  10  10   4   6   6   2
```

Both engines reconstruct this matrix from a search hit. They check all 49 inner products in $A$, obtaining seven on the diagonal and zero everywhere else. The oracle explicitly forms the conjugate transpose and multiplies the two matrices using polynomial arithmetic.

## References

- A. T. Butson, *Generalized Hadamard matrices* (1962), introduced the root-of-unity extension of real Hadamard matrices. [Article](https://doi.org/10.1090/S0002-9939-1962-0142557-0)

- K. J. Horadam, *Hadamard Matrices and Their Applications* (2007), treats Butson matrices and the relation between Hadamard constructions and groups. [Book](https://doi.org/10.1515/9781400842902)

- W. de Launey, *Generalised Hadamard matrices which are developed modulo a group* (1992), studies group development for generalized Hadamard matrices. [Article](https://doi.org/10.1016/0012-365X%2892%2990624-O)

- P. H. J. Lampio, P. R. J. Östergård and F. Szöllősi, *Orderly Generation of Butson Hadamard Matrices* (2020), gives computational classifications at several small parameters. [Article](https://doi.org/10.1090/mcom/3453)
