# Where should the split stop?

Write $C$ for the infimum of $\|\rho*\rho\|_\infty$ over probability densities on $[0,1]$. Compressing the support to $[-1/4,1/4]$ doubles the peak, so the [table convention](https://github.com/teorth/optimizationproblems/blob/965c866653906f1a4bf5373ff30e21528bca0b3c/constants/1a.md) is $C_{1a}=2C$. The following upper bound comes from one probability density.

$$
 C_{1a}\le Q=
 \frac{30188977912979803589979777416581238520399375917077885853260481}
      {20090296715120097573607379078340635182037353515625000000000000}
 <1.502664611731.
$$

For $L$ cells with nonnegative heights $h_i$, put $S=\sum h_i>0$. On the unit interval give cell $i$ density $Lh_i/S$. Convolving two cell indicators gives a triangle of height $1/L$ at $(i+j+1)/L$. Hence the square interpolates linearly between successive knots, with endpoint values zero. On the shorter interval the peak is therefore

$$
 Q(h)=\frac{2L}{S^2}\max_k\sum_{i+j=k}h_ih_j.
$$

## Construction

Begin with [Xue Kang's 524,288 heights](https://github.com/genesis-wiki/sidon-autoconvolution/blob/a0941b12602c72b6f3635d2ca6bbb96648424dd0/data/witness.txt), also archived in [Kang's manuscript and data](https://doi.org/10.5281/zenodo.25338511). All indices start at zero. After line endings are normalised to LF, the SHA-256 of the input including its header is `1a95b6b204ae61634c749944ced10ccb40c1238b0737e5a3df26c1811727b815`. The original mass is $91795866939857498164$ and the maximum $12075591165117175014653223584509726$ occurs at $402606$. These give the comparison

$$
 Q_{\rm Kang}=
 \frac{791385942597119181760313660834429403136}
      {526655074202501425277981056443328960681},
 \qquad Q_{\rm Kang}-Q>\frac{8796}{10^{15}}.
$$

Add the 63 signed increments in the `peak.patch` array of [certificate.json](certificate.json) at their listed positions to obtain $a$. Tilt and round once, then split every cell in the same proportion,

$$
 b_i=a_i+\left\lfloor\frac{1138384\,i\,a_i+5\cdot10^{22}}{10^{23}}\right\rfloor,
 \qquad (h_{2i},h_{2i+1})=((D+u)b_i,(D-u)b_i)
$$

with $D=10^{14}$ and $u=124428063$. All cells remain nonnegative. The tilt exploits the identity $i+j=k$ on each convolution diagonal. Before rounding, multiplying heights by $1+ti$ multiplies every product on that diagonal by $1+tk+t^2ij$. The linear change therefore depends only on the knot. In the search, moving a single height by $d$ at position $j$ adds $2d a_{k-j}+d^2\mathbf 1_{k=2j}$ to knot $k$ of the current square. This made it possible to test small moves at many nearly tight knots. The final check uses all knots, including those far below the old peak.

The mass after rounding is $91795866940410277784$ with peak $12075591165210617280259941701495804$ at $517230$. After splitting there are $1048576$ cells with mass $18359173388082055556800000000000000$. The unique maximum at $1034461$ is

$$
 241511823303838428719838219332649908163195007336623086826083848.
$$

## Optimality for this last operation

For the fixed $b$ put $c=b*b$, extending by zero, and $M=\max c$. Divide the child coefficients by $D^2$ and put $t=u/D$. The odd and even rows respectively are

$$
 2(1-t^2)c_k,\qquad (1+t)^2 c_k+(1-t)^2 c_{k-1}.
$$

The odd peak always decreases with $|t|$. An adjacent pair limits how far this can go. For $t\ge0$ put $x=c_k,y=c_{k-1}$. The even row first meets the odd maximum at

$$
 r(x,y)=\frac{y-x+2\sqrt{M^2-xy}}{2M+x+y}.
$$

This is the nonnegative root of the equality of the two expressions with $c_k$ in the odd row replaced by $M$. The quadratic difference starts nonpositive. At the root the even row itself is nondecreasing, since

$$
 (x+y)^2(M^2-xy)-M^2(x-y)^2=xy\big(4M^2-(x+y)^2\big)\ge0.
$$

Indeed its half derivative there is $x-y+(x+y)r$, which is nonnegative by this identity. Convexity keeps it nondecreasing thereafter. Thus up to the first crossing the odd peak controls the maximum. After it, each even row that has crossed is nondecreasing, and the others are bounded by the decreasing odd peak. The continuous optimum on this ray is at the first crossing. For $t\le0$ exchange $x,y$ and repeat. Two adjacent integers per ray suffice on the grid.

[The verifier](peak.py) evaluates $\lfloor D r\rfloor$ by taking the integer square root of $4D^2(M^2-xy)$ before the final floor division. Rounding down this inner radical cannot change the quotient, since the other numerator term and the denominator are integers. A pair still strictly below the odd peak at the current grid floor cannot lower that floor. For both signs the adjacent pair ending at index $507911$ gives the minimum floor, $124428063$ for the positive sign and $124427992$ for the negative sign. Comparing both neighbours on each ray proves optimality **only over this common split grid for this parent**. The sparse changes and tilt are feasible choices.

## Consequence for sums

The [multiplicity argument](profiles.md) implies a quasi-Sidon construction with coefficient $2/\sqrt Q>1.63154466050514$ subject to the sparse difference input. Take the point law given by this step density and use the constraint $c^2\mu*\mu/2\le dx$ with $c=2/\sqrt Q$. The direction matters. An upper bound on the peak gives a **lower** construction coefficient via the lifting theorem. For the opposite direction one needs a lower bound on $C_{1a}$.

For completeness, allowing arbitrary probability measures on the unit interval with bounded convolution density does not lower the infimum. Convolve the measure with a probability density supported on $[0,\epsilon]$. Its square averages the old square and has no larger peak. Compress back to the unit interval, paying at most a factor $1+\epsilon$, and take $\epsilon$ to zero. Thus the necessary measure inequality gives the upper coefficient $2/\sqrt{C_{1a}}$ even without a density for the limiting point law.

## Sources and arithmetic

Kang's construction refines [the heights published by BalAlperen](https://github.com/BalAlperen/c1a-upper-bound/tree/3be301efa761995bafaf48f16ece17a89e31b926) in the lineage of Hurst, Kirschenman, Van Horn and Lin. See the [upstream notice](https://github.com/genesis-wiki/sidon-autoconvolution/blob/a0941b12602c72b6f3635d2ca6bbb96648424dd0/data/NOTICE.txt) and [changes](https://github.com/genesis-wiki/sidon-autoconvolution/blob/a0941b12602c72b6f3635d2ca6bbb96648424dd0/data/CHANGES.txt). The linked table records the earlier split constructions of Gebendorfer and Bal, and later refinements by Du, Wright and collaborators, and Tiruviluamala. Compare also [Kang's table submission](https://github.com/teorth/optimizationproblems/pull/1072). This directory supplies the changes and verification code. The original height file stays upstream.

The [earlier Sidon study](../studies/sidon-gramian-heritage/) used the same mass and knot normalization. Here a single integer square gives all parent coefficients, since Cauchy–Schwarz bounds each by $\sum b_i^2$, strictly smaller than the packing base. The [independent check](check_peak.py) bypasses the split identity. It squares both the initial and final polynomials directly modulo primes, checks the orders of the roots of unity and reconstructs each coefficient by the Chinese remainder theorem. Padding to twice the length prevents circular overlap. The product of the primes exceeds the corresponding sum of squares, so reconstruction is unique.
