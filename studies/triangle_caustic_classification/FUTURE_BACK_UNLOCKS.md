# Where the triangle proof can travel

## Can the shape map be inverted by a smaller polynomial?

**N1 observation.** For fixed rational $T>1$ the two positive coordinates in §2 give rational squared side ratios and barycentrics on every rational input. These shapes are dense by continuity and surjectivity. The inverse at algebraic data is algebraic, since the two polynomial equations have a nonsingular isolated solution. Charge ratios can still involve real powers.

For [the three-charge problem](https://github.com/Foundation-0/point-charges) at Coulomb, $d=3/2$, $q_i\propto\lambda_i |v_i|^3$, $H=3S-I_2$ and $E=9A^2\prod\lambda_i J-2P$. This is the same sextic and log charge Jacobian as in the inverse equilibrium map. The 90 computations in §7 suggest testing whether a degree twelve equation suffices generically after removing extraneous factors. The degree fourteen specialization is a useful check on any proposed cancellation. One must lift projected roots to simultaneous real solutions in the open triangle.

## What if the shape and the exponent vary together?

**N0 connection.** For the centre-cut square in [incentre lattices](https://github.com/Foundation-0/incentre-lattices), a triangular sector with vertices $(-1,0),(1,0),(0,1)$ has side weights $(\sqrt{2},\sqrt{2},2)$. The height of its incenter is $\sqrt{2}-1$. These same normalized weights give the unique isotropic Riesz frame for the sector. This correspondence concerns the centre of one triangle. It gives no rigidity statement for an assembly of sectors.

For fixed shape the cubic of §4 predicts the approach to each vertex. When a triangle flattens the factor $B_0$ can tend to zero. Determine the joint scaling of the angle and $\tau$ at which the first-order displacement loses accuracy. A uniform bound for one fixed compact set of shapes would be a useful intermediate result.

## What survives an extra site or dimension?

**N0 obstruction.** With four planar sites, the three orthonormal columns of §2 give a projector of rank three. For a unit vector $z$ perpendicular to them the row identity acquires $-TD z_i z_j/\sqrt{w_i w_j}$. On the square with axial sites $(\pm1,0),(0,\pm1)$ put weights $(\tau,\tau,1-\tau,1-\tau)/2$ at the centre. The normalized Hessian is $\operatorname{diag}(0,2\alpha)$, all cubic derivatives vanish by central symmetry and two horizontal projections coincide. The moving charge map also has an extra barycentric degree of freedom. The three-site label proof stops here.

**N0 dimensional limit.** For a regular tetrahedron the centre has $S=I_3/3$. At $\alpha=1/2$ the normalized Hessian is zero and its adjugate vanishes automatically. Rank one and a single null line were essential in the plane. In higher dimensions try first restricting to a simple zero eigenvalue and retaining each transverse variance separately. A scalar transverse covariance would need its own hypothesis.

## Which matrix tests transfer?

**N0 operator identity.** Choose a positive pivot $a$ in a symmetric matrix with other diagonal $c$ and off-diagonal $b$. Eliminating that coordinate leaves $c-b^2/a$ and $\det H=a(c-b^2/a)$. In a network the same block operation is $Y_{PP}-Y_{PI}Y_{II}^{-1}Y_{IP}$ for invertible internal block. On the critical oval the derivative of the scalar complement along the null line is the contact test up to a positive factor. A network interpretation alone supplies neither the moment relation nor the cusp count.

For signed symmetric stability tests the transferable calculation is inertia under exact elimination. Here the determinant sign already suffices because the trace is $2\alpha>0$. Close to a zero a rounded determinant may lose that sign. An interval implementation could return an undecided result whenever zero is enclosed and use the integer Jacobian certificate to refine the box. For a nonsymmetric matrix, replacing it by its symmetric part changes the operator.
