# Sharp CMI Constants and Dales-Zelazko Obstructions

## 1. Precise formulation

Let P be a probability distribution on a standard Borel sample space. Let

```
Z~ = (Z_{i,0}, Z_{i,1})_{i=1}^n ~ P^{2n},    S ~ Unif({0,1}^n)
```

be independent. Define X_i = Z_{i,S_i} and X_i' = Z_{i,1-S_i}. The algorithm W = A(X_1,...,X_n) may use independent randomness. For a measurable loss l in [0,1], write:

```
R(w)  = integral of l(w,z) dP(z)
R^(w) = (1/n) * sum_i l(w, X_i)
R     = E[R(W)]
T     = E[R^(W)]
delta = |R - T|
I     = I(W; S | Z~)
c     = I/n
```

Information is measured in nats. Put L = ln 2.

The two principal constants are:

```
C_iid = sup_{n,P,A,l, I>0}  sqrt(n) * delta / sqrt(I)
C_int = sup_{n,P,A,l, I>0, T=0}  n*R / I
```

These are different optimisation problems. A constant algorithm with Bernoulli(1/2) loss independent of its output gives I = 0 while E[(R(W) - R^(W))^2] = 1/(4n). A bound proportional solely to I/n cannot control the second moment in general.

We use N0 for an exact theorem or counterexample, N1 for an exact characterisation under additional hypotheses, and N2 for a question whose unrestricted resolution remains open.

## 2. The even binary information function

Define for -1 <= x <= 1:

```
phi(x) = D((1+x)/2 || 1/2)
       = ((1+x)/2) * ln(1+x) + ((1-x)/2) * ln(1-x)
```

where D(p||q) = p*ln(p/q) + (1-p)*ln((1-p)/(1-q)). On the interior:

```
phi'(x)  = atanh(x)
phi''(x) = 1/(1-x^2)
```

The power series phi(x) = sum_{j>=1} x^{2j} / ((2j-1)(2j)) implies phi(x) >= x^2/2 with strict inequality for 0 < |x| <= 1.

## 3. Theorem 1: Exact relaxed hypercube frontier (N0)

Let S be uniform on the hypercube and let Y be the output of an arbitrary channel from S. For measurable coefficients a_i(Y) in [-1,1], define:

```
b = (1/n) * E[ sum_i (-1)^{S_i} * a_i(Y) ]
```

Then I(S;Y) >= n * phi(|b|). Every value b in [-1,1] is attainable.

**Proof.** For fixed Y = y, let Q_y be the posterior of S and U the uniform prior. The relative-entropy variational inequality gives, for t >= 0:

```
D(Q_y || U) >= t * E_{Q_y}[ sum_i (-1)^{S_i} a_i(y) ] - sum_i ln cosh(t * a_i(y))
```

Because |a_i| <= 1, we have sum_i ln cosh(t*a_i(y)) <= n * ln cosh(t). Averaging over Y, reversing signs if necessary, and optimising over t:

```
I(S;Y) >= n * sup_{t>=0} { t*|b| - ln cosh(t) } = n * phi(|b|)
```

For equality, let E_i be independent Bernoulli variables with Pr(E_i = 1) = (1-b)/2. Set Y_i = S_i xor E_i and a_i(Y) = (-1)^{Y_i}. Then Y is uniform, the score is b, and I(S;Y) = n*phi(b). This proves both directions.

**Sharp square-root coefficient.** Since phi(x)/x^2 -> 1/2 as x -> 0:

```
C_cube = sqrt(2)
```

This coefficient is approached at vanishing nonzero information. There is no nonzero equality witness for the quadratic relaxation because phi(x) > x^2/2 away from zero. The binary symmetric channel attains the exact nonlinear frontier.

**Variance-aware refinement.** Define V = (1/n) * sum_i E[a_i(Y)^2]. Using ln cosh(u) <= u^2/2 before optimisation gives b^2 <= 2V * I(S;Y)/n. A stronger version follows from concavity of z -> ln cosh(t*sqrt(z)):

```
I(S;Y)/n >= phi(|b| / sqrt(V))
```

when V > 0. For the loss-difference application, V <= R + T, giving (R-T)^2 <= 2(R+T)c. Solving the quadratic when R >= T gives R <= T + c + sqrt(c^2 + 4Tc).

## 4. Exact finite-sample combinatorics

Let eps_i be independent uniform signs. The hypercube score B_n = sum_i eps_i has exact mass function Pr(B_n = n-2j) = 2^{-n} * binom(n,j). Consequently:

```
E|B_n| = (n / 2^{n-1}) * binom(n-1, floor((n-1)/2))
```

This follows by telescoping (n-2j)*binom(n,j) = n*[binom(n-1,j) - binom(n-1,j-1)].

For a deterministic output cell containing exactly m selectors, the maximal aligned score is the sum of the largest m hypercube scores. Define B_r = sum_{j=0}^r binom(n,j) and choose r with B_{r-1} < m <= B_r. The maximum conditional average normalised score is exactly:

```
[ sum_{j=0}^{r-1} (n-2j)*binom(n,j) + (m - B_{r-1})*(n-2r) ] / (n*m)
```

A Hamming ball supplemented by the required number of points in its outer layer attains this expression.

## 5. Theorem 2: Sharp iid square-root constant (N0)

Under the iid assumptions of Section 1:

```
(R - T)^2 <= I / (n * ln 2)
C_iid = 1 / sqrt(ln 2)
```

The result holds for every fixed n >= 1, and the coefficient is attained.

**Proof, step 1: Reduction to random-order Bernoulli experiments.**

Introduce auxiliary independent uniforms and replace every evaluated loss u in [0,1] by a Bernoulli mark having success probability u. This preserves its expectation. Let Y_i denote the resulting ordered pair of marks in row i.

Because the selected sample is iid with law P^n regardless of S, we have S independent of W. Entropy subadditivity and data processing give:

```
I = n*L - H(S | W, Z~)
  >= sum_i { L - H(S_i | W, Y_i) }
  = sum_i I(S_i; Y_i | W)
```

Fix W = w, and define p_i(w) = E[l(w, X_i) | W=w] and q(w) = R(w). The training mark is Bernoulli(p_i(w)). The ghost mark is independently Bernoulli(q(w)).

The observed pair Y_i = (M_{i,0}, M_{i,1}) is recorded in **slot order**: the first coordinate is the mark at supersample position (i,0) and the second at (i,1). The selector S_i determines which slot is the training mark and which is the ghost mark. The order is not independently randomised; S_i itself is the order.

**Step 2: Exact row information.**

Suppress indices. Set m = p + q - 2pq and v = |q - p|. The marks disagree with probability m. Equal marks reveal nothing about their order. Conditional on disagreement, the posterior bias has magnitude v/m. Thus the exact row information is:

```
F(p,q) = m * phi(v/m)
```

with the continuous convention F = 0 when m = 0.

For fixed v, differentiation gives d/dm [m*phi(v/m)] = (1/2)*ln(1 - v^2/m^2) <= 0. Also m = (1 + v^2 - (p+q-1)^2)/2 <= (1+v^2)/2. The least information for a specified row gap therefore occurs at p + q = 1.

Define:

```
h(v) = ((1+v^2)/2) * phi(2v/(1+v^2))
```

We have established I >= sum_i E[h(|q(W) - p_i(W)|)].

**Step 3: Global quadratic minorant.**

For 0 < v < 1, direct differentiation gives:

```
h'(v)  = ln((1+v)/(1-v)) + v * ln((1-v^2)/(1+v^2))
h''(v) = 2/(1+v^2) + ln((1-v^2)/(1+v^2))
```

The second derivative is strictly decreasing. Since h(0) = h'(0) = 0:

```
h(v)/v^2 = integral_0^1 (1-u) * h''(u*v) du
```

Consequently h(v)/v^2 decreases strictly on (0,1). At the endpoints, lim_{v->0} h(v)/v^2 = 1 and h(1) = L. It follows that:

```
h(v) >= L * v^2
```

with equality precisely at v = 0, 1. Finally:

```
I >= L * sum_i E[(q(W) - p_i(W))^2]
  >= n*L * (E[q(W)] - (1/n)*sum_i E[p_i(W)])^2
  = n*L * (R - T)^2
```

**Step 4: Exact witness.**

Let P be uniform on [0,1]. The learner returns its entire training sample, and l(w,z) = 1{z not in w}. Almost surely all 2n supersample points are distinct. Hence T = 0, R = 1, I = nL. Therefore sqrt(n)*|R-T|/sqrt(I) = 1/sqrt(L). This proves sharpness.

## 6. Theorem 3: Exact non-asymptotic minimax frontier (N0)

Define G_n(c) = sup{|R-T| : I(W;S|Z~) <= n*c} for 0 <= c <= L. The supremum ranges over iid learning problems and randomised algorithms.

Let H be the lower convex envelope of h on [0,1]. Then:

```
G_n(c) = H^{-1}(c)
```

for every positive integer n. The function H has an explicit one-dimensional description. There is a unique a in (0,1) satisfying h(a) + (1-a)*h'(a) = L. It obeys the certified bracket:

```
3/5 < a < 61/100
```

Then:

```
H(x) = h(x)                       for 0 <= x <= a
H(x) = h(a) + (x-a)*h'(a)         for a <= x <= 1
```

**Proof of the envelope.** The derivative h'' decreases from 2 to negative infinity and has exactly one zero. For B(x) = h(x) + (1-x)*h'(x) - L, we have B'(x) = (1-x)*h''(x). Thus B first increases and then decreases. Moreover B(0) = -L and B(1) = 0. The strict signs at 3/5 and 61/100 are certified in the verifier.

The tangent at a reaches (1,L), lies below h, and joins the initial convex portion of h. Every convex minorant is bounded above by this chord between a and 1.

**Upper bound on the achievable gap.** Since H <= h, and H is nondecreasing and convex:

```
c >= (1/n) * sum_i E[H(|q-p_i|)]
  >= H((1/n) * sum_i E[|q-p_i|])
  >= H(|R-T|)
```

**Matching finite-alphabet construction.** Fix v in [0,1] and set p = (1-v)/2, q = (1+v)/2. Let P be uniform on N sites. The algorithm returns a binary table W = (W_1,...,W_N). Conditional on the training sample, its coordinates are independent, with Pr(W_j = 1 | X) = p if j occurs in the training sample, and q otherwise. Use loss l(W,j) = W_j.

Then T = p and R - T = v*(1-1/N)^n. Whenever the 2n supersample sites are distinct, the conditional channel factors into n independent slot-order experiments. Its information is exactly n*h(v).

The collision probability is bounded by binom(2n,2)/N. The stronger finite-N inequality I <= n*h(v) holds. By the chain rule:

```
I(S;W | Z~) <= sum_i I(S_i; W | Z~, S_{-i})
```

After fixing all other selectors, a row either produces the two-site experiment, a one-site marginal of it, or a constant channel. Each costs at most h(v). For the one-site marginal, the channel has information phi(v)/2, and phi(v)/2 <= L*v^2/2 <= h(v) since phi(v)/v^2 increases to L and h >= L*v^2.

Independent flagged mixing of two learners gives the corresponding convex combination of their gaps and information costs. Thus the entire lower convex envelope is achievable in closure.

**Dual certificate.** The exact frontier also admits a supporting-line formulation:

```
H(x) = sup_{lambda>=0} { lambda*x - max_{0<=v<=1} [lambda*v - h(v)] }
```

For x < a, a certificate is lambda = h'(x). For a <= x <= 1, the single certificate lambda = h'(a) supports the entire linear portion.

**Small-information behavior.** Since h(v)/v^2 -> 1:

```
lim_{c->0} G_n(c) / sqrt(c) = 1
```

The global sharp coefficient 1/sqrt(ln 2) comes from the large-gap endpoint.

## 7. When is the exact frontier attained?

The supremum in Theorem 3 need not be a maximum.

For n = 1, take the circle with its uniform probability measure. Let w determine an arc of length q = (1+v)/2, and let l(w,z) be its indicator. Put p = 1-q and define:

```
f_w(z) = p/q   if l(w,z) = 1
f_w(z) = q/p   if l(w,z) = 0
```

For 0 < v < 1, the learner can sample w from density f_w(z) dw given training observation z. Translation invariance gives integral of f_w(z) dw = 1. This realises the exact pair (v, h(v)).

There is a more general criterion for the linear portion of the frontier. Suppose x = tau*a + (1-tau) with 0 <= tau <= 1, and write p = (1-a)/2, q = (1+a)/2. Define:

```
K_n(a) = q*(p/q)^n + (1-q)*(q/p)^n
```

Then exact attainment on this portion is possible precisely when:

```
tau * K_n(a) <= 1
```

### 7.1 Sufficiency

Use the circle construction, but now assign the arc-output branch the subprobability density tau * (product_i f_w(z_i)) dw. Holder's inequality gives:

```
integral of (product_i f_w(z_i)) dw <= (product_i (integral of f_w(z_i)^n dw)^{1/n}) = K_n(a)
```

The stipulated inequality makes this a valid subprobability kernel. Use the remaining probability for the tagged memorisation learner of Theorem 2.

On the arc branch, the posterior of the selector factors by rows, and the row information is h(a). On the memorisation branch the information is nL. The resulting gap and cost are exactly:

```
x = tau*a + 1 - tau,    c = tau*h(a) + (1-tau)*L
```

### 7.2 Necessity: equality characterisation lemma

The necessity direction requires a precise characterisation of when equality holds throughout the chain of inequalities. We prove this as a separate lemma.

**Lemma (equality conditions).** Equality G_n(c) = H^{-1}(c) at an interior point x = tau*a + (1-tau) with 0 < tau < 1 requires all of the following:

(a) **Conditional row factorisation.** Equality in H(S|W,Y) <= sum_i H(S_i|W,Y_i) holds if and only if, conditional on (W, Z~), the selector coordinates S_i are independent. This is the standard equality condition for entropy subadditivity: the joint entropy equals the sum of marginals exactly when the variables are independent.

(b) **Binary losses on the branch.** Equality in the Bernoulli marking data-processing step holds if and only if the loss l(w,z) takes only values in {0,1} almost surely on the branch. For a continuous loss value u in (0,1), the Bernoulli mark with success probability u strictly loses information.

The mapping from u to Bernoulli(u) is not injective. The marked channel has strictly smaller mutual information than the original loss channel whenever the loss distribution has non-degenerate support in (0,1).

(c) **Common sign and row gaps in {a,1}.** Strict Jensen inequality for the convex envelope H on the linear piece forces every interior row gap |q-p_i| to equal either a or 1, with a common sign across rows. If any row gap were strictly between 0 and a, or strictly between a and 1, the strict convexity of h on [0,a) and the strict inequality H < h on (a,1) would make the Jensen gap strictly positive.

(d) **Row cost identity.** F(p,q) = h(v) if and only if p + q = 1. This follows from the strict decrease of m -> m*phi(v/m) for fixed v: the minimum over m at fixed v is attained uniquely at the maximal feasible m, which occurs at p + q = 1.

**Proof of (a).** The inequality H(S|W,Y) <= sum_i H(S_i|W,Y_i) is entropy subadditivity. Equality holds if and only if the conditional joint distribution factors as a product of its marginals, which is the definition of conditional independence.

**Proof of (b).** The Bernoulli marking replaces a loss value u in [0,1] by an independent Bernoulli(u) random variable. The data-processing inequality gives I(S; marked channel) <= I(S; original channel). Equality holds if and only if the marking is a sufficient statistic, which requires the original loss to be recoverable from the mark.

Since Bernoulli(u) and Bernoulli(u') have the same distribution when u = u', the marking is injective only on {0,1}. For any u in (0,1), distinct loss values u != u' can produce identically distributed marks, strictly reducing information unless the loss is almost surely binary.

**Proof of (c).** On the linear portion [a,1], H is affine with slope h'(a). The Jensen gap for a row with gap v is H(v) minus the linear interpolation. For v in (a,1), H(v) = h(a) + (v-a)*h'(a) < h(v) because h is strictly convex on [0,a) and the tangent at a lies strictly below h on (a,1).

For v in (0,a), H(v) = h(v) and the Jensen gap is zero only at the endpoints of any interval where h is strictly convex. The only way to achieve zero total Jensen gap while mixing rows is for every row gap to be at an endpoint of the linear piece, namely a or 1, with a common sign so that the signs do not cancel in the average.

**Proof of (d).** For fixed v = |q-p|, the function m -> m*phi(v/m) is strictly decreasing in m (as shown in Theorem 2, step 2). The constraint m = p + q - 2pq = (1 + v^2 - (p+q-1)^2)/2 is maximised when p + q = 1, giving m = (1+v^2)/2. At this maximum, F(p,q) = ((1+v^2)/2)*phi(2v/(1+v^2)) = h(v). For any other (p,q) with the same v, m is strictly smaller and F(p,q) > h(v).

**Derivation of the posterior ratio identity.**

From (a), the posterior of S given (W=w, Z~) factors by rows. From (d), each interior row satisfies p_i + q = 1. From (b), the losses are binary on the branch.

For an interior output w, write Q_w for the conditional law of the marked training vector and P_w for the one-point marked ghost law. Comparing the posterior probabilities of the selectors 0^n and 1^n:

```
Q_w(dx) * P_w^n(dy) = [ (product_i r(x_i)) / (product_i r(y_i)) ] * P_w^n(dx) * Q_w(dy)
```

where r(1) = p/q and r(0) = q/p on the binary marks. This identity follows from (a) and (d): the row factorisation means the posterior ratio between any two selectors is the product of per-row likelihood ratios, and p+q=1 forces the per-row ratio to be r(x_i)/r(y_i).

After division and integration, normalisation yields:

```
Q_w(dx) = (product_i r(x_i)) * P_w^n(dx)
```

Since the training and ghost marks use the same conditional Bernoulli mechanism, the unequal likelihood ratios force the loss to be binary almost surely on this branch (by (b)). Hence the unmarked conditional training density is product_i f_w(z_i).

The unconditional training law is P^n, so:

```
P^n >= tau * integral of f_w^{tensor n} dP^n dmu(w)
```

where mu is the conditional distribution of the interior output. For every finite measurable partition P, apply this domination to the rectangles B^n, divide by P(B)^{n-1}, and sum over positive-mass cells:

```
1 >= tau * integral integral of (E_P[f_w | P])^n dP dmu(w)
```

Increasing generating partitions and bounded convergence imply:

```
1 >= tau * K_n(a)
```

For the strictly convex portion 0 < x < a, the same proof has tau = 1 and a replaced by x. Strict Jensen gives K_n(x) > 1 when n >= 2.

**Consequences.**

- For n = 1, the entire frontier is attainable.
- For n >= 2, the strictly convex interior generally gives a supremum without a maximiser.
- The global quadratic constant nevertheless has an exact maximiser for every n.

## 8. Theorem 4: Sharp interpolative constant (N0)

If R^(W) = 0 almost surely, then:

```
R <= I / (n * ln 2)
```

The coefficient is exactly 1/ln 2.

**Proof.** Condition on (W, Z~). A row having a positive loss in one of its entries must have that entry in the ghost sample. Otherwise the empirical loss would be positive. Let B be the number of such rows. The selector has at most 2^{n-B} possible values. Hence:

```
H(S | W, Z~) <= (n - E[B]) * L
```

Therefore I >= L * E[B]. The sum of ghost losses is at most B. Taking expectations gives n*R <= E[B], proving the assertion.

The memorisation witness gives equality. More generally, independently choose the memorisation learner with probability theta, and a zero-loss constant learner otherwise. Include the branch flag in the output. Then T = 0, R = theta, I = theta*n*L. Thus every information budget on the interpolating frontier is exactly attainable.

This proof also works for evaluated CMI because the evaluated loss matrix itself identifies the forced selector coordinates.

## 9. Theorem 5: Sharp fast-rate family with nonzero training loss (N0)

For beta > 1, consider the optimal constant in R <= beta*T + C_beta * c.

Let lambda_beta be the unique positive solution of:

```
e^{lambda_beta} + e^{-beta*lambda_beta} = 2
```

Then:

```
C_beta = 1 / lambda_beta
```

**Upper certificate.** For u,v in [0,1], consider:

```
G(u,v) = (1/2) * (e^{lambda*u - beta*lambda*v} + e^{lambda*v - beta*lambda*u})
```

This is convex on the square. Its maximum is attained at a vertex. At the four vertices, its values are 1, e^{(1-beta)*lambda}, (e^lambda + e^{-beta*lambda})/2, (e^lambda + e^{-beta*lambda})/2. For lambda = lambda_beta, all are at most 1.

The uniform selector reference measure therefore satisfies:

```
E_ref exp[ lambda_beta * sum_i (l_ghost,i - beta*l_train,i) ] <= 1
```

Applying the KL variational inequality yields I >= n * lambda_beta * (R - beta*T).

**Matching lower bound.** Take the lookup-table construction from Section 6 with arbitrary Bernoulli parameters:

```
p = s * e^{-beta*lambda_beta},    q = s * e^{lambda_beta}
```

for sufficiently small positive s. Its limiting information cost is:

```
F(p,q) = (p+q-2pq) * D( q*(1-p)/(p+q-2pq) || 1/2 )
```

Since e^{lambda_beta} + e^{-beta*lambda_beta} = 2, continuity of binary KL gives:

```
lim_{s->0} F(p,q) / (q - beta*p) = lambda_beta
```

The matching upper and lower coefficients prove sharpness.

**Particular case beta = 2.** Put x = e^lambda. The defining equation becomes:

```
x^3 - 2x^2 + 1 = 0 = (x-1)(x^2 - x - 1)
```

Thus:

```
C_2 = 1 / ln((1+sqrt(5))/2)
```

The verifier certifies:

```
2078/1000 < C_2 < 2079/1000
```

It also checks the explicit rational rare-event witness p = 382/100000000, q = 1618/100000000, for which 1000*(q-2p) > 2078*F(p,q). This gives a concrete lower certificate in addition to the exact limiting argument.

## 10. Full CMI, joint evaluated CMI and rowwise information

Let L = (l(W, Z_{i,b}))_{i,b} be the evaluated loss matrix. Define:

```
I_eval = I(L; S | Z~)
I_row  = sum_i I(L_i; S_i | Z~)
```

Then I_row <= I_eval <= I. A prediction-based functional CMI also dominates the loss-table information whenever the evaluated loss is a measurable function of predictions and the supersample.

### 10.1 Rowwise sharpness of sqrt(2)

On a nonatomic domain, draw one common random sign. With probability (1+v)/2, use the memoriser. Otherwise use its complementary loss. The expected gap is v, and every row separately has information phi(v). Therefore I_row = n*phi(v). The rowwise sharp square-root coefficient is sqrt(2).

The joint evaluated information of exactly the same construction is I_eval = (n-1)*L + phi(v). The common sign produces dependence between the row posteriors.

### 10.2 Exact finite-dimensional formulation of joint evaluated CMI (N1)

For binary vectors t,g in {0,1}^n, let K(t,g) be a probability law on training and ghost marks. Define the compact convex set:

```
K_n = conv{ delta_t tensor Bern(q)^{tensor n} : t in {0,1}^n, 0 <= q <= 1 }
```

Let sigma_s swap row entries according to s, and define K-bar = 2^{-n} * sum_s (sigma_s)_# K. Write H for discrete entropy and b(K) = (1/n) * E_K[sum_i (g_i - t_i)]. Then the exact evaluated-CMI cost in closure is:

```
J_n(x) = min_{K in K_n, b(K)=x} (H(K-bar) - H(K)) / n
```

**Proof.** Independent Bernoulli marking preserves expected losses and decreases information. Conditional on the learned output, the ghost marks are iid Bernoulli with parameter R(W). Conditional on their latent state, the training marks can have any joint law. Thus the marked distribution belongs to K_n.

Dropping the supersample from the observation decreases information. The randomised swapping channel then has information I(S; sigma_S(t,g)) = H(K-bar) - H(K).

Conversely, sample a finite mixture representation of K, generate a random lookup table on N sites with the chosen ghost probability, and overwrite the selected training sites with the chosen training marks. On a collision-free supersample the evaluated channel is exactly the desired one. The error vanishes as N -> infinity.

Compactness and continuity give the stated minimum in the finite-dimensional optimisation.

For a loss taking at most k values, binary losses already suffice for these unrestricted frontiers whenever k >= 2. For k = 1, the loss is constant and the gap vanishes.

### 10.3 Strict separation for finite n >= 2

Let C_{eval,n} denote the sharp coefficient for joint evaluated CMI. Then:

```
1/sqrt(L) < C_{eval,n} <= sqrt(768/385) < sqrt(2),    n >= 2
```

Furthermore:

```
lim_{n->infinity} C_{eval,n} = 1/sqrt(L)
```

**Strict lower bound.** In the common-sign example, choose eps = 2^{-4n} and v = 1 - 2*eps. Its information per observation is c = L - H_b(eps)/n. Since:

```
H_b(eps) > eps * ln(1/eps) = 4n*eps*L > 4n*eps*(1-eps)*L
```

we obtain c < L*(1-2*eps)^2. This gives a strict improvement over the full-CMI witness ratio.

**Upper bound.** Symmetrise the binary training/ghost channel over row permutations. This preserves the gap and cannot increase information, by convexity of mutual information in the channel.

Let m be the common mismatch probability, and let c denote the information per observation of this symmetrised channel. The rowwise argument gives delta^2 <= 2*m*c and c >= phi(delta).

For i != j, put e_0 = E[(G_i - T_i)*(2*G_j - 1)]. Conditional independence of the ghost marks implies:

```
2*e_0 = E[(2q-1)^2] - (1-2m)
```

so m <= 1/2 + e_0. The observer of the marked loss table and S_j can determine G_j. Conditional Pinsker bounds the correlation with the unseen sign S_i, giving |e_0| <= sqrt(2*I(S_i; L, S_j)).

Entropy subadditivity after revealing S_j and exchangeability imply:

```
(n-1) * I(S_i; L, S_j) <= n*c
```

Hence, for n >= 2, m <= 1/2 + 2*sqrt(c).

If c <= 1/64, then delta^2/c <= 2m <= 3/2. Otherwise, if delta^2 < c, the desired bound is immediate. In the remaining case:

```
c >= phi(delta) >= delta^2/2 + delta^4/12 > delta^2 * (1/2 + 1/768)
```

Thus delta^2/c <= 768/385.

**Asymptotic limit.** After row symmetrisation, the latent state may be represented by the training count j and ghost parameter q. Given this state the training mark vector is uniform among weight-j vectors.

Conditioning on that latent state increases the selector information by at most 2*ln(n+1). To see this, write:

```
I(S; L, j, q) <= n*c + H(j | L) + I(q; S | L)
```

Given (L, k) where k is the ghost count, q is independent of S, so I(q; S | L) <= H(k | L) <= ln(n+1). Also H(j | L) <= ln(n+1). Thus the total increase is at most 2*ln(n+1).

Now condition on (j, q). The training marks are uniform among weight-j vectors, the ghosts are iid Bernoulli(q), and S is uniform. Running the Theorem 2 row argument conditional on this latent state gives:

```
n*c + 2*ln(n+1) >= n*L*delta^2
```

Along any sequence with c bounded away from zero, this implies the desired asymptotic upper bound. Along sequences with c -> 0, the previous mismatch inequality gives limsup delta^2/c <= 1. The memorisation lower bound completes the proof.

This gives an exact variational characterisation and rational bounds for the evaluated quantity, without asserting an unproved elementary closed form for every finite n.

## 11. Exact finite shattered-domain minimax value (N0)

Let a class shatter d points. Fix a distribution on those points with probabilities p_1,...,p_d. For zero-one prediction:

```
inf_A sup_{h in {0,1}^d} E[R_h(A)] = (1/2) * sum_{j=1}^d p_j * (1-p_j)^n
```

**Proof.** Choose the target labels independently and uniformly. Whenever point j is absent from the training sample, its label remains a fair independent bit. Every learner has conditional error 1/2 there. The absence probability is (1-p_j)^n. Summing gives the lower bound.

A learner that memorises observed labels and independently guesses each unseen label achieves the same risk for every target.

For n >= d >= 2, take p_1 = ... = p_{d-1} = 1/(n+1) and p_d = 1 - (d-1)/(n+1). Then:

```
n * R_minimax >= ((d-1)/2) * (n/(n+1))^{n+1} >= (d-1)/8
```

The final inequality follows from monotonicity of (1-1/m)^m for integers m >= 2.

For consistent learners, Theorem 4 implies that some realisable target satisfies:

```
I >= (d-1) * ln 2 / 8
```

The asymptotic lower coefficient from this explicit family is (d-1)/(2e) for nR.

### 11.1 Exact consistent-learner CMI on the shattered domain

For fixed supersample locations x, write V_s for the distinct sites selected by s. The fair-completion learner has output distribution:

```
Q_s(w) = 2^{|V_s|-d} * 1{w agrees with the target on V_s}
```

Its CMI is exactly:

```
E_x [ 2^{-n} * sum_s D(Q_s || 2^{-n} * sum_t Q_t) ]
```

It minimises worst-target full CMI among consistent predictors on this finite shattered domain.

To see this, symmetrise any consistent learner by independent uniform label flips, undoing the flips in the output. Convexity of mutual information in the channel bounds the worst-target CMI of the resulting learner by the original worst-target CMI. The unseen flips force independent uniform completion.

For d = 2, n = 1, p_1 = p_2 = 1/2, the exact risk and CMI are R = 1/4 and I = (ln 2)/4. The verifier checks this channel directly.

## 12. Proper learners and the logarithmic obstruction (N0)

The proper realisable conjectures in the original Steinke-Zakynthinou formulation are false. Here is a self-contained lower-bound family.

Fix positive integers r,d, and put m = 4^r, n = d*m*r. Construct d disjoint blocks of m+1 points each. Each hypothesis selects exactly one positive point in each block and labels every other point negative. The VC dimension is d.

Choose the hidden positives independently and uniformly. The data distribution is uniform over the d*m negative points. Every observed label is zero.

Let U denote the number of unseen negative points in a specified block. Then:

```
mu = E[U] = m * (1 - 1/(d*m))^n >= 1
```

The unseen indicators are negatively correlated, giving E[U^2] <= mu + mu^2. Conditional on the observed sample, the actual positive is uniform among the 1+U unseen possibilities in its block.

Any proper learner must designate one positive. Its probability of error in this designation is at least E[U/(1+U)]. Cauchy-Schwarz gives:

```
E[U/(1+U)] >= mu^2 / E[U*(1+U)] >= mu^2 / (2*mu + mu^2) >= 1/3
```

Each incorrectly designated positive contributes 1/(d*m) population risk. Summing over the blocks proves that some realisable distribution has:

```
n*R >= d*r/3
```

For consistent learners:

```
I >= d*r*ln(2)/3
```

Even if T <= C*d/n, Theorem 5's two-parameter exponential argument permits the rational exponential pair e^lambda = 3/2, e^{-gamma} = 1/2. It gives I >= n*lambda*R - n*gamma*T and hence:

```
I >= d * ( (r/3)*ln(3/2) - C*ln 2 )
```

Since r is arbitrary, universal O(d) information is impossible for this proper-learning requirement.

## 13. A universal Omega(d) lower bound allowing training errors (N0)

An expected training-error allowance of C*d/n does not eliminate every linear information obstruction, even for improper learners.

Let b = d-1 and choose an integer a >= 32(C+1), n >= max{ab, 16a^2}. Give each of the b rare shattered points probability a/n, placing the remaining mass on one more shattered point. Choose target labels independently and uniformly.

Each rare point has expected training count a. Chebyshev's inequality bounds the probability that its count is below a/2 by 4/a. Consequently, the expected number of incorrectly predicted rare labels is at most 2Cd/a + 4b/a <= b/8.

Fix the supersample locations **and labels**. For each rare site j, let B_j denote the set of rows containing it. Every selector coordinate lies in at most two sets B_j. The chain rule and independence of the selector bits imply:

```
sum_j I(W; S_{B_j} | Z~) <= 2 * I(W; S | Z~)
```

Call a rare site good if it occurs between 1 and 4a times in the supersample and does not appear twice in any row. The probability of goodness is at least 1 - 1/(2a) - 1/16.

For a good site, the event A_j that it is never selected has probability at least 2^{-4a}. Let p_j be its prediction-error probability conditional on the supersample, and let q_j be the probability conditional also on A_j.

The per-site Pinsker bound below is valid **because the conditioning includes the target labels**, making the error indicator a deterministic function of W given the supersample. With labels treated as fresh randomness the inequality would be false.

By binary data processing and Pinsker:

```
I(W; S_{B_j} | Z~ = z) >= 2 * 2^{-4a} * (q_j - p_j)^2
```

for a good site in the fixed supersample (locations and labels).

Averaging the independent target labels makes the conditional error on an unseen site 1/2. Thus:

```
E[ sum_j 1_good * (q_j - p_j) ] >= b/4
```

Cauchy-Schwarz and the twofold-overlap inequality now give:

```
E[I] >= (2^{-4a} / 16) * (d-1)
```

Some realisable target achieves this lower bound. The same proof applies to evaluated CMI, because a good site is present somewhere in the evaluated table.

This establishes an Omega_C(d) lower bound with explicit constants.

## 14. Theorem 6: Evaluated-CMI upper bound 120d (N0)

For binary VC dimension d >= 1, there exists a randomised improper learner that interpolates every realisable training sample and satisfies:

```
sup_{z~ realisable} I(L; S | Z~ = z~) <= 120d
```

Assume the usual measurability of the selected predictors, which holds automatically on finite domains.

**Lemma (one-inclusion orientation).** For any finite restriction V of a VC-d class, there is an orientation of its one-inclusion graph with outdegree at most d.

*Proof.* For each induced subgraph with vertex set U, |E(U)| <= d*|U|. This is proved by induction on the number of coordinates. Split the vertices according to the last coordinate. The union of their projections has VC dimension at most d. The intersection has VC dimension at most d-1, since any shattered set in the intersection extends to a shattered set including the last coordinate.

The internal edges are bounded by the sum of those two projected graphs, and the crossing edges are counted by the size of the intersection. This gives the claimed inequality. The induction uses inclusion-exclusion: |E(V_0)| + |E(V_1)| = |E(union)| + |E(intersection)|.

Assign every edge to one of its endpoints using Hall's theorem with d available slots at each vertex. Orient it outward from the endpoint receiving it. The induced-subgraph inequality is exactly the required capacity condition. Hall's condition is equivalent to the induced-subgraph bound.

The corresponding leave-one-out predictor makes at most d errors across all m possible held-out locations of a realisable labeled sample. A uniformly held-out location therefore has error at most d/m.

**Proof of Theorem 6.** For n >= 5, partition the n training indices uniformly at random into five balanced groups with sizes m_j. Train one one-inclusion predictor on each group. Predict by majority vote, then overwrite predictions at training locations with their known labels.

Fix a realisable supersample and condition on the partition. For any evaluated point from row i, let j_0 be its own group. Let p_j denote the error probability of predictor j at that point over the selector randomness.

The five group predictors depend on disjoint selector sets. For the majority to be wrong, at least two of the four predictors outside j_0 must err. Therefore the final error probability p, including the interpolation correction, satisfies:

```
p <= sum_{j<k, j,k != j_0} p_j * p_k
```

The binary entropy obeys H_b(p) <= 2*sqrt(p). Indeed, -p*ln p <= (2/e)*sqrt(p) and -(1-p)*ln(1-p) <= p. Thus:

```
H_b(p) <= 2 * sum_{j<k, j,k != j_0} sqrt(p_j * p_k) <= 3 * sum_{j != j_0} p_j
```

The last step uses sum_{j<k} sqrt(p_j*p_k) <= (3/2) * sum_j p_j for four terms, which follows from the inequality sqrt(ab) <= (a+b)/2 applied to each pair.

For a specified group j, averaging over the random partition, the leave-one-out guarantee gives:

```
E_partition sum_{i not in j, b in {0,1}} p_j(Z_{i,b}) <= 2*(n-m_j)*d / (m_j+1)
```

To justify the factor 2, first average over the selection of each outside row. Its two possible evaluated locations contribute twice the expectation at its randomly selected location. Conditional on the selected labeled sample, a random group and an outside test point are a uniformly held-out example from their union.

Now use subadditivity of entropy over the 2n evaluated losses and independence of the partition from S:

```
I_eval <= H(L | Z~, partition)
       <= 6d * sum_{j=1}^5 (n-m_j)/(m_j+1)
       <= 6d * 5 * 4
       = 120d
```

The last step uses balanced group sizes: n - floor(n/5) <= 4*(floor(n/5)+1) for all n >= 5. For n < 5, use the elementary I_eval <= n*ln 2 bound and any interpolating learner.

**What remains open.** The theorem controls information in predictions on the supersample. The complete predictor may encode substantially more information elsewhere. Consequently it does not resolve the unrestricted improper full-CMI conjecture (N2).

## 15. Certified rational constants

The logarithm certificate used below is valid for every positive rational x. Set:

```
z = (x-1)/(x+1)
P_N(x) = 2 * sum_{j=0}^{N-1} z^{2j+1} / (2j+1)
```

Then:

```
|ln x - P_N(x)| <= 2*|z|^{2N+1} / ((2N+1)*(1-z^2))
```

This follows by summing the geometric majorant of the remainder of the atanh series. The verifier enforces a width guard: the remainder must be below 1/1000, refusing vacuous enclosures for extreme inputs.

For the exponential constant, let E_N = sum_{j=0}^N 1/j!. The factorial-series tail satisfies:

```
E_N < e < E_N + 1/(N * N!)
```

Binary KL is enclosed by interval linear combinations of the logarithm enclosures, with the standard convention 0*ln 0 = 0.

### 15.1 Certified inequalities

The executed verifier establishes the following strict rational brackets:

| Quantity | Lower bound | Upper bound |
|---|---|---|
| ln 2 | 693147/1000000 | 693148/1000000 |
| e | 2718281/1000000 | 2718282/1000000 |
| sqrt(2) | 14142/10000 | 14143/10000 |
| 1/ln 2 | 14426/10000 | 14427/10000 |
| 1/sqrt(ln 2) | 1201/1000 | 1202/1000 |
| C_2 | 2078/1000 | 2079/1000 |
| D(3/4 || 1/2) | 1308/10000 | 1309/10000 |
| D(1/2 || 1/3) | 58/1000 | 59/1000 |
| h(1/2) | 23/100 | 231/1000 |
| Convex-envelope contact a | 3/5 | 61/100 |
| Golden ratio phi | 1618033/1000000 | 1618034/1000000 |

In particular:

```
1/sqrt(ln 2) < sqrt(2) < 1/ln 2 < 2079/1000 < 383/100
```

These comparisons refer to distinct normalisations. None supports the claimed common sharp coefficient.

## 16. Dales-Zelazko algebraic obstructions

### 16.1 Correct algebraic formulation

Let A be an associative unital algebra over a field k. Let M be a maximal left ideal generated by g elements: M = A*x_1 + ... + A*x_g. Products of subspaces mean finite linear spans of products.

One critical distinction is whether M is two-sided. The general Banach conjecture is stated in Dales and Zelazko, *Generators of maximal left ideals in Banach algebras*, Studia Mathematica 212 (2012).

### 16.2 Theorem 7: Exact one-sided dichotomy (N0)

If a maximal left ideal M is not two-sided, then M^2 = M. In particular, M^k = M for all k >= 1.

**Proof.** The space MA is a left ideal containing M. Because M is not two-sided, this containment is strict. Maximality forces MA = A. Using AM = M:

```
M^2 = M*(AM) = (MA)*M = A*M = M
```

Thus dim_k(A/M^k) = dim_k(A/M) for every k. There is no bound in terms of g alone.

For example, let A = M_r(k) and M = {B : B*e_1 = 0}. Then M = A*(I - E_{11}), so M is principal, yet dim_k(A/M) = r. Here r can be arbitrarily large.

Moreover, A/M is naturally a left module. Unless M is two-sided, it does not carry the usual quotient-algebra multiplication. Consequently the standard associated graded algebra gr_M(A) is not generally defined for such an M.

### 16.3 Theorem 8: Noncommutative word bound (N0)

Suppose M is two-sided and maximal as a left ideal. Then D = A/M is a division ring. For j >= 0, define h_j = dim_D(M^j / M^{j+1}) using left D-dimension. Then:

```
h_j <= g^j
```

Therefore:

```
dim_k(A/M^k) <= (dim_k D) * sum_{j=0}^{k-1} g^j
```

**Proof.** Because M is two-sided, M^j = sum_{i_1,...,i_j} A*x_{i_1}*...*x_{i_j}. Indeed, inductively M^{j+1} = M^j * M = sum_i M^j * A * x_i = sum_i M^j * x_i. Modulo M^{j+1}, each left coefficient factors through D. There are g^j words of length j. Summing the dimensions of the successive layers proves the assertion.

The Hilbert series bound is coefficientwise: Hilb_{gr_M(A)}(t) <= 1/(1-g*t).

**Sharpness.** Use the truncated free algebra A_{g,k} = k<x_1,...,x_g> / (all words of length k). Its augmentation ideal M is the unique maximal left ideal, generated minimally by the g variables. The words of length j < k form a basis of M^j/M^{j+1}. Hence dim_k(A_{g,k}) = sum_{j=0}^{k-1} g^j.

### 16.4 Theorem 9: Commutative bound (N0)

If A is commutative, the words reduce to monomials. For g >= 1:

```
h_j <= binom(g+j-1, j)
```

Consequently:

```
dim_k(A/M^k) <= (dim_k D) * binom(g+k-1, g)
```

The Hilbert series satisfies Hilb_{gr_M(A)}(t) <= (1-t)^{-g}. The sharp witness is A = k[x_1,...,x_g]/(x_1,...,x_g)^k.

For g = 0, the maximal ideal is zero and the quotient is simply the division algebra.

**Why the residue-field hypothesis is indispensable.** Take a finite extension K/k of degree s, and let A = K[t]/(t^k). Then its maximal ideal is principal, while dim_k(A) = s*k. For finite fields, use F_{p^s}/F_p. Over Q, use the degree-s extension generated by a root of X^s - 2, irreducible by Eisenstein's criterion.

There is therefore no uniform base-field dimension bound depending on g,k alone. For complex unital Banach algebras with a two-sided maximal left ideal, the quotient is a complex Banach division algebra and hence is C by Gelfand-Mazur.

### 16.5 Theorem 10: Semisimple-top formula (N0)

Let A be a finite-dimensional or left-Artinian unital algebra. Put J = rad(A) and B = A/J = product_i M_{n_i}(D_i). Let S_i denote the simple left module of block i. For a finitely generated left module X, write mu_A(X) for its minimal number of generators.

Suppose X/JX = direct-sum_i S_i^{m_i}. Then:

```
mu_A(X) = max_i ceil(m_i / n_i)
```

**Proof.** The left regular B-module decomposes as B = direct-sum_i S_i^{n_i}. If X is generated by g elements, then B^g surjects onto X/JX. This requires m_i <= g*n_i for every i.

Conversely, these inequalities permit a surjection B^g -> X/JX. Lift the images of its generators to X. Their generated submodule Y satisfies X = Y + JX. Nakayama's lemma applied to X/Y gives X = Y.

For completeness, the needed form of Nakayama follows by choosing a minimal generating list. A relation expressing the final generator modulo the others has coefficient 1-j for some j in J, which is invertible. This contradicts minimality unless the quotient vanishes.

**Local case.** For an Artinian local algebra A, the unique maximal left ideal is its radical J, and D = A/J is a division ring. The formula becomes mu_A(J) = dim_D(J/J^2). This is the exact embedding-dimension criterion.

In particular, for A = Q[x_1,...,x_r]/I with I contained in (x_1,...,x_r)^2 and nilpotent augmentation ideal, mu_A(J) = r. Relations with nonzero linear parts reduce this number by the rank of their linear components.

**General maximal left ideals.** Choose a primitive idempotent e_i in the i-th block of B, and define a_{ji} = [(J/J^2)*e_i : S_j]. A maximal left ideal of type i has quotient S_i. After choosing the appropriate primitive idempotent:

```
M_i/J = B*(1-e_i)
J*M_i/J^2 = (J/J^2)*(1-e_i)
```

Therefore the semisimple top splits as:

```
M_i / J*M_i = B*(1-e_i) + (J/J^2)*e_i
```

The exact generator classification is:

```
mu_A(M_i) = max_j ceil( (n_j - 1{i=j} + a_{ji}) / n_j )
```

Equivalently, all maximal left ideals are generated by at most g elements exactly when:

```
a_{ji} <= (g-1)*n_j + 1{i=j}    for every i,j
```

This criterion works over arbitrary division-ring blocks and, in particular, over Q and finite fields.

### 16.6 Exterior towers

Let V have dimension r over k, and let A = Lambda(V). The augmentation ideal is J = direct-sum_{j=1}^r Lambda^j(V). Every element with nonzero scalar term is invertible by the finite geometric-series formula. Thus A is local.

The exterior basis gives J^k = direct-sum_{j=k}^r Lambda^j(V), and consequently:

```
dim A = 2^r
mu_A(J) = r
dim(J^k / J^{k+1}) = binom(r,k)
Hilb_{gr_J(A)}(t) = (1+t)^r
J^r != 0,  J^{r+1} = 0
```

These statements remain valid in characteristic two when the exterior algebra is defined by the alternating relations.

**Exact obstruction in the unamplified tower.** A uniform generator bound g in the family Lambda(V) forces r <= g, dim A <= 2^g, J^{g+1} = 0.

For an infinite-dimensional vector space V, the algebraic exterior algebra is still local. Each element of its augmentation ideal belongs to a finite exterior subalgebra and is nilpotent. But J/J^2 = V. Hence the augmentation ideal cannot be finitely generated.

### 16.7 Matrix amplification defeats the two-generator obstruction (N0)

Let R be an Artinian local algebra, with radical m, residue division ring D, and r = dim_D(m/m^2). Put A = M_s(R). Then J(A) = M_s(m) and every maximal left ideal has the same minimal generator number:

```
mu_A(M) = ceil((s-1+r)/s)
```

This follows immediately from the block classification with one simple-module type and multiplicity s. Therefore:

```
mu_A(M) <= g  iff  r <= (g-1)*s + 1
```

**Exact exterior witness with two generators.** Take A_s = M_s(Lambda(Q^{s+1})). Then:

```
mu_{A_s}(M) = ceil((s-1+s+1)/s) = 2
```

for every maximal left ideal. Yet J(A_s)^{s+1} != 0 and J(A_s)^{s+2} = 0. Its dimension is dim_Q(A_s) = s^2 * 2^{s+1}.

This provides arbitrarily large radical length with the exact uniform two-generator bound.

**Explicit verified example.** Choose s = 3, and let e_1,e_2,e_3,e_4 generate the exterior algebra. Then A = M_3(Lambda(Q^4)) and dim A = 144.

Take the maximal left ideal consisting of matrices whose first column lies in the augmentation ideal. Two explicit generators are the matrices X and Y where X has e_1 in position (1,1) and 1 on the rest of the diagonal, and Y has e_2, e_3, e_4 in the first column.

Indeed, arbitrary left multiplication forms arbitrary combinations of their rows. These produce the two unrestricted columns and the entire first-column radical.

The semisimple top has dimension 18, whereas A/J has dimension 9. One generator is impossible. The verifier independently computes dim(M/JM) = 18, dim(J^4) = 9, J^5 = 0. It also verifies all 16^3 = 4096 exterior basis associativity triples.

### 16.8 Incidence rings and triangular matrices (N0)

A second independent obstruction arises from upper triangular matrices A = T_s(k). The radical J consists of strictly upper triangular matrices. Its powers satisfy J^k = span{E_{ij} : j-i >= k}. Thus J^{s-1} = k*E_{1s} != 0 and J^s = 0.

There are s maximal left ideals M_i = {B : B_{ii} = 0}. Explicit generators are M_1 = A*(1-E_{11}), and for i > 1, M_i = A*(1-E_{ii}) + A*E_{i-1,i}.

The top formula proves minimality: mu(M_1) = 1 and mu(M_i) = 2 for i > 1.

The same argument works for the incidence algebra of an arbitrary finite poset. Its radical layers correspond to chains, and the first radical layer records cover relations. For each maximal ideal, each simple type in the top has multiplicity at most two.

Thus finite incidence algebras provide another family with uniformly bounded maximal-ideal generation and arbitrarily large radical length.

### 16.9 Theorem 11: Sharp global radical bound (N0)

Suppose B = A/J = product_i M_{n_i}(D_i) and N = sum_i n_i, and all maximal left ideals have at most g generators, with g >= 1. Then:

```
mu_A(J) <= 1 + (g-1)*N
```

This bound is sharp.

**Proof.** For each simple type S_i, choose a maximal left ideal M_i with quotient S_i. Compare the presentations:

```
0 -> J -> A -> B -> 0
0 -> direct-sum_i M_i^{n_i} -> A^N -> B -> 0
```

Taking the fiber product of the two surjections yields:

```
J + A^N = A + direct-sum_i M_i^{n_i}
```

Both decompositions follow by splitting the projections onto free modules. In particular J is finitely generated.

Passing to semisimple tops, the multiplicity of S_j in J/J^2 is at most n_j + g*N*n_j - N*n_j = [1+(g-1)*N]*n_j. The top formula finishes the proof.

Writing r = 1+(g-1)*N gives the global word bound:

```
dim_k(A/J^k) <= (dim_k B) * sum_{j=0}^{k-1} r^j
```

**Sharp witness.** Take A = M_N(k<x_1,...,x_r>/(words of length k)). Every maximal left ideal requires exactly ceil((N-1+r)/N) = g generators, and every radical layer has dimension N^2 * r^j for j < k.

The script verifies the case N = 2, g = 2, r = 3, k = 4, for which dim A = 4*(1+3+9+27) = 160.

## 17. Infinite dimension and Banach completeness

### 17.1 The exact algebraic stabilization threshold (N0)

Assume A/J is finite-dimensional and J is finitely generated as a left ideal. Then the following are equivalent:

```
dim_k(A) < infinity
J^k = 0 for some k
J^k = J^{k+1} for some k
sup_k dim_k(A/J^k) < infinity
```

**Proof.** Finite-dimensionality implies stabilization of the descending radical powers. The ideal J^k is finitely generated by length-k words in a finite generating list for J. Hence J^k = J^{k+1} = J*J^k implies J^k = 0 by Nakayama's lemma.

If J^k = 0, the finite radical-layer bounds imply that A = A/J^k is finite-dimensional. Finally, the quotient dimensions form a nondecreasing sequence of nonnegative integers. A bounded such sequence stabilises, forcing equality of two successive radical powers.

The condition intersection_k J^k = 0 alone is insufficient.

### 17.2 Algebraic counterexample: C[[t]] (N0)

Consider A = C[[t]]. This is a local unital algebra whose unique maximal ideal is J = tA. It satisfies:

```
mu(J) = 1
 dim_C(A/J^k) = k
J^k != 0
intersection_k J^k = 0
```

Nevertheless A is infinite-dimensional. The localisation C[t]_{(t)} gives another example with the same finite quotient dimensions.

Even radical nilpotence without finite-dimensional semisimple quotient would not suffice in general. For instance, the infinite-dimensional algebra C[t] has zero Jacobson radical and principal maximal ideals.

### 17.3 Why C[[t]] cannot be a complex Banach algebra (N0)

Suppose a complete submultiplicative complex algebra norm could be placed on the given algebra.

First, tA would be closed because maximal left ideals in a unital Banach algebra are closed. Indeed, a dense proper left ideal would contain an element sufficiently close to 1 to be invertible.

Multiplication by t, L_t : A -> tA, is an algebraically bijective bounded linear map. By the bounded inverse theorem, ||t*x|| >= c*||x|| for some c > 0. Iteration gives ||t^k|| >= c^k * ||1||.

However every lambda != 0 yields the formal inverse (lambda - t)^{-1} = sum_{j=0}^infinity lambda^{-j-1} * t^j. This is an algebraic identity inside the formal-power-series ring. Hence sigma(t) = {0}.

The Banach-algebra spectral-radius formula requires lim_{k->infinity} ||t^k||^{1/k} = 0, contradicting the lower estimate.

Thus C[[t]] admits no compatible complex Banach-algebra norm. The obstruction uses completeness, the bounded inverse theorem, and the spectrum of the radical element.

### 17.4 Baire category and automatic closedness

**Lemma 1.** Let I be a closed left ideal generated algebraically by x_1, x_2, ... . For m >= 1, define T_m : A^m -> I by T_m(a_1,...,a_m) = sum_{j=1}^m a_j*x_j. The countable union of the images of integer-radius balls covers I.

Baire's category theorem implies that the closure of one of these images contains a nonempty open set. Taking differences and rescaling, the closure of the image of a unit ball contains a ball about zero.

A geometric approximation argument gives an actual bounded lift for every element of I. Namely, successively approximate the residual errors by elements of decreasing image balls, and sum their preimages in the complete space A^m. Thus T_m is onto, proving finite generation.

**Lemma 2.** If the closure of a left ideal is finitely generated, the ideal is closed. Suppose I-bar = A*x_1 + ... + A*x_g. The generator map A^g -> I-bar is a bounded surjection. By open mapping, the coefficients of sufficiently small residuals can be chosen uniformly small.

Approximate the generators x_i by elements y_i in I so closely that, in column notation, y = (1-B)*x with ||B|| < 1 for a matrix B in M_g(A). The Neumann series makes 1-B invertible. Hence every x_i belongs to I, proving I = I-bar.

These facts control countable algebraic generation. They do not identify topological generation with finite algebraic generation.

### 17.5 Theorem 12: Commutative Banach algebra (N0)

A commutative unital complex Banach algebra in which every maximal ideal is finitely generated is finite-dimensional.

**Proof.** Suppose some ideal is not finitely generated. By Zorn's lemma, there exists an ideal I maximal among non-finitely-generated ideals. To justify the chain condition, if the union of an ascending chain were finitely generated, a single member would contain its finite generating set, making that member equal to the union.

Lemma 2 implies I is closed. Otherwise I-bar strictly contains I, so maximality makes I-bar finitely generated, a contradiction.

We claim I is prime. Suppose a,b not in I and a*b in I. Since I+(a) is finitely generated, write I+(a) = K+(a) for some finitely generated ideal K contained in I. The colon ideal (I:a) = {x : x*a in I} strictly contains I, because it contains b. It is therefore finitely generated. But I = K + a*(I:a), a contradiction.

Thus B = A/I is a commutative Banach integral domain in which every nonzero ideal is finitely generated. Lemma 2 shows that every ideal of B is closed.

Now fix b in B and choose lambda in the boundary of sigma(b). If b - lambda != 0, multiplication by b - lambda is injective because B is a domain. Its range is closed, so the bounded inverse theorem makes it bounded below.

On the other hand, choose resolvent points lambda_m -> lambda. Normalised resolvents u_m = (b - lambda_m)^{-1} / ||(b - lambda_m)^{-1}|| satisfy ||u_m|| = 1 and ||(b - lambda)*u_m|| -> 0. The resolvent norms diverge because lambda belongs to the spectrum. This contradicts boundedness below.

Therefore b = lambda*1, and B = C. It follows that I is a maximal ideal, contradicting the original finite-generation hypothesis.

We have proved that every ideal of A is finitely generated. In particular, A is Noetherian and every ideal is closed.

Finally, suppose A is infinite-dimensional. The ascending chain condition supplies an ideal I_0 maximal among ideals of infinite codimension. Then B_0 = A/I_0 is infinite-dimensional, and every nonzero ideal of B_0 is closed and has finite codimension.

If a*b = 0 with a,b != 0, then b*B_0 is contained in ker(L_a). Since b*B_0 has finite codimension, a*B_0 is finite-dimensional. But a*B_0 also has finite codimension, forcing B_0 to be finite-dimensional.

This contradiction shows that B_0 is a domain. The preceding spectral argument again yields B_0 = C, another contradiction. Hence A is finite-dimensional.

### 17.6 Theorem 13: Conditional noncommutative radical-collapse (N1)

Let A be a unital complex Banach algebra with finite-dimensional A/J, where J is the Jacobson radical. Assume J = A*x_1 + ... + A*x_g.

Choose a bounded projection P onto a finite-dimensional complementary subspace F, with kernel J. The open mapping theorem provides C > 0 such that every x in J has a representation x = sum_i a_i*x_i with sum_i ||a_i|| <= C*||x||.

Define b_k = max_{i_1,...,i_k} ||x_{i_1}*...*x_{i_k}||.

If for some k:

```
(C * ||1-P||)^k * b_k < 1
```

then A is finite-dimensional. In this setting, the following are equivalent:

1. A is finite-dimensional
2. J is nilpotent
3. The generating tuple has joint spectral radius zero
4. The displayed strict contraction holds for some k

**Proof.** Split each coefficient into a_i = P*a_i + (1-P)*a_i. The first parts yield terms in F*x_i. The residual coefficients belong to J, so they can be expanded again using the bounded lifting property. Iterate k times.

Every element of the unit ball of J lies within distance at most (C*||1-P||)^k * b_k of the finite-dimensional space F_k = span{F * x_{i_1}*...*x_{i_j} : 1 <= j <= k}.

If the distance bound is strictly below 1, Riesz's lemma implies that J is finite-dimensional. Since A/J is finite-dimensional, so is A.

Finite-dimensionality implies radical nilpotence, which implies eventual vanishing of b_k, which implies joint spectral radius zero. Joint spectral radius zero implies the contraction for sufficiently large k, completing the equivalence.

**Commuting generators.** If the x_i commute, then each is quasinilpotent and for every eps > 0 there are constants K_i such that ||x_i^m|| <= K_i * eps^m. Reordering each word gives b_k <= (product_i K_i) * eps^k. The joint spectral radius vanishes and the theorem applies.

**Principal maximal left ideals.** If A/J is finite-dimensional and every maximal left ideal is principal, Theorem 11 gives mu_A(J) <= 1. A single radical generator is quasinilpotent, so Theorem 13 proves finite-dimensionality in this case.

**Remaining obstruction.** Individual quasinilpotence of noncommuting generators does not, by itself, furnish the uniform word-norm estimate used in Theorem 13. Also, the general conjecture does not supply finite-dimensionality of the semisimple quotient as an initial hypothesis. These are real limitations of the argument. The finite algebraic classification does not establish the unrestricted Banach conjecture (N2).

## 18. Relationship between the problems

There is no established nontrivial isomorphism between the two exact optimisation problems developed here.

The CMI problem uses relative entropy and convex duality, conditional probability distributions, binary experiment comparison, and convex envelopes with information budgets.

The algebra problem uses powers of ideals and associated graded objects, semisimple module multiplicities, Nakayama's lemma, and Banach-space completeness with spectral theory.

An entropy inequality cannot be substituted for radical nilpotence, and a finite generator bound does not produce a KL contraction. Both problems admit finite extremal witnesses, but that is insufficient to identify their operators or invariants.

```
NO_FORCED_LINK
```

## 19. Scope and limitations

| Result | Status | Scope |
|---|---|---|
| 383/100 refutation | N0 | Exact, both canonical inequalities |
| C_cube = sqrt(2) | N0 | Exact, all n |
| C_iid = 1/sqrt(ln 2) | N0 | Exact, all n, attained |
| C_int = 1/ln 2 | N0 | Exact, all n, attained |
| C_2 = 1/ln(phi) | N0 | Exact, golden ratio |
| Frontier G_n(c) = H^{-1}(c) | N0 | Exact variational characterisation |
| Attainment iff tau*K_n(a) <= 1 | N0 | Exact criterion, all n |
| Evaluated CMI J_n(x) | N1 | Finite-dimensional convex program |
| C_{eval,n} bounds | N1 | Rational bounds, asymptotic limit |
| Shattered minimax value | N0 | Exact finite formula |
| Proper O(d) CMI refuted | N0 | Coupon-collector family |
| Omega(d) with training errors | N0 | Explicit constants |
| 120d evaluated-CMI bound | N0 | Realisable supersamples |
| Improper full-CMI VC | N2 | Open |
| M^2 = M collapse | N0 | Exact, one-sided ideals |
| sum g^j word bound | N0 | Exact, two-sided ideals |
| binom(g+k-1,g) commutative | N0 | Exact, residue field |
| Semisimple-top formula | N0 | Exact, Artinian |
| M_3(Lambda^4) obstruction | N0 | Explicit 144-dim witness |
| mu(J) <= 1+(g-1)N | N0 | Sharp global bound |
| C[[t]] counterexample | N0 | Algebraic, infinite-dim |
| Commutative Banach theorem | N0 | Complete proof |
| Conditional collapse Thm 13 | N1 | Under finite-dim A/J hypothesis |
| General Dales-Zelazko | N2 | Open |
| NO_FORCED_LINK | N0 | No common invariant established |

The finite Python computations certify explicit rational inequalities and finite witnesses. They cannot constitute formal verification of infinitely quantified statements. The general theorems are proved here by hand.
