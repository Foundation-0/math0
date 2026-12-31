# Theorem C: Which operator transfers?

**The cited bridge fails at source identification.** The [requested v2 HTML](https://arxiv.org/html/2411.14449v2) is Shin and Park, *Unlearn to Relearn Backdoors*, cs.CR, 25 November 2024. [§3, Eq. (1)](https://arxiv.org/html/2411.14449v2#S3.E1) evaluates classifiers before and after fine-tuning. [§4.2, Eq. (4)](https://arxiv.org/html/2411.14449v2#S4.E4) updates model parameters. Neither defines a diffusion reverse kernel, a denoising conditional law or an inverse transport. No replacement paper is assumed.

The inspected HTML was 262,403 bytes with SHA-256 `a46119385c3436ea8df1ab5dbb828f9f4a352c36ccca8d2afbbcd6e6aef05573`. As a secondary check, the lowercased text nodes collected with Python's HTMLParser had zero occurrences of each of `diffusion`, `denois`, `transport`, `wiener`, `tweedie`. The identification above rests on the equations. The page digest records the retrieval and may change with HTML regeneration.

## Typed obstruction (N0)

Fix the training data, hyperparameters and randomness. The cited update has type $U_{\mathcal D}:\Theta\to\Theta$, with $\Theta$ a parameter space. The target at a fixed layer has type $W:\mathcal Y\to\mathcal X$, from observed activations to estimates of their clean counterparts. For centered variables with $S=\operatorname{Cov}(Y)\succ0$, the linear least-squares map requires $C=\operatorname{Cov}(X,Y)$ and equals $CS^{-1}$.

**Claim.** Even if the parameter and activation spaces are identified, the update together with the full marginal laws of $X$ and $Y$ cannot determine $W$ for every compatible channel.

**Proof.** Hold the update fixed. Let $X,Z$ be independent standard normal scalars and $Y=hX+\sigma Z$. Both choices below leave $X,Y$ individually standard normal. They supply different cross-covariances $C=h$. The cited update imposes no condition selecting either coupling.

| $h$ | $\sigma$ | $S=h^2+\sigma^2$ | $W(1)=h/S$ | $\operatorname{Var}(X\mid Y)=1-h^2/S$ |
|---:|---:|---:|---:|---:|
| $3/5$ | $4/5$ | 1 | $3/5$ | $16/25$ |
| $4/5$ | $3/5$ | 1 | $4/5$ | $9/25$ |

The required maps disagree almost surely. For any proposed common gain $a$, the excess risks are $(a-3/5)^2$ and $(a-4/5)^2$. Their maximum is at least their average
$$
  (a-7/10)^2+1/100 \ \ge\ 1/100 .
$$
Equality in the minimax bound occurs at $a=7/10$. One dimension suffices. This rules out identification from the stated inputs. Extra calibration can supply the missing coupling. $\square$

## What does transfer independently? (N0)

If a separate diffusion model **stipulates** $Y=\alpha X+\sigma Z$ with $X\sim\mathcal N(0,P)$, $P\succ0$, independent standard Gaussian $Z$ and $\alpha,\sigma>0$, the conditional mean is exactly Theorem A with $M=\alpha I$ and $Q=\sigma^2 I$. Indeed
$$
 W=\alpha P(\alpha^2P+\sigma^2 I)^{-1}
   =\alpha^{-1}P\big(P+(\sigma/\alpha)^2 I\big)^{-1}.
$$
The jointly Gaussian residual $X-WY$ has zero covariance with $Y$, hence is independent of it. This proves the conditional mean identity. A deterministic transport taking the noisy law to the clean law must also reproduce $P$. The variance decomposition gives
$$
 P-\operatorname{Cov}(WY)=\operatorname{Cov}(X\mid Y)
   =(P^{-1}+\alpha^2 I/\sigma^2)^{-1}\succ0 .
$$
Thus the conditional mean alone fails the transport test, even for the unit-variance examples in the table. Adding an independent sample from the Gaussian posterior residual restores the target law. The deterministic estimator and this stochastic kernel have distinct output types.

**Prior work checked before fetching v2.** A prior internal report on diffusion convergence (December 24), lines 76-112, covers Gaussian elimination and coupling ambiguity. Its SHA-256 is `f1879be4c444b2e3717fb06c96824803d72d37c46a45ec79c6e3083f47440afd`. The [pinned verifier](https://github.com/Moissanite-Labs/diffusion/blob/b202a267630ca8254da2bd1aed0e3f821b26ff2a/verifiers/verify_diffusion_operators.py#L181-L222) already checks the Gaussian resolvent (D1) and [Markov composition](https://github.com/Moissanite-Labs/diffusion/blob/b202a267630ca8254da2bd1aed0e3f821b26ff2a/verifiers/verify_diffusion_operators.py#L291-L325) (D4). This study adds the source audit and the two-coupling witness. It takes no novelty credit for the Gaussian identity.
