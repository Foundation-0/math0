# Pillar A literature snapshot, 29 December 2026

These comparisons reflect external claims. Local verification covers only the project's own files. A numerical SDP estimate, a rounded display of a verified inequality, and a theorem about a limiting density carry different meanings. None of the decimals below enters the local proof.

## Ordinary Turán density of 3-graphs

The normalization is edges divided by $\binom n3$. Forbidden copies can have additional edges. Uniform density, minimum codegree and squared codegree are separate problems.

| Forbidden 3-graph | Earlier benchmarks | Subsequent evidence |
|---|---|---|
| Tetrahedron $K_4^{(3)}$ | Turán's construction gives $5/9$. [Razborov, pp. 947–948, (2)](https://people.cs.uchicago.edu/~razborov/files/turan.pdf) reports $0.438334$ for the complementary minimization and explicitly describes the calculation as numerical. [Baber–Talbot, §2.4](https://arxiv.org/pdf/1004.3733v2) report exact verification of $0.561666$. [Baber, §5.1](https://arxiv.org/pdf/1201.3587v2) gives $0.5615$ using vertex colours and regularity. | [Jeong et al., v2, Thm. 1.1 and Table 3](https://arxiv.org/pdf/2609.27495v2) give a seven-vertex exact bound $14993367693127837/26880000000000000$ and a **rounded** six-vertex comparison $0.561665585236$ with degree stationarity. [Lidický–Volec, Table 2](https://arxiv.org/pdf/2610.33850v1) report $0.557522$ numerically. See also the 107a candidate below. |
| $K_4^{(3)-}$, three edges on four vertices | [Razborov, (9)](https://people.cs.uchicago.edu/~razborov/files/turan.pdf) gives $0.2978$. [Baber–Talbot, Thm. 2.2](https://arxiv.org/pdf/1004.3733v2) give $0.2871$. The $0.286889$ figure belongs to [Falgas-Ravry–Vaughan, Prop. 16](https://arxiv.org/pdf/1110.1623v2). | [Balogh, Lidický, Pfender and Volec, §§1.2–1.3 and 5](https://hexagonmath.org/pdf/2612.00285v2) report exact verification of the earlier $0.286504$ bound and an upper bound $(n^3-n)/21$ using partition arguments and flag algebras. This gives $2/7$ with Frankl–Füredi's construction. A [second December preprint](https://hexagonmath.org/2612.01018v1) also reports $2/7$. |
| $F_5=\{123,124,345\}$ | [Balogh–Mubayi, p. 2](https://homepages.math.uic.edu/~mubayi/papers/aaF5revised7.pdf) summarize Bollobás for the cancellative family $\{F_5,K_4^{(3)-}\}$ and Frankl–Füredi for $F_5$ alone. | The balanced complete tripartite 3-graph is extremal for sufficiently large $n$. Its $n^3/27+O(n^2)$ edges give density $2/9$. A proof in the cancellative family needs a reduction to establish the single-forbidden result. |
| Tight $C_5^{(3)}=\{123,234,345,451,512\}$ | [Falgas-Ravry–Vaughan, Prop. 16](https://arxiv.org/pdf/1110.1623v2) give $0.468287$. [Lidický–Volec, §6](https://arxiv.org/pdf/2610.33850v1) report $0.465031$. | [Graham, preprint](https://hexagonmath.org/pdf/2611.00770v1) and [Dvořák et al., Thm. 2 and §5](https://arxiv.org/pdf/2612.00820v1) give $2\sqrt3-3$. The latter reuses a certificate of Graham and reports $0.46828664$ numerically for plain order six. Rational certificates support intermediate estimates in the partition proof. No single rational $c$ can equal this irrational density. |

For context, [Lidický–Volec, Table 3](https://arxiv.org/pdf/2610.33850v1) report 1,295,600 unlabelled tetrahedron-free seven-vertex hosts, a largest block of size 990 and 174 GB of RAM for their method. Resource needs depend on the algorithm.

## Multiplicity, inducibility and directed triangles

Here $M(K_t)$ is the limiting minimum probability that a uniform $t$-set spans a monochromatic clique in a two-colouring. $I(H)$ is the limiting maximum fraction of vertex sets inducing $H$.

| Problem | Comparison and source |
|---|---|
| $M(K_3)$ | Goodman's $1/4$ for two colours, as summarized by [Even-Zohar–Linial, §1](https://arxiv.org/pdf/1312.1205v2). |
| $M(K_4)$ | The random value is $1/32$. [Thomason's first counterexample](https://teorth.github.io/optimizationproblems/constants/89a.html) gives $1/33$. [Grzesik et al., p. 14](https://arxiv.org/pdf/2012.02057v2) report a nine-vertex lower bound $1/33.77$ and cite the earlier $0.0294343$. [Parczyk et al., Thm. 1.1](https://arxiv.org/pdf/2206.04036v3) give an upper bound $4551721/(2^{24}3^2)$. |
| $M(K_5)$ | [Parczyk et al., Thm. 1.2](https://arxiv.org/pdf/2206.04036v3) give $0.001524 < M(K_5) \le 2320651/(2^{24}3^4)$. The [89b tracker](https://teorth.github.io/optimizationproblems/constants/89b.html) distinguishes a nine-vertex numerical estimate of $0.001557$ from exact lower bounds. |
| $C_5$ in triangle-free graphs | [Hatami et al., Thm. 3.1, Eq. (6) and Cor. 3.3](https://people.cs.uchicago.edu/~razborov/files/erdos.pdf) give explicit rational forms on 14 five-vertex hosts and the count $(n/5)^5$. See also [Grzesik](https://www.sciencedirect.com/science/article/pii/S0095895612000287). The limiting fraction of five-sets is $5!/5^5=24/625$, whereas the count divided by $n^5$ is at most $1/3125$. |
| $I(C_5)$ | [Balogh, Hu, Lidický and Pfender, Thm. 2](https://arxiv.org/pdf/1411.4645v1) obtain $1/26$ in unrestricted graphs by combining flag estimates and stability. The extremal limit comes from iterated blow-ups. |
| $I(K_{1,3})$ | [Brown–Sidorenko](https://doi.org/10.1002/jgt.3190180610) give asymptotically balanced complete bipartite extremizers. The limiting density is $2\binom{4}{1}/2^4=1/2$. |
| $I(P_4)$ | [Li–Liu–Zhang, p. 1](https://arxiv.org/pdf/2612.35147v1) summarize the lower bound $6600/32767$ due to Bożyk, Kielak and Żak. [Lidický–Volec, Thm. 6.1](https://arxiv.org/pdf/2610.33850v1) report $0.20332375$ from order nine, improving Vaughan's $0.204513$. |
| Caccetta–Häggkvist, directed triangle | The parameter is the supremum of $\delta^+(D)/n$ over oriented graphs with no directed triangle. Circulants on $3r+1$ vertices with steps $1,\ldots,r$ give a limiting lower bound $1/3$. [Hladký, Král’ and Norin, Thm. 1.2](https://arxiv.org/pdf/0908.2791v4) give the published threshold $0.3465$. See 96a below for updated comparisons. |

## Dated records and provisional claims

The following rows transcribe selected data from the [optimizationproblems revision 65f2920](https://github.com/teorth/optimizationproblems/tree/65f2920919ad45b18dd35ab8c6c2d719f1ac4641/constants). The last column preserves the tracker's provisional status. Unstarred entries can also be recent preprints or independent computational checks. Neither category establishes novelty for a new implementation of an old bound.

| Pin | Tracker entries without an asterisk | Provisional comparisons |
|---|---|---|
| [107a](https://github.com/teorth/optimizationproblems/blob/65f2920919ad45b18dd35ab8c6c2d719f1ac4641/constants/107a.md) | $5/9$ to $0.55753$ | [Kamieth](https://doi.org/10.5281/zenodo.25665532) gives an upper candidate $27624129189731083697/49567735803096000000<0.557300606$. |
| [89a](https://github.com/teorth/optimizationproblems/blob/65f2920919ad45b18dd35ab8c6c2d719f1ac4641/constants/89a.md) | $1/33.77$ to Du's $0.0301388301229196$ | [Escobar Brunaud](https://doi.org/10.5281/zenodo.25697293) reports an upper bound of $0.0301388300387435$. |
| [89b](https://github.com/teorth/optimizationproblems/blob/65f2920919ad45b18dd35ab8c6c2d719f1ac4641/constants/89b.md) | Du's $0.00152415$ to $62996970773869175491/38208246329257435856896$ | [Kamieth](https://doi.org/10.5281/zenodo.25688038) reports the lower bound $0.0015241619$. The [Foundation-0 construction](https://github.com/Foundation-0/math0/tree/20debb72ffabfb9757999f8292cf2c09cce3e13f/studies/ramsey-multiplicity-k5-k6) gives the upper bound $15673714979759994163603416177079938391/9506253325201064188052898478602128982016$. |
| [96a](https://github.com/teorth/optimizationproblems/blob/65f2920919ad45b18dd35ab8c6c2d719f1ac4641/constants/96a.md) | $1/3$ to $16933/50000$ | [Kamieth](https://doi.org/10.5281/zenodo.25687711) reports $0.338289$ with the Chudnovsky–Seymour–Sullivan bound and $0.338229$ with a stronger feedback-arc bound. |

## Source fingerprints

These SHA-256 hashes identify the PDF files consulted. Rendered PDFs from archives can change even at a versioned URL.

| Source | SHA-256 |
|---|---|
| Razborov 2010 | `795ee4c22c4d8067b9dceb180c6a9e607e788f64fd1e0670cab1fdaa6ccc3613` |
| Hatami et al. | `7817446bdc23a4ee62f8e97176052e11947d66621b7d83ed6990ebb25e29cff6` |
| Balogh–Mubayi | `37f1b0e06f6aa0942c6108c2d6bb9c8eec2cbc4991249d19903dc91424e817a6` |
| 1004.3733 | `45656735e730a0595223b7907359bfa52e409dd4519161e4526534f228db908c` |
| 1110.1623 | `0283ab50b2c11e54069e85bc6c396647eba90bb5a4d59642db44c7de9cc536c1` |
| 1201.3587 | `c1aacbbea7e0c879fe501c83a87bc22b613d92625c9f5de8d3ecbe109fc6feeb` |
| 2609.27495v2 | `ed7cf1cbdb3ad2471553ff310f01e6fd8c32f5dc6e928c277f43b3cee0e435a4` |
| 2610.33850 | `3a048d4d041f4c1b99a84f4512fbc2ebb3a89468cf7e9b767fb4ac341c65e40e` |
| 2611.00770v1 | `b5bbd525d9849f5edd9f2de59c75fd5dc518a78a2439178ff55855d342ac5666` |
| 2612.00285v2 | `60909ec48e22463804b41caf4268b7e9f3843579cce790ee397653cb61da274c` |
| 2612.00820 | `1baf1113469c87f9db947cd25b89a88c8820f1bcf8d4a29eb2790b9cd0106155` |
| 2012.02057 | `8bab35a8306f360cef6e75318fb5ef941ad8a352be4675fea535464041abe0bf` |
| 2206.04036 | `742ec9e87d05106e6c7a9a7dd8344990f982354ff06039b37261ec3f74cc2464` |
| 1411.4645 | `bd8bdbabb5233595354433cdf5952ef7e4dc7698929399ec3ba0a8cada54c84e` |
| 2612.35147 | `78f5d67f43fdf223d6b916154fa1a69c2ee1b0e527b48de090efac6ecff0518b` |
| 0908.2791 | `14cad24571d153239cd0ee3965299232fc15ab6949795fbdbab580c35ff2c1f7` |
| 1312.1205 | `0964c74337b07e536850a1bc0396fe90fef0f78c0f5d5989caa852365c46129c` |
