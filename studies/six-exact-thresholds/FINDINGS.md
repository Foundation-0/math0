# Evidence and scope

N0 denotes a replay or a direct consequence of the starting arguments. N1 denotes an extension relative to that record. Neither label makes a priority claim. All results here are a mathematical study with written proofs and exact finite checks.

| Evidence | Claim and distinguishing test | Where to check |
|---|---|---|
| N1 | $N-2$ unit-charge wells for $\alpha\ge7/4$ and separately near zero for each $N$. A face fails at $3/2$ | Second proofs section 1, `verify_second.py` lines 233–438 |
| N1 | 26 wells in four polygons, including seven on nine sites at both exponents | `polygons`, lines 298–438 |
| N1 | $D^*_{\rm int}(9)=D^*_{\rm int}(10)=558$. Eight cuts reject 620 sector tuples. The next even constraint gives at least 2195 | Second proofs section 2, `verify_second.py` lines 17–232 |
| N0 | 556 interior atoms, one extra odd degree free under opposite roots | `disk`, lines 194–227 |
| N1 | Infimal leading coefficient 2 for the specified partition and projection rules. The unpartitioned estimate has a barrier of $2+2/27$ | Second proofs section 3, rate checks at lines 439–452 |
| N1 | A 21-set at length eight requires $7,7,7$ in every column. Size 20 attained | `balanced_test` and helpers, lines 568–839 |
| N0 | 49 exceptional pairs through 1,000, three higher constant terms | `carry`, lines 453–567 |
| N1 | $D+[h=1]B=0\bmod p$ on first hits. At $(17,10)$ height one has order two despite constant order four | Second proofs section 4 and `carry` |

The first proofs retain the connected swap and Hessian analyses. The second certificate does not change those conclusions. The formalisation requirements are listed separately.
