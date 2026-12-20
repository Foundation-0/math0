# Follow-up questions

Each row names what the theorems make testable and the result that would kill the proposal. $\mu(n,R)$ is the largest $q$ for which some sequence of length $R+1$ in $C_n^R$ is free.

| Question | Why it is now in reach | Kill test |
|---|---|---|
| In rank two, is a free sequence of length 3 at $n=mq$ possible exactly when $q\le(m-1)m$ or $q=m^2$? | Exact for $m=2..5$, with $m=5$ predicted before it was run. The first range ends at the peak family of pull request 251, and the tiling point is isolated. The gap would need the count of the cliff proof at $n=mt$, where step 1 no longer forces bijections. | At $m=6$: some $q$ in 31 to 35 that is free at $n=6q$, or some $q\le30$ that is not. |
| What replaces that rule in rank three? | The same rule with $(m-1)m^{R-1}$ and $m^R$ is false. The free values of $q$ at $n=mq$ are 2, 4, 8 for $m=2$ and 2 to 12, 14, 15, 18, 27 for $m=3$. | Any stated rule that misses one of those two sets. |
| How far does the value fall after the tiling point? | In rank two $\mu(m^3+1,2)$ is 3, 8, 14, 23, 32 for $m=2..6$, against $m^2=4,9,16,25,36$. The proof gives only "below $m^2$". Its count can be rerun with a smaller target in place of $t$. | A formula that fails at $m=7$, where $n=344$. |
| Does the left neighbour attain the volume bound in any rank above two? | In rank three it does not: 5 against 7 at $n=15$, and 22 against 26 at $n=80$. Digit rotation explains rank two and fails on strings of 0 and $m-1$ in longer words. | A pair $(R,m)$ with $R\ge3$ and $\mu(m^{R+1}-1,R)$ equal to the bound. |
| Is the cliff already known as a bound on cube packings of tori? | The two papers on perfect codes in the largest-coordinate metric, arXiv:1512.05908 and arXiv:1506.02517, were read. They hold the tiling for odd $m$ and nothing on packings that are not tilings. The wider literature on cube packings in tori was not searched. | A source with a bound below the volume bound for cubes of side $t$ in $(\mathbb Z/(mt+1))^{R+1}$. The theorem then becomes a citation. |
| Does the cliff proof extend to $n=mt+r$ with $1<r<t$? | Step 1 used only $\gcd(t,n)=1$ and a window count that is tight. For larger $r$ the windows have slack, and the count of full classes weakens by the same amount. | A value of $r$ with $\gcd(t,mt+r)=1$ where a sequence of length $R+1$ is free at $q=t$. |
