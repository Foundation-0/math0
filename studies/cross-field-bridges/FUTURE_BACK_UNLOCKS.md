# Follow-up questions

Each row names what the peeling passes make testable and the result that would kill the proposal. Notation is that of [WHY_PEEL_AND_UNLOCKS.md](WHY_PEEL_AND_UNLOCKS.md).

## On the Davenport and packing object

| Question | Why it is now in reach | Kill test |
|---|---|---|
| In rank two, is a free sequence of length 3 at $n=mq$ possible exactly when $q\le(m-1)m$ or $q=m^2$? | Exact for $m=2..5$, with $m=5$ predicted before it was run. The lower range is the family of #251 and smaller $q$. The gap would need the count of the cliff proof at $n=mt$, where step 1 no longer forces units. | At $m=6$: some $q$ in 31 to 35 that is free at $n=6q$, or some $q\le30$ that is not. |
| What replaces that rule in rank three? | The guessed rule failed. The recorded free sets are 2, 4, 8 for $m=2$ and 2 to 12, 14, 15, 18, 27 for $m=3$. | Any stated rule that misses one of those two sets. |
| How far does the value fall after the tiling point? | Rank two gives 3, 8, 14, 23, 32 against $m^2=4,9,16,25,36$. The proof gives only "below $m^2$". Its count can be rerun with $t$ replaced by a smaller target. | A formula for $\mu(m^3+1,2)$ that fails at $m=7$, where $n=344$. |
| Does the left neighbour attain the volume bound in any rank above two? | In rank three it does not: 5 against 7, and 22 against 26. Digit rotation explains rank two and fails for strings of 0 and $m-1$ in longer words. | A pair $(R,m)$ with $R\ge3$ and $\mu(m^{R+1}-1,R)$ equal to the bound. |
| Can the family, the left neighbour and the cliff be checked in Lean with `Init` alone? | #251 has digit injectivity and the packing bound in that style. The three proofs here are digit arguments and one count. | A step of the cliff proof that does not formalise as written. That would mean the hand proof has a gap. |
| Is the cliff already known as a non-existence result near perfect codes? (Partly answered: the two named papers were read and do not hold it. See the audit log.) | The owner field is identified: Qureshi and Costa on cube tilings of tori, Campello and coauthors on perfect codes in the maximum metric. | The statement in either paper, read in full. The entry then becomes a citation. |

## On the other bridges

| Question | Why it is now in reach | Kill test |
|---|---|---|
| R2. Is the longest minimal zero-sum sequence over a box always supported on three vectors? | The source counts circuits. The full constant counts Graver elements. Girard and Plagne treat boxes and may already answer it. | An exhaustive run on $[-2,2]^2$ that finds a longer sequence on four or more vectors. |
| R3. Do #216 and #231 prove more than the known transitivity criterion? | The outside theory is identified. The independent check found the constant-term hypothesis unused at $p=5$. | A statement in the source studies that Anashin's criterion does not give, or none. |
| R4. Do the exceptional sizes match those of Gadouleau and Zeng on the shared slice? | Both sides are exact and the slice is the family with no paired pages. | One size where the two disagree. |
| R5. Does any exact finite test survive with three lenses? | With two lenses the trace is quadratic in the strength and the range test is exact. With three it is cubic. | A three-lens cell where endpoint and turning-point checks miss an unstable band. |

## On the method

| Question | Why it is now in reach | Kill test |
|---|---|---|
| Do any of the ten stated bridges join two objects by a map the definitions do not force? | The five tested ones do not. The test is one line per entry: can the map fail on an object of the type? | All ten fail that test. The atlas is then a list of dictionaries and should say so. |
