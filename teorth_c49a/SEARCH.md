# From ten states to eight, then fifteen

## Changing the relation

A word can be unusable because of a reachable state triple. Removing another word can make that triple unreachable. This is why we let the solver choose the edge entries and the state triples together.

An entry is a source, a target and a word. Give each entry $e$ a binary selection variable $x_e$ and each unordered state triple $s$ a binary variable $r_s$. For three compatible entries, let $s,t$ be their source and target triples and let $E$ be the set of distinct entries among the three. Skip three identical entries. Impose

$$
\sum_{e\in E}x_e + r_s - r_t \le \lvert E\rvert,
$$

using zero in place of the target term when the targets coincide. This rules out a merge of nonidentical transitions. When all entries are chosen and the source is allowed, the target must be allowed. Two copies of one entry and one of another give a two-variable sum. Set the diagonal and start variables to one and $r_{011}$ to zero.

To find the constraints, pair two words and enumerate every possible third word by taking their intersection and adding any subset of the positions outside their union. The same join finds conflicts between a candidate and two old entries, two candidates and one old entry, and three candidates.

The search used HiGHS with weights proportional to $\ell_i v_j$ on edge $i\to j$, where $\ell,v$ are approximate left and right Perron vectors. It limited the neighbourhood by adding the smallest deletion weights across disjoint conflicts. For expensive transitions it propagated required triples forwards and forbidden ones backwards. Each round discarded the solver's proposed relation and recomputed reachability. The weights and cutoffs only guide discovery. No optimality claim is needed.

In the first exchange, for example, 167 entries left and 59 entered. This opened the permutations of $(3,6,8)$ and $(7,7,9)$. Later state 5 lost its exits and state 9 became unreachable. Removing them and numbering the remaining states consecutively gave the eight-state problem. Further exchanges and single insertions gave the first row below. The final restriction to these eight states uses exactly the original triples supported on the surviving states.

## Adding states

For a fresh state $N$, pair an incoming entry $(i,N,x)$ with an outgoing entry $(N,a,y)$. Keep the previous relation fixed. Encode new triples of the forms $(N,b,c)$ and $(N,N,b)$ as bits. The new diagonal is implicit. The incoming entry induces a set of required bits by pairing it with old entries, including the case where the incoming entry is used twice. The outgoing entry similarly induces a set of forbidden bits. Join disjoint masks and close under continuations involving both new entries. Discard a pair when a forbidden bit becomes reachable.

Group the survivors by their closed masks. Starting with a pair in a promising group, add further entries greedily, testing all interactions among the additions. The selection favours large products of the sums of left weights on arrivals and right weights on departures. After each extension scan again for single insertions on the whole graph. The following intermediate constructions can all be read off [the final data](automaton.txt) by keeping states $0$ through $m-1$. Each row gives a strict lower bound on the rate, within $10^{-18}$.

| $m$ | Initial pair $(i,x,a,y)$ | Entries | Ordered triples | Lower bound |
|---:|---|---:|---:|---:|
| 8 | | 2,812 | 353 | 1.571688714676892824 |
| 9 | 0, 27853, 4, 7424 | 2,991 | 474 | 1.571688832431493678 |
| 10 | 3, 1690, 2, 3738 | 3,890 | 577 | 1.571688931903458160 |
| 11 | 7, 18254, 0, 16959 | 4,080 | 656 | 1.571688975908315574 |
| 12 | 0, 9088, 2, 21184 | 4,132 | 795 | 1.571689000064051327 |
| 13 | 10, 5963, 0, 30703 | 4,582 | 937 | 1.571689035713282936 |
| 14 | 11, 26375, 0, 30703 | 4,988 | 1,058 | 1.571689058444570313 |
| 15 | 6, 26332, 0, 9327 | 5,260 | 1,179 | 1.571689079515775735 |

## Sources and data

- Will Kirschenman's [four-state walk](https://github.com/willk30/optimization-certificates/tree/44f4759345d070c369faa4b25e743f8c84701044/c49a-sunflower-15bit) supplies the 15-bit blocks and the endpoint convention. G. Du's [ten-state construction](https://github.com/math-optimization-problems/c49a-sunflower-capacity/tree/a7563fdafec40418d496b1ec5aed1db43f855763/lower-bound-lean) develops the layer and growth argument. Devin Wright's [extension](https://github.com/d3lefts/d3lefts/tree/80b7e53512d28f46d536c2565ca1b516752b4fa1/research/optimization-constants/2026-12-17/49a) supplies the relation and certificate format.
- [gupta.txt](gupta.txt) is Manan Gupta's [automaton](https://github.com/mnn31/sunflower-49a/blob/009f46e28e9283743d950bc90e2525ec1cf9759f/ship/49a-v3/certificate/automaton.txt) unchanged. His [exchange search](https://github.com/mnn31/sunflower-49a/tree/009f46e28e9283743d950bc90e2525ec1cf9759f/ship/49a-v3) is the starting point. Nakul Tiruviluamala's [14-state result](https://github.com/theslyprofessor/sunflower-capacity-c49a/tree/cb72275c3aeb4e6025558d23338acf19b9088d12) motivated adding states with short return paths.
- Gupta provides a [CC0 notice](https://github.com/mnn31/sunflower-49a/blob/009f46e28e9283743d950bc90e2525ec1cf9759f/LICENSE) for his set lists and certificate data. The [upstream notices](https://github.com/mnn31/sunflower-49a/blob/4620c3bfea0f2191023426e3cb5e6d4dea30e005/ship/49a-v3-lean/THIRD_PARTY_NOTICES-upstream.md) detail the earlier contributions. Will Kirschenman's replay data carry the MIT notice reproduced below. G. Du and Devin Wright released their adaptations under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). The adapted edge data in `automaton.txt` are distributed on those terms, with the changes described above. The Python programs here were written afresh.

MIT License

Copyright (c) 2026 Will Kirschenman

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
