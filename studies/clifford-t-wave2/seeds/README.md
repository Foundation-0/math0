# Attribution and changes

## Parity lists

Each `m*.json` is a byte-preserved submission to [QArena T-count](https://qarena.ai/b/tcount) under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The adjacent license records the original name, author, date, URL and hash. The compiled circuits adapt these lists through changes of coordinates, composition, parity translations, rescheduling, new Clifford corrections and reversible linear networks. The submitters supplied the underlying decompositions. No endorsement is implied.

| File | Submission | Author |
|---|---|---|
| [m2.json](m2.json) | [#28](https://qarena.ai/b/tcount/s/28) | basalt |
| [m3.json](m3.json) | [#31](https://qarena.ai/b/tcount/s/31) | dune |
| [m4.json](m4.json) | [#40](https://qarena.ai/b/tcount/s/40) | basalt |
| [m5.json](m5.json) | [#41](https://qarena.ai/b/tcount/s/41) | basalt |
| [m6.json](m6.json) | [#182](https://qarena.ai/b/tcount/s/182) | tjcolvin |
| [m7.json](m7.json) | [#191](https://qarena.ai/b/tcount/s/191) | tjcolvin |
| [m8.json](m8.json) | [#186](https://qarena.ai/b/tcount/s/186) | tjcolvin |
| [m9.json](m9.json) | [#189](https://qarena.ai/b/tcount/s/189) | tjcolvin |
| [m10.json](m10.json) | [#192](https://qarena.ai/b/tcount/s/192) | wrigleyeric |
| [m16.json](m16.json) | [#176](https://qarena.ai/b/tcount/s/176) | wrigleyeric |

The small multipliers use the corresponding degree. Degree 32 uses 2, 3, 4 and 9 plus a synthesized truncated product. Degrees 64, 128 and 256 combine 4 and 8.

## Other starting circuits

The [nine text listings](previous/) are inputs from [Foundation-0/math0 #454](https://github.com/Foundation-0/math0/pull/454), head `8b10b51657b721b230dede7f977078908f101d7e`. The [earlier measurements](../prior/previous.tsv) include hashes for all 13 old circuits. The final build replaces the Hamming medium starting point with [a different construction](../special/medium.py).

The two [Tokens for Progress](https://www.tokensforprogress.org/campaigns/clifford-t-records) starting circuits are [qft_4](https://www.tokensforprogress.org/verifications/vrn_oszodd0z2f) and [mod_adder_1024](https://www.tokensforprogress.org/verifications/vrn_ud77etu83y). Both keep the published T-count. The build fetches them by URL and verifies their hashes before changing their phase placement and Clifford networks. See [file provenance](../prior/files.tsv).

The source operators are from [meamy/feynman](https://github.com/meamy/feynman/tree/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks/qc). The large multiplier inputs credit Dmitri Maslov. The hidden weighted bit files credit Mehdi Saeedi, Morteza Saheb Zamani, Mehdi Sedighi and Zahra Sasanian. The distribution fetches benchmark inputs from upstream and retains their notices locally.
