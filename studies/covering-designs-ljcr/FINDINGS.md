# Upper bounds for nine covering numbers

For C(20,8,6), 1,644 blocks cover all 38,760 sixes. The final La Jolla entry uses 1,979 blocks. The difference is 335.

The table gives the Schönheim lower bound, Gordon's archived lower and upper bounds, and the smallest earlier upper bound located in the sources checked on 27 December 2026. The gain uses that last comparison. Each count in the final column refers to distinct required subsets.

| (v,k,t) | Schönheim | Archive lower | Archive upper | Earlier upper | Certified upper | Gain | Subsets |
|---|---:|---:|---:|---:|---:|---:|---:|
| (19,7,5) | 554 | 557 | 703 | 660 | 654 | 6 | 11,628 |
| (20,7,5) | 852 | 852 | 977 | 977 | 972 | 5 | 15,504 |
| (20,8,6) | 1,385 | 1,393 | 1,979 | 1,979 | 1,644 | 335 | 38,760 |
| (21,8,6) | 2,237 | 2,237 | 2,888 | 2,888 | 2,614 | 274 | 54,264 |
| (43,5,3) | 1,265 | 1,265 | 1,390 | 1,390 | 1,330 | 60 | 12,341 |
| (44,5,3) | 1,329 | 1,329 | 1,469 | 1,468 | 1,368 | 100 | 13,244 |
| (45,5,3) | 1,485 | 1,485 | 1,582 | 1,582 | 1,501 | 81 | 14,190 |
| (46,5,3) | 1,555 | 1,555 | 1,688 | 1,688 | 1,674 | 14 | 15,180 |
| (47,5,3) | 1,627 | 1,627 | 1,820 | 1,820 | 1,808 | 12 | 16,215 |

## Where the results overlap

Two searches on 20 points give the 972 and 1,644 block families. The 19 point result follows by taking the blocks through one point of the larger family and deleting that point. This direct consequence accounts for one row. The 21 point design combines the two families and saves two more blocks by local search.

The five designs on 43 to 47 points share a construction. Together the nine files contain 13,565 blocks. They save 931 blocks against the archive or 887 against the earlier bounds in the table.

## Limits of the comparison

[Gordon](https://dmgordon.org/ljcr/) froze the database after 1 March 2026. The comparison uses the corrected [November release](https://zenodo.org/records/24119701). [David Ayuso](https://github.com/davidayusosanchez-ops/covering-designs-genesis) reports 660 for (19,7,5). [Sameer Ahmed](https://github.com/codeNinja62/covering-design-records-repair) reports 1,468 for (44,5,3).

The search included indexed [successor updates](https://www.coveringrepository.com/systems.aspx?li=2), recent papers and public code. Direct requests to the successor site were blocked. I could not verify its full current table. Priority remains open beyond the sources checked. Each listed lower bound is below the certified upper bound, so these results leave all nine exact values open.
