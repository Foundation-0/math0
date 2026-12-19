# Verified spectra and minimum cuts

Each open interval isolates one real algebraic root of the corresponding
polynomial in the [graph records](data/graphs.jsonl) or its squared transform.
The verifier compares thresholds by Sturm variations. The gap is d − λ₂.
ρ² omits the bipartite sign mode. Λ² retains it for mixing.
The final column gives the signed Rayleigh quotient of each obstruction.

| Graph | n | d | λ₂ | ρ² | Λ² | 4(d−1) | h | Minimum proof | Obstruction |
| --- | ---: | ---: | --- | --- | --- | ---: | ---: | --- | ---: |
| K4 | 4 | 3 | -1 | 1 | 1 | 8 | 2/3 | exhaustive | — |
| K6 | 6 | 5 | -1 | 1 | 1 | 16 | 3/5 | exhaustive | — |
| Petersen | 10 | 3 | 1 | 4 | 4 | 8 | 1/3 | exhaustive | — |
| Paley5 | 5 | 2 | (40503/65536, 5063/8192) | (171575/65536, 21447/8192) | (171575/65536, 21447/8192) | 4 | 1/2 | exhaustive | — |
| Paley9 | 9 | 4 | 1 | 4 | 4 | 12 | 1/2 | exhaustive | — |
| Paley13 | 13 | 6 | (42689/32768, 85379/65536) | (173761/32768, 347523/65536) | (173761/32768, 347523/65536) | 20 | 4/9 | exhaustive | — |
| Paley17 | 17 | 8 | (102337/65536, 51169/32768) | (430017/65536, 215009/32768) | (430017/65536, 215009/32768) | 28 | 7/16 | exhaustive | — |
| Paley29 | 29 | 14 | (143693/65536, 71847/32768) | (667981/65536, 333991/32768) | (667981/65536, 333991/32768) | 52 | 22/49 | integer degrees | — |
| Cyclic11 | 11 | 4 | (91611/65536, 22903/16384) | (683183/65536, 42699/4096) | (683183/65536, 42699/4096) | 12 | 2/5 | exhaustive | — |
| PSL5 | 60 | 15 | 3 | 25 | 25 | 56 | 2/5 | gap equality | — |
| Q3 | 8 | 3 | 1 | 1 | 9 | 8 | 1/3 | exhaustive | — |
| Q4 | 16 | 4 | 2 | 4 | 16 | 12 | 1/4 | exhaustive | — |
| Q5 | 32 | 5 | 3 | 9 | 25 | 16 | 1/5 | gap equality | — |
| Q6 | 64 | 6 | 4 | 16 | 36 | 20 | 1/6 | gap equality | — |
| Q7 | 128 | 7 | 5 | 25 | 49 | 24 | 1/7 | gap equality | 5 |
| Disjoint | 10 | 4 | 4 | 16 | 16 | 12 | 0 | exhaustive | 4 |
| Dumbbell | 12 | 5 | (292559/65536, 18285/4096) | (653007/32768, 1306015/65536) | (653007/32768, 1306015/65536) | 16 | 1/15 | exhaustive | 13/3 |
| Random12 | 12 | 3 | (34113/16384, 136453/65536) | (374151/65536, 46769/8192) | (374151/65536, 46769/8192) | 8 | 2/9 | exhaustive | — |
| Random14 | 14 | 4 | (90485/32768, 180971/65536) | (546873/65536, 273437/32768) | (546873/65536, 273437/32768) | 12 | 3/14 | exhaustive | — |
| Circulant16 | 16 | 4 | (13361/4096, 213777/65536) | (697333/65536, 348667/32768) | (697333/65536, 348667/32768) | 12 | 3/16 | exhaustive | — |
| Circulant48 | 48 | 4 | (64139/16384, 256557/65536) | (15693/1024, 1004353/65536) | (15693/1024, 1004353/65536) | 12 | 1/16 | cycles | 7/2 |
| K4,4 | 8 | 4 | 0 | 0 | 16 | 12 | 1/2 | exhaustive | — |

## Mixing witnesses

Each pair attains the displayed squared discrepancy after dividing by
s t (n−s)(n−t). A failure exceeds 4(d−1) while respecting Λ².

| Graph | Equality at Λ² | Failure value |
| --- | ---: | ---: |
| K4 | 1 | — |
| K6 | 1 | — |
| Petersen | 4 | — |
| Paley9 | 4 | — |
| Q3 | 9 | — |
| Q4 | 16 | — |
| Q5 | 25 | — |
| Q6 | 36 | — |
| Q7 | 49 | 25 |
| Disjoint | 16 | 16 |
| Dumbbell | — | 169/9 |
| Circulant48 | — | 49/4 |
| K4,4 | 16 | — |
