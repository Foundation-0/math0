# Shorter difference triangle sets

These integer rulers give smaller upper bounds for 14 entries in published tables. Researchers can inspect every mark, repeat the distance checks and read a formal proof for each family.

A difference triangle set has \(n\) rulers, each with \(k+1\) marks. Each ruler starts at zero. Measure the distance between every two marks on the same ruler. No distance may occur twice, even on different rulers. The largest mark is the scope.

Eight rulers with nine marks each fit in scope 392. The earlier bound was 395. The [coordinates](data/n8k8.txt) give 288 distances, and the [construction notes](WHY_PEEL.md) explain how the outer marks account for the 32 largest ones.

## Results and evidence

The [comparison table](FINDINGS.md) distinguishes improvements from 20 additional families beyond the range of the tables. The [source data](sources.json) include the earlier values and the date of the review. Each proof establishes existence at the stated scope. Smaller scopes may still be possible.

Each line in a data file gives one ruler. The [index](bounds.tsv) lists the scope, sum of lengths and number of distances for each family. The [proofs](lean/Rulers.lean) check the same coordinates and show that every distance occupies a separate position in the list.

## Reproduction

The [verification instructions](verification.txt) give the commands and recorded results. The short replay rebuilds each family from a modular construction or a partial set with three unfinished rulers. Three independent checks compare the entire list of missing distances and reject damaged inputs.

The [manifest](SHA256SUMS) covers the study files. Check it before building the proofs, since the build creates additional files.
