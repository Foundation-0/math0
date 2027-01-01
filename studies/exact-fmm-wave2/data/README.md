# Normalized inputs and provenance

The [input manifest](inputs.json) maps 91 keys to exact Git blob URLs and SHA-256 digests. [blocks.json.gz](blocks.json.gz) stores only numerical data in trace order. Each entry is a list of triples of dense, flattened coefficient matrices in shapes $a\times b$, $b\times c$, $c\times a$. A key encodes the sorted dimensions and T for ternary, F for binary, Q for rational or G for the grouped outer formula. For the two larger narrow inputs the dimensions have explicit x separators. In the [plans](../results/plans.json.gz), L denotes the [recovered ternary signings](../results/lifted.json.gz) of 224T, 234T or 244T. The [block checks](../results/blocks.csv) cover all 91 inputs and six successful lifts.

## Credits

* [Perminov](https://github.com/dronperminov/FastMatrixMultiplication/tree/28f5876c6f31eef50c03b5f72991104df2bd1dbb) supplies the status and addition programs, serendipitous bases, collected Maple tensors and other deposited algorithms. The [MIT notice](LICENSE-Perminov) accompanies the numerical extraction. The main outer 348G and a subset of input blocks are from the same [earlier commit](https://github.com/dronperminov/FastMatrixMultiplication/tree/9ba3be6133e66af6b6525135516a3768f25a1938) as PR 457. The comparison uses the newer snapshot.
* The input paths identify third-party contributions including [Smirnov's 40](https://fmm.univ-lille.fr/3x3x6.html), the [rational 48](https://arxiv.org/abs/2506.13242), [Paprzycki's constructions](https://github.com/compxed/fmm-4x4x6/tree/bb89c263f8e9908cbdce665dfc9e29af4e238a76) and [Aviv Orly's rational coefficients](https://github.com/avivorly/matmul-explicit-schemes/tree/5409bc96ac7af970e59cacd66c7bc1a17c6e843f). Credit Orly under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The linear programs were expanded, indices permuted and their numerical factors used for block substitution.
* 444F uses the binary [AlphaTensor data](https://github.com/google-deepmind/alphatensor/tree/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/algorithms) by Fawzi et al. under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We converted the fixed-width array to trace factors. The other binary inputs are [Kauers and Moosbauer's 445](https://github.com/jakobmoosbauer/flips/blob/e31a0a0f0d2577cee5da047ca7dcae0c61992e40/solutions/445-60-mod2.exp), [Arai's 455](https://github.com/Yamato-Arai/adap/blob/fe7b20408a329815c0431115b5d1861f2b564a65/data/455_73.m) and the [Kauers collection's 456](https://github.com/mkauers/matrix-multiplication/blob/12c26b29a5458e173813911fb4f2c2865fba841e/456/k08dcabe7aa6634b.mod2.exp). Preserve the [flips GPLv3 notice](../frontier_a/FLIPS_LICENSE) and the original source links.
* [Previous comparison](previous.csv) is the 680-row PR 457 audit before its new formulas. The supporting [main pins](previous-pins.json), [supplement](previous-extra.json), [paper pins](previous-literature.json), [observations](previous-literature.csv) and [grouped reference](grouped_reference.csv.gz) retain their provenance. See the [supplementary audit](../references/README.md) for other attribution and coverage. [math0.json](math0.json) binds both Foundation-0 PRs to their inspected commits. We used the 44 signed file digests in [pr457_baseline.csv](pr457_baseline.csv) to compare with the PR 457 manifest. The PR 457 local scripts and the claims calculator are outside the Wave 2 verifier's trust boundary.

## Replay

From the study root, `python3 -I -B -W error check_blocks.py` checks the supplied numerical blocks offline. To test the original extraction without changing the shipped archive, use a temporary directory. The extraction checks every hash before parsing. It does not execute upstream programs or unpickle object arrays.

```sh
tmp=$(mktemp -d)
mkdir "$tmp/data"
cp prepare.py "$tmp"
cp data/inputs.json "$tmp/data"
python3 -I -B -W error "$tmp/prepare.py"
cmp <(gzip -cd data/blocks.json.gz) <(gzip -cd "$tmp/data/blocks.json.gz")
```

The optional argument to `prepare.py` is a cache containing one raw input per manifest key.
