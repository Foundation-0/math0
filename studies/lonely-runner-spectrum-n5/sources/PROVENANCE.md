# Provenance of third-party sources

This study analysed three third-party sources. None of them is redistributed in this repository. Each is cited here with the SHA-256 of the exact local copy that was analysed, so the analysis can be replayed against the same bytes. No script in this study reads the third-party files at verification time; `run_r4.py` seals only this repository's own files.

## arXiv:2304.01462 (Giri and Kravitz)

Vikram Giri and Noah Kravitz, *The structure of Lonely Runner spectra*. Submitted 2023-04-04; published in Math. Proc. Cambridge Philos. Soc. 180 (2026), 343-361, doi:10.1017/S0305004125101497. The arXiv record states the licence CC BY-SA 4.0, which is not CC-BY, so the source is not redistributed here.

Analysed copy: `2304.01462.tex`, SHA-256 `aa535f013a4b8867ebf24d4d84f6744548f6172780dd926790aff73a44390e0e`. Fetch: https://arxiv.org/abs/2304.01462

## arXiv:2610.40694 (Yi, Gill, Kim and Bu)

Hyunjun Yi, Karam Gill, Rayoon Kim and Bryan Bu, *Barely lonely runners: four to seven speeds and short odd relations*. Submitted 2026-10-28 (v3). No CC-BY licence is recorded for this paper, so under this study's redistribution policy the source is not redistributed here.

Analysed copies, with an `anc/` directory of ancillary programs that were neither run nor included. Fetch: https://arxiv.org/abs/2610.40694

| File | SHA-256 |
|---|---|
| `barely_lonely_runners.tex` | `3a216a16b3bb05af4336cec54fb25e2f172d9ff19d87552919f16a92199b88d2` |
| `suppA.tex` | `51af4bce0c22008743f41239285a4796fcb30cf152126907268cd22ea88fef40` |
| `suppB.tex` | `0b742639441232d86ace7022146ff9c2c2ee2cc57e2cfe4ec4c17d1364053a05` |
| `suppC.tex` | `3e95191099f0758aa8a266603950ae5699f2644fd2ce8d88536bfd382125a5fe` |

## google-deepmind/formal-conjectures PR #13236

Pull request 13236, "feat(Arxiv/2304.01462): formalize Giri-Kravitz Lonely Runner spectrum conjecture", opened 2026-12-30. The diff adds `FormalConjectures/Arxiv/2304.01462/LonelyRunnerSpectra.lean` under the Apache License 2.0. The diff is cited here, not redistributed.

Analysed copy: `pr13236.diff`, SHA-256 `688bf7ad10dfd31f0d6b1851fed89ad9c8305136ad2691746e03d08d123d9072`. Fetch: https://github.com/google-deepmind/formal-conjectures/pull/13236

## Own survey

`sources/PRIOR_ART_SURVEY.md` is this study's own prior-art survey and is original to this repository.
