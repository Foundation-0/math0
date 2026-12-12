# Cryptographically Pinned Islamic Scientific Heritage Corpus Atlas & $K_{10}$ Exact-Operator Mesh

- **Track ID:** `TRACK-S89-ISLAMIC-HERITAGE-CORPUS-ATLAS`
- **Arithmetic & Proof Discipline:** Pure-$\mathbb{Z}/\mathbb{Q}$ Python 3 standard library only (`int`, `fractions.Fraction`, `decimal.Decimal`; zero production floats, zero bare `assert`s, zero external dependencies, zero dataset copies in repository) paired with **`17/17` pure-`Init` `Lean 4.36.0` theorems** (`15` universally quantified `∀` theorems + `2` exact ground witnesses; `0` external imports, `0` warnings, `0` `Classical.choice`, `0` banned axioms: `3` `[]`, `14` `[propext, Quot.sound]`).
- **Pinned Upstream Dataset (Read-Only External Reference, `0` Copies Shipped):** `hozifa1/islamic-scientific-heritage` @ `4698695f7835aab044ce77733172494bbab9e33e` (`CC-BY-4.0`, `file_inventory.json` SHA-256 `43a2742e00baa4f0afb2bd6b67508d2f254ec3510e94f7c47bd3b7d289ebf8af`, `823,358` bytes).
- **Canonical Certificate:** [`s89_heritage_atlas_certificate.json`](s89_heritage_atlas_certificate.json) (`50,836` bytes; `payload_sha256 = 7867608b606a5950388f57ecce39ac15992aa14d9f6af557acee98deb56a3192`, `certificate_sha256 = 67bbb7a234f25143eb43ff0ecb72a0d374715ac1a59eb17ca0756f73a24962da`).

---

## Prior Art & Honest Novelty Separation (`N0` vs. `N1`, Zero `N2` Claims)

- **`N0` Established Prior Art (`Foundation-0/bayt-al-hikma` — `AUDIT-091-V2`, `AUDIT-092R2`, `AUDIT-094-V2`, `AUDIT-095R`):** Verified pure-$\mathbb{Q}$ transcripts of classical exact mathematical constructions (Al-Khwarizmi quadratic normal forms, Thabit ibn Qurra amicable numbers, Ibn al-Haytham reflection geometry, Umar al-Khayyam cubic/curvature trichotomy, Al-Biruni dip-angle geodesy, planar Al-Tusi couple, Banu Musa / Al-Jazari float-valve mechanisms, and Al-Kashi contractive cubic / $3 \cdot 2^{28}$-gon $\pi$ enclosure), together with pure-$\mathbb{Q}$ quantification of Arabic-to-English root-edge translation loss (`50.91%–65.88%` 1st-order loss), are established `N0` prior art in `Foundation-0/bayt-al-hikma` and are credited explicitly here.
- **`N1` Contributions of This Study (Max Novelty Tier = `N1`, `0` `N2` Claims):**
  1. **Pillar 1 — Pinned Corpus Cartography Snapshot (`hozifa1/islamic-scientific-heritage`):** Pins the inventory census (`2,694` files, `25,155,918,980` bytes / `23.4283` GiB, `593` PDFs) and downloaded text-layer summary (`1,460` files, `119,327,981` bytes, `10,871,572` words, `0` invalid UTF-8, `0` duplicate SHA-256) captured from an external read-only checkout of the unshipped `23.43` GiB dataset, documenting **5 upstream metadata and formatting defects**. Note: `--check` verifies internal arithmetic consistency and cryptographic digests against these pinned tables; `--verify-corpus <text_root> --inventory <file_inventory.json>` against a local checkout of the `23.43` GiB dataset is the only live verification against the corpus itself:
     - `PAL_JSONL_UNESCAPED_NEWLINES`: `1,413/11,299` (`12.5055%`) malformed `.jsonl` lines across `2/51` `.jsonl` files (`pal_arabic_facsimiles_catalog.jsonl` `9/91`, `pal_arabic_folios_manifest.jsonl` `1,404/11,208`);
     - `README_PDF_DISCIPLINE_DRIFT`: exact $L_1$ drift of `212` PDFs across disciplines `01..06` despite identical `593` totals;
     - `README_OMITTED_TOP_DIRS`: `2` real top-level directories (`04_physics_optics` with `18` files / `7,724,511` bytes including Ibn al-Haytham's *Kitab al-Manazir*, plus `raw_data`) omitted from the upstream README tree;
     - `WORK_COUNT_DRIFT`: `158` tiered work directories (`51` `3/3`, `8` `2/3`, `99` `1/3`) vs. `"156 Works"` stated in README (`+2` delta);
     - `CRLF_TEXT_FILES`: `106/1,460` (`53/730 ≈ 7.2603%`) text files with CRLF line endings.
  2. **Pillar 2 — `20` Primary-Source SHA-256 Anchors (`h00..h09`):** Cryptographically anchors `10` classical exact-operator nodes (`Al-Khwarizmi`, `Thabit ibn Qurra`, `Al-Biruni`, `Ibn al-Haytham`, `Umar al-Khayyam`, `Nasir al-Din al-Tusi`, `Al-Kashi`, `Kamal al-Din al-Farisi`, `Banu Musa / Al-Jazari / Al-Khazini`, and `Ibn al-Nafis / Ibn Sina / Al-Razi`) directly to `20` verbatim primary Arabic and catalog files (`3,423,129` bytes, `347,895` words) with exact rational algebraic witnesses.
  3. **Pillar 3 — Exact Pure-$\mathbb{Z}/\mathbb{Q}$ $K_{10}$ Heritage Mesh & `10 × 8` Cross-Millennium Bridge:** Constructs the $K_{10}$ exact-operator mesh (`45` typed pathways: `16` `EXACT_COMMUTE`, `18` `CONDITIONAL_BRIDGE`, `11` `EXACT_OBSTRUCTION`; $\sum w = 111$; Laplacian Sylvester $LDL^\top$ inertia `[9, 0, 1]`; exact Foster sum `= 9`; **`45/45`** strict Schur compounding in `[2.9380x, 12.4555x]`; `120` triangles; **`210/210`** tetrahedral $\mathbb{Z}_2$ Bianchi `== 0`; exact `5|5` silo-cut destruction ladder `5/9 < 5/6 < 20/21`), plus an **`80`-entry (`10 × 8`)** Law-5 bridge to the frozen $K_8$ epistemic mesh (`18` `EXACT_OPERATOR_ISOMORPHISM`, `12` `CONDITIONAL_TRANSPOSITION`, `50` explicit `EXACT_LAW5_OBSTRUCTION` walls preventing metaphorical smuggling).
  4. **Pillar 4 — Live Pure-`Init` `Lean 4.36.0` Formal Companion (`ClassicalHeritageAtlas.lean`):** `17/17` universal (`∀`) theorems compiled kernel-clean with zero external imports, zero warnings, zero `Classical.choice`, and zero banned axioms.

---

## Live `Lean 4.36.0` Formalization (`17/17` Universal Pure-`Init` Theorems)

All `17` theorems in [`ClassicalHeritageAtlas.lean`](ClassicalHeritageAtlas.lean) compile directly under `Lean 4.36.0` (`Init` only, zero warnings, exact `#print axioms` verification strictly within `{"propext", "Quot.sound"}`):

| # | Theorem (`ClassicalHeritageAtlas.*`) | Scope | Kernel Axioms |
| :-: | :--- | :--- | :--- |
| 1 | `kn_silo_cut_edges_exact` | Universal $K_N$ bipartition edge-cut identity | `[propext, Quot.sound]` |
| 2 | `k10_silo_cut_five_five_ladder` | Exact $K_{10}$ `5\|5` silo-cut ladder `5/9 < 5/6 < 20/21` | `[]` |
| 3 | `foster_uniform_kn_cleared` | Uniform $K_N$ Foster sum $\sum w R_{\text{eff}} = N - 1$ from Kirchhoff dipole equations | `[propext, Quot.sound]` |
| 4 | `schur_3node_compounding_strict` | 3-node Kirchhoff Schur elimination & strict compounding above direct weight $w$ | `[propext, Quot.sound]` |
| 5 | `tetrahedral_z2_bianchi_universal` | Universal tetrahedral $\mathbb{Z}_2$ Bianchi conservation ($\delta^2 = 0$) | `[]` |
| 6 | `khwarizmi_completing_square_exact` | Al-Khwarizmi exact completing-the-square identity (`h00`) | `[propext, Quot.sound]` |
| 7 | `thabit_amicable_product_identity` | Thabit ibn Qurra amicable divisor product identity (`h01`) | `[propext, Quot.sound]` |
| 8 | `thabit_n3_composite_obstruction` | Thabit `n = 3` composite obstruction `r_3 = 287 = 7 · 41` (`h01`) | `[]` |
| 9 | `biruni_dip_radius_cleared_identity` | Al-Biruni horizon dip-angle cleared identity (`h02`) | `[propext, Quot.sound]` |
| 10 | `haytham_reflection_norm_invariance` | Ibn al-Haytham 2D Householder specular norm invariance & angle-flip law (`h03`) | `[propext, Quot.sound]` |
| 11 | `khayyam_cubic_positive_neg_discriminant` | Umar al-Khayyam depressed cubic negative discriminant (`h04`) | `[propext, Quot.sound]` |
| 12 | `tusi_planar_curl_annihilation` | Al-Tusi 2D vector `-2:1` double-angle Tusi-couple rectilinear identity (`h05`) | `[propext, Quot.sound]` |
| 13 | `tusi_spherical_obstruction_pos` | Al-Tusi spherical $S^2$ hippopede obstruction positivity (`h05`) | `[propext, Quot.sound]` |
| 14 | `kashi_cubic_difference_factorization` | Al-Kashi contractive cubic difference factorization (`h06`) | `[propext, Quot.sound]` |
| 15 | `farisi_rainbow_caustic_separation` | Al-Farisi universal $k$-reflection caustic ordering & primary existence bracket (`h07`) | `[propext, Quot.sound]` |
| 16 | `khazini_hydrostatic_alloy_inverse` | Al-Khazini hydrostatic alloy inverse identity (`h08`) | `[propext, Quot.sound]` |
| 17 | `nafis_septal_wall_rerouting_exact` | Ibn al-Nafis Kirchhoff parallel-conductance flow divider & septal cut equivalence (`h09`) | `[propext, Quot.sound]` |

---

## Files in This Study (`9` Files, Zero Dataset Copies)

| File | SHA-256 | Role |
| :--- | :--- | :--- |
| [`README.md`](README.md) | *(this file)* | Public overview, `N0`/`N1` provenance, theorem index, and quickstart commands |
| [`REPORT.md`](REPORT.md) | `18b99fd62cb8ba69b4b44d49908601903e3102bb3d32e7b89b979582611fc25b` | Complete corpus census, `20`-anchor ledger, $K_{10}$ & `10 × 8` bridge tables, and verification receipts |
| [`ClassicalHeritageAtlas.lean`](ClassicalHeritageAtlas.lean) | `8bd06d2c71eed3a732af45c47be6fb8702e57ccb4059e441f380065d8f97c0a5` | `17/17` pure-`Init` `Lean 4.36.0` theorems (`0` imports, `0` warnings) |
| [`lakefile.toml`](lakefile.toml) | `40cebcde95ef89e4034c818723423eaed660e6a957930e608b8586315343891b` | Lean 4 `lake` package configuration |
| [`lean-toolchain`](lean-toolchain) | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | Pinned `leanprover/lean4:v4.36.0` toolchain |
| [`s89_heritage_atlas_oracle.py`](s89_heritage_atlas_oracle.py) | `2966cf9c93a1a0aac8141c3eb83fa6058368a01199ded83961f2618d9c7d50af` | Pure-$\mathbb{Z}/\mathbb{Q}$ reference oracle and canonical certificate builder (`0` floats, `0` bare asserts) |
| [`verify_s89_heritage_atlas.py`](verify_s89_heritage_atlas.py) | `46562518a7dff70540b739ac528a8cbfa0e14c431777fc5c4240274da6a05dd8` | Zone-B hardened standalone verifier, independent secondary auditor, static + live `Lean 4` kernel checker, and optional read-only `--verify-corpus` auditor |
| [`s89_heritage_atlas_certificate.json`](s89_heritage_atlas_certificate.json) | `c65e36510e2e0e95a4d3452268ca8d70d10b98d24d77375ccbf09c0b797147b0` | Committed canonical zero-float JSON certificate (`50,836` bytes) |
| [`test_s89_heritage_atlas_r5.py`](test_s89_heritage_atlas_r5.py) | `58feb884cb8360c5b3481c821eaf541e79c9b5d6a943ef2317c3234738b23f22` | Assertion-free verification, tamper, filesystem, static Lean gate, and live/Lean-less test suite (`8/8 OK`, `0` skips) |

---

## Quickstart & Exact Reproduction

From `studies/s89-islamic-heritage-corpus-atlas/`:

```bash
# 1. Verify the committed zero-float canonical JSON certificate (full pure-Z/Q replay; works without lean)
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 \
  python3 -I -B verify_s89_heritage_atlas.py \
    --check s89_heritage_atlas_certificate.json --json

# 2. Verify all 17 universal pure-Init Lean 4.36.0 theorems via static anti-bypass + live kernel check
#    (requires lean 4.36.0 on PATH)
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 \
  python3 -I -B verify_s89_heritage_atlas.py \
    --verify-lean ClassicalHeritageAtlas.lean --json

# 3. Run full test suite across isolated Python modes (8/8 OK, 0 skips even lean-less)
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_s89_heritage_atlas_r5.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B test_s89_heritage_atlas_r5.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error test_s89_heritage_atlas_r5.py
env -i PATH=/usr/bin:/bin HOME=/nonexistent python3 -I -B test_s89_heritage_atlas_r5.py

# 4. Optional live verification against a local checkout of the external 23.43 GiB dataset
#    (requires hozifa1/islamic-scientific-heritage @ 4698695f... and file_inventory.json)
python3 -I -B verify_s89_heritage_atlas.py --verify-corpus /path/to/corpus_text --inventory /path/to/file_inventory.json --json
```
