# Reproducing the higher-distance and qutrit QEC certificate suite

Environment: Python 3.14.8. The three check scripts use the standard library only. Run every command from this directory.

## Step 1: manifest

```sh
sha256sum -c SHA256SUMS
```

All 61 entries must report OK. The manifest is sorted with LC_ALL=C.

## Step 2: exact verifier

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_qec_higher_distance.py
```

Expected: 23/23 certificates OK, 10/10 controls OK, novelty counts N0=23 N1=0 N2=0, portfolio digest `84711a5f68c4b8ec6580734efca88676bd677e46eea2f0346def9fefde05ccf6`, exit code 0, empty stderr. The verifier also checks every file in the directory against the manifest, so run step 1 first.

## Step 3: mutation battery

```sh
python3 -I -B mutate_qec_higher_distance.py
```

Expected final line: `mutants: 302 ; killed: 302 ; survivors: 0 ; kill rate: 100%`, exit code 0. Runtime is about a minute.

## Step 4: independent cross-check

```sh
python3 -I -B independent_audit_qec_hd.py
python3 -I -B independent_audit_qec_hd.py --attacks
```

Expected: the default run ends with `Independent mathematics PASS`. The `--attacks` run additionally ends with `Attacks 35 rejected 35 accepted 0 []`. The attack phase executes the verifier on disposable copies inside a temporary subdirectory and takes several minutes.

The cross-check shares no code with the verifier: every LP row, Terwilliger block, dual certificate and control enumerator is rebuilt from scratch with integers and exact fractions.

## Step 5: three-mode parity (R4)

Run each script under all three flag sets, with CUDA_VISIBLE_DEVICES="" and PYTHONDONTWRITEBYTECODE=1 set:

```sh
python3 -I -B <script>
python3 -I -O -B <script>
python3 -I -B -W error <script>
```

For each script, all three runs must exit 0, produce 0 stderr bytes, and give byte-identical stdout. The recorded stdout SHA-256 values (also in `R4_PARITY.json`):

| Script | stdout SHA-256, identical across the three modes |
|---|---|
| `verify_qec_higher_distance.py` | `3af1697cfb5388cbe01362f34823f1377bbd5bcae9fc63c649081d189407e0ab` |
| `mutate_qec_higher_distance.py` | `e1552b480c2ab14bab8fcb16a3ba205ab46ba3897c37da31f3d7204ba056e263` |
| `independent_audit_qec_hd.py` | `ae268fee03eacf5759abed676e36e475bffcfae27e11eceac2ec736028eb5cd2` |

## Step 6: fresh-clone check

Clone the repository at the commit under review, change into this directory, and repeat steps 1 to 5. The manifest check must pass and the stdout hashes must match `R4_PARITY.json` exactly.

## Solver side (optional, not part of the exact claims)

`solver/` holds the numerical search tooling that produced the certificates. It uses external numerical packages and floating point, so it is outside the exact claims and is not needed for any check above. Entry points: `solver/gen_lp.py` (LP rows and Farkas points), `solver/sdpexact.py` (exact rationalisation of SDP duals), `solver/build_certs.py` (certificate assembly), `solver/scan2.py` (boundary scans).
