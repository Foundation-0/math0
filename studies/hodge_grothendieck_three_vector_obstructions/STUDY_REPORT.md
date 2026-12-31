# Verification and sealing

The bundle contains exact certificates for three mathematical
investigations. Vector 1 is PARTIAL. The passing Seidel spectrum has
undecided realizability here. The moment test for the excluded spectrum
is not certified in this bundle; its [independent review](https://github.com/Foundation-0/math0/pull/544#pullrequestreview-6575977854) records exact linear checks and numerical PSD checks using #543 moments. No exact full PSD certificate is claimed.

## Live mathematics

`verify_hg_r4.py` builds the JSON certificate.
`independent_checks.py` reads it and derives the same fields without
importing or calling the generator. The certificate stores recomputed
data under `independently_computed`, the manuscript's numerical rows
under `headline_results`, and the three Markdown file digests under
`document_digests`.

Some fields store inputs along with outputs. Examples are the rank-two
matrices, curve coefficients, and the signed tables split into their
positive and negative parts with their background matrices. The Seidel
spectra and three denominator integers are inputs declared in the Python
sources. The certificate stores their derived traces, factorizations
and divisibility tests, respectively.

| Calculation | Generator | Independent verifier |
|---|---|---|
| Seidel cube traces and Gram counts | Newton identities and all sign patterns with cofactors | Vieta and switching classes with permutation expansion |
| Rank-two counterexamples and elliptic invariants | Matrix multiplication and generalized Weierstrass invariants | Quadratic-form evaluations and the short Weierstrass equation |
| Two-flag tables and positivity tails | Polynomial convolution and forward differences of sampled Bareiss determinants | Direct factor selections, polynomial subset expansion and ordinary coefficient shifts |
| Coxeter units and polar orbits | Fano products, code supports and simple-root reflections | Binary hyperplanes, Cayley-Dickson multiplication and orbits modulo coordinate signs |
| Cone normals and skew forms | Integer elimination and trace-free coordinate covectors | Modular rank bounds, rational elimination and interleaved alternating blocks |
| Albert chart and Hessians | Coordinate adjoints and centered differences | Gradients from cubic values, full polarization and finite differences |

The Target 2C data live under `independently_computed.2.flags`. The
shift-three array is nonsymmetric. Its formal leading-minor thresholds
and the thresholds for its symmetric quadratic form are both reported.
The manuscript gives the infinite-tail argument and the principal-block
argument that rules out the symmetric R2 signature.

Vector 3 stores the chosen 27 facet normal rows and their determinant
under `independently_computed.3.coxeter`. It stores chart coefficients in
both cubic conventions under `independently_computed.3.g2_albert` and the
corank-one matrix under `independently_computed.3.skew`. The programs
compute the two polar orbits. Coxeter's facet counts establish that
these orbits exhaust the polar vertices.

The relative bound, the trace identity, the rectangular line-sum kernel,
the Coxeter classification and the Albert determinant are established
mathematics. The claims here concern the specified examples, their
arithmetic and their stated scope.

## Probes

Semantic probes change certificate values or types, change mathematical
expressions in source, or change manuscript results while refreshing its
document digest. The source probes change formulas in both implementations,
including the trace law, a Newton coefficient, a cofactor sign, a facet
count and the flag inequalities.

When a generator mutant emits a vector,
the harness places it in a certificate copy and asks the independent
checker to verify that vector.

Direct `--check` probes cover certificate tampering with and without
refreshed digests, empty-object and null certificates, README and script
edits, an extra file, an extra directory with a nested file, and both
listed and unlisted dangling links.

The same entry point tests a repeated manifest line, CRLF conversion of
the manifest and receipt, a malformed receipt, changes to receipt fields,
and a temporary parent inside the bundle. Receipt probes refresh the
manifest so the receipt check sees the change.

The `--write` probes cover an existing seal with a changed README, an
inconsistent receipt, a malformed manifest, a missing README at clean
initialization, and a report with invalid mutation counts. Each probe
checks that file content, permissions and modification times stay fixed
during invocation.

Scanner probes use a POSIX path, a Windows path, an account mention, a
tracking-shaped token and a non-ASCII character. They also test augmented
true division, negative and variable powers, two-argument builtin `pow`,
qualified and imported `sqrt`, an aliased `float` call, and JSON decoding
that would accept a noninteger numeric token.

The operational control runs `--check --skip-mutations` in a read-only
copy addressed by a relative root from its parent.

Three crash controls cover exceptions in the generator and independent
checker, including a failed certificate open in the checker. They exercise
tracebacks in stderr and stdout. The orchestrator reports the failed
stage and sets the crash flag. The harness checks both output streams for
tracebacks and treats unexpected exits as crashes.

A semantic kill counts a mathematics disagreement at the intended
detector. An expected refusal counts a seal or scanner rejection.
A survivor exits successfully. A misattribution refuses at the wrong
stage. An exception-only detection crashes instead of refusing. The
crash-as-kill count measures exception controls classified as semantic
detections. The two control categories are outside falsification totals.

<!-- MUTATION-BREAKDOWN-START -->
falsification_probes=57
json_value=8
source_logic=11
prose_math=2
seal_integrity=18
fresh_write=5
scanner=13
operational_controls=1
crash_controls=3
semantic_kills=21
expected_refusals=36
survivors=0
misattributed=0
exception_only=0
crash_as_kill=0
control_failures=0
<!-- MUTATION-BREAKDOWN-END -->

## Reproduce or renew the seal

The default check runs both math programs under each interpreter mode
shown below, verifies the receipt and manifest, and reruns the probes.

The bundle keeps temporary output outside its root. The mutation suite
uses per-child time limits, so the suite can run serially without a
single deadline for all probes. The explicit
`--skip-mutations` check used inside the operational probe verifies the
same seal and arithmetic with no nested probe run.

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B run_r4.py --check --jobs 2
python3 -I -O -B run_r4.py --check --jobs 2
python3 -I -B -W error run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
```

An existing complete seal is checked first. `--write` refuses a partial
or inconsistent seal and leaves its files untouched. With an existing
valid seal it verifies without rewriting. For an intentional update,
remove all three generated files, then initialize a clean seal.

```sh
rm -f hg_r4_certificates.json R4_RECEIPT.json SHA256SUMS.txt
PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2
```

Fresh initialization builds a proposed seal in a temporary directory.
It checks both arithmetic implementations and compares live mutation
counts to this report before installing the generated files. The directory
entry check requires the README and rejects extras of any type.

The source scanner requires ASCII and checks for account mentions,
tracking-shaped tokens with boundaries at both ends, common absolute
POSIX roots, Windows drive and UNC paths, and file URIs.

The AST check covers assertions, float and complex literals, common inexact APIs, true
division and nonliteral or negative powers, including augmented forms.
It restricts library imports and module members to an approved list and
allows builtin `pow` only with an integer modulus. It requires JSON
decoders to reject noninteger numeric tokens and checks for dynamic
execution. These are source rules for this bundle.
