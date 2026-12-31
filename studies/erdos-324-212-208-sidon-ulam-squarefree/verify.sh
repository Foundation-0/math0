#!/usr/bin/env bash
# Run in the environment of the pinned arithmetic library (lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16).
set -euo pipefail
cd "$(dirname "$0")"

lean --version | grep -F 'version 4.36.0,'

if grep -niE '\b(sorry|admit|axiom|native_decide|unsafe)\b' \
    Erdos324.lean DoubleCoverGeneralType.lean Erdos212.lean VojtaRadical.lean Erdos208.lean; then
  echo "FAIL: forbidden token detected"
  exit 1
fi

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:?Set up the arithmetic library first}"

for name in Erdos324 DoubleCoverGeneralType Erdos212 VojtaRadical Erdos208; do
  lean -DautoImplicit=false -DmaxSynthPendingDepth=3 -DwarningAsError=true \
    -o "$work/$name.olean" "$name.lean"
  leanchecker -v "$name"
  if [ "${RUN_FRESH:-0}" = "1" ]; then
    leanchecker --fresh -v "$name"
  fi
done

AXIOM_OUT=$(lean --stdin <<'LEOF'
import Erdos324
import DoubleCoverGeneralType
import Erdos212
import VojtaRadical
import Erdos208

#print axioms Erdos324.le_rat_num_natAbs_of_affine_ratio
#print axioms Erdos324.exists_sidon_affine_pow
#print axioms Erdos324.erdos_324
#print axioms Erdos324.not_injOn_linear
#print axioms Erdos324.not_injOn_sq
#print axioms Erdos324.not_injOn_cube
#print axioms Erdos324.not_injOn_pow_four
#print axioms PostAbcErdos.doubleCover_quintic_forms_mem_formsAt
#print axioms PostAbcErdos.prod_quintic_not_sq
#print axioms PostAbcErdos.mvPoly_div_mod_quad
#print axioms PostAbcErdos.doubleCover_product_quintic_isCutOut_and_dominatesGeneralType
#print axioms PostAbcErdos.erdos_ulam_subset_real_algebraic_curve
#print axioms PostAbcErdos.dense_real_axis_rational_distances
#print axioms PostAbcErdos.infinite_unit_circle_rational_distances
#print axioms Erdos212.not_erdos_212
#print axioms PostAbcErdos.vojta_radical_linear_factors
#print axioms PostAbcErdos.infinite_squarefree
#print axioms PostAbcErdos.squarefree_s
#print axioms PostAbcErdos.strictMono_s
#print axioms PostAbcErdos.s_zero
#print axioms PostAbcErdos.succ_le_s
#print axioms PostAbcErdos.s_pos
#print axioms PostAbcErdos.not_squarefree_between
#print axioms PostAbcErdos.exists_prime_sq_dvd_of_not_squarefree
#print axioms PostAbcErdos.squarefree_free_interval_le
#print axioms PostAbcErdos.exists_large_squarefree_gap
#print axioms PostAbcErdos.squarefree_initial_values
#print axioms Erdos208.erdos_208.parts.i
LEOF
)
python3 -I -B - "$AXIOM_OUT" <<'PYEOF'
import re, sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
text = sys.argv[1]
matches = re.findall(
    r"'([^']+)'\s+(?:(does not depend on any axioms)|depends on axioms:\s*\[([^\]]*)\])",
    text,
    flags=re.S,
)
if len(matches) != 28:
    raise RuntimeError(f"Expected 28 axiom records, got {len(matches)}\n{text}")
for name, none_flag, ax_str in matches:
    if none_flag:
        continue
    bad = {a.strip() for a in ax_str.split(",") if a.strip()} - allowed
    if bad:
        raise RuntimeError(f"Forbidden axioms {bad} in {name}")
PYEOF

python3 -I -B oracle.py > "$work/r1.json"
python3 -I -O -B oracle.py > "$work/r2.json"
python3 -I -B -W error oracle.py > "$work/r3.json"
cmp "$work/r1.json" "$work/r2.json"
cmp "$work/r1.json" "$work/r3.json"
