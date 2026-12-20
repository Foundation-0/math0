#!/bin/sh
# Compile both modules with warnings as errors, build oleans, list axioms,
# and replay every module in the kernel with leanchecker (-v and --fresh).
set -eu
cd "$(dirname "$0")"
if grep -nE 'sorr[y]|admi[t]|nativ[e]_decide|^axiom|unsafe' MinkowskiPeaks.lean PadicPeriodLaw.lean; then
  echo "forbidden token found"; exit 1
fi
lean -DwarningAsError=true MinkowskiPeaks.lean
lean -DwarningAsError=true PadicPeriodLaw.lean
lake build
export LEAN_PATH="$PWD/.lake/build/lib/lean"
lean CheckAxioms.lean
for m in MinkowskiPeaks PadicPeriodLaw; do
  leanchecker -v "$m" </dev/null
  leanchecker --fresh "$m" </dev/null
  echo "leanchecker -v and --fresh passed: $m"
done
echo "lean verification complete"
