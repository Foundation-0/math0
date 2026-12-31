#!/usr/bin/env bash
# Local reproduction using the pinned worker's compiled runtime, in a network-free mount namespace.
set -euo pipefail
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
prefix=$(lean --print-prefix)
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
root=$PWD/.build
rt=$root/runtime
cd "$root"
test -s "$rt/foundation/Main.olean"
test -s "$rt/deps/zeta/ChallengeDeps.olean"
base="$rt/compat:$(find "$rt/deps" -mindepth 1 -maxdepth 1 -type d | sort | paste -sd:):$prefix/lib/lean"
clean="$root/spec:$rt/interface:$base"
module_dir=${MODULE_DIR:-single}
test "$module_dir" = proof || test "$module_dir" = single
linked="$rt/foundation:$root/$module_dir:$root/spec:$base"
read -ra primitives < ../../full-basis/sources/required-targets.txt
targets=(riemannHypothesis candidate_strict_improvement candidate_critical_line_bound candidate_critical_line_bound_cumulative)
run_lean() {
  local location=$1 path=$2
  shift 2
  bwrap --die-with-parent --unshare-all --clearenv --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib /lib64 \
    --symlink usr/bin /bin --dev /dev --proc /proc --tmpfs /tmp --ro-bind "$prefix" "$prefix" \
    --ro-bind "$root" "$root" --bind "$root/$location" "$root/$location" --chdir "$root/$location" \
    --setenv HOME /tmp --setenv PATH "$prefix/bin:/usr/bin" --setenv LEAN_PATH "$path" \
    --setenv LEAN_NUM_THREADS 6 --setenv LEAN_ABORT_ON_PANIC 1 --setenv LD_LIBRARY_PATH "$prefix/lib/lean:$prefix/lib" "$@"
}
case ${1-} in
spec|common)
  mkdir -p spec/ChallengeDeps ref proof/Solution
  cp ../../full-basis/sources/Multiplicity.lean spec/
  cp ../sources/CandidateSpec.lean spec/ChallengeDeps/
  cp ../sources/Low.lean ref/Reference.lean
  ln -sf "$rt/deps/zeta/ChallengeDeps.olean" spec/ChallengeDeps.olean
  python3 -I -B ../assemble.py --common > proof/Common.lean
  run_lean spec "$clean" lean -j2 -o Multiplicity.olean Multiplicity.lean
  run_lean spec "$clean" lean -j2 -o ChallengeDeps/CandidateSpec.olean ChallengeDeps/CandidateSpec.lean
  if test "$1" = spec; then exit 0; fi
  run_lean proof "$clean" lean -j6 --tstack=400000 -o Common.olean Common.lean
  ;;
reference)
  run_lean ref "$clean" lean -j2 -o Reference.olean Reference.lean
  run_lean ref "$root/ref:$clean" leanexport Reference -- "${primitives[@]}" "${targets[@]}" > reference.ndjson
  ;;
candidate)
  cp ../FourDetectors.lean proof/Solution/Candidate.lean
  run_lean proof "$root/proof:$clean" lean -j4 --tstack=400000 -o Solution/Candidate.olean Solution/Candidate.lean
  ;;
single)
  mkdir -p single/Solution
  python3 -I -B ../assemble.py > single/Solution/Candidate.lean
  cmp ../Solution.lean single/Solution/Candidate.lean
  sha256sum single/Solution/Candidate.lean
  run_lean single "$clean" lean -j6 --tstack=400000 -o Solution/Candidate.olean Solution/Candidate.lean
  ;;
fresh) run_lean "$module_dir" "$linked" leanchecker --fresh -v Solution.Candidate ;;
export)
  printf 'import Main\nimport Solution.Candidate\n' > "$module_dir"/Bundle.lean
  run_lean "$module_dir" "$linked" lean -j1 -o Bundle.olean Bundle.lean
  run_lean "$module_dir" "$linked" leanexport Bundle -- "${primitives[@]}" "${targets[@]}" > solution.ndjson
  ;;
check)
  bwrap --die-with-parent --unshare-all --clearenv --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib /lib64 \
    --symlink usr/bin /bin --dev /dev --proc /proc --tmpfs /tmp --ro-bind "$prefix" "$prefix" \
    --ro-bind "$root/nanoda_bin" "$prefix/bin/nanoda_bin" --ro-bind "$root" /build \
    --ro-bind "$root/check-export.sh" /official/check-export.sh --ro-bind "$root/nanoda.py" /official/nanoda.py \
    --ro-bind "$root/nanoda-release.json" /official/nanoda-release.json --chdir /build \
    --setenv HOME /tmp --setenv PATH "$prefix/bin:/usr/bin" --setenv LD_LIBRARY_PATH "$prefix/lib/lean:$prefix/lib" \
    bash /official/check-export.sh reference.ndjson solution.ndjson runtime/checker/matchrunner compact
  ;;
*) echo 'Choose spec, common, reference, candidate, single, fresh, export or check.' >&2; exit 2 ;;
esac
