#!/bin/bash
# From the package root. Checks stay active under Python optimisation.
set -euo pipefail
root=$PWD
trial=$(mktemp -d "$root/.verify.XXXXXX")
trap 'python3 -I -B -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$trial"' EXIT
mkdir "$trial/logs"
cp logs/flip.log "$trial/logs/"
cp -r certificates "$trial/"
# Destroy just one nonzero coefficient in a private negative control.
sed -i '1s/^1 /0 /' "$trial/certificates/U.txt"
for name in oracle_int oracle_fraction; do
  for mode in isolated optimised warnings; do
    case "$mode" in
      isolated) flags=(-I -B) ;;
      optimised) flags=(-I -O -B) ;;
      warnings) flags=(-I -B -W error) ;;
    esac
    echo "python3 ${flags[*]} src/$name.py"
    python3 "${flags[@]}" "src/$name.py" | tee "$trial/result"
    cmp "$trial/result" "logs/$name.log"
    if (cd "$trial" && python3 "${flags[@]}" "$root/src/$name.py") >"$trial/invalid" 2>&1; then
      echo "corrupt U was accepted" >&2
      exit 1
    fi
    grep -q 'ValueError: failed check:' "$trial/invalid"
    echo 'RC=0 original, rejected corrupt coefficient'
  done
done
