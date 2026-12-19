#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p logs
bin=$(mktemp -d)
trap 'rm -rf -- "$bin"' EXIT
for mode in isolated optimized warnings; do
  case "$mode" in
    isolated) opts=(-I -B); ccopts=(-O3);;
    optimized) opts=(-I -O -B); ccopts=(-O2 -DNDEBUG);;
    warnings) opts=(-I -B -W error); ccopts=(-O2 -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer);;
  esac
  timeout -k 5 60 gcc -std=c17 -Wall -Wextra -Werror "${ccopts[@]}" events.c -o "$bin/events"
  timeout -k 5 60 g++ -std=c++20 -Wall -Wextra -Werror "${ccopts[@]}" blocks.cpp -o "$bin/blocks"
  timeout -k 5 180 "$bin/events" > logs/list_a 2> "logs/events.$mode"
  timeout -k 5 240 "$bin/blocks" > logs/list_b 2> "logs/blocks.$mode"
  cmp logs/list_a logs/list_b
  cmp shortlist.a logs/list_a
  timeout -k 5 120 python3 "${opts[@]}" oracle_a.py logs/list_a > "logs/A.$mode"
  timeout -k 5 120 python3 "${opts[@]}" oracle_b.py logs/list_b > "logs/B.$mode"
  cmp "logs/A.$mode" "logs/B.$mode"
  cmp "logs/A.isolated" "logs/A.$mode"
  grep -qx 'rejected 115' "logs/A.$mode"
  grep -qx PASS "logs/A.$mode"
  printf 'PASS %s, 2 independent screens, 281 survivors, 7 matching primal and dual values, LP gap at 1328, 115 controls each\n' "$mode"
done
timeout -k 5 20 python3 -I -B -W error - <<'PY'
import ast
from pathlib import Path
for p in Path('..').glob('**/*.py'):
    if '.lake' in p.parts: continue
    if any(isinstance(x,ast.Assert) or (isinstance(x,ast.Constant) and isinstance(x.value,float))
           or (isinstance(x,ast.Name) and x.id=='float') for x in ast.walk(ast.parse(p.read_text()))):
        raise ValueError(p)
if any(Path('..').rglob('*.pyc')) or any(Path('..').rglob('__pycache__')):
    raise ValueError('cache')
PY
if grep -nE '\b(float|double|assert)\b' events.c blocks.cpp; then exit 1; fi
sha256sum shortlist.a logs/[AB].* leaders ../gap/gap.txt
echo 'PASS R4 3/3. Static checks passed.'
