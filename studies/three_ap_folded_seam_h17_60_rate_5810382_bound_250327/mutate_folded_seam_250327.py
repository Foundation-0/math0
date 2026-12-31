#!/usr/bin/env python3
"""Paired semantic mutation suite for verify_folded_seam_250327.py.

Each pair holds two semantic mutants of the same check, one per side. Every
mutant is applied as an exact single string replacement to a copy of the
verifier, executed in a temporary directory outside the bundle, and
classified as killed (non-zero exit carrying the check failure signature),
crash (any other non-zero exit) or survived (zero exit). A mutant counts as
killed only through a proper check failure, never through a crash.

Prints per-pair kill counts and the totals killed, crash_as_kill and
wrong_scorer; exits zero only when every mutant is killed by a check
failure, no crash is counted as a kill, and no classification disagrees
with the expected outcome. Child processes inherit the optimisation and
warning flags of this process, so the suite behaves identically under
-I -B, -I -O -B and warning-as-error modes.
"""

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERIFIER = HERE / 'verify_folded_seam_250327.py'
SIGNATURE = b'certificate failure'
TIMEOUT = 180

# (pair name, mutant name, old string, new string); every old string must
# occur exactly once in the verifier source.
PAIRS = [
    ('row-constants', [
        ('lower', "C(lo) - m(lo) == F('.124')", "C(lo) - m(lo) == F('.125')"),
        ('upper', 'and B == F(17, 60))', 'and B == F(17, 61))'),
    ]),
    ('terminal-window', [
        ('lower', "check(F('.08') < y < F('.12'))", "check(F('.11') < y < F('.12'))"),
        ('upper', "check(F('.08') < y < F('.12'))", "check(F('.08') < y < F('.09'))"),
    ]),
    ('seam-cutoff', [
        ('lower', 'check(0 < z < U(t))', 'check(0 < z < U(t) / 2)'),
        ('upper', 'check(e == 0 or z < cut(t))', 'check(e == 0 or z < cut(t) / 2)'),
    ]),
    ('slope-curvature', [
        ('lower', '0 <= y - w <= F(6, 5) * (z - t)', '0 <= y - w <= F(1, 2) * (z - t)'),
        ('upper', '* (z - t) ** 2 / 16', '* (z - t) ** 2 / 2'),
    ]),
    ('witness-rates', [
        ('lower', 'low, high = F(5810382, 10 ** 7), F(5810384, 10 ** 7)',
         'low, high = F(5810383, 10 ** 7), F(5810384, 10 ** 7)'),
        ('upper', 'low, high = F(5810382, 10 ** 7), F(5810384, 10 ** 7)',
         'low, high = F(5810382, 10 ** 7), F(5810382, 10 ** 7)'),
    ]),
]


def child_flags():
    flags = ['-I', '-B']
    if sys.flags.optimize:
        flags.append('-O' * sys.flags.optimize)
    for opt in sys.warnoptions:
        flags.extend(['-W', opt])
    return flags


def run_mutant(source, old, new, workdir):
    if source.count(old) != 1:
        return 'error', 'old string occurs %d times' % source.count(old)
    mutant = source.replace(old, new)
    path = workdir / 'mutant.py'
    path.write_text(mutant, encoding='utf-8')
    try:
        proc = subprocess.run([sys.executable] + child_flags() + [str(path)],
                              cwd=str(HERE), capture_output=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return 'crash', 'timeout'
    if proc.returncode == 0:
        return 'survived', ''
    if SIGNATURE in proc.stderr:
        return 'killed', ''
    return 'crash', proc.stderr.decode('utf-8', 'replace')[-200:]


def main():
    source = VERIFIER.read_text(encoding='utf-8')
    workdir = Path(tempfile.mkdtemp(prefix='folded-seam-mutants-'))
    killed = 0
    total = 0
    crash_as_kill = 0
    wrong_scorer = 0
    try:
        for pair_name, mutants in PAIRS:
            pair_killed = 0
            for name, old, new in mutants:
                total += 1
                outcome, detail = run_mutant(source, old, new, workdir)
                if outcome == 'killed':
                    killed += 1
                    pair_killed += 1
                elif outcome == 'crash':
                    crash_as_kill += 1
                    wrong_scorer += 1
                    print('pair %s mutant %s CRASH %s' % (pair_name, name, detail))
                elif outcome == 'survived':
                    wrong_scorer += 1
                    print('pair %s mutant %s SURVIVED' % (pair_name, name))
                else:
                    wrong_scorer += 1
                    print('pair %s mutant %s ERROR %s' % (pair_name, name, detail))
            print('pair %s: %d/%d killed' % (pair_name, pair_killed, len(mutants)))
    finally:
        shutil.rmtree(workdir, ignore_errors=True)
    print('mutations killed=%d/%d crash_as_kill=%d wrong_scorer=%d'
          % (killed, total, crash_as_kill, wrong_scorer))
    if killed == total and crash_as_kill == 0 and wrong_scorer == 0:
        print('MUTATIONS PASS')
        return 0
    print('MUTATIONS FAIL')
    return 1


if __name__ == '__main__':
    sys.exit(main())
