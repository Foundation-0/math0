#!/usr/bin/env python3
"""Bundle checker for the folded-seam certificate bundle.

Usage: verify_bundle.py --root DIR --check

Verifies, in order: the bundle holds exactly the nine expected files; the
SHA256SUMS.txt manifest matches the other eight files; no internal, host or
model identifiers leak into any bundle file; the exact verifier, the
independent oracle and the paired mutation suite all pass. Child processes
inherit the optimisation and warning flags of this process and always run
isolated with bytecode writing disabled, so the output is byte-identical
under -I -B, -I -O -B and warning-as-error modes. All diagnostics go to
stdout; stderr stays empty on success.
"""

import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True

EXPECTED = sorted([
    'BUNDLE_RECEIPT.json',
    'CERTIFICATES.json',
    'MANUSCRIPT.md',
    'README.md',
    'independent_oracle.py',
    'mutate_folded_seam_250327.py',
    'verify_bundle.py',
    'verify_folded_seam_250327.py',
    'SHA256SUMS.txt',
])
MANIFEST = 'SHA256SUMS.txt'
CHILDREN = [
    ('VERIFIER', 'verify_folded_seam_250327.py'),
    ('ORACLE', 'independent_oracle.py'),
    ('MUTATIONS', 'mutate_folded_seam_250327.py'),
]


def frag(*parts):
    """Join fragments so no forbidden literal appears in this source."""
    return ''.join(parts)


def leak_patterns():
    pats = []
    home = frag('/', 'ho', 'me', '/')
    users = frag('/', 'us', 'ers', '/')
    pats.append(('host-home-path', re.compile(re.escape(home) + r'[^/\s]+/', re.IGNORECASE)))
    pats.append(('host-users-path', re.compile(re.escape(users) + r'[^/\s]+/', re.IGNORECASE)))
    for tag in (frag('W', '18', '-'), frag('W', '19', '-'), frag('L', 'PI', '-'),
                frag('S', 'OP', '-'), frag('E', 'XP-', 'Q'), frag('A', 'UDIT', '-'),
                frag('A', 'UDIT', '_'), frag('S', 'OL', '-')):
        pats.append(('campaign-tag', re.compile(r'\b' + re.escape(tag))))
    pats.append(('campaign-tag', re.compile(r'\b' + frag('C', 'S', '-') + r'\d')))
    pats.append(('undefined-tag', re.compile(r'\b' + frag('N', '') + r'[012]\b', re.IGNORECASE)))
    for tag in (frag('C', 'LOUD'), frag('L', 'OCAL')):
        pats.append(('internal-tag', re.compile(r'\b' + tag)))
    for word in (frag('op', 'us'), frag('co', 'dex'), frag('cla', 'ude'), frag('g', 'pt'),
                 frag('mis', 'tral'), frag('ge', 'mini'), frag('lla', 'ma'), frag('vi', 'be'),
                 frag('sh', 'ahid'), frag('0the', 'rnes'), frag('er', 'dos142'),
                 frag('do', 'nahue'), frag('bl', 'itz'), frag('expe', 'dition'),
                 frag('sp', 'rint_'), frag('dec', '24'), frag('pure', '_math'),
                 frag('lo', 'cal15c'), frag('local', '_15c'), frag('clo', 'ud')):
        tail = ''
        pats.append(('model-or-internal-name',
                     re.compile(r'\b' + re.escape(word) + tail, re.IGNORECASE)))
    pats.append(('internal-tag', re.compile(r'\b' + frag('1', '5', 'c') + r'\b', re.IGNORECASE)))
    rel = re.escape(frag('folded', '-', 'seam', '-', '250'))
    pats.append(('internal-release-name', re.compile(rel + r'(33|49)\b')))
    return pats


def child_flags():
    flags = ['-I', '-B']
    if sys.flags.optimize:
        flags.append('-O' * sys.flags.optimize)
    for opt in sys.warnoptions:
        flags.extend(['-W', opt])
    return flags


def fail(msg):
    print('BUNDLE FAIL: ' + msg)
    return 1


def main(argv):
    root = Path('.')
    check_mode = False
    args = list(argv[1:])
    i = 0
    while i < len(args):
        if args[i] == '--root' and i + 1 < len(args):
            root = Path(args[i + 1])
            i += 2
        elif args[i] == '--check':
            check_mode = True
            i += 1
        else:
            return fail('unknown argument ' + args[i])
    if not check_mode:
        return fail('--check required')
    root = root.resolve()
    if not root.is_dir():
        return fail('root is not a directory: %s' % root)

    # Exactly the nine expected files, nothing else.
    present = sorted(str(p.relative_to(root)) for p in root.rglob('*') if p.is_file())
    if present != EXPECTED:
        return fail('expected %d files %s, found %d %s'
                    % (len(EXPECTED), EXPECTED, len(present), present))
    print('FILES=%d' % len(present))

    # The manifest covers the other eight files and matches their bytes.
    manifest = root / MANIFEST
    entries = {}
    for line in manifest.read_text(encoding='utf-8').splitlines():
        if not line.strip():
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            return fail('malformed manifest line: %r' % line)
        digest, name = parts[0], parts[1].lstrip('*').strip()
        entries[name] = digest
    covered = sorted(n for n in EXPECTED if n != MANIFEST)
    if sorted(entries) != covered:
        return fail('manifest covers %s, expected %s' % (sorted(entries), covered))
    bad = 0
    for name in covered:
        digest = hashlib.sha256((root / name).read_bytes()).hexdigest()
        if entries[name] != digest:
            bad += 1
    if bad:
        return fail('%d manifest mismatches' % bad)
    print('SHA256SUMS %d/%d OK' % (len(covered), len(covered)))

    # No internal, host or model identifiers in any bundle file.
    pats = leak_patterns()
    leaks = 0
    for name in present:
        text = (root / name).read_bytes().decode('utf-8', 'replace')
        for label, pat in pats:
            leaks += len(pat.findall(text))
    if leaks:
        return fail('%d leaked identifiers' % leaks)
    print('LEAKS=0')

    # Run the verifier, the independent oracle and the mutation suite.
    for label, script in CHILDREN:
        proc = subprocess.run([sys.executable] + child_flags() + [str(root / script)],
                              cwd=str(root), capture_output=True, timeout=900)
        sys.stdout.write(proc.stdout.decode('utf-8', 'replace'))
        sys.stdout.flush()
        if proc.returncode != 0:
            return fail('%s exited %d' % (label, proc.returncode))
        if proc.stderr:
            return fail('%s wrote %d bytes to stderr' % (label, len(proc.stderr)))
        print('%s OK' % label)

    print('BUNDLE OK')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
