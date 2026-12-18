"""Orchestrate two separate programs as black boxes. No proof logic shared."""
import ast
from pathlib import Path
import subprocess
import tempfile
import json
import sys

root = Path(__file__).resolve().parent
programs = ('verify.py', 'pinned/oracle.py')
profiles = ('-I -B', '-I -O -B', '-I -B -W error')
original = json.loads((root / 'bounds.json').read_bytes())
mutations = dict(
    determinant=3, neighbors=[1, 4], weight_den=110, weight_sum=289,
    cutoff_mass=629, chi_bits=22, smooth_bits=43, kernel_bits=49,
    shift_bits=66, empty_factor=3, tile_sum=63, low_bits=147,
    coarse_den=4, linear_bits=155, mixed_bits=326, gap_order=9,
    kernel_osc_bits=21, horizontal_bits=11, vertical_bits=13,
    global_L2_bits=18, moment_degree=1, term_choices=135, coefficient=8,
    atom_bound=7, cutoffs=4, local_symbol_bits=337, high_bits=528, sum_den=64,
    series_factor=144, pair_bits=567, threshold_bits=611,
    disk_radius_fourth_num=17, disk_radius_fourth_den=26, lattice_radius_den=2)
if mutations.keys() != original.keys():
    sys.exit('Change list does not cover all parameters')
for file in (*programs, 'audit.py'):
    for n in ast.walk(ast.parse((root / file).read_bytes())):
        if isinstance(n, ast.Assert) or (isinstance(n, ast.Constant) and
                                         type(n.value) in (float, complex)):
            sys.exit(f'Forbidden syntax in {file}:{n.lineno}')
print('AST of both checkers and driver: 0 floating/complex literals, 0 asserts')
cases = {}
for field, substitution in mutations.items():
    if isinstance(substitution, list):
        for i, change in enumerate(substitution):
            edited = original[field].copy()
            edited[i] = change
            cases[f'{field}[{i}]'] = dict(original, **{field: edited})
    else:
        cases[field] = dict(original, **{field: substitution})
if len(cases) != 35:
    sys.exit('Wrong number of nonzero substitutions')

with tempfile.TemporaryDirectory(dir=root) as work:
    path = Path(work) / 'changed.json'
    for source in programs:
        prior = None
        for flags in profiles:
            command = [sys.executable, *flags.split(), source]
            def execute(*args):
                return subprocess.run([*command, *args], cwd=root, capture_output=True,
                                      timeout=30)
            good = execute()
            if good.returncode or good.stderr or b'PASS' not in good.stdout or b'35/35' not in good.stdout:
                sys.exit(str(good))
            report = [good.stdout]
            for case, data in cases.items():
                path.write_text(json.dumps(data), encoding='ascii')
                bad = execute(str(path))
                if bad.returncode != 1 or not bad.stderr.startswith(b'FAIL '):
                    sys.exit(f'Control {case} unexpected result: {bad}')
                report.append(bad.stderr)
            if prior is not None and prior != report:
                sys.exit('Mode mismatch: ' + source)
            if prior is None:
                print(good.stdout.decode().strip())
                for label, refusal in zip(cases, report[1:], strict=True):
                    print(' ', label, refusal.decode().strip())
            prior = report
            print(source, flags, '35/35 nonzero substitutions rejected')
print('PASS 3/3 interpreter modes per verifier. 70/70 distinct controls rejected by both.')
