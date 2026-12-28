"""Build independent, pinned packages in a private work directory."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import tomllib

HERE = Path(__file__).resolve().parents[1]
WORK = Path(os.environ.get('LEAN_SFT_WORK', Path.home() / '.cache/init-lean-437-sft-v2')).resolve()
REC = HERE / 'receipts'
OUT = Path.home() / 'hf-releases/init-lean-437-sft-v2'
GUARD_ENV = os.environ.get('LEAN_GUARD_BIN', '')
GUARD = Path(GUARD_ENV) if GUARD_ENV and Path(GUARD_ENV).is_file() else None
PIN = 'leanprover/lean4:v4.37.1'
VERSION = '6be762c4573d467cf3159beda61a8e74cc269a36'
ROOT = HERE.parents[2]
STUDIES = json.loads((HERE / 'miner/pins.json').read_text())
ALLOW = {'propext', 'Quot.sound'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()


def save(path, obj):
    path.write_text(json.dumps(obj, sort_keys=True, ensure_ascii=False, indent=2) + '\n')


def command(args, cwd, lake=False):
    env = dict(os.environ, ELAN_TOOLCHAIN=PIN, TMPDIR=str(WORK), LEAN_NUM_THREADS='2')
    env.pop('LEAN_PATH', None)
    if not lake:
        env['LEAN_PATH'] = str(cwd / '.lake/build/lib/lean')
    if GUARD is not None:
        cmd = ['python3', '-I', '-B', str(GUARD), '--exec', '--pool', 'lean',
               '--wait-seconds', '600', '--', *args]
    else:
        cmd = list(args)
    return cmd, env


def guarded(*args, cwd, failed=False, lake=False, audit=False, imports=None):
    cmd, env = command(args, imports or cwd, lake)
    start = time.monotonic()
    while True:
        p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
        if not any('ERROR[' + x + ']' in p.stderr for x in
                   ('COMPETING_LEAN_PROCESS', 'INSUFFICIENT_CPU_RAM', 'HIGH_MEMORY_PRESSURE', 'HEAVY_LEAN_CONFLICT', 'POOL_FULL')):
            break
        time.sleep(5)
    elapsed = round(time.monotonic() - start, 3)
    print(cwd.name, *args, p.returncode, elapsed, flush=True)
    if audit and p.returncode == 1 and 'error: axiom policy failed on ' in p.stdout:
        require(not p.stderr, p.stderr)
        return p.stdout, elapsed
    require(p.returncode == int(failed) and (lake or not p.stderr),
            (args, p.stderr[-1500:], p.stdout[-2000:]))
    return p.stdout, elapsed


def src_dir(root, info):
    override = os.environ.get('LEAN_SFT_SNAPSHOT_ROOT', '')
    if override:
        return (Path(override) / root).resolve()
    return ROOT / info['directory']


def inputs(root):
    info = STUDIES[root]
    src = src_dir(root, info)
    if info['manifest']:
        base = src.parent if src.name == 'lean' else src
        require(digest((base / 'SHA256SUMS').read_bytes()) == info['manifest'], root)
    files = {k: (src / k).read_bytes() for k in info['sha256']}
    require({k: digest(v) for k, v in files.items()} == info['sha256'], root)
    require(files['lean-toolchain'].decode().strip() == PIN, root)
    config = tomllib.loads(files['lakefile.toml'].decode())
    require(not config.get('require') and config['defaultTargets'][0] == root and
            not json.loads((src / 'lake-manifest.json').read_bytes())['packages'], root)
    expected = set((src / root).rglob('*.lean'))
    require(expected == {src / k for k in files if k.startswith(root + '/')}, root)
    for k, data in files.items():
        if k.endswith('.lean') and k != 'AxiomAudit.lean':
            imports = re.findall(r'^import (\S+)', data.decode(), re.M)
            require(all(n.split('.')[0] == root for n in imports), k)
    return files


def verify(roots=STUDIES):
    require(not WORK.is_relative_to(HERE.parents[4]) and not WORK.is_relative_to(OUT), WORK)
    WORK.mkdir(parents=True, exist_ok=True)
    version, _ = guarded('lean', '--version', cwd=WORK, lake=True)
    require(VERSION in version and '4.37.1' in version, version)
    for root in roots:
        cwd = WORK / root
        cwd.mkdir(exist_ok=True)
        for name, data in inputs(root).items():
            (cwd / name).parent.mkdir(parents=True, exist_ok=True)
            (cwd / name).write_bytes(data)
        out, build = guarded('lake', 'build', '--wfail', cwd=cwd, lake=True)
        (cwd / 'build.log').write_text(out)
        checker = os.environ.get('LEANCHECKER_BIN', 'leanchecker')
        out, fresh = guarded('lake', 'env', checker,
                             '--fresh', root, cwd=cwd, lake=True)
        (cwd / 'fresh.log').write_text(out)
        (cwd / 'Audit.lean').write_text((HERE / 'miner/Audit.lean').read_text().replace('ROOT', root))
        raw, audit = guarded('lean', '-j2', 'Audit.lean', cwd=cwd, audit=True)
        ax = {}
        errors = []
        for line in raw.splitlines():
            if not line.startswith('['):
                errors.append(line)
                continue
            m, (n, (k, axioms)) = json.loads(line)
            require(n not in ax and m.split('.')[0] == root, n)
            ax[n] = [m, k, sorted(axioms)]
        require(ax, root)
        bad = violations(ax)
        require((not bad and not errors) or (bad and len(errors) == 1 and
                errors[0].endswith(f'error: axiom policy failed on {len(bad)} constants')), errors)
        save(cwd / 'audit.json', ax)
        save(cwd / 'verified.json', dict(version=version.strip(), build_rc=0, fresh_rc=0,
              audit_rc=int(bool(bad)), build_s=build, fresh_s=fresh, audit_s=audit, constants=len(ax)))


def violations(ax):
    return {n: [m, a] for n, (m, k, a) in sorted(ax.items())
            if k == 'axiom' or set(a) - ALLOW}


def collect():
    records, axioms = {}, {}
    for root, pin in STUDIES.items():
        cwd = WORK / root
        result = json.loads((cwd / 'verified.json').read_text())
        ax = json.loads((cwd / 'audit.json').read_text())
        files = inputs(root)
        require(all((cwd / k).read_bytes() == v for k, v in files.items()), root)
        bad = violations(ax)
        require(result['constants'] == len(ax) and len(ax) > 0 and
                [result[k] for k in ('build_rc', 'fresh_rc', 'audit_rc')] ==
                [0, 0, int(bool(bad))] and VERSION in result['version'], root)
        origin = json.loads((HERE / 'miner/provenance.json').read_text())[root]
        if 'ref' in origin:
            require(origin['matched_files'] == len(files), root)
        result.update(study=pin['study'], domain=pin['domain'], root=root, provenance=origin,
                      pin=PIN, external_dependencies=[], manifest_sha256=pin['manifest'],
                      modules=sum(k.endswith('.lean') and k != 'AxiomAudit.lean' for k in files),
                      written=sum(len(re.findall(rb'(?m)^(?:@\[simp\] )?(?:theorem|lemma) ', data))
                                  for k, data in files.items() if k.endswith('.lean') and k != 'AxiomAudit.lean'),
                      source_hashes=pin['sha256'], forbidden_constants=len(bad),
                      forbidden_axioms=sorted({a for _, names in bad.values() for a in names} - ALLOW),
                      included=not bad)
        if bad:
            witness = next((n for n in bad if ax[n][1] == 'theorem' and not n.startswith('_')
                            and '._' not in n), next(iter(bad)))
            result.update(reason='Forbidden dependency in library closure',
                          witness=dict(name=witness, module=ax[witness][0], axioms=ax[witness][2]))
        else:
            require(origin['license'] == 'Apache-2.0' and not axioms.keys() & ax.keys(), root)
            axioms.update(ax)
        records[root] = result
    save(REC / 'build.json', records)
    save(REC / 'axioms.json', axioms)


def prepare():
    """Recreate only the included packages without rewriting the saved census."""
    build = json.loads((REC / 'build.json').read_bytes())
    ax = json.loads((REC / 'axioms.json').read_bytes())
    require(build.keys() == STUDIES.keys(), 'candidate set')
    roots = [r for r in STUDIES if build[r]['included']]
    verify(roots)
    for root in roots:
        current = json.loads((WORK / root / 'audit.json').read_bytes())
        expected = {n: v for n, v in ax.items() if v[0].split('.')[0] == root}
        require(current == expected and not violations(current), root)


if __name__ == '__main__':
    prepare()
