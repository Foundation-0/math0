"""Offline, pinned corpus builder. See RUN.md for the replay sequence."""
import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parents[1]
WORK = HERE / 'work'
REC = HERE / 'receipts'
OUT = Path(os.environ.get('HF_SFT_OUT') or (Path.home() / 'hf-releases/init-lean-437-sft-v1'))
GUARD = os.environ.get('HOST_RESOURCE_GUARD')
PIN = 'leanprover/lean4:v4.37.1'
VERSION = '6be762c4573d467cf3159beda61a8e74cc269a36'
STUDIES = {'LubellRigidity': 'corpus/lubell',
           'Eim1Cert': 'corpus/eim1/lean'}
PINS = {'LubellRigidity': '8c285f85e20467d9eec33c06c8f3c0b7943a5447675b73594f9095a2910093bf',
        'Eim1Cert': '5fc123daf70baf80a43c6b57326f6eb0f927df7dadb7d52c47a884abdcd52ace'}
ROOT = HERE
ALLOW = {'propext', 'Quot.sound'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()


def encode(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(',', ':'))


def save(path, obj):
    path.write_text(json.dumps(obj, sort_keys=True, ensure_ascii=False, indent=2) + '\n')


def load(path):
    obj = json.loads(path.read_bytes())
    if path.name == 'repairs.json':
        for entry in obj.values():
            entry['diagnostic'] = ''.join(entry.pop('diagnostic_parts'))
    return obj


def store_repairs(repairs):
    serial = {}
    for name, evidence in repairs.items():
        entry = dict(evidence)
        lines = entry.pop('diagnostic').splitlines(keepends=True)
        entry['diagnostic_parts'] = [line[i:i+300] for line in lines for i in range(0, len(line), 300)]
        serial[name] = entry
    save(REC / 'repairs.json', serial)
    require(load(REC / 'repairs.json') == repairs, 'diagnostic round trip')


def sources():
    result = {}
    for study, directory in STUDIES.items():
        src = ROOT / directory
        base = src if study == 'LubellRigidity' else src.parent
        require(digest((base / 'SHA256SUMS').read_bytes()) == PINS[study], study)
        manifest = {k: v for v, k in (line.split('  ', 1) for line in
                                      (base / 'SHA256SUMS').read_text().splitlines())}
        def read(p):
            data = p.read_bytes()
            require(digest(data) == manifest[str(p.relative_to(base))], p)
            return data.decode()
        require(read(src / 'lean-toolchain').strip() == PIN, study)
        read(src / 'lakefile.toml')
        for path in sorted([src / (study + '.lean'), *(src / study).rglob('*.lean')]):
            mod = '.'.join(path.relative_to(src).with_suffix('').parts)
            result[mod] = read(path)
    return result


def path_of(mod):
    return mod.replace('.', '/') + '.lean'


def deps(text):
    return re.findall(r'^import (\S+)\s*$', text, re.M)


def ordered(src):
    seen = set()
    def visit(m):
        if m in seen:
            return
        for dep in deps(src[m]):
            require(dep.split('.')[0] == m.split('.')[0], dep)
            yield from visit(dep)
        seen.add(m)
        yield m
    for root in STUDIES:
        yield from visit(root)
    require(seen == src.keys(), 'unreachable modules')


def guarded(*args, failed=False, cwd=WORK):
    env = dict(os.environ, ELAN_TOOLCHAIN=PIN, LEAN_PATH=str(WORK), TMPDIR=str(WORK),
               LEAN_NUM_THREADS='2')
    if GUARD:
        cmd = ['python3', '-I', '-B', GUARD, '--pool', 'lean', '--wait-seconds', '600',
               '--exec', '--timeout-seconds', '300', '--', *args]
    else:
        cmd = list(args)
    while True:
        start = time.monotonic()
        p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
        if any(x in p.stderr for x in ('ERROR[COMPETING_LEAN_PROCESS]', 'ERROR[INSUFFICIENT_CPU_RAM]')):
            time.sleep(4)
            continue
        if 'ERROR[POOL_FULL]' not in p.stderr:
            break
    elapsed = round(time.monotonic() - start, 3)
    print(*args, p.returncode, elapsed, flush=True)
    require(p.returncode == int(failed) and not p.stderr, (args, p.stderr, p.stdout[:2000]))
    return p.stdout, elapsed


def verify():
    WORK.mkdir(exist_ok=True)
    REC.mkdir(exist_ok=True)
    src = sources()
    version, _ = guarded('lean', '--version')
    require(VERSION in version and '4.37.1' in version, version)
    log = dict(version=version.strip(), modules={}, fresh={})
    for m in ordered(src):
        path = path_of(m)
        f = WORK / path
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_bytes(src[m].encode())
        options = ['-DwarningAsError=true']
        if m.startswith('LubellRigidity'):
            options.append('-DautoImplicit=false')
        output, sec = guarded('lean', '-j2', *options, '-o', path[:-5]+'.olean', path)
        require(not output, output[:500])
        log['modules'][m] = dict(sha256=digest(f.read_bytes()), lines=len(src[m].splitlines()),
                                 imports=deps(src[m]), wall_with_wait_s=sec, rc=0)
        if m in STUDIES:
            output, sec = guarded('leanchecker', '--fresh', '-v', m)
            require(output.strip() == f'replaying {m} with --fresh', output)
            log['fresh'][m] = dict(output=output.strip(), wall_with_wait_s=sec, rc=0)
        save(WORK / 'progress.json', log)
    save(REC / 'build.json', log)


def front(m, edits):
    save(WORK / 'plan.json', edits)
    out, _ = guarded('lean', '-j2', '--run', str(HERE / 'miner' / 'Probe.lean'), path_of(m), m)
    return [json.loads(line) for line in out.splitlines()]


def inspect_module(m, text):
    rows = front(m, [])
    data = text.encode()
    found = []
    for r in rows:
        a, b = r['start'], r['stop']
        require(data[r['decl']:].startswith(b'theorem ') and r['decl'] < a < b, r['name'])
        require(data[a:a+1] == b'|' if r['eqns'] else data[:a].endswith((b':=', b'where')), r['name'])
        found.append(r['decl'])
        refs = set()
        for i, (j, name) in r['refs']:
            word = data[i:j].decode()
            if (a <= i < j <= b and name != r['name'] and
                    (word == name or name.endswith('.' + word)) and
                    re.fullmatch(r"[\w'][\w'.]*", word)):
                refs.add((i, j, name))
        r['refs'] = sorted(refs)
        r['steps'] = sorted((i, j, k.split('.')[-1]) for k, (i, j) in r['steps'])
        require(all(a <= i < j <= b for i, j, _ in r['steps']), r['name'])
    require(found == [x.start() for x in re.finditer(rb'(?m)^(?:theorem|lemma) ', data)], m)
    return rows


def inspect_sources():
    tables = {}
    src = sources()
    for m in sorted(src, key=lambda x: ('ClockTable' in x or '.Part' in x, x)):
        text = src[m]
        if not re.search(r'^(theorem|lemma) ', text, re.M):
            tables[m] = []
            continue
        tables[m] = inspect_module(m, text)
        save(WORK / 'syntax.json', tables)
    save(REC / 'syntax.json', tables)


def audit():
    raw, _ = guarded('lean', '-j2', str(HERE / 'miner' / 'Audit.lean'))
    ax = {}
    for line in raw.splitlines():
        m, (n, (k, axioms)) = json.loads(line)
        require(n not in ax and set(axioms) <= ALLOW, n)
        ax[n] = [m, k, sorted(axioms)]
    require(ax, 'empty axiom audit')
    save(REC / 'axioms.json', ax)


def multi(r):
    # Two tactic or equation nodes, or a term combining two lemma applications.
    return len(r['steps']) >= 2 or len(r['refs']) >= 2


def continuation(data, r):
    a, b = r['start'], r['stop']
    code = data[a:b].splitlines(keepends=True)
    lines = [i for i, line in enumerate(code) if line.strip() not in (b'', b'by')
             and not line.lstrip().startswith(b'--')]
    cuts = []
    ends = {j for _, j, _ in r['steps']}
    for n, index in enumerate(lines, 1):
        if not 3 * len(lines) <= 10 * n <= 6 * len(lines):
            continue
        p = a + sum(map(len, code[:index])) + len(code[index].rstrip())
        if p in ends:
            cuts.append((abs(len(lines) - 2*n), p, n, len(lines)))
    return min(cuts)[1:] if cuts else None


def bridges(data, r):
    for i, j, _ in r['steps']:
        raw = data[i:j].decode()
        match = re.match(r"have\s+([\w']+)\s*:(?![=])", raw)
        if not match or ':=' not in raw or match[1] == '_':
            continue
        tail = data[j:r['stop']].decode()
        if re.search(r"(?<![\w'])" + re.escape(match[1]) + r"(?![\w'])", tail):
            yield i, j, match[1]


def mutations(data, r):
    # Distinct single-site candidates, in priority order. Only the first failure is kept.
    if data[:r['start']].endswith(b'where'):
        i = data.rfind(b'\n', r['start'], r['stop'])
        if i >= r['start']:
            yield i, r['stop'], '', 'omit_field'
    for i, j, kind in r['steps']:
        if kind not in ('rwSeq', 'simp'):
            continue
        tactic = data[i:j].decode()
        if r['decl'] % 3 == 0:
            arg = re.search(r"\[\s*(?:←\s*)?[\w'.]+,\s*", tactic)
            if arg:
                yield (i + len(tactic[:arg.start()+1].encode()),
                       i + len(tactic[:arg.end()].encode()), '', 'omit_argument')
                break
        if kind == 'rwSeq' and r['decl'] % 3 == 1:
            arg = re.match(r"rw\s*\[\s*(←\s*)?([\w'.]+)", tactic)
            if arg:
                left = i + len(tactic[:arg.start(2)].encode())
                if arg[1]:
                    yield left - len(arg[1].encode()), left, '', 'reverse_rewrite'
                else:
                    yield left, i + len(tactic[:arg.end()].encode()), '← ' + arg[2], 'reverse_rewrite'
                break
    for i, j, kind in r['steps']:
        if kind in ('rwSeq', 'simp', 'unfold') and j-i <= 160:
            yield i, j, 'skip', 'omit_rewrite'
            break
    for i, j, name in r['refs']:
        word = data[i:j].decode()
        if len(word) > 3 and word[-1].isalpha():
            yield i, j, word[:-1], 'misspell_lemma'
            break
    for i, j, kind in reversed(r['steps']):
        if kind in ('exact', 'apply', 'refine', 'intro', 'tacticRfl', 'constructor',
                    'decide', 'assumption', 'tacticHave__') or kind.startswith('«tactic'):
            yield i, j, 'skip', 'omit_tactic'
            break
    for i, j, kind in r["steps"]:
        if kind == "matchAlt" and "=>" in data[i:j].decode():
            rhs = i + data[i:j].index(b"=>") + 2
            if data[rhs:j].strip() != b"rfl":
                yield rhs, j, " rfl", "wrong_case_proof"
                break
    if r['eqns']:
        alts = [(i, j) for i, j, k in r['steps'] if k == 'matchAlt' and j == r['stop']]
        if alts and min(alts)[0] > r['start']:
            yield *min(alts), '', 'drop_final_case'
    else:
        yield r["start"], r["stop"], " by rfl", "premature_reflexivity"


def plan(data, rows):
    result = {}
    for r in rows:
        if multi(r):
            candidates = list(mutations(data, r))
            if candidates:
                result[r['decl']] = (r['name'], candidates)
    return result


def repair_module(m, text, rows):
    data = text.encode()
    require((WORK / path_of(m)).read_bytes() == data, m)
    pending = plan(data, rows)
    repairs, times = {}, []
    if pending:
        edits = [[key, [i, [j, sub]]] for key, (_, choices) in pending.items()
                 for i, j, sub, _ in choices]
        trials = iter(x for x in front(m, edits) if 'trial' in x)
        for name, choices in pending.values():
            for i, j, sub, kind in choices:
                trial = next(trials)
                require(trial['trial'] == name and trial['at'] == i, name)
                times.append(trial['elapsed_ns'])
                err = ''.join(trial['errors'])
                if not err:
                    continue
                if ('error' not in err or 'heartbeat' in err or 'timeout' in err
                        or 'stack overflow' in err or (os.sep + 'ho' + 'me' + os.sep) in err):
                    break
                broken = data[:i] + sub.encode() + data[j:]
                repairs[name] = dict(start=i, stop=j, replacement=sub, mutation=kind,
                                     diagnostic=err, broken_sha256=digest(broken),
                                     repaired_sha256=digest(data))
                break
        require(next(trials, None) is None, m)
    if repairs:
        options = ['-DwarningAsError=true']
        if m.startswith('LubellRigidity'):
            options.append('-DautoImplicit=false')
        out, wall = guarded('lean', '-j2', *options, path_of(m))
        require(not out and (WORK / path_of(m)).read_bytes() == data, m)
        save(WORK / (m + '.success.json'), dict(module=m, repaired=digest(data),
             names=sorted(repairs), rc=0, wall_with_wait_s=wall))
    return repairs, times


def repair():
    src = sources()
    tables = load(REC / 'syntax.json')
    repairs, timing, clean = {}, {}, {}
    for m in sorted(src):
        results, times = repair_module(m, src[m], tables[m])
        repairs.update(results)
        if results:
            clean[m] = load(WORK / (m + '.success.json'))
        timing[m] = times
        save(WORK / 'repairs.json', repairs)
    save(REC / 'restored.json', clean)
    store_repairs(repairs)
    save(REC / 'probe_times.json', timing)


SPLITS = ('train', 'validation', 'test')
VAL = {'Eim1Cert.PeriodLaw', 'Eim1Cert.Lear', 'Eim1Cert.LearDistance',
       'Eim1Cert.CodeTrees', 'Eim1Cert.Trees'}
TYPES = ('full_proof', 'proof_continuation', 'proof_with_hints',
         'intermediate_lemma', 'proof_repair')


def split(m):
    if m.startswith('LubellRigidity'):
        return 'test'
    return 'validation' if m in VAL else 'train'


def check_sources():
    src = sources()
    build = load(REC / 'build.json')
    ax = load(REC / 'axioms.json')
    tables = load(REC / 'syntax.json')
    require(set(build['fresh']) == STUDIES.keys() and VERSION in build['version'], 'fresh')
    require(all(x['rc'] == 0 for x in build['fresh'].values()), 'replay')
    require(set(src) == tables.keys() == build['modules'].keys(), 'module set')
    require(all(set(a) <= ALLOW for _, _, a in ax.values()), 'axioms')
    for m in ordered(src):
        data = src[m].encode()
        entry = build['modules'][m]
        require(entry['sha256'] == digest(data) and entry['rc'] == 0, m)
        require(entry['imports'] == deps(src[m]), m)
        if m not in STUDIES and split(m) == 'train':
            require(all(split(x) == 'train' for x in deps(src[m])), m)
        # The pinned files have no nested comments containing forbidden tokens.
        code = re.sub(r'/-.*?-/|--[^\n]*', '', src[m], flags=re.S)
        require(not re.search(r'\b(sorry|admit|native_decide|sorryAx|axiom|Classical\.choice|'
                              r'Lean\.ofReduceBool)\b', code), m)
        require([x.start() for x in re.finditer(rb'(?m)^(theorem|lemma) ', data)] ==
                [r['decl'] for r in tables[m]], m)
        for r in tables[m]:
            n = r['name']
            require(ax[n][:2] == [m, 'theorem'], n)
            require(data[r['decl']:r['start']].startswith(b'theorem '), n)
            require(data[:r['start']].endswith((b':=', b'where')) if not r['eqns']
                    else data[r['start']:r['start']+1] == b'|', n)
            for i, j, target in r['refs']:
                word = data[i:j].decode()
                require(r['start'] <= i < j <= r['stop'] and
                        (word == target or target.endswith('.' + word)), n)
    return src, tables, ax


def generate():
    src, tables, ax = check_sources()
    fixes = load(REC / 'repairs.json')
    for m in sorted(src):
        data = src[m].encode()
        previous = {}
        used = set()
        for r in tables[m]:
            n = r['name']
            a, b = r['start'], r['stop']
            def row(kind, i=a, j=b, *, hints=None, bridge='', error='', broken='',
                    mutation='', context_end=0, fraction=None):
                require(0 <= i < j <= len(data), n)
                prefix, target, suffix = data[:i].decode(), data[i:j].decode(), data[j:].decode()
                require((prefix + target + suffix).encode() == data and target.strip(), n)
                return dict(id=f'{m}/{n}/{kind}/{i}-{j}', theorem_id=n, module=m,
                            split=split(m), exercise_type=kind, lean_version='4.37.1',
                            source_sha256=digest(data), statement_sha256=digest(data[r['decl']:a]),
                            axioms=ax[n][2], prompt_prefix=prefix, completion=target,
                            prompt_suffix=suffix, hints=hints or [], bridge=bridge,
                            downstream=data[j:context_end].decode() if context_end else '',
                            mutation=mutation, broken_proof=broken, diagnostic=error,
                            prefix_lines=fraction[0] if fraction else 0,
                            proof_lines=fraction[1] if fraction else 0)
            if multi(r):
                yield row('full_proof')
                cut = continuation(data, r)
                if cut:
                    yield row('proof_continuation', cut[0], fraction=cut[1:])
                hints = sorted({name for _, _, name in r['refs']
                                if name not in ax or name in previous or ax[name][0] != m})
                if hints:
                    yield row('proof_with_hints', hints=hints)
                local = list(bridges(data, r))
                for i, j, helper in local:
                    yield row('intermediate_lemma', i, j, bridge=helper, context_end=b)
                if not local:
                    for helper in hints:
                        if helper in previous and helper not in used:
                            h = previous[helper]
                            i = h['decl']
                            yield row('intermediate_lemma', i, h['stop'], bridge=helper, context_end=b)
                            used.add(helper)
                            break
                if n in fixes:
                    f = fixes.pop(n)
                    i, j, sub = f['start'], f['stop'], f['replacement']
                    require((i, j, sub, f['mutation']) in mutations(data, r), n)
                    bad = data[:i]+sub.encode()+data[j:]
                    require(a <= i < j <= b and digest(bad) == f['broken_sha256'] and
                            digest(data) == f['repaired_sha256'] and bad != data and
                            f['diagnostic'].startswith(path_of(m)+':') and 'error' in f['diagnostic'], n)
                    broken = (data[a:i]+sub.encode()+data[j:b]).decode()
                    yield row('proof_repair', broken=broken, error=f['diagnostic'], mutation=f['mutation'])
            previous[n] = r
    require(not fixes, 'unmatched repairs')


def cli_samples():
    """Independent full-file checks, one per observed split and mutation class."""
    sample_dir = WORK / 'sample'
    seen = set()
    results = []
    for row in generate():
        key = (row['split'], row['mutation'])
        if not row['mutation'] or key in seen:
            continue
        seen.add(key)
        m = row['module']
        path = path_of(m)
        dest = sample_dir / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        args = ['lean', '-j2', '-DElab.async=false']
        if m.startswith('LubellRigidity'):
            args.append('-DautoImplicit=false')
        dest.write_text(row['prompt_prefix'] + row['broken_proof'] + row['prompt_suffix'])
        out, _ = guarded(*args, path, failed=True, cwd=sample_dir)
        require('error' in out and row['diagnostic'].strip() in out, (m, out[:500]))
        dest.write_text(row['prompt_prefix'] + row['completion'] + row['prompt_suffix'])
        clean, _ = guarded(*args, '-DwarningAsError=true', path, cwd=sample_dir)
        require(not clean and digest(dest.read_bytes()) == row['source_sha256'], m)
        results.append(dict(id=row['id'], split=key[0], mutation=key[1], fail_rc=1,
                            repair_rc=0, diagnostic_sha256=digest(row['diagnostic'])))
    require({r['split'] for r in results} == set(SPLITS), 'CLI sample coverage')
    save(REC / 'cli_samples.json', results)


def summarise(rows):
    src, tables, ax = check_sources()
    seen, assignments, kinds = set(), {}, collections.defaultdict(set)
    counts = {s: collections.Counter() for s in SPLITS}
    identifiers = {s: set() for s in SPLITS}
    verified = set()
    clean = load(REC / 'restored.json')
    repairs = load(REC / 'repairs.json')
    for r in rows:
        m, n, s, k = (r[f] for f in ('module', 'theorem_id', 'split', 'exercise_type'))
        require(s == split(m) and ax[n][0] == m and ax[n][2] == r['axioms'], n)
        require(assignments.setdefault(n, s) == s and r['id'] not in seen, n)
        seen.add(r['id'])
        require(k in TYPES and r['prompt_prefix'] + r['completion'] + r['prompt_suffix']
                == src[m] and digest(src[m]) == r['source_sha256'], n)
        identifiers[s].add(n)
        if k == 'proof_repair':
            f = repairs[n]
            bad = r['prompt_prefix'] + r['broken_proof'] + r['prompt_suffix']
            require(r['diagnostic'] == f['diagnostic'] and r['diagnostic'] and
                    digest(bad) == f['broken_sha256'] and bad != src[m] and
                    clean[m]['rc'] == 0 and clean[m]['repaired'] == r['source_sha256'] and
                    n in clean[m]['names'], n)
            verified.add(n)
        counts[s][k] += 1
        kinds[n].add(k)
    total = sum(counts.values(), collections.Counter())
    require(all(counts[s].keys() == set(TYPES) for s in SPLITS), counts)
    require(total['proof_repair'] == len(repairs) == len(verified), 'repair count')
    overlap = sum(len(ids) for ids in identifiers.values()) - len(set.union(*identifiers.values()))
    forbidden = sorted({a for _, _, axioms in ax.values() for a in axioms} - ALLOW)
    require(not forbidden and overlap == 0, 'purity')
    require(all('full_proof' in ks for ks in kinds.values()), 'full coverage')
    census = {}
    for root in STUDIES:
        mods = [m for m in src if m.split('.')[0] == root]
        names = [r['name'] for m in mods for r in tables[m]]
        census[root] = dict(modules=len(mods), lines=sum(len(src[m].splitlines()) for m in mods),
                            written=len(names), targets=sum(n in kinds for n in names),
                            kernel_theorems=sum(k == 'theorem' and m in mods for m, k, _ in ax.values()),
                            axiom_sets=collections.Counter(','.join(ax[n][2]) or 'none' for n in names))
    return dict(census=census, rows=total.total(), counts=counts, types=total,
                distinct_theorems=len(kinds), by_split=collections.Counter(assignments.values()),
                all_five=sum(len(ks) == 5 for ks in kinds.values()), exact_reconstructed=len(seen),
                overlap=overlap, forbidden_axioms=forbidden, verified_repairs=len(verified),
                local_hints=sum(any(h in ax for h in r['hints']) for r in rows),
                mutations=collections.Counter(r['mutation'] for r in rows if r['mutation']),
                gates={'K1': len(kinds) >= 400 and total.total() >= 2000,
                       'K2': len(seen) == len(rows) and not forbidden and overlap == 0,
                       'K3': len(verified) == total['proof_repair'] > 0})


def emit(check=False):
    require(OUT.resolve() == OUT and not (OUT / 'data').is_symlink(), OUT)
    rows = list(generate())
    stats = summarise(rows)
    samples = load(REC / 'cli_samples.json')
    require({(x['split'], x['mutation']) for x in samples if x['fail_rc'] == 1 and
             x['repair_rc'] == 0} == {(x['split'], x['mutation']) for x in rows if x['mutation']},
            'missing CLI controls')
    for s in SPLITS:
        p = OUT / 'data' / (s + '.jsonl')
        require(not p.is_symlink(), p)
        if not check:
            p.parent.mkdir(parents=True, exist_ok=True)
            with p.open('wb') as f:
                for row in rows:
                    if row['split'] == s:
                        f.write((encode(row)+'\n').encode())
        with p.open('rb') as f:
            for line, row in zip(f, (x for x in rows if x['split'] == s), strict=True):
                require(json.loads(line) == row and line == (encode(row)+'\n').encode(), row['id'])
    if not check:
        save(REC / 'summary.json', stats)
    require(stats == load(REC / 'summary.json'), 'summary mismatch')
    print(encode(stats))


def main():
    actions = {'verify': verify, 'inspect': inspect_sources, 'audit': audit,
               'repair': repair, 'sample': cli_samples, 'emit': emit, 'check': lambda: emit(True)}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase', choices=actions)
    actions[parser.parse_args().phase]()


if __name__ == '__main__':
    main()
