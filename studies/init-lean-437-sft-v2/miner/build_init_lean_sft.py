"""Offline, pinned corpus builder. See RUN.md for the replay sequence."""
import argparse
import collections
from functools import cache
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile
import tomllib
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import (HERE, WORK, REC, OUT, VERSION, ALLOW, STUDIES, inputs,
                    require, digest, command, guarded, save)


def encode(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(',', ':'))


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


def library(root):
    return {k[:-5].replace('/', '.'): v.decode() for k, v in inputs(root).items()
            if k.endswith('.lean') and k != 'AxiomAudit.lean'}


@cache
def included():
    build = load(REC / 'build.json')
    require(build.keys() == STUDIES.keys(), 'missing candidate')
    return [r for r in STUDIES if build[r]['included']]


def sources():
    return {m: text for root in included() for m, text in library(root).items()}


def root_of(m):
    return m.split('.')[0]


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
    for root in sorted({root_of(m) for m in src}):
        yield from visit(root)
    require(seen == src.keys(), 'unreachable modules')


def declarations(data):
    return [m.start(1) for m in re.finditer(rb'(?m)^(?:@\[simp\] )?((?:theorem|lemma) )', data)]


def normalise(data, r):
    a, b = r['start'], r['stop']
    require(data[r['decl']:].startswith(b'theorem ') and r['decl'] < a < b, r['name'])
    require(data[a:a+1] == b'|' if r['eqns'] else data[:a].endswith((b':=', b'where')), r['name'])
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
    # Keep the reductions that make large kernel computations tractable.
    # Removing the final decision leaves a goal without expanding the raw problem.
    if r['name'] in {'A380592.a_four_eq', 'A380592.fails_for_four', 'A380592.score_lt'}:
        for i, j, _ in reversed(r['steps']):
            if j == r['stop'] and data[i:j].startswith((b'simp only', b'decide')):
                yield i, j, 'skip', 'omit_tactic'
                return
    if r['name'].startswith(('QldpcKunneth.', 'A380592.')):
        for i, j, _ in reversed(r['steps']):
            if data[i:j] == b'decide +kernel':
                yield i, j, 'skip', 'omit_tactic'
                return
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


SPLITS = ('train', 'validation', 'test')
TYPES = ('full_proof', 'proof_continuation', 'hinted_proof', 'intermediate_lemma', 'proof_repair')
V1 = {'LubellRigidity', 'Eim1Cert'}


def split(m):
    root = root_of(m)
    if root in {'LubellRigidity', 'CycleWilf'}:
        return 'test'
    if root in {'QldpcKunneth', 'DiscreteGeometryConvexity'}:
        return 'validation'
    if root == 'TcoreRank' and 'DiscreteGeometryConvexity' not in included():
        return 'validation'
    return 'train'


def probe(m, text):
    while True:
        result = attempt(m, text)
        if result is not None:
            return result
        time.sleep(5)


def attempt(m, text):
    cwd = WORK / root_of(m)
    path = path_of(m)
    data = text.encode()
    require((cwd / path).read_bytes() == data, m)
    rows, repairs, times = [], {}, []
    if declarations(data):
        cmd, env = command(['lean', '-j2', '--run', str(HERE / 'miner/Probe.lean'), path, m], cwd)
        with tempfile.TemporaryFile(mode='w+', dir=WORK) as err, subprocess.Popen(
                cmd, cwd=cwd, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                stderr=err, text=True) as proc:
            try:
                for line in proc.stdout:
                    require(line.startswith('{'), line)
                    r = json.loads(line)
                    normalise(data, r)
                    rows.append(r)
                    n = r['name']
                    if m.startswith(('Eim1Cert.ClockTable', 'LubellRigidity.Parity.Part')):
                        require(not multi(r), m)
                        continue
                    edits = list(mutations(data, r)) if multi(r) else []
                    with (WORK / 'current_probe.txt').open('w') as progress:
                        print(m, n, edits, file=progress)
                    proc.stdin.write(encode([[i, [j, sub]] for i, j, sub, _ in edits]) + '\n')
                    proc.stdin.flush()
                    for i, j, sub, kind in edits:
                        trial = json.loads(next(proc.stdout))
                        require([trial[k] for k in ('trial', 'at', 'end', 'sub')] == [n, i, j, sub], n)
                        times.append(trial['elapsed_ns'])
                        diag = ''.join(trial['errors'])
                        if not diag:
                            continue
                        require(re.match(re.escape(path) + r':\d+:\d+: error', diag) and
                                not re.search(r'heartbeat|timeout|stack overflow|/ho' 'me/', diag), (n, diag[:500]))
                        bad = data[:i] + sub.encode() + data[j:]
                        repairs[n] = dict(start=i, stop=j, replacement=sub, mutation=kind,
                                          diagnostic=diag, broken_sha256=digest(bad),
                                          repaired_sha256=digest(data))
                        break
            finally:
                proc.stdin.close()
            rc = proc.wait()
            err.seek(0)
            stderr = err.read()
            if not rows and any('ERROR[' + x + ']' in stderr for x in
                                ('COMPETING_LEAN_PROCESS', 'INSUFFICIENT_CPU_RAM', 'HIGH_MEMORY_PRESSURE', 'HEAVY_LEAN_CONFLICT', 'POOL_FULL')):
                return None
            require(rc == 0 and not stderr, (m, rc, stderr[-2000:]))
    require([r['decl'] for r in rows] == declarations(data), (m, len(rows), len(declarations(data))))
    print(m, len(rows), len(repairs), len(times), flush=True)
    return dict(rows=rows, repairs=repairs, times=times, sha256=digest(data))


def probe_study(root):
    cwd = WORK / root
    require(load(cwd / 'verified.json')['audit_rc'] == 0, root)
    ax = load(cwd / 'audit.json')
    require(all(set(a) <= ALLOW and k != 'axiom' for _, k, a in ax.values()), root)
    for m, text in sorted(library(root).items()):
        result = probe(m, text)
        for r in result['rows']:
            require(ax[r['name']][:2] == [m, 'theorem'], r['name'])
        save(cwd / (m + '.probe.json'), result)



def collisions(src, tables):
    # An evaluation target may already appear verbatim in a different package's context.
    by_sig = collections.defaultdict(list)
    for m, text in src.items():
        data = text.encode()
        for r in tables[m]:
            by_sig[digest(data[r['decl']:r['start']])].append((split(m), r['name']))
    return {n: dict(statement_sha256=h, also_in=sorted(x for t, x in group if t != s))
            for h, group in by_sig.items() for s, n in group
            if any(SPLITS.index(t) < SPLITS.index(s) for t, _ in group)}


def combine():
    src = sources()
    tables, fixes, times = {}, {}, {}
    for m in ordered(src):
        raw = load(WORK / root_of(m) / (m + '.probe.json'))
        require(raw['sha256'] == digest(src[m]), m)
        tables[m], times[m] = raw['rows'], raw['times']
        require(not fixes.keys() & raw['repairs'].keys(), m)
        fixes.update(raw['repairs'])
    blocked = collisions(src, tables)
    save(REC / 'syntax.json', tables)
    save(REC / 'probe_times.json', times)
    store_repairs({k: v for k, v in fixes.items() if k not in blocked})
    check_sources()


def check_sources():
    src = sources()
    build = load(REC / 'build.json')
    ax = load(REC / 'axioms.json')
    tables = load(REC / 'syntax.json')
    require(src.keys() == tables.keys(), 'module set')
    for root, result in build.items():
        require(result['fresh_rc'] == result['build_rc'] == 0 and VERSION in result['version']
                and result['source_hashes'] == STUDIES[root]['sha256'], root)
        require(result['included'] == (result['audit_rc'] == 0) ==
                (result['forbidden_constants'] == 0), root)
        if result['included']:
            require(result['provenance']['license'] == 'Apache-2.0' and
                    sum(root_of(m) == root for m, _, _ in ax.values()) == result['constants'], root)
    require(all(set(a) <= ALLOW and k != 'axiom' and m in src for m, k, a in ax.values()), 'axioms')
    for m in ordered(src):
        data = src[m].encode()
        require(all(split(x) == split(m) for x in deps(src[m])), m)
        # The pinned files have no nested comments containing forbidden tokens.
        code = re.sub(r'/-.*?-/|--[^\n]*', '', src[m], flags=re.S)
        require(not re.search(r'\b(sorry|admit|native_decide|sorryAx|axiom|Classical\.choice|'
                              r'Lean\.(?:ofReduceBool|trustCompiler))\b', code), m)
        require(declarations(data) ==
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
    blocked = collisions(src, tables)
    fixes = load(REC / 'repairs.json')
    for m in sorted(src):
        data = src[m].encode()
        previous = {}
        used = set()
        for r in tables[m]:
            n = r['name']
            if n in blocked:
                continue
            a, b = r['start'], r['stop']
            root = root_of(m)
            def row(kind, i=a, j=b, *, hints=None, bridge='', error='', broken='',
                    mutation='', context_end=0, fraction=None):
                require(0 <= i < j <= len(data), n)
                prefix, target, suffix = data[:i].decode(), data[i:j].decode(), data[j:].decode()
                require((prefix + target + suffix).encode() == data and target.strip(), n)
                return dict(id=f'{m}/{n}/{kind}/{i}-{j}', theorem_id=n, module=m,
                            split=split(m), exercise_type=kind, lean_version='v4.37.1',
                            study=STUDIES[root]['study'], domain=STUDIES[root]['domain'], in_v1=root in V1,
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
                    yield row('hinted_proof', hints=hints)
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


def restore():
    src = sources()
    clean = {}
    for row in generate():
        m = row['module']
        restored = (row['prompt_prefix'] + row['completion'] + row['prompt_suffix']).encode()
        require(restored == src[m].encode(), row['id'])
        if m not in clean:
            clean[m] = dict(repaired=digest(restored), names=[], rows=0)
            src[m] = restored.decode()
        clean[m]['rows'] += 1
        if row['mutation']:
            clean[m]['names'].append(row['theorem_id'])
    # Lake can schedule both independent matrix packages in a single build.
    # Each package keeps its own lakefile, modules and build directory.
    pair = [r for r in included() if r in {'FmmRigidity', 'TcoreRank'}]
    groups = ([pair] if pair else []) + [[r] for r in included() if r not in pair]
    for roots in groups:
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            base = Path(tmp)
            targets = []
            config = ['name = "restoration"']
            for root in roots:
                package = base / root if len(roots) > 1 else base
                files = inputs(root)
                for k, original in files.items():
                    mod = k[:-5].replace('/', '.')
                    data = src[mod].encode() if mod in src else original
                    require(data == original, k)
                    (package / k).parent.mkdir(exist_ok=True, parents=True)
                    (package / k).write_bytes(data)
                if len(roots) > 1:
                    name = tomllib.loads(files['lakefile.toml'].decode())['name']
                    config.extend(['[[require]]', f'name = "{name}"', f'path = "{root}"'])
                    targets.append('@' + name)
            if targets:
                (base / 'lakefile.toml').write_text('\n'.join(config) + '\n')
            _, seconds = guarded('lake', 'build', '--wfail', *targets, cwd=base, lake=True)
            for root in roots:
                package = base / root if targets else base
                for m in library(root):
                    obj = (package / '.lake/build/lib/lean' / path_of(m)).with_suffix('.olean')
                    require(obj.is_file() and obj.stat().st_size > 0, m)
                    entry = clean.setdefault(m, dict(repaired=digest(src[m]), names=[], rows=0))
                    entry.update(rc=0, build_s=seconds, build_group=roots)
                save(WORK / (root + '.restored.json'),
                     {m: clean[m] for m in library(root)})
    save(REC / 'restored.json', clean)


def cli_samples():
    """Cover each study and every (split, mutation) pair with independent CLI trials."""
    # Prefer files with fewer large kernel evaluations within each coverage group.
    evals = {m: text.count('decide +kernel') for m, text in sources().items()}
    def cost(x):
        return (evals[x['module']], len(x['prompt_prefix']) + len(x['prompt_suffix']), x['id'])
    choices = {}
    for row in generate():
        if not row['mutation']:
            continue
        for key in [(row['split'], row['mutation']), (row['study'],)]:
            if key not in choices or cost(row) < cost(choices[key]):
                choices[key] = row
    results = []
    for row in {r['id']: r for r in choices.values()}.values():
        m = row['module']
        root = root_of(m)
        sample_dir = WORK / 'sample' / root
        path = path_of(m)
        dest = sample_dir / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        args = ['lean', '-j2', '-DElab.async=false']
        if root != 'Eim1Cert':
            args.append('-DautoImplicit=false')
        dest.write_text(row['prompt_prefix'] + row['broken_proof'] + row['prompt_suffix'])
        broken_hash = digest(dest.read_bytes())
        out, _ = guarded(*args, path, failed=True, cwd=sample_dir, imports=WORK / root)
        diag = row['diagnostic']
        require('error' in out and diag.strip() in out, (m, diag[:400], out[:500]))
        dest.write_text(row['prompt_prefix'] + row['completion'] + row['prompt_suffix'])
        clean, _ = guarded(*args, '-DwarningAsError=true', path, cwd=sample_dir, imports=WORK / root)
        require(not clean and digest(dest.read_bytes()) == row['source_sha256'], m)
        results.append(dict(id=row['id'], study=row['study'], split=row['split'],
                            mutation=row['mutation'], fail_rc=1, repair_rc=0,
                            broken_sha256=broken_hash, restored_sha256=row['source_sha256'],
                            diagnostic_sha256=digest(diag), matched_full_diagnostic=True))
    require({r['study'] for r in results} == {STUDIES[x]['study'] for x in included()}, 'CLI coverage')
    save(REC / 'cli_samples.json', results)


def summarise(rows):
    src, tables, ax = check_sources()
    seen, assignments, kinds = set(), {}, collections.defaultdict(set)
    counts = {s: collections.Counter() for s in SPLITS}
    identifiers = {s: set() for s in SPLITS}
    verified = set()
    clean = load(REC / 'restored.json')
    repairs = load(REC / 'repairs.json')
    require(clean.keys() == src.keys() and all(clean[m]['rc'] == 0 and
            clean[m]['repaired'] == digest(text) for m, text in src.items()), 'restoration')
    studies, signatures = {}, {}
    for r in rows:
        m, n, s, k = (r[f] for f in ('module', 'theorem_id', 'split', 'exercise_type'))
        root = root_of(m)
        require(r['study'] == STUDIES[root]['study'] and r['domain'] == STUDIES[root]['domain']
                and r['in_v1'] is (root in V1) and r['lean_version'] == 'v4.37.1', n)
        require(studies.setdefault(r['study'], s) == signatures.setdefault(r['statement_sha256'], s) == s, n)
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
    blocked = collisions(src, tables)
    require(not blocked.keys() & kinds.keys(), 'duplicate statement')
    for root in included():
        mods = [m for m in src if m.split('.')[0] == root]
        names = [r['name'] for m in mods for r in tables[m]]
        tasks = collections.Counter(r['exercise_type'] for r in rows if r['module'] in mods)
        require(tasks['proof_repair'] > 0, root)
        census[root] = dict(rows=tasks.total(), tasks=tasks, split=split(root),
                            single_step=sum(not multi(r) for m in mods for r in tables[m]),
                            filtered=sum(r['name'] in blocked and multi(r) for m in mods for r in tables[m]),
                            modules=len(mods), lines=sum(len(src[m].splitlines()) for m in mods),
                            written=len(names), targets=sum(n in kinds for n in names),
                            kernel_theorems=sum(k == 'theorem' and m in mods for m, k, _ in ax.values()),
                            axiom_sets=collections.Counter(','.join(ax[n][2]) or 'none' for n in names))
    require(sum(c['targets'] + c['single_step'] + c['filtered'] for c in census.values()) ==
            sum(len(t) for t in tables.values()), 'target census')
    require(sum(x['rows'] for x in clean.values()) == len(rows), 'restoration count')
    return dict(census=census, study_overlap=0, cross_split_imports=0, statement_overlap=0,
                excluded_statements=blocked, restored_modules=len(clean),
                without_repair=sorted(n for n in kinds if n not in repairs), rows=total.total(), counts=counts, types=total,
                distinct_theorems=len(kinds), by_split=collections.Counter(assignments.values()),
                all_five=sum(len(ks) == 5 for ks in kinds.values()), exact_reconstructed=len(seen),
                overlap=overlap, forbidden_axioms=forbidden, verified_repairs=len(verified),
                local_hints=sum(any(h in ax for h in r['hints']) for r in rows),
                mutations=collections.Counter(r['mutation'] for r in rows if r['mutation']),
                gates={'K1': all(set(t) == set(TYPES) for t in counts.values()),
                       'K2': len(seen) == len(rows) and not forbidden and overlap == 0,
                       'K3': len(verified) == total['proof_repair'] > 0})


def emit(check=False):
    require(OUT.resolve() == OUT and not (OUT / 'data').is_symlink(), OUT)
    rows = list(generate())
    stats = summarise(rows)
    require(all(stats['gates'].values()), 'corpus gate')
    samples = load(REC / 'cli_samples.json')
    by_id = {r['id']: r for r in rows if r['mutation']}
    for trial in samples:
        r = by_id[trial['id']]
        require(all(trial[k] == r[k] for k in ('study', 'split', 'mutation')) and
                (trial['fail_rc'], trial['repair_rc']) == (1, 0) and
                trial['matched_full_diagnostic'] is True and
                trial['diagnostic_sha256'] == digest(r['diagnostic']) and
                trial['restored_sha256'] == r['source_sha256'] and
                trial['broken_sha256'] == digest(r['prompt_prefix'] + r['broken_proof'] +
                                                  r['prompt_suffix']), trial['id'])
    require({(x['split'], x['mutation']) for x in samples if x['fail_rc'] == 1 and
             x['repair_rc'] == 0} == {(x['split'], x['mutation']) for x in rows if x['mutation']},
            'missing CLI controls')
    require({x['study'] for x in samples if x['matched_full_diagnostic']} ==
            {x['study'] for x in rows}, 'CLI studies')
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
    actions = {'probe': lambda: [probe_study(r) for r in included()],
               'combine': combine, 'restore': restore, 'sample': cli_samples,
               'emit': emit, 'check': lambda: emit(True)}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase', choices=actions)
    actions[parser.parse_args().phase]()


if __name__ == '__main__':
    main()
