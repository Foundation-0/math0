"""Release replay plus negative controls. Uses only the Python standard library."""
import ast
import hashlib
import itertools
import json
import os
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
B = runpy.run_path(str(ROOT / 'miner/build_init_lean_sft.py'))


class Corpus(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.src, cls.tables, cls.ax = B['check_sources']()
        cls.names = {r['name']: r for seq in cls.tables.values() for r in seq}
        cls.rows = list(B['generate']())
        cls.stats = B['load'](ROOT / 'receipts/summary.json')

    def test_guard(self):
        guard_env = os.environ.get('LEAN_GUARD_BIN', '')
        guard = Path(guard_env) if guard_env and Path(guard_env).is_file() else None
        for args in (['lean', '--run', 'Probe.lean'], ['lake', 'build', '--wfail'],
                     ['lean', 'Example.lean']):
            cmd, env = B['command'](args, ROOT, lake=args[0] == 'lake')
            expected = (['python3', '-I', '-B', str(guard), '--exec', '--pool',
                         'lean', '--wait-seconds', '600', '--', *args]
                        if guard is not None else list(args))
            self.assertEqual(cmd, expected)
            self.assertEqual(env['ELAN_TOOLCHAIN'], 'leanprover/lean4:v4.37.1')

    def test_census(self):
        census = self.stats['census']
        self.assertEqual(len(self.names), sum(c['written'] for c in census.values()))
        self.assertEqual(len(self.src), sum(c['modules'] for c in census.values()))
        self.assertEqual(sum(len(x.splitlines()) for x in self.src.values()),
                         sum(c['lines'] for c in census.values()))
        self.assertEqual(len(self.names), sum(len(v) for v in self.tables.values()))
        self.assertEqual(len(self.names), sum(len(B['declarations'](v.encode())) for v in self.src.values()))
        self.assertTrue(all(self.stats['gates'].values()))
        self.assertEqual(len(B['STUDIES']), 13)
        self.assertEqual(set(census), set(B['included']()))
        self.assertEqual(set(B['ordered'](self.src)), self.src.keys())
        for path in ROOT.rglob('*.py'):
            self.assertFalse(any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_text()))))
        self.assertEqual(B['summarise'](self.rows), self.stats)

    def test_splits(self):
        for field in ['study', 'module', 'theorem_id', 'statement_sha256', 'source_sha256']:
            sets = [{r[field] for r in self.rows if r['split'] == s} for s in B['SPLITS']]
            for left, right in itertools.combinations(sets, 2):
                self.assertFalse(left & right)
        val = {'QldpcKunneth', 'DiscreteGeometry' if 'DiscreteGeometryConvexity' in self.src else 'TcoreRank'}
        for m in self.src:
            self.assertTrue(all(B['split'](d) == B['split'](m) for d in B['deps'](self.src[m])))
        for r in self.rows:
            study = r['study']
            self.assertEqual(r['split'], 'test' if study in {'LubellRigidity', 'CycleWilf'} else
                             'validation' if study in val else 'train')
            self.assertEqual(r['lean_version'], 'v4.37.1')
            self.assertIs(r['in_v1'], study in {'LubellRigidity', 'Eim1Cert'})
            self.assertTrue(r['domain'])
        for split in B['SPLITS']:
            self.assertEqual({r['exercise_type'] for r in self.rows if r['split'] == split}, set(B['TYPES']))

    def test_eligibility(self):
        records = B['load'](ROOT / 'receipts/build.json')
        for root, record in records.items():
            self.assertEqual(record['pin'], 'leanprover/lean4:v4.37.1')
            self.assertEqual(record['external_dependencies'], [])
            self.assertEqual((record['build_rc'], record['fresh_rc']), (0, 0))
            self.assertEqual(root in self.src, record['included'])
            self.assertEqual(record['included'], record['audit_rc'] == 0)
            if record['included']:
                self.assertFalse(record['forbidden_axioms'])
                origin = record['provenance']
                self.assertEqual(origin['license'], 'Apache-2.0')
                self.assertEqual(origin['repo'], 'Foundation-0/math0')
                self.assertRegex(origin['ref'], r'^[a-f0-9]{40}$')
                self.assertEqual(origin['matched_files'], len(record['source_hashes']))
            else:
                self.assertGreater(record['forbidden_constants'], 0)
                self.assertEqual(set(record['witness']['axioms']) - B['ALLOW'], {'Classical.choice'})
                self.assertTrue(record['witness']['name'] and record['reason'])
        for n in self.stats['excluded_statements']:
            self.assertFalse(any(n in (r['theorem_id'], r['bridge']) for r in self.rows))

    def test_v1(self):
        def canonical(r):
            v = dict(r)
            for k in ('split', 'lean_version', 'study', 'domain', 'in_v1'):
                v.pop(k, None)
            for k in ('id', 'exercise_type'):
                v[k] = v[k].replace('proof_with_hints', 'hinted_proof')
            return v
        prior = {}
        for split in B['SPLITS']:
            p = B['OUT'].with_name('init-lean-437-sft-v1') / 'data' / (split + '.jsonl')
            with p.open('rb') as stream:
                for line in stream:
                    r = canonical(json.loads(line))
                    prior[r['id']] = r
        self.assertEqual(len(prior), 2721)
        for row in self.rows:
            if row['in_v1']:
                self.assertEqual(canonical(row), prior.pop(row['id']))
        self.assertFalse(prior)

    def test_integrity(self):
        for s in B['SPLITS']:
            with (B['OUT'] / 'data' / (s+'.jsonl')).open('rb') as stream:
                records = [r for r in self.rows if r['split'] == s]
                for raw, r in zip(stream, records, strict=True):
                    self.assertEqual(json.loads(raw), r)
                    text = (r['prompt_prefix'] + r['completion'] + r['prompt_suffix']).encode()
                    self.assertEqual(text, self.src[r['module']].encode())
                    self.assertEqual(hashlib.sha256(text).hexdigest(), r['source_sha256'])
                    meta = self.names[r['theorem_id']]
                    sig = text[meta['decl']:meta['start']]
                    self.assertEqual(hashlib.sha256(sig).hexdigest(), r['statement_sha256'])
                    self.assertLessEqual(set(r['axioms']), {'propext', 'Quot.sound'})

    def test_task_fields(self):
        for r in self.rows:
            kind = r['exercise_type']
            meta = self.names[r['theorem_id']]
            data = self.src[r['module']].encode()
            self.assertEqual(bool(r['hints']), kind == 'hinted_proof')
            self.assertEqual(bool(r['diagnostic']), kind == 'proof_repair')
            self.assertEqual(bool(r['downstream']), kind == 'intermediate_lemma')
            self.assertEqual(bool(r['proof_lines']), kind == 'proof_continuation')
            if kind == 'hinted_proof':
                self.assertEqual(r['hints'], sorted(set(r['hints'])))
                for hint in r['hints']:
                    self.assertIn(hint, [ref[2] for ref in meta['refs']])
                    self.assertNotEqual(hint, r['theorem_id'])
                    if hint in self.names and self.ax[hint][0] == r['module']:
                        self.assertLess(self.names[hint]['stop'], meta['decl'])
            elif kind == 'proof_continuation':
                self.assertIn(len(r['prompt_prefix'].encode()), {j for i,j,k in meta['steps']})
                f = r['prefix_lines'] / r['proof_lines']
                self.assertTrue(0.30 <= f <= 0.60)
                self.assertTrue(r['completion'].startswith(('\n', ' ')))
            elif kind == 'intermediate_lemma':
                self.assertTrue(r['completion'].startswith(('have ', 'theorem ')))
                self.assertTrue(r['prompt_suffix'].startswith(r['downstream']))
            if kind in ('full_proof', 'proof_repair', 'hinted_proof'):
                self.assertEqual(r['completion'].encode(), data[meta['start']:meta['stop']])

    def test_lean_evidence(self):
        repairs = B['load'](ROOT / 'receipts/repairs.json')
        samples = B['load'](ROOT / 'receipts/cli_samples.json')
        classes = set()
        for r in self.rows:
            if r['exercise_type'] != 'proof_repair':
                continue
            classes.add((r['split'], r['mutation']))
            bad = r['prompt_prefix'] + r['broken_proof'] + r['prompt_suffix']
            entry = repairs[r['theorem_id']]
            self.assertNotEqual(r['broken_proof'], r['completion'])
            self.assertEqual(hashlib.sha256(bad.encode()).hexdigest(), entry['broken_sha256'])
            self.assertEqual(r['diagnostic'], entry['diagnostic'])
            self.assertRegex(r['diagnostic'], r'^.+\.lean:\d+:\d+: error')
        self.assertEqual(classes, {(s['split'], s['mutation']) for s in samples})
        self.assertEqual({s['study'] for s in samples}, {r['study'] for r in self.rows})
        self.assertTrue(all(s['matched_full_diagnostic'] for s in samples))
        by_id = {r['id']: r for r in self.rows}
        for s in samples:
            self.assertEqual((s['fail_rc'], s['repair_rc']), (1, 0))
            r = by_id[s['id']]
            for k in ('study', 'mutation', 'split'):
                self.assertEqual(s[k], r[k])
            self.assertEqual(B['digest'](r['diagnostic']), s['diagnostic_sha256'])
            self.assertEqual(repairs[r['theorem_id']]['broken_sha256'], s['broken_sha256'])
            self.assertEqual(r['source_sha256'], s['restored_sha256'])

    def test_negative_controls(self):
        first = self.rows[0]
        for change in [dict(completion=''), dict(prompt_suffix='bad'), dict(axioms=['sorryAx']),
                       dict(axioms=['Classical.choice']), dict(split='invalid'),
                       dict(axioms=['Lean.ofReduceBool']), dict(axioms=['extra']), dict(axioms=['Lean.trustCompiler']),
                       dict(study='wrong'), dict(domain='wrong'), dict(lean_version='4.37'),
                       dict(in_v1=not first['in_v1'])]:
            with self.assertRaises(ValueError):
                B['summarise']([dict(first, **change), *self.rows[1:]])
        with self.assertRaises(ValueError):
            B['summarise']([*self.rows, first])
        index = next(i for i, row in enumerate(self.rows) if row['diagnostic'])
        for key in ['diagnostic', 'broken_proof']:
            damaged = self.rows.copy()
            damaged[index] = dict(damaged[index], **{key: 'tampered'})
            with self.assertRaises(ValueError):
                B['summarise'](damaged)
        with self.assertRaises(ValueError):
            B['require'](False, 'must survive optimisation')


if __name__ == '__main__':
    unittest.main()
