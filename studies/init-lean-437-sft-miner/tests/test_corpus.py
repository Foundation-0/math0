"""Release replay plus negative controls. Uses only the Python standard library."""
import ast
import hashlib
import itertools
import json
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

    def test_census(self):
        self.assertEqual(len(self.names), 666)
        self.assertEqual(len(self.src), 47)
        self.assertEqual(sum(len(x.splitlines()) for x in self.src.values()), 9522)
        self.assertEqual(set(B['ordered'](self.src)), self.src.keys())
        for path in ROOT.rglob('*.py'):
            self.assertFalse(any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_text()))))
        self.assertEqual(B['summarise'](self.rows), self.stats)

    def test_splits(self):
        for field in ['module', 'theorem_id', 'statement_sha256', 'source_sha256']:
            sets = [{r[field] for r in self.rows if r['split'] == s} for s in B['SPLITS']]
            for left, right in itertools.combinations(sets, 2):
                self.assertFalse(left & right)
        for m in set(r['module'] for r in self.rows if r['split'] == 'train'):
            self.assertTrue(all(B['split'](d) == 'train' for d in B['deps'](self.src[m])))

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
            self.assertEqual(bool(r['hints']), kind == 'proof_with_hints')
            self.assertEqual(bool(r['diagnostic']), kind == 'proof_repair')
            self.assertEqual(bool(r['downstream']), kind == 'intermediate_lemma')
            self.assertEqual(bool(r['proof_lines']), kind == 'proof_continuation')
            if kind == 'proof_with_hints':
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
            if kind in ('full_proof', 'proof_repair', 'proof_with_hints'):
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
        by_id = {r['id']: r for r in self.rows}
        for s in samples:
            self.assertEqual((s['fail_rc'], s['repair_rc']), (1, 0))
            self.assertEqual(B['digest'](by_id[s['id']]['diagnostic']), s['diagnostic_sha256'])

    def test_negative_controls(self):
        first = self.rows[0]
        for change in [dict(completion=''), dict(prompt_suffix='bad'), dict(axioms=['sorryAx']),
                       dict(axioms=['Classical.choice']), dict(split='invalid'),
                       dict(axioms=['Lean.ofReduceBool']), dict(axioms=['extra'])]:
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
