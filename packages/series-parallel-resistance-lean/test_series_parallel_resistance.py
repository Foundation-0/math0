"""SeriesParallelResistance live Lean verification suite (unittest only, no bare asserts).

Checks, all LIVE against the `lean` binary:
  * rc == 0 on SeriesParallelResistance.lean and VerifyAxioms.lean
  * forbidden-token scan of every .lean file
  * `#print axioms` output for every exported theorem is a subset of
    {propext, Quot.sound, Classical.choice}
  * R5 negative control: `PosRat.le (series a b) a` is REJECTED by the kernel
    (with a positive control proving the harness accepts the `parallel` form)
  * independent fractions.Fraction oracle vs Lean `#eval effRes` on 50
    deterministic random AND-OR trees
  * the whole suite re-run under `python3 -I -B`, `-I -O -B`, `-I -B -W error`

Paths are derived from __file__; nothing is hard-coded to a home directory.
"""
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
MAIN = os.path.join(HERE, "SeriesParallelResistance.lean")
VERIFY = os.path.join(HERE, "VerifyAxioms.lean")
LEAN = shutil.which("lean")
ALLOWED_AXIOMS = {"propext", "Quot.sound"}
FORBIDDEN = ["sorry", "admit", "native_decide", "Float", "Mathlib", "axiom "]
INNER = os.environ.get("SPR_LEAN_INNER") == "1"


def read(path):
    with open(path, encoding="utf-8") as fh:
        return fh.read()


def run(cmd, env_extra=None, cwd=None):
    env = dict(os.environ)
    if env_extra:
        env.update(env_extra)
    return subprocess.run(cmd, capture_output=True, text=True, env=env, cwd=cwd, timeout=300)


def strip_comments(text):
    """Remove Lean block (nested) and line comments so token scans hit code only."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


class Shared:
    """Build the .olean once into an ephemeral dir outside the project tree."""
    tmp = None
    build = None

    @classmethod
    def ensure(cls):
        if cls.tmp is None:
            cls.tmp = tempfile.mkdtemp(prefix="spr_lean_")
            shutil.copyfile(MAIN, os.path.join(cls.tmp, "SeriesParallelResistance.lean"))
            cls.build = run([LEAN, "-o", "SeriesParallelResistance.olean", "SeriesParallelResistance.lean"], cwd=cls.tmp)
        return cls

    @classmethod
    def lean_path(cls):
        return {"LEAN_PATH": cls.tmp}


def tearDownModule():
    if Shared.tmp:
        shutil.rmtree(Shared.tmp, ignore_errors=True)


class TestLean(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if LEAN is None:
            raise unittest.SkipTest("lean not on PATH")
        Shared.ensure()

    def test_main_compiles(self):
        r = run([LEAN, MAIN], cwd=Shared.tmp)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertEqual(Shared.build.returncode, 0, Shared.build.stderr)
        self.assertNotIn("error", (r.stdout + r.stderr).lower())

    def test_verify_axioms_compiles_and_subset(self):
        r = run([LEAN, VERIFY], env_extra=Shared.lean_path(), cwd=Shared.tmp)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        listed = re.findall(r"#print axioms\s+(\S+)", read(VERIFY))
        theorems = re.findall(r"^theorem\s+(\S+)", read(MAIN), re.M)
        self.assertEqual(len(listed), len(set(listed)))
        self.assertGreaterEqual(len(listed), 31)
        seen = {}
        for line in r.stdout.splitlines():
            m = re.match(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])$", line)
            self.assertIsNotNone(m, "unparsed line: " + line)
            axs = set() if m.group(3) is None else {a.strip() for a in m.group(3).split(",") if a.strip()}
            self.assertTrue(axs <= ALLOWED_AXIOMS, (m.group(1), axs))
            seen[m.group(1)] = axs
        self.assertEqual(set(seen), set(listed))
        self.assertEqual(len(seen), len(listed))
        # every top-level `theorem` in the main file is covered (namespaced ones are PosRat.*)
        short = {k.split(".")[-1] for k in seen}
        for t in theorems:
            self.assertIn(t, short)
        for required in ["PosRat.le_refl", "PosRat.le_trans", "PosRat.lt_imp_le", "series_comm",
                         "parallel_comm", "series_assoc", "parallel_assoc", "parallel_lt_left",
                         "parallel_lt_right", "parallel_le_left", "parallel_le_right",
                         "series_gt_left", "series_gt_right", "series_mono", "parallel_mono",
                         "effRes_mono", "backpressure_strict_and", "backpressure_lyapunov_or"]:
            self.assertIn("SeriesParallelResistance." + required, seen)

    def test_r5_negative_control(self):
        hdr = "import SeriesParallelResistance\nopen SeriesParallelResistance\n"
        bad = hdr + "theorem bad (a b : PosRat) : PosRat.le (series a b) a :=\n  parallel_le_left a b\n"
        bad2 = hdr + "theorem bad (a b : PosRat) : PosRat.le (series a b) a := by\n  exact PosRat.lt_imp_le (series_gt_left a b)\n"
        good = hdr + "theorem ok (a b : PosRat) : PosRat.le (parallel a b) a :=\n  parallel_le_left a b\n"
        with tempfile.TemporaryDirectory(prefix="spr_lean_r5_") as d:
            for name, src, want_ok in [("bad", bad, False), ("bad2", bad2, False), ("good", good, True)]:
                p = os.path.join(d, name + ".lean")
                with open(p, "w") as f:
                    f.write(src)
                r = run([LEAN, p], env_extra=Shared.lean_path(), cwd=d)
                if want_ok:
                    self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                else:
                    self.assertNotEqual(r.returncode, 0, name + " was ACCEPTED")
                    self.assertIn("mismatch", (r.stdout + r.stderr).lower())

    def test_fraction_oracle_50_trees(self):
        rng = random.Random(256)

        def gen(depth):
            if depth == 0 or rng.random() < 0.25:
                n, d = rng.randint(1, 40), rng.randint(1, 40)
                return ("leaf", n, d)
            return (rng.choice(["and", "or"]), gen(depth - 1), gen(depth - 1))

        def lean_src(t):
            if t[0] == "leaf":
                return "(L %d %d)" % (t[1], t[2])
            ctor = "RTree.andNode" if t[0] == "and" else "RTree.orNode"
            return "(%s %s %s)" % (ctor, lean_src(t[1]), lean_src(t[2]))

        def oracle(t):
            if t[0] == "leaf":
                return Fraction(t[1], t[2])
            a, b = oracle(t[1]), oracle(t[2])
            return a + b if t[0] == "and" else 1 / (1 / a + 1 / b)  # independent of Lean's formula

        trees = [gen(rng.randint(1, 5)) for _ in range(50)]
        lines = ["import SeriesParallelResistance", "open SeriesParallelResistance",
                 "def L (n d : Nat) : RTree :=",
                 "  if h : 0 < n ∧ 0 < d then RTree.leaf ⟨n, d, h.1, h.2⟩",
                 "  else RTree.leaf ⟨1, 1, Nat.one_pos, Nat.one_pos⟩"]
        for i, t in enumerate(trees):
            lines.append("#eval s!\"{(effRes %s).num} {(effRes %s).den}\"" % (lean_src(t), lean_src(t)))
        with tempfile.TemporaryDirectory(prefix="spr_lean_eval_") as d:
            p = os.path.join(d, "Oracle.lean")
            with open(p, "w") as f:
                f.write("\n".join(lines) + "\n")
            r = run([LEAN, p], env_extra=Shared.lean_path(), cwd=d)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        outs = [ln.strip() for ln in r.stdout.splitlines() if ln.strip()]
        self.assertEqual(len(outs), 50)
        nontrivial = 0
        for t, ln in zip(trees, outs):
            n, dn = (int(x) for x in ln.strip('"').split())
            self.assertGreater(n, 0)
            self.assertGreater(dn, 0)
            self.assertEqual(Fraction(n, dn), oracle(t))
            nontrivial += t[0] != "leaf"
        self.assertGreater(nontrivial, 30)


class TestTokens(unittest.TestCase):
    def test_no_forbidden_tokens(self):
        files = sorted(f for f in os.listdir(HERE) if f.endswith(".lean"))
        self.assertIn("SeriesParallelResistance.lean", files)
        self.assertIn("VerifyAxioms.lean", files)
        for f in files:
            raw = read(os.path.join(HERE, f))
            code = strip_comments(raw)
            for tok in FORBIDDEN:
                # raw text (comments included) must be clean too, except the `#print axioms` command
                scan = raw.replace("#print axioms", "#print AX")
                self.assertNotIn(tok, scan, "%s contains forbidden token %r" % (f, tok))
                self.assertNotIn(tok, code)
            self.assertNotRegex(raw, r"^import\s+(?!SeriesParallelResistance\b)\S+", f)  # Init only
            self.assertNotIn("/ho" + "me/", raw)


class TestIsolation(unittest.TestCase):
    """Re-run the full suite under three hardened interpreter modes."""

    @unittest.skipIf(INNER, "no recursion")
    def test_three_isolated_modes_pass(self):
        modes = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
        passed = 0
        for m in modes:
            r = run([sys.executable] + m + [os.path.abspath(__file__)],
                    env_extra={"SPR_LEAN_INNER": "1", "PYTHONDONTWRITEBYTECODE": "1"})
            self.assertEqual(r.returncode, 0, " ".join(m) + "\n" + r.stderr)
            self.assertRegex(r.stderr, r"OK")
            passed += 1
        self.assertEqual(passed, 3)


if __name__ == "__main__":
    unittest.main(verbosity=2)
