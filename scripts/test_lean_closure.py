#!/usr/bin/env python3
"""Tests for scripts/lean_closure.py.

Run from the repository root:  python scripts/test_lean_closure.py
Standard library only; no network and no Lean toolchain.
"""
from __future__ import annotations

import contextlib
import io
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_closure as C  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent


def write(base: Path, module: str, text: str) -> None:
    path = base / (module.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.encode("utf-8"))


def run(argv: list[str]) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            code = C.main(argv)
        except SystemExit as e:
            code = e.code
    return code, out.getvalue(), err.getvalue()


class Header(unittest.TestCase):
    def test_plain_imports_stop_at_the_first_command(self):
        src = "import A.B\nimport C\n\ntheorem t : True := trivial\nimport D\n"
        self.assertEqual(C.imports(src), ["A.B", "C"])

    def test_module_system_keywords(self):
        src = "module\n\npublic import A\nimport all B\npublic meta import C\nprivate import D\n\n@[expose] public section\n"
        self.assertEqual(C.imports(src), ["A", "B", "C", "D"])

    def test_prelude(self):
        self.assertEqual(C.imports("prelude\nimport Init.Core\n"), ["Init.Core"])

    def test_comments_do_not_count(self):
        src = "/- import X\n/- nested import Y -/ still a comment -/\n-- import Z\nimport A -- import W\ndef x := 1\n"
        self.assertEqual(C.imports(src), ["A"])

    def test_an_import_named_in_a_docstring_is_ignored(self):
        src = "import A\n/-- docs\nimport B\n-/\ndef x := 1\n"
        self.assertEqual(C.imports(src), ["A"])

    def test_lines_and_bytes(self):
        self.assertEqual(C.count_lines(""), 0)
        self.assertEqual(C.count_lines("a\nb\n"), 2)
        self.assertEqual(C.count_lines("a\nb"), 2)


class Closure(unittest.TestCase):
    def test_each_module_is_followed_once_and_other_roots_are_not_opened(self):
        with TemporaryDirectory() as d:
            base = Path(d)
            write(base, "P", "import P.A\nimport P.B\n")
            write(base, "P.A", "import Mathlib\nimport P.C\n")
            write(base, "P.B", "import P.C\n")
            write(base, "P.C", "theorem t : True := trivial")
            write(base, "P.Orphan", "import P.C\n")
            seen = C.closure(str(base), ["P"], {"P"})
            self.assertEqual(sorted(seen), ["P", "P.A", "P.B", "P.C"])
            code, out, err = run(["--base", d, "--local", "P", "--list", "P"])
            self.assertEqual(code, 0)
            self.assertEqual(out.split(), ["P.lean", "P/A.lean", "P/B.lean", "P/C.lean"])
            # 2 + 2 + 1 lines, and one more for the last line of P/C.lean, which has no newline.
            self.assertIn("4 project modules, 6 lines, ", err)

    def test_crlf_bytes_are_counted_as_stored(self):
        with TemporaryDirectory() as d:
            write(Path(d), "P", "def x := 1\r\n")
            _, _, err = run(["--base", d, "--local", "P", "P"])
            self.assertIn("1 project modules, 1 lines, 12 bytes", err)

    def test_a_missing_module_is_an_error(self):
        with TemporaryDirectory() as d:
            write(Path(d), "P", "import P.Gone\n")
            code, _, _ = run(["--base", d, "--local", "P", "P"])
            self.assertIn("P.Gone is imported", str(code))

    def test_allow_rejects_an_unexpected_root(self):
        with TemporaryDirectory() as d:
            write(Path(d), "P", "import Mathlib\nimport Elsewhere.X\n")
            self.assertEqual(run(["--base", d, "--local", "P", "P"])[0], 0)
            self.assertEqual(run(["--base", d, "--local", "P", "--allow", "Mathlib,Elsewhere", "P"])[0], 0)
            code, _, _ = run(["--base", d, "--local", "P", "--allow", "Mathlib", "P"])
            self.assertIn("unexpected dependency Elsewhere.X", str(code))


class Tracked(unittest.TestCase):
    def repo(self, d: str) -> Path:
        base = Path(d)
        subprocess.run(["git", "init", "-q", d], check=True)
        write(base, "P", "import P.A\n")
        write(base, "P.A", "def a := 1\n")
        return base

    def add(self, d: str) -> None:
        subprocess.run(["git", "-C", d, "add", "-A"], check=True)

    def test_passes_when_tracked_and_reached_agree(self):
        with TemporaryDirectory() as d:
            self.repo(d)
            self.add(d)
            code, _, err = run(["--base", d, "--local", "P", "--tracked", "P"])
            self.assertEqual(code, 0)
            self.assertIn("All 2 tracked project modules are reachable", err)

    def test_a_tracked_file_no_root_imports_fails(self):
        with TemporaryDirectory() as d:
            base = self.repo(d)
            write(base, "P.Orphan", "def o := 1\n")
            self.add(d)
            code, _, err = run(["--base", d, "--local", "P", "--tracked", "P"])
            self.assertEqual(code, 1)
            self.assertIn("P/Orphan.lean is tracked but no root module imports it", err)

    def test_an_imported_file_git_does_not_track_fails(self):
        with TemporaryDirectory() as d:
            base = self.repo(d)
            self.add(d)
            write(base, "P", "import P.A\nimport P.New\n")
            write(base, "P.New", "def n := 1\n")
            code, _, err = run(["--base", d, "--local", "P", "--tracked", "P"])
            self.assertEqual(code, 1)
            self.assertIn("P/New.lean is imported but git does not track it", err)


class Math0Tree(unittest.TestCase):
    def test_every_tracked_math0_module_is_built(self):
        code, _, err = run(["--allow", "Mathlib,FormalConjectures,Lean,Std,Init,Batteries",
                            "--tracked", "Math0"])
        self.assertEqual(code, 0, err)

    def test_statements_are_all_reached_from_their_own_root(self):
        """verify.sh builds statements from Math0/Statements.lean before any result."""
        base = ROOT / "lean"
        seen = C.closure(str(base), ["Math0.Statements"], {"Math0"})
        files = {p.relative_to(base).with_suffix("").as_posix().replace("/", ".")
                 for p in (base / "Math0" / "Statements").rglob("*.lean")}
        self.assertEqual(files - set(seen), set())


if __name__ == "__main__":
    unittest.main()
