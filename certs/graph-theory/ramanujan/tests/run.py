"""Deterministic cross-language replay. Any changed output fails the build."""
import hashlib
import io
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]

import mutants
from ramcert.certificate import verify
from ramcert.examples import corpus


def main(executable):
    tests = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    output = io.StringIO()
    result = unittest.TextTestRunner(stream=output).run(tests)
    if not result.wasSuccessful() or result.skipped or not result.testsRun:
        sys.exit(output.getvalue())
    print("unit tests", result.testsRun)

    expected = {}
    digest = hashlib.sha256()
    for name, g, mode in corpus():
        path = ROOT / "certs" / (name + ".rc")
        data = path.read_bytes()
        if verify(data) != (g, mode):
            raise RuntimeError("graph or mode mismatch " + name)
        mutants.check_c(executable, data, True)
        digest.update(data)
        if name in expected:
            raise RuntimeError("duplicate graph name")
        expected[name] = mode
        verdict = next(row for row in data.splitlines() if row.startswith(b"verdict "))
        if verdict.split()[2:4] != ([b"0"] if name.startswith(("Outside", "Upper", "Lower")) else [b"1"])*2:
            raise RuntimeError("wrong verdict " + name)
    if {p.stem for p in (ROOT / "certs").glob("*.rc")} != expected.keys():
        raise RuntimeError("corpus mismatch")
    print("records", len(expected), "lifts", sum(expected.values()), digest.hexdigest())
    count, isolated = mutants.run(executable)
    print("rejected by both", count, "isolated guard deletions per language", isolated)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
