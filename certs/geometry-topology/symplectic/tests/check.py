"""Rebuild evidence in fresh directories and compare exact bytes, including stderr."""

import ast
from hashlib import sha256
from pathlib import Path
import resource
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PEAKS = []
MODES = ((), ("-O",), ("-W", "error"), ("-O", "-W", "error"))


def execute(folder, command, data=b"", success=True):
    # wait4 attributes peak RSS to this child and its descendants. Files
    # avoid blocking on a full pipe while waiting for a process to finish.
    with (tempfile.TemporaryFile() as inp, tempfile.TemporaryFile() as out,
          tempfile.TemporaryFile() as err):
        inp.write(data)
        inp.seek(0)
        with subprocess.Popen(command, cwd=folder, stdin=inp, stdout=out, stderr=err) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0)
        err.seek(0)
        result = subprocess.CompletedProcess(command, proc.returncode, out.read(), err.read())
    PEAKS.append(usage.ru_maxrss)
    if usage.ru_maxrss >= 250 * 1024:
        raise RuntimeError(f"peak RSS {usage.ru_maxrss} KiB running {command}")
    if success:
        valid = result.returncode == 0 and not result.stderr
    else:
        valid = result.returncode == 1 and not result.stdout and result.stderr
    if not valid:
        raise RuntimeError(f"{command} failed with {result.returncode}: {result.stderr!r}")
    return result.stdout if success else result.stderr


def same(left, right, context):
    if left != right:
        raise RuntimeError(f"byte mismatch in {context}")


def isolated(folder, mode, data):
    shutil.copy(ROOT / "run.py", folder)
    for child in ("certificates", "symplectic", "tests"):
        shutil.copytree(ROOT / child, folder / child)
    py = [sys.executable, "-I", "-B", *mode]
    cli = [*py, "run.py"]
    emitted = execute(folder, [*cli, "emit"])
    same(data, emitted, "certificate regeneration")
    result = execute(folder, cli)
    for name in ("verify", "sanitize"):
        same(result, execute(folder, [ROOT / "build" / name], emitted), name)
    unit = execute(folder, [*py, "tests/unit.py"])
    invalid = execute(folder, [*cli, "verify", "-"], b"SC1 1\nQ bad 2 0 0 0 0\n", False)
    for name in ("symlink", "missing", "tests"):
        if name == "symlink":
            (folder / name).symlink_to("certificates/examples.sc")
        execute(folder, [*cli, "verify", name], success=False)
    return result, unit, invalid


def main():
    for file in [ROOT / "run.py", *ROOT.glob("symplectic/*.py"), *ROOT.glob("tests/*.py")]:
        for node in ast.walk(ast.parse(file.read_bytes())):
            if isinstance(node, ast.Assert) or (isinstance(node, ast.Constant)
                                                and type(node.value) in (float, complex)):
                raise RuntimeError(f"inexact literal or removable check in {file.name}")
    execute(ROOT, ["make", "-s", "all"])
    print(f"build peak RSS={PEAKS[-1]} KiB", flush=True)
    data = (ROOT / "certificates/examples.sc").read_bytes()
    baseline = None
    for mode in MODES:
        start = len(PEAKS)
        with tempfile.TemporaryDirectory() as temp:
            evidence = isolated(Path(temp), mode, data)
        if baseline is None:
            baseline = evidence
        same(baseline, evidence, mode)
        print(f"replay {' '.join(('-I', '-B', *mode))} sha256={sha256(evidence[0]).hexdigest()}",
              f"peak RSS={max(PEAKS[start:])} KiB", flush=True)
    print(baseline[1].decode().strip(), f"records={baseline[0].count(b'OK ')}",
          f"certificate_sha256={sha256(data).hexdigest()}", flush=True)
    py = [sys.executable, "-I", "-B", "-W", "error"]
    for script, args in (("tamper.py", ["build/verify", "build/sanitize"]), ("mutate.py", [])):
        output = execute(ROOT, [*py, f"tests/{script}", *args])
        print(output.decode().strip(), f"peak RSS={PEAKS[-1]} KiB", flush=True)
    peak = max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, *PEAKS)
    if peak >= 250 * 1024:
        raise RuntimeError(f"peak RSS {peak} KiB")
    print(f"check peak process RSS={peak} KiB")


if __name__ == "__main__":
    main()
