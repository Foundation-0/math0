"""Full offline validation in one interpreter mode."""

import hashlib
import io
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

from transport_certs import Invalid, verify
from transport_certs.generate import examples
from .controls import controls
from .mutations import mutations
from .source_mutants import run as source_mutations

ROOT = Path(__file__).resolve().parents[1]
MODES = {
    "release": ["-O3"],
    "sanitize": [
        "-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
        "-fno-omit-frame-pointer", "-fno-pie", "-no-pie",
    ],
}


def compile_c(source, binary, mode):
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-Wall", "-Wextra", "-Werror",
                    *MODES[mode], source, "-o", binary], check=True)


def differential(directory, docs, binaries):
    expected = bytearray()
    paths = []
    for name, data in docs.items():
        path = directory / (name + ".ot")
        path.write_bytes(data)
        expected.extend((verify(data) + "\n").encode("ascii"))
        paths.append(path)
    for binary in binaries.values():
        result = subprocess.run([binary, *paths], capture_output=True)
        if result.returncode or result.stderr or result.stdout != expected:
            raise RuntimeError(f"positive parity failed: {result!r}")
    return hashlib.sha256(expected).hexdigest()


def negative(directory, docs, binaries):
    path = directory / "invalid.ot"
    names, payloads = set(), set()
    digest = hashlib.sha256()
    for name, data in mutations(docs):
        if name in names or data in payloads or data in docs.values():
            raise RuntimeError(f"duplicate mutation {name}")
        names.add(name)
        payloads.add(data)
        digest.update(data)
        try:
            verify(data)
        except Invalid:
            pass
        else:
            raise RuntimeError(f"Python accepted {name}")
        path.write_bytes(data)
        for binary in binaries.values():
            result = subprocess.run([binary, path], capture_output=True)
            # A crash, a sanitizer report or a file error is never a kill.
            if (result.returncode != 1 or result.stdout
                    or not result.stderr.startswith(os.fsencode(path) + b": ")
                    or result.stderr.count(b"\n") != 1
                    or b"Sanitizer" in result.stderr or b"runtime error" in result.stderr):
                raise RuntimeError(f"expected clean rejection of {name}: {result!r}")
    if len(names) < 295:
        raise RuntimeError("certificate mutation coverage regressed")
    return len(names), digest.hexdigest()


def check():
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"), top_level_dir=str(ROOT))
    log = io.StringIO()
    result = unittest.TextTestRunner(stream=log).run(suite)
    if not result.wasSuccessful() or result.skipped or result.testsRun < 14:
        raise RuntimeError("unit tests failed or skipped\n" + log.getvalue())
    print(f"unit tests {result.testsRun} passed, zero skipped")
    docs = examples()
    shipped = {p.stem: p.read_bytes() for p in (ROOT / "certificates").glob("*.ot")}
    if docs != shipped:
        raise RuntimeError("reconstructed certificates differ from the published files")
    for name, data in docs.items():
        print(name, hashlib.sha256(data).hexdigest(), verify(data))
    positives = dict(controls(docs))
    with tempfile.TemporaryDirectory() as work:
        directory = Path(work)
        binaries = {mode: directory / mode for mode in MODES}
        for mode, binary in binaries.items():
            compile_c(ROOT / "csrc" / "transport_cert.c", binary, mode)
        digest = differential(directory, docs | positives, binaries)
        print(f"parity {len(docs)} examples + {len(positives)} controls, output sha256 {digest}")
        killed, digest = negative(directory, docs, binaries)
        print(f"corrupted documents {killed}/{killed} rejected in all three, sha256 {digest}")
        scratch = directory / "source"
        scratch.mkdir()
        count = source_mutations(scratch, binaries, compile_c)
        print(f"source mutants {count}/{count} killed in each of Python, C -O3, C ASan/UBSan")
