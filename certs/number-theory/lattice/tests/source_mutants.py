"""Test matched source mutations on the original, valid witness.

--build DIR creates two C binaries from an instrumented temporary tree.
Passing either binary runs its control and every mutation alongside a
temporary Python package. The selector is absent from production code.
"""

import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SELECTOR = "LATTICE_MUTANT"


def cases():
    """Each tuple identifies the operation, family, index and operand."""
    for n in (2, 4, 8, 24):
        for i in range(n):
            yield ("basis", n, i, 2)
    for name in ("E4", "E6", "Delta"):
        for i in range(6):
            for delta in (-1, 1):
                yield (name, 0, i, delta)
    for n, degree in ((8, 6), (24, 10)):
        for i in range(degree + 1):
            for delta in (-1, 1):
                yield ("gegenbauer", n, i, delta)
    for i in range(12):
        yield ("golay", 24, i, 1 << 23)


def patch(path, old, new):
    source = path.read_text(encoding="utf-8")
    if source.count(old) != 1:
        raise RuntimeError(f"expected one mutation site in {path.name} for {old!r}")
    path.write_text(source.replace(old, new), encoding="utf-8")


def instrument_python(root):
    package = root / "lattice_certs"
    shutil.copytree(ROOT / package.name, package, ignore=shutil.ignore_patterns("__pycache__"))
    patch(package / "lattices.py",
          "claims == list(witnesses[36:41]) == [3, 4, 4, 1, 1]",
          'claims == [3, 4, 4, 1, 1] and (claims == list(witnesses[36:41])'
          ' or perturb("omit-det", 8, 0))')
    patch(package / "harmonics.py", "or gcd(num, den) != 1:",
          'or (gcd(num, den) != 1 and not perturb("omit-gcd", d, len(coeff))):')
    patch(package / "lattices.py", "        matrix = gram(rows, scale)", """
        for i in range(len(rows)):
            factor = perturb("basis", len(rows), i)
            if factor:
                rows[i] = [x * factor for x in rows[i]]
        matrix = gram(rows, scale)""")
    patch(package / "lattices.py", "        words.update({row ^ w for w in words})", """
        row ^= perturb("golay", 24, i)
        words.update({row ^ w for w in words})""")
    patch(package / "modular.py", "    cube = product(product(e4, e4), e4)", """
    for name, values in (("E4", e4), ("E6", e6), ("Delta", delta)):
        for i in range(WIDTH):
            values[i] += perturb(name, 0, i)
    cube = product(product(e4, e4), e4)""")
    patch(package / "harmonics.py", "    return rows", """
    for k, row in enumerate(rows):
        row[k] += perturb("gegenbauer", dimension, k)
    return rows""")


C_SELECTOR = r"""
static int perturb(const char *site, int n, int i)
{
    const char *id = getenv("LATTICE_MUTANT");
    char name[16];
    int family, index, operand;
    if (id && sscanf(id, "%15s %d %d %d", name, &family, &index, &operand) == 4
        && !strcmp(site, name) && family == n && index == i) {
        fprintf(stderr, "mutate %s\n", id);
        return operand;
    }
    return 0;
}
"""


def build(root):
    root.mkdir(parents=True, exist_ok=True)
    if any(root.iterdir()):
        raise ValueError("use an empty build directory")
    src = root / "csrc"
    shutil.copytree(ROOT / src.name, src)
    shutil.copyfile(ROOT / "Makefile", root / "Makefile")
    main, header = src / "lattice_cert.c", src / "lattices.h"
    patch(main, '#include "lattices.h"', C_SELECTOR + '#include "lattices.h"')
    patch(header, "CHECK(det == witnesses[n == 4 ? 38 : 39]);",
          'CHECK(det == witnesses[n == 4 ? 38 : 39] || perturb("omit-det", n, 0));')
    patch(main, "CHECK(gcd64(a, b) == 1);",
          'CHECK(gcd64(a, b) == 1 || perturb("omit-gcd", d, k));')
    patch(header, "certify_gram(const int b", "certify_gram(int b")
    patch(header, "    i128 a[24][48] = {{0}};", """
    for (int i = 0; i < n; ++i) {
        int factor = perturb("basis", n, i);
        if (factor)
            for (int j = 0; j < width; ++j)
                b[i][j] *= factor;
    }
    i128 a[24][48] = {{0}};""")
    patch(header, """    for (int i = 0; i < 12; ++i)
        for (int j = 0; j < 1 << i; ++j)
            words[j + (1 << i)] = words[j] ^ (unsigned)witnesses[i];""", """
    for (int i = 0; i < 12; ++i) {
        unsigned row = (unsigned)witnesses[i] ^ (unsigned)perturb("golay", 24, i);
        for (int j = 0; j < 1 << i; ++j)
            words[j + (1 << i)] = words[j] ^ row;
    }""")
    patch(main, "        i128 cube = 0, square = 0;", """
        a[n] += perturb("E4", 0, n);
        b[n] += perturb("E6", 0, n);
        tau[n] += perturb("Delta", 0, n);
        i128 cube = 0, square = 0;""")
    patch(main, "            poly[i] += scaled * (j % 2 ? -term : term);", """
            if (j == 0)
                term += perturb("gegenbauer", d, k);
            poly[i] += scaled * (j % 2 ? -term : term);""")
    subprocess.run(["make", "-C", str(root), "all", "build/checked"], check=True)


def native(binary, witness, selector=None):
    env = os.environ.copy()
    env.pop(SELECTOR, None)
    if selector:
        env[SELECTOR] = selector
    return subprocess.run([binary, "-"], input=witness, capture_output=True, env=env)


def reasons(site, n):
    """Require rejection by the corresponding mathematical checks."""
    if site == "basis":
        # At ranks 8 and 24 a doubled row already makes the pairing
        # singular mod two, before the determinant comparison.
        failure = {2: b"det == 3", 4: b"index * index == det", 8: b"p < n", 24: b"p < n"}
        return ("wrong Gram determinant",), failure[n]
    if site == "golay":
        return ("missing all-ones word", "wrong Golay weight distribution"), b"in_golay(w)"
    if site == "gegenbauer":
        return ("positive at a contact angle", "factorization remainder"), b"poly[j] * product"
    return ("discriminant identity",), b"cube - square == 1728"


def compare(binary, root):
    instrument_python(root)
    sys.path.insert(0, str(root))
    from lattice_certs import harmonics, lattices, modular
    from lattice_certs.certificate import decode, encode, summary, verify

    target = None
    hits = []

    def perturb(site, n, i):
        if target and target[:3] == (site, n, i):
            hits.append(target)
            return target[3]
        return 0

    for module in (lattices, modular, harmonics):
        if not Path(module.__file__).is_relative_to(root):
            raise RuntimeError("mutation test did not load the temporary package")
        module.perturb = perturb

    witness = (ROOT / "certificates/witness.txt").read_bytes()
    control = native(binary, witness)
    reference = (summary(verify(witness)) + "\n").encode()
    if control.returncode or control.stderr or control.stdout != reference:
        raise RuntimeError(f"instrumented control failed: {control!r}")

    corpus = list(cases())
    if len(corpus) != len(set(corpus)) or len(corpus) != 122:
        raise RuntimeError("unexpected source mutation coverage")
    digest = hashlib.sha256()
    for target in corpus:
        selector = " ".join(map(str, target))
        digest.update((selector + "\n").encode())
        py_reasons, c_reason = reasons(*target[:2])
        hits.clear()
        try:
            verify(witness)
        except ValueError as error:
            if hits != [target] or str(error) not in py_reasons:
                raise RuntimeError(f"unexpected Python result for {target}") from error
        else:
            raise RuntimeError(f"Python survivor {target}")
        result = native(binary, witness, selector)
        lines = result.stderr.splitlines()
        # A crash, sanitizer diagnostic or wrong activation can never count.
        if (result.returncode != 1 or result.stdout or len(lines) != 2
                or lines[0] != f"mutate {selector}".encode()
                or not lines[1].startswith(b"reject: ") or c_reason not in lines[1]):
            raise RuntimeError(f"unexpected C result for {target}: {result!r}")
    # Guard isolation. In each case a single missing check must let a
    # known bad input pass. The production refusal suite would then fail.
    for omission in (("omit-det", 8, 0, 1), ("omit-gcd", 8, 1, 1)):
        rows = decode(witness)
        if omission[0] == "omit-det":
            rows[2][3] = 2
        else:
            rows[8][2:4] = [8, 6]  # 4/3 without cancellation
        raw = encode(rows)
        target = None
        try:
            verify(raw)
        except ValueError:
            pass
        else:
            raise RuntimeError("ineffective Python guard")
        before = native(binary, raw)
        if before.returncode != 1 or before.stdout or not before.stderr.startswith(b"reject: "):
            raise RuntimeError(f"ineffective C guard: {before!r}")
        hits.clear()
        target = omission
        if (summary(verify(raw)) + "\n").encode() != reference or hits != [target]:
            raise RuntimeError(f"Python deletion failed to isolate {omission}")
        selector = " ".join(map(str, target))
        after = native(binary, raw, selector)
        if (after.returncode or after.stdout != reference
                or after.stderr != f"mutate {selector}\n".encode()):
            raise RuntimeError(f"C deletion failed to isolate {omission}: {after!r}")
    print("Two isolated guard deletions exposed by negative controls.")
    print(f"source mutants: Python {len(corpus)}/{len(corpus)}, "
          f"C {len(corpus)}/{len(corpus)}, sha256 {digest.hexdigest()}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--build", type=Path, metavar="DIR")
    action.add_argument("binary", nargs="?", type=Path)
    args = parser.parse_args()
    if args.build:
        build(args.build.resolve())
    else:
        with tempfile.TemporaryDirectory() as directory:
            compare(args.binary.resolve(), Path(directory))


if __name__ == "__main__":
    main()
