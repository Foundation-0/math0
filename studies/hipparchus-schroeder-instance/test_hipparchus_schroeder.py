#!/usr/bin/env python3
"""Known-answer checks and must-fail controls for hipparchus_schroeder_verify.py.

Prints nothing and exits 0 when every check passes. Any failure prints one line per failed
check to stderr and exits 1. No bare assert statements, so the checks stay active under -O.

    python3 -I -B test_hipparchus_schroeder.py
    python3 -I -O -B test_hipparchus_schroeder.py
    python3 -I -B -W error test_hipparchus_schroeder.py
"""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFIER_NAME = "hipparchus_schroeder_verify.py"
VERIFIER = os.path.join(HERE, VERIFIER_NAME)
CERT = os.path.join(HERE, "hipparchus_schroeder_certificate.json")

_spec = importlib.util.spec_from_file_location("hipparchus_schroeder_verify", VERIFIER)
mod = importlib.util.module_from_spec(_spec)
sys.modules["hipparchus_schroeder_verify"] = mod
_spec.loader.exec_module(mod)

FAILURES: list[str] = []


def check(cond: bool, label: str) -> None:
    if cond is not True:
        FAILURES.append(label)


def must_fail(label: str, fn) -> None:
    """The call must raise VerificationError; anything else is a failed control."""
    try:
        fn()
    except mod.VerificationError:
        return
    except Exception as exc:  # a crash is not a refusal
        FAILURES.append(f"{label}: raised {type(exc).__name__} instead of VerificationError")
        return
    FAILURES.append(f"{label}: accepted a broken input")


def with_patch(name: str, value, fn):
    def run_patched():
        old = getattr(mod, name)
        setattr(mod, name, value)
        try:
            fn()
        finally:
            setattr(mod, name, old)
    return run_patched


def known_answers() -> None:
    # The objects of results/oeis-a281000, against values written out by hand.
    check([mod.narayana(4, j) for j in range(1, 5)] == [1, 6, 6, 1], "Narayana row 4")
    check([mod.schroeder_by_narayana(n) for n in range(0, 6)] == [1, 1, 3, 11, 45, 197], "A001003 first six terms")
    check(mod.schroeder_by_recurrence(6) == [1, 1, 3, 11, 45, 197], "recurrence first six terms")
    rows = [[mod.triangle_t(n, k) for k in range(0, n + 1)] for n in range(0, 5)]
    check(rows == [[1], [3, 1], [10, 10, 1], [35, 70, 21, 1], [126, 420, 252, 36, 1]],
          "A281000 rows 0 to 4, as listed in OEIS")
    check(mod.triangle_t(2, 3) == 0 and mod.triangle_t(0, 1) == 0, "A281000 is zero above the diagonal")
    check([mod.antidiagonal_sum(n) for n in range(0, 4)] == [1, 3, 11, 45], "antidiagonal sums 0 to 3")
    check(mod.antidiagonal_sum(8) == 24310 + 60060 + 18018 + 660 + 1, "antidiagonal sum 8, term by term")
    check(mod.antidiagonal_sum(8) == 103049, "antidiagonal sum 8")
    # Enumeration.
    check(list(mod.compositions(4, 2)) == [(1, 3), (2, 2), (3, 1)], "compositions of 4 into 2 parts")
    check(sum(1 for _ in mod.compositions(10, 3)) == 36, "compositions of 10 into 3 parts")
    table = mod.list_bracketings(4)
    leaf = mod.LEAF
    check(table[2] == [(leaf, leaf)], "one bracketing of two letters")
    check(set(table[3]) == {(leaf, leaf, leaf), (leaf, (leaf, leaf)), ((leaf, leaf), leaf)},
          "three bracketings of three letters")
    check(len(table[4]) == 11 and len(set(table[4])) == 11, "eleven bracketings of four letters")
    check(all(mod.leaf_count(tree) == 4 for tree in table[4]), "each has four letters")
    check(mod.bracketings_by_forest_count(6) == [0, 1, 1, 3, 11, 45, 197], "forest count to six letters")
    check([mod.kirkman_cayley(6, k) for k in range(0, 4)] == [1, 9, 21, 14], "dissections of a hexagon")
    check([mod.kirkman_cayley(5, k) for k in range(0, 3)] == [1, 5, 5], "dissections of a pentagon")
    check(mod.catalan(9) == 4862 and mod.catalan(3) == 5, "Catalan numbers")
    # The second number.
    check(mod.first_group_size(((leaf, leaf), leaf)) == 2, "first group of ((a b) c)")
    check(mod.first_group_size((leaf, leaf, leaf)) == 3, "first group of (a b c)")
    check(mod.first_group_size((((leaf, leaf, leaf), leaf), leaf)) == 3, "first group, two levels down")
    check(mod.leaf_count(((leaf, leaf), (leaf, leaf, leaf))) == 5, "letter count")
    check(mod.group_count(((leaf, leaf), (leaf, leaf, leaf))) == 3 and mod.group_count(leaf) == 0, "group count")
    whole, first = mod.unbracketed_readings(3)
    check(whole == (leaf, (leaf, leaf, leaf)) and first == ((leaf, leaf), leaf, leaf), "two readings of NOT a b c")
    check(mod.beginning_constituents_total(1, [0, 1, 1, 3]) == 1, "beginning constituents, one letter")
    check(mod.beginning_constituents_total(2, [0, 1, 1, 3]) == 2, "beginning constituents, two letters")
    check(mod.beginning_constituents_total(3, [0, 1, 1, 3, 11]) == 7, "beginning constituents, three letters")
    check(mod.one_letter_neighbours(100) == {200, 300, 400, 500, 600, 700, 800, 900}, "neighbours of 100")
    near = mod.one_letter_neighbours(52)
    check(len(near) == 16 and 54 in near and 12 in near and 50 not in near and 2 not in near, "neighbours of 52")
    check(310954 in mod.one_letter_neighbours(310952) and 310950 not in mod.one_letter_neighbours(310952),
          "the model is one letter from the transmitted number; a zero is not a letter")
    check(mod.exact_quotient(12, 4, "x") == 3, "exact quotient")
    must_fail("inexact quotient", lambda: mod.exact_quotient(13, 4, "x"))
    must_fail("req refuses a truthy non-True value", lambda: mod.req(1, "x"))
    # The two results.
    first_result = mod.check_instance()
    check(first_result["instance_value"] == 103049 and first_result["instance_index_n"] == 8, "instance value and index")
    check(first_result["instance_terms"] == [24310, 60060, 18018, 660, 1], "instance terms")
    check(len(first_result["counts_agreeing"]) == 6, "six counts agree")
    second_result = mod.check_second_number()
    check(second_result["model_value"] == 310954 and second_result["model_minus_transmitted"] == 2, "model and gap")
    check(second_result["explicit_counts_for_1_to_10_letters"][:4] == [1, 2, 7, 28], "explicit counts, small cases")
    check(second_result["bracketings_visited_at_ten_letters"] == 518859, "every eleven-letter bracketing visited")
    check(second_result["verdict"] == "open: neither candidate is certified", "verdict stays open")


def must_fail_controls() -> None:
    inst = mod.check_instance
    second = mod.check_second_number
    must_fail("first number off by one", with_patch("TRANSMITTED_FIRST", 103050, inst))
    must_fail("first number set to the next Schroeder number", with_patch("TRANSMITTED_FIRST", 518859, inst))
    must_fail("first number set to its printed variant", with_patch("TRANSMITTED_FIRST", 101049, inst))
    must_fail("instance index one too small", with_patch("INSTANCE_INDEX", 7, inst))
    must_fail("instance index one too large", with_patch("INSTANCE_INDEX", 9, inst))
    must_fail("nine letters", with_patch("LETTERS", 9, inst))
    must_fail("eleven letters", with_patch("LETTERS", 11, inst))
    must_fail("triangle without its division",
              with_patch("triangle_t", lambda n, k: 0 if k > n else mod.comb(2 * n + 1, 2 * k + 1) * mod.comb(2 * n - 2 * k, n - k), inst))
    real_t = mod.triangle_t
    must_fail("triangle wrong in one entry",
              with_patch("triangle_t", lambda n, k: real_t(n, k) + (1 if (n, k) == (4, 4) else 0), inst))
    real_n = mod.narayana
    must_fail("Narayana triangle wrong in one entry",
              with_patch("narayana", lambda n, j: real_n(n, j) + (1 if (n, j) == (9, 5) else 0), inst))
    must_fail("explicit list with one bracketing dropped",
              with_patch("list_bracketings", lambda m: {k: v[:-1] if k == 10 else v for k, v in _real_lists(m).items()}, inst))
    must_fail("explicit list with one bracketing repeated",
              with_patch("list_bracketings", lambda m: {k: v + v[:1] if k == 10 else v for k, v in _real_lists(m).items()}, inst))
    must_fail("second number equal to the model", with_patch("TRANSMITTED_SECOND", 310954, second))
    must_fail("second number one short of the model", with_patch("TRANSMITTED_SECOND", 310953, second))
    must_fail("second number four short of the model", with_patch("TRANSMITTED_SECOND", 310950, second))
    must_fail("variant of the first number two letters away", with_patch("TRANSMITTED_FIRST_VARIANT", 101059, second))
    must_fail("variant of the first number differing in a zero", with_patch("TRANSMITTED_FIRST_VARIANT", 113049, second))
    must_fail("negation rule that accepts every bracketing", with_patch("first_group_size", lambda tree: 2, second))
    must_fail("negation rule that asks for three members",
              with_patch("first_group_size", lambda tree: 2 if _real_first(tree) == 3 else 0, second))
    must_fail("numeral model in which a zero can be replaced",
              with_patch("one_letter_neighbours", lambda v: _real_near(v) | {v + 1000}, second))
    must_fail("the same reading counted twice",
              with_patch("unbracketed_readings", lambda m: (_real_readings(m)[0], _real_readings(m)[0]), second))
    must_fail("a reading that the model does not count",
              with_patch("unbracketed_readings",
                         lambda m: (_real_readings(m)[0], (mod.LEAF, mod.LEAF) + ((mod.LEAF,) * (m - 1),)), second))
    must_fail("float in the certificate", lambda: mod.no_floats({"a": [1, {"b": float(1)}]}))
    must_fail("non-string key in the certificate", lambda: mod.no_floats({1: 2}))


_real_lists = mod.list_bracketings
_real_first = mod.first_group_size
_real_near = mod.one_letter_neighbours
_real_readings = mod.unbracketed_readings


def run(args: list[str], cwd: str) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, "-I", "-B"] + args, cwd=cwd, capture_output=True, text=True, timeout=600)


def certificate_controls() -> None:
    cert = mod.build_certificate()
    check(mod.canonical(cert) == mod.canonical(mod.build_certificate()), "certificate is deterministic")
    with open(CERT, "rb") as fh:
        on_disk = fh.read()
    check(on_disk == mod.canonical(cert), "committed certificate matches recomputation")
    check(on_disk.endswith(b"\n") and on_disk.count(b"\n") == 1 and b"\r" not in on_disk, "one LF-terminated line")
    check(hashlib.sha256(mod.canonical(cert["payload"])).hexdigest() == cert["payload_sha256"], "payload hash")
    check(cert["payload"]["attributions_checked_by_this_program"] is False, "attributions are not claimed as checked")
    check(cert["payload"]["claim_label"] == "KNOWN (N0), re-verified", "claim label")
    tmp = tempfile.mkdtemp(prefix="hipparchus-schroeder-test-")
    try:
        shutil.copyfile(VERIFIER, os.path.join(tmp, VERIFIER_NAME))
        res = run([VERIFIER_NAME, "--check"], tmp)
        check(res.returncode == 1 and res.stderr.startswith("FAIL HIPPARCHUS_SCHROEDER") and res.stdout == "",
              "missing certificate is refused")
        with open(CERT, "r", encoding="ascii") as fh:
            data = json.load(fh)
        data["payload"]["checks"]["second_number"]["model_minus_transmitted"] = 0
        with open(os.path.join(tmp, mod.CERT_NAME), "wb") as fh:
            fh.write(mod.canonical(data))
        res = run([VERIFIER_NAME, "--check"], tmp)
        check(res.returncode == 1 and "FAIL" in res.stderr and res.stdout == "", "edited value is refused")
        data["payload_sha256"] = hashlib.sha256(mod.canonical(data["payload"])).hexdigest()
        with open(os.path.join(tmp, mod.CERT_NAME), "wb") as fh:
            fh.write(mod.canonical(data))
        res = run([VERIFIER_NAME, "--check"], tmp)
        check(res.returncode == 1 and "FAIL" in res.stderr, "re-hashed forgery is refused")
        with open(os.path.join(tmp, mod.CERT_NAME), "wb") as fh:
            fh.write(mod.canonical(cert) + b"\n")
        res = run([VERIFIER_NAME, "--check"], tmp)
        check(res.returncode == 1, "extra trailing newline is refused")
        shutil.copyfile(CERT, os.path.join(tmp, mod.CERT_NAME))
        res = run([VERIFIER_NAME, "--check"], tmp)
        check(res.returncode == 0 and res.stdout.startswith("PASS HIPPARCHUS_SCHROEDER checks=2 ") and res.stderr == "",
              "true certificate is accepted")
        res_default = run([VERIFIER_NAME], tmp)
        check(res_default.returncode == 0 and res_default.stdout == res.stdout, "no flag means --check")
        res = run([VERIFIER_NAME, "--json"], tmp)
        check(res.returncode == 0 and res.stdout.encode("ascii") == on_disk, "--json prints the certificate")
        res = run([VERIFIER_NAME, "--nonsense"], tmp)
        check(res.returncode == 2 and res.stdout == "", "unknown flag is refused")
        res = run([VERIFIER_NAME, "--check", "--json"], tmp)
        check(res.returncode == 2, "two flags are refused")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def hygiene() -> None:
    for name in sorted(os.listdir(HERE)):
        path = os.path.join(HERE, name)
        if not os.path.isfile(path):
            continue
        with open(path, "rb") as fh:
            raw = fh.read()
        check(b"\r" not in raw, f"hygiene: no CR bytes in {name}")
        if name.endswith(".py"):
            tree = ast.parse(raw.decode("utf-8"), filename=name)
            for node in ast.walk(tree):
                check(not isinstance(node, ast.Assert), f"hygiene: no bare assert in {name}")
                check(not (isinstance(node, ast.Constant) and isinstance(node.value, float)),
                      f"hygiene: no float literal in {name}")
                check(not isinstance(node, (ast.Div, ast.Pow)), f"hygiene: no true division or power in {name}")


def main() -> int:
    known_answers()
    must_fail_controls()
    certificate_controls()
    hygiene()
    for line in FAILURES:
        sys.stderr.write(f"FAIL {line}\n")
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
