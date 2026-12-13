"""Each verifier with one guard removed must accept exactly its own forgery."""

import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from adversarial import (
    CLEAN, ROOT, c_input, certificate, python_input, replace_once, require,
)


def word(proof):
    return replace_once(CLEAN, b"WORD 1 0 0 1 0\n", b"WORD 1 0 0 1 " + proof + b"\n")


# The oversized prefix is 4*10^18 - 1, still representable in int64_t.
# The determinant -1 reflection recovers the right form via improper equivalence.
EVIDENCE = {
    "replay": word(b"1 S 2"),
    "decimal": word(b"1 T -0"),
    "exponent": word(b"1 S 1000000000000004"),
    "prefix": word(b"6 T 2000000000 S 1 T 2000000000 T -2000000000 S -1 T -2000000000"),
    "proper": replace_once(CLEAN, b"5 16 13 1 0 1 -2 3 1 -2", b"5 16 13 1 0 1 2 3 -1 -2"),
    "action": replace_once(CLEAN, b"7 23 19 1 1 1 -2 3 1 -2", b"7 23 19 1 1 1 1 0 0 1"),
}


def challenge(check, removed=None):
    require(check(CLEAN), f"failed clean control under {removed}")
    for name, data in EVIDENCE.items():
        require(check(data) == (name == removed), f"unexpected {name} verdict under {removed}")


def python_guards():
    challenge(python_input)
    src = (ROOT / "modular_certs/geometry.py").read_text(encoding="utf-8")
    edits = {
        "replay": ("_replay(word, bounded=True) != matrix", "_replay(word, bounded=True) is None"),
        "decimal": ("token != str(value)", "False"),
        "exponent": ("_bounded(e, 10**15)", "_bounded(e, 2**63 - 1)"),
        "prefix": ("bounded and any", "False and any"),
        "proper": ("a * d - b * c != 1", "False"),
        "action": ("transform(source, change) != target", "transform(source, change) is None"),
    }
    original = certificate.verify_geometry
    try:
        for name in EVIDENCE:
            namespace = {}
            mutated = replace_once(src, *edits[name])
            exec(compile(mutated, f"<omit {name}>", "exec"), namespace)
            certificate.verify_geometry = namespace["verify_geometry"]
            challenge(python_input, name)
    finally:
        certificate.verify_geometry = original


def c_source():
    src = (ROOT / "csrc/modular_cert.c").read_text(encoding="utf-8")
    helper = """static bool omit(const char *name)
{
    const char *guard = getenv("OMIT_GUARD");
    return guard && !strcmp(guard, name);
}

"""
    anchor = "static bool read_record(void)"
    src = replace_once(src, anchor, helper + anchor)
    # The conditional expressions preserve all other checks, including parsing.
    edits = {
        "replay": ("!same(value, target)", "false"),
        "decimal": ("(*digits == '0' && (digits != s || digits[1]))", "false"),
        "exponent": ("number(&power, INT64_C(1000000000000000))", "number(&power, INT64_MAX)"),
        "prefix": ("v[i] < -limit || v[i] > limit", "false"),
        "proper": ("proper(*m)", "true"),
        "action": ("!equal_forms(substitute(source, proof), rep)", "false"),
    }
    for name in EVIDENCE:
        expr, disabled = edits[name]
        src = replace_once(src, expr, f'(omit("{name}") ? {disabled} : ({expr}))')
    return src


def c_guards(binary, compiler):
    challenge(lambda data: c_input(binary, data))
    with TemporaryDirectory() as folder:
        main = Path(folder) / "guards.c"
        main.write_text(c_source(), encoding="utf-8")
        mutated = Path(folder) / "guards"
        subprocess.run([*compiler, "-I", ROOT / "csrc", main, "-o", mutated], check=True)
        try:
            for name in (None, *EVIDENCE):
                os.environ["OMIT_GUARD"] = name or ""
                challenge(lambda data: c_input(mutated, data), name)
        finally:
            os.environ.pop("OMIT_GUARD", None)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        python_guards()
    else:
        c_guards(sys.argv[1], sys.argv[2:])
    print(f"killed {len(EVIDENCE)}/{len(EVIDENCE)} guard mutants with matched forgeries")
