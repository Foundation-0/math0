"""Paired semantic mutation testing for verify_welch_sic_butson.py.

For each semantic mutation site in the verifier, this suite creates a
"kill" mutant (changes program semantics, must be detected by a
RuntimeError) and a "survive" mutant (semantically equivalent
refactoring, must still pass). This paired design proves the mutation
scorer discriminates real semantic changes from cosmetic ones.

Metrics reported:
- killed: mutants correctly detected as failing
- survived: equivalent mutants correctly passing
- crash_as_kill: mutants that crashed with a Python error instead of
  a clean RuntimeError (must be 0; a crash is not a valid kill)
- wrong_scorer: mutants misclassified relative to expectations (must be 0)

The suite passes (exit 0) only when crash_as_kill=0, wrong_scorer=0,
and every kill mutant is killed while every survive mutant survives.

Must produce identical output under both -I -B and -I -O -B.

Run with: python3 -I -B mutate_welch_sic_butson.py
"""

import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFIER = os.path.join(HERE, "verify_welch_sic_butson.py")


def read_verifier():
    with open(VERIFIER, "r", encoding="utf-8") as f:
        return f.read()


# Each entry: (name, old_string, new_string, expect_kill)
# expect_kill=True:  mutant must fail with RuntimeError (killed)
# expect_kill=False: mutant must still pass (survived, equivalent)
MUTATIONS = [
    # --- Kill mutants: semantic changes that must be detected ---
    (
        "kill_sic_denominator",
        "check(score(v, w) * (d + 1) == norm * norm, (\"SIC\", d, p, q))",
        "check(score(v, w) * (d + 2) == norm * norm, (\"SIC\", d, p, q))",
        True,
    ),
    (
        "kill_zauner_multiplicity_sum",
        "x + y + w == d",
        "x + y + w == d + 1",
        True,
    ),
    (
        "kill_octic_coeff",
        "check(f == [4096, 13312, 20224, 3904, 7504, -488, 316, -26, 1], \"octic\")",
        "check(f == [4096, 13312, 20224, 3904, 7504, -488, 316, -26, 2], \"octic\")",
        True,
    ),
    (
        "kill_noncube_prime",
        "power(23, 3) % 79 == 1",
        "power(23, 3) % 79 == 2",
        True,
    ),
    (
        "kill_schmidt_rank",
        "check(ranks() == (201, 134), \"Schmidt ranks\")",
        "check(ranks() == (201, 135), \"Schmidt ranks\")",
        True,
    ),
    (
        "kill_tao_histogram",
        "check(hist == [0, 360, 180, 360, 0, 720, 1125, 720, 360, 180, 0], \"pair histogram\")",
        "check(hist == [0, 360, 180, 360, 0, 720, 1125, 720, 360, 180, 1], \"pair histogram\")",
        True,
    ),
    (
        "kill_butson_count",
        "len(rows) == 30 and len(solutions) == 12 and solutions == orbit",
        "len(rows) == 30 and len(solutions) == 13 and solutions == orbit",
        True,
    ),
    (
        "kill_welch_floor",
        "check(F(d * d - d, d * (d * d - 1)) == F(1, d + 1), \"Welch\")",
        "check(F(d * d - d, d * (d * d - 1)) == F(1, d + 2), \"Welch\")",
        True,
    ),
    (
        "kill_moment_bound",
        "F(2 * n * n, d * (d + 1))",
        "F(2 * n * n, d * (d + 2))",
        True,
    ),
    (
        "kill_crt_labels",
        "check(len(labels) == 36, \"CRT\")",
        "check(len(labels) == 35, \"CRT\")",
        True,
    ),
    # --- Survive mutants: semantically equivalent, must still pass ---
    (
        "survive_range_explicit",
        "for p in range(d):\n        for q in range(d):\n            if p or q:",
        "for p in range(0, d):\n        for q in range(0, d):\n            if p or q:",
        False,
    ),
    (
        "survive_comment_add",
        "def check(cond, label):",
        "# Verification helper\ndef check(cond, label):",
        False,
    ),
    (
        "survive_var_rename",
        "    v = 1\n    for _ in range(n):\n        v = v * a\n    return v",
        "    result = 1\n    for _ in range(n):\n        result = result * a\n    return result",
        False,
    ),
    (
        "survive_paren_add",
        "return ((a * c - b * d) % 11, (a * d + b * c) % 11)",
        "return (((a * c) - (b * d)) % 11, ((a * d) + (b * c)) % 11)",
        False,
    ),
    (
        "survive_empty_line",
        "def main():\n    auxiliaries()",
        "def main():\n\n    auxiliaries()",
        False,
    ),
]


def run_mutant(source, mutation_name):
    """Write mutated source to a temp file and run it. Returns (returncode, stderr, stdout)."""
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".py", delete=False, encoding="utf-8"
    ) as f:
        f.write(source)
        tmp_path = f.name
    try:
        proc = subprocess.run(
            [sys.executable, "-I", "-B", tmp_path],
            capture_output=True,
            text=True,
            timeout=120,
        )
        return proc.returncode, proc.stderr, proc.stdout
    finally:
        os.unlink(tmp_path)


def classify_result(returncode, stderr, stdout):
    """Classify a mutant run result.

    Returns one of: "killed" (RuntimeError), "survived" (exit 0),
    "crashed" (Python error / non-RuntimeError failure).
    """
    if returncode == 0:
        if "PASS" in stdout:
            return "survived"
        return "crashed"  # exit 0 but no PASS is suspicious
    # Non-zero exit. Check if it's a clean RuntimeError from check()
    if "RuntimeError" in stderr and "Traceback" in stderr:
        # Verify it's our check() raising, not an unrelated error
        lines = stderr.strip().splitlines()
        last = lines[-1] if lines else ""
        if last.startswith("RuntimeError:"):
            return "killed"
    return "crashed"


def main():
    source = read_verifier()

    killed = 0
    survived = 0
    crash_as_kill = 0
    wrong_scorer = 0
    total = len(MUTATIONS)

    for name, old, new, expect_kill in MUTATIONS:
        if old not in source:
            print(f"MUTATION-SITE-MISSING {name}")
            wrong_scorer += 1
            continue
        if source.count(old) != 1:
            print(f"MUTATION-SITE-AMBIGUOUS {name} count={source.count(old)}")
            wrong_scorer += 1
            continue

        mutated = source.replace(old, new, 1)
        rc, stderr, stdout = run_mutant(mutated, name)
        result = classify_result(rc, stderr, stdout)

        if result == "crashed":
            crash_as_kill += 1
            print(f"CRASH {name}")
            continue

        if expect_kill:
            if result == "killed":
                killed += 1
                print(f"KILLED {name}")
            else:
                wrong_scorer += 1
                print(f"WRONG-SCORER {name} expected=kill got={result}")
        else:
            if result == "survived":
                survived += 1
                print(f"SURVIVED {name}")
            else:
                wrong_scorer += 1
                print(f"WRONG-SCORER {name} expected=survive got={result}")

    print(f"MUTATION total={total} killed={killed} survived={survived} "
          f"crash_as_kill={crash_as_kill} wrong_scorer={wrong_scorer}")

    ok = (crash_as_kill == 0 and wrong_scorer == 0
          and killed + survived == total)
    if ok:
        print("MUTATION PASS")
        return 0
    print("MUTATION FAIL")
    return 1


if __name__ == "__main__":
    sys.exit(main())
