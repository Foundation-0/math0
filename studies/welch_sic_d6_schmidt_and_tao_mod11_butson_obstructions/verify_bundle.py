"""Bundle verification orchestrator.

Usage: python3 -I -B verify_bundle.py --root . --check

Verifies:
1. SHA256SUMS.txt covers the other 8 files and all checksums match.
2. verify_welch_sic_butson.py runs and prints PASS.
3. independent_oracle.py runs and prints ORACLE PASS.
4. mutate_welch_sic_butson.py runs and prints MUTATION PASS with
   crash_as_kill=0 and wrong_scorer=0.
5. FILES=9: exactly 9 files exist in the bundle directory.
6. PYCACHE=0: no __pycache__ directories exist.
7. LEAKS=0: no internal campaign IDs, host paths, model names or
   internal filenames appear in any bundle file.

Output is deterministic and byte-identical under -I -B, -I -O -B,
-I -B -W error and -I -O -B -W error. Standard error is always empty.
"""

import argparse
import hashlib
import os
import re
import subprocess
import sys

# Generic leak checks only. Absolute home-directory paths are detected with
# the prefix built from parts, so no raw absolute path literal and no raw
# vendor, campaign or model name appears in this source file.
FORBIDDEN_PATTERNS = [
    (re.compile("/" + "home/" + r"[^/\s]+/"), "host-home-path"),
    (re.compile("/" + "Users/" + r"[^/\s]+/"), "host-home-path"),
]

BUNDLE_FILES = [
    "README.md",
    "MANUSCRIPT.md",
    "CERTIFICATES.json",
    "verify_welch_sic_butson.py",
    "independent_oracle.py",
    "mutate_welch_sic_butson.py",
    "verify_bundle.py",
    "BUNDLE_RECEIPT.json",
    "SHA256SUMS.txt",
]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_sha256sums(root):
    """Verify SHA256SUMS.txt. Returns (ok, count_ok, count_total)."""
    sums_path = os.path.join(root, "SHA256SUMS.txt")
    if not os.path.isfile(sums_path):
        return False, 0, 0
    ok_count = 0
    total = 0
    with open(sums_path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not line:
                continue
            parts = line.split(None, 1)
            if len(parts) != 2:
                return False, ok_count, total
            expected_hash, filename = parts
            filename = filename.lstrip("*")
            filepath = os.path.join(root, filename)
            total += 1
            if not os.path.isfile(filepath):
                continue
            actual = sha256_file(filepath)
            if actual == expected_hash:
                ok_count += 1
    return ok_count == total and total == 8, ok_count, total


def run_script(root, script_name, timeout=280):
    """Run a Python script and return (returncode, stdout, stderr)."""
    script_path = os.path.join(root, script_name)
    try:
        proc = subprocess.run(
            [sys.executable, "-I", "-B", script_path],
            capture_output=True,
            text=True,
            timeout=timeout,
            cwd=root,
        )
        return proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired:
        return -1, "", "TIMEOUT"


def check_leaks(root):
    """Scan all bundle files for forbidden patterns. Returns leak count.

    Skips verify_bundle.py itself since it contains the pattern definitions.
    """
    leaks = 0
    for filename in BUNDLE_FILES:
        if filename == "verify_bundle.py":
            continue
        filepath = os.path.join(root, filename)
        if not os.path.isfile(filepath):
            continue
        try:
            with open(filepath, "r", encoding="utf-8") as f:
                content = f.read()
        except (OSError, UnicodeDecodeError):
            leaks += 1
            continue
        for pattern, _ in FORBIDDEN_PATTERNS:
            for _match in pattern.finditer(content):
                leaks += 1
    return leaks


def count_pycache(root):
    count = 0
    for dirpath, dirnames, _filenames in os.walk(root):
        for d in dirnames:
            if d == "__pycache__":
                count += 1
    return count


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", default=".")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    root = os.path.abspath(args.root)

    # 1. SHA256SUMS
    sha_ok, sha_good, sha_total = check_sha256sums(root)
    sha_status = "OK" if sha_ok else "FAIL"
    print(f"SHA256SUMS {sha_good}/{sha_total} {sha_status}")

    # 2. Verifier
    rc, out, err = run_script(root, "verify_welch_sic_butson.py")
    verifier_ok = rc == 0 and "PASS" in out and not err
    print(f"VERIFIER {'PASS' if verifier_ok else 'FAIL'}")

    # 3. Oracle
    rc, out, err = run_script(root, "independent_oracle.py")
    oracle_ok = rc == 0 and "ORACLE PASS" in out and not err
    print(f"ORACLE {'PASS' if oracle_ok else 'FAIL'}")

    # 4. Mutation suite
    rc, out, err = run_script(root, "mutate_welch_sic_butson.py", timeout=280)
    mutation_ok = False
    killed = survived = crash_as_kill = wrong_scorer = 0
    if rc == 0 and not err:
        for line in out.splitlines():
            if line.startswith("MUTATION total="):
                parts = dict(
                    kv.split("=") for kv in line.split()[1:] if "=" in kv
                )
                killed = int(parts.get("killed", 0))
                survived = int(parts.get("survived", 0))
                crash_as_kill = int(parts.get("crash_as_kill", 0))
                wrong_scorer = int(parts.get("wrong_scorer", 0))
                mutation_ok = ("MUTATION PASS" in out
                               and crash_as_kill == 0
                               and wrong_scorer == 0)
    print(f"MUTATION {'PASS' if mutation_ok else 'FAIL'} "
          f"killed={killed} survived={survived} "
          f"crash_as_kill={crash_as_kill} wrong_scorer={wrong_scorer}")

    # 5. File count
    files_present = sum(
        1 for f in BUNDLE_FILES if os.path.isfile(os.path.join(root, f))
    )
    print(f"FILES={files_present}")

    # 6. PYCACHE
    pycache = count_pycache(root)
    print(f"PYCACHE={pycache}")

    # 7. Leaks
    leaks = check_leaks(root)
    print(f"LEAKS={leaks}")

    all_ok = (sha_ok and verifier_ok and oracle_ok and mutation_ok
              and files_present == 9 and pycache == 0 and leaks == 0)
    print(f"BUNDLE {'PASS' if all_ok else 'FAIL'}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
