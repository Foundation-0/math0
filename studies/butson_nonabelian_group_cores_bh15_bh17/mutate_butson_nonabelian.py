#!/usr/bin/env python3
"""Exercise matched mathematical defects, altered records, and stage crashes."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory

ENGINES = ("verify_butson_nonabelian.py", "independent_oracle.py")
FILES = (*ENGINES, "mutate_butson_nonabelian.py", "verify_bundle.py", "README.md",
         "MANUSCRIPT.md", "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt")
ERRORS = ("OSError", "ValueError", "TypeError", "KeyError", "IndexError", "RuntimeError", "SyntaxError",
          "AttributeError", "NameError", "AssertionError", "ArithmeticError", "MemoryError")
CHILD_TIMEOUT = 600

# Each row specifies the scope, the expected rejection reason and the same
# mathematical change in both dialects.
PAIRS = (
    ("cyclotomic constant", "ring",
     ("table[i - 2] - table[i - 4]", "table[i - 2] + table[i - 4]", b"root cycle"),
     ("coefficients[k - 4] -= coefficients[k]", "coefficients[k - 4] += coefficients[k]", b"root cycle")),
    ("root product without conjugation", "ring",
     ("Z[(a - b) % 12]", "Z[(a + b) % 12]", b"conjugation"),
     ("multiply(a, conjugate(b)) for b in ROOTS", "multiply(a, b) for b in ROOTS", b"root product table")),
    ("increase norm target", "control",
     ("if norm == order:", "if norm == order + 1:", b"case census"),
     ("if magnitude == (2 * size + 1, 0, 0, 0):", "if magnitude == (2 * size + 2, 0, 0, 0):", b"case census")),
    ("reverse unit in quotient norm", "control",
     ("norm += 2 * (s + sum(Z[-i] for i in symbols)) + 1",
      "norm += -2 * (s + sum(Z[-i] for i in symbols)) + 1", b"case census"),
     ("doubled = (2 * s0 + 1,", "doubled = (2 * s0 - 1,", b"case census")),
    ("lose words in tail generation", "control",
     ("alphabet = tuple(i for i, count in enumerate(remaining) if count)",
      "alphabet = tuple(i for i, count in enumerate(remaining) if count > 1)", b"anchor census"),
     ("pivot = len(tail) - 2", "pivot = len(tail) - 3", b"anchor census")),
    ("omit the identity automorphism", "control",
     ("if all(alpha[alpha[i]] == i for i in idx):",
      "if alpha != tuple(idx) and all(alpha[alpha[i]] == i for i in idx):", b"case census"),
     ("if any(f[f[i]] != i for i in range(k)):",
      "if f == tuple(range(k)) or any(f[f[i]] != i for i in range(k)):", b"case census")),
    ("omit the zero twist", "control",
     ("if alpha[i] == i)))", "if i and alpha[i] == i)))", b"case census"),
     ("if i == v)))", "if i and i == v)))", b"case census")),
    ("omit the cross twist", "cross",
     ("r[add[j][h]] + rc[neg[alpha[j]]]", "r[j] + rc[neg[alpha[j]]]", b"cross product"),
     ("s[inverse[add[action[j]][twist]]]", "s[inverse[action[j]]]", b"cross product")),
    ("omit cross conjugation", "cross",
     ("+ rc[neg[alpha[j]]]", "+ r[neg[alpha[j]]]", b"cross product"),
     ("plus(t, conjugate(s[inverse[add[action[j]][twist]]]))",
      "plus(t, s[inverse[add[action[j]][twist]]])", b"cross product")),
    ("omit the first nonzero autocorrelation lag", "keys",
     ("range(1, len(neg)) if i <= neg[i]", "range(2, len(neg)) if i <= neg[i]",
      b"inverse lag representatives"),
     ("return out\n\n\ndef correlation", "return out[1:]\n\n\ndef correlation",
      b"inverse lag representatives")),
    ("reverse complement constant", "keys",
     ("tuple(-1 - v for v in key)", "tuple(1 - v for v in key)", b"complement lookup"),
     ("tuple((-1 - a, -b, -c, -d)", "tuple((1 - a, -b, -c, -d)", b"complement lookup")),
    ("omit the elementary abelian half", "scope",
     ("CASES = ((3,), (7,), (8,), (4, 2), (2, 2, 2))", "CASES = ((3,), (7,), (8,), (4, 2))",
      b"required half groups"),
     ("TYPES = [(3,), (7,), (8,), (4, 2), (2, 2, 2)]", "TYPES = [(3,), (7,), (8,), (4, 2)]",
      b"required half groups")),
    ("invert the coset acceptance value", "control",
     ("if all(v == -1 for v in cross_values(r, rc, alpha, h, add, neg)):",
      "if all(v == 1 for v in cross_values(r, rc, alpha, h, add, neg)):", b"case census"),
     (".count(MINUS_ONE) == size:", ".count(ONE) == size:", b"case census")),
    ("corrupt the witness matrix construction", "control",
     ("((0,) * 7,)", "((0,) * 6,)", b"witness Gram matrix"),
     ("multiply_extension(add, action, twist, x, j) == row",
      "multiply_extension(add, action, twist, x, j) != row", b"witness Gram matrix")),
    ("omit the group multiplication twist", "cross",
     ("z = add[z][h]", "z = z + 0", b"cross product"),
     ("add[result][twist] + size", "result + size", b"cross product")),
    ("omit the zero cross lag", "cross",
     ("rc[neg[alpha[j]]] for j in range(len(add))", "rc[neg[alpha[j]]] for j in range(1, len(add))",
      b"cross product"),
     ("for j, t in enumerate(s))", "for j, t in list(enumerate(s))[1:])", b"cross product")),
    ("corrupt the automorphism construction", "control",
     ("y = add[y][row[a]]", "y = add[y][row[0]]", b"case census"),
     ("f[addition[x][y]] == addition[f[x]][f[y]]",
      "f[addition[x][y]] != addition[f[x]][f[y]]", b"case census")),
    ("keep only the first autocorrelation lag", "search",
     ("for shift in shifts)", "for shift in shifts[:1])", b"case census"),
     ("for lag in translated:", "for lag in translated[:1]:", b"case census")),
    ("invert the isomorphism test", "search",
     ("mapping[left[x][y]] == right[mapping[x]][mapping[y]]",
      "mapping[left[x][y]] != right[mapping[x]][mapping[y]]", b"group classification"),
     ("colors_a[x] != colors_b[y]", "colors_a[x] == colors_b[y]", b"group classification")),
    ("keep only the first two autocorrelation lags", "search",
     ("for shift in shifts)", "for shift in shifts[:2])", b"case census"),
     ("for lag in translated:", "for lag in translated[:2]:", b"case census")),
)


class AuditError(Exception):
    pass


class CertificateAuditError(Exception):
    pass


class HarnessError(Exception):
    pass


class UnsafeLocation(Exception):
    pass


class ChildTimeout(Exception):
    pass


def demand(condition, reason, error=AuditError):
    if not condition:
        raise error(reason)


def reject_float(token):
    raise ValueError("non-integer JSON number")


def dump(record):
    return (json.dumps(record, indent=2, sort_keys=True, ensure_ascii=True) + "\n").encode()


def physical_path(value, file=False):
    path = Path(value).absolute()
    current = Path(path.anchor)
    for index, component in enumerate(("", *path.parts[1:])):
        current = current.joinpath(component)
        mode = os.lstat(current).st_mode
        predicate = stat.S_ISREG if file and index == len(path.parts) - 1 else stat.S_ISDIR
        if not predicate(mode):
            raise UnsafeLocation("unsafe path component")
    # Parent references can be folded after the unresolved walk.
    parts = []
    for component in path.parts[1:]:
        if component == "..":
            if parts:
                parts.pop()
        else:
            parts.append(component)
    return Path(path.anchor, *parts)


def temp_location(root):
    locations = [physical_path(v) for key in ("TMPDIR", "TEMP", "TMP") if (v := os.environ.get(key))]
    if not locations:
        locations = [physical_path("/tmp")]
    if any(p == root or root in p.parents for p in locations):
        raise UnsafeLocation("temporary path is inside the bundle")
    return locations[0]


def replay(script, root, *args, stdin=b""):
    argv = [sys.executable, "-I", "-B"]
    if sys.flags.optimize:
        argv.append("-O")
    if "error" in sys.warnoptions:
        argv.extend(("-W", "error"))
    argv.extend((str(script), "--root", str(root), *args))
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    with subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, env=env) as child:
        try:
            out, err = child.communicate(stdin, timeout=CHILD_TIMEOUT)
        except subprocess.TimeoutExpired as error:
            child.kill()
            child.communicate()
            raise ChildTimeout("engine timed out") from error
        return child.returncode, out, err


def patch_once(source, old, new):
    demand(source.count(old) == 1 and old != new, f"ambiguous mutation anchor {old!r}", HarnessError)
    return source.replace(old, new, 1)


def scored(results, code, prefix, treat_crash_as_kill=False):
    killed = crash_as_kill = 0
    for rc, out, err in results:
        rejected = rc == code and out.startswith(prefix) and out.count(b"\n") == 1 and not err
        crashed = rc == 1 and not out and err.startswith(b"CRASH ")
        kill = rejected or (crashed and treat_crash_as_kill)
        killed += kill
        crash_as_kill += kill and crashed
    return killed, crash_as_kill


def certify_score(score, expected):
    if score != (expected, 0):
        raise HarnessError("rejection tally or crash accounting failed")


def alterations(raw):
    def changed(*keys, value):
        doc = deepcopy(parsed)
        entry = doc
        for key in keys[:-1]:
            entry = entry[key]
        entry[keys[-1]] = value
        return dump(doc)

    parsed = json.loads(raw.decode("utf-8"), parse_float=reject_float, parse_constant=reject_float)
    yield "BOM", b"\xef\xbb\xbf" + raw
    yield "invalid UTF-8", b"\xff" + raw
    yield "non-integer number", raw.replace(b'"schema": 1', b'"schema": 1.0')
    yield "non-finite number", raw.replace(b'"schema": 1', b'"schema": NaN')
    yield "CRLF", raw.replace(b"\n", b"\r\n")
    yield "noncanonical whitespace", b" " + raw
    yield "duplicate object member", b'{\n  "schema": 1,' + raw[1:]
    yield "wrong schema type", changed("schema", value=True)
    yield "wrong ordered pool", changed("cases", 1, "ordered_halves", value=282239)
    yield "wrong polynomial coordinate", changed("cases", 0, "compositions", 0, 1, 0, value=9)
    yield "wrong candidate count", changed("cases", 2, "candidate_pairs", value=625)
    yield "wrong automorphism image", changed("cases", 2, "actions", 0, 0, 1, value=0)
    yield "wrong fixed point", changed("cases", 0, "actions", 1, 1, 0, value=1)
    yield "wrong hit twist", changed("cases", 0, "hits", 0, 3, value=1)
    yield "wrong extension class", changed("coverage", 0, 3, value=2)
    yield "wrong witness exponent", changed("witness", 1, 1, value=3)
    yield "oversized integer", raw.replace(b'"schema": 1', b'"schema": 1' + b"1" * 5000)


def run_suite(root, work, baselines):
    texts = [((root.joinpath(name)).read_bytes()).decode("utf-8") for name in ENGINES]
    raw = (root.joinpath("CERTIFICATES.json")).read_bytes()
    for name in FILES:
        (work.joinpath(name)).write_bytes((root.joinpath(name)).read_bytes())
    demand(baselines == [raw, raw], "replayed certificate baseline", CertificateAuditError)
    summary = []
    for engine, source in zip(ENGINES, texts):
        script = work.joinpath(engine)
        probes = sorted({topic for _, topic, *_ in PAIRS})
        for topic in probes:
            expected = (0, ("PROBE-PASS math " + topic + "\n").encode(), b"")
            demand(replay(script, work, "--math", topic) == expected, "math probe baseline", HarnessError)
        demand(replay(script, work, "--certificate-probe", stdin=raw)
               == (0, b"PROBE-PASS certificate\n", b""), "certificate probe baseline", HarnessError)
        summary.append({"engine": engine, "math_kills": 0, "certificate_kills": 0,
                        "crash_as_kill": 0, "scoring_self_check": 0, "crashes": []})
    for label, topic, *changes in PAIRS:
        for i, (engine, source, (old, new, reason)) in enumerate(zip(ENGINES, texts, changes)):
            script = work.joinpath(engine)
            script.write_text(patch_once(source, old, new), encoding="utf-8")
            run = replay(script, work, "--math", topic)
            demand(scored([run], 10, b"MATH-REJECT ") == (1, 0) and reason in run[1],
                   f"{engine}: {label}: {run!r}")
            summary[i]["math_kills"] += 1
            script.write_text(source, encoding="utf-8")
    cert = work.joinpath("CERTIFICATES.json")
    for label, altered in alterations(raw):
        demand(altered != raw, f"certificate alteration did not change bytes: {label}", HarnessError)
        cert.write_bytes(altered)
        for i, engine in enumerate(ENGINES):
            run = replay(work.joinpath(engine), work, "--certificate-probe", stdin=raw)
            demand(scored([run], 11, b"CERT-REJECT ") == (1, 0), f"{engine}: {label}: {run!r}",
                   CertificateAuditError)
            summary[i]["certificate_kills"] += 1
    cert.write_bytes(raw)
    for i, (engine, source) in enumerate(zip(ENGINES, texts)):
        script = work.joinpath(engine)
        for stage, function, args, code, label in (
            ("math", "def math_probe(topic):", ("--math", "ring"), 10, b"MATH-REJECT "),
            ("certificate", "def certificate_probe(", ("--certificate-probe",), 11, b"CERT-REJECT "),
        ):
            header = next(line for line in source.splitlines() if line.startswith(function))
            crashes = []
            for exception in ERRORS:
                replacement = header + f'\n    raise {exception}("control")'
                script.write_text(patch_once(source, header, replacement), encoding="utf-8")
                run = replay(script, work, *args, stdin=raw)
                expected = (1, b"", f"CRASH {stage} {exception}\n".encode())
                demand(run == expected, f"{engine}: crash probe: {run!r}", HarnessError)
                crashes.append(run)
                summary[i]["crashes"].append([stage, exception])
            score = scored(crashes, code, label)
            certify_score(score, 0)
            summary[i]["crash_as_kill"] += score[1]
            wrong = scored(crashes, code, label, treat_crash_as_kill=True)
            demand(wrong[1] == len(crashes), "fault injection did not score actual crashes as kills",
                   HarnessError)
            try:
                certify_score(wrong, 0)
            except HarnessError:
                summary[i]["scoring_self_check"] += 1
            else:
                raise HarnessError("crash-as-kill self-check failed")
        script.write_text(source, encoding="utf-8")
    return summary


def full_baselines(root):
    baselines = []
    for engine in ENGINES:
        code, out, err = replay(root.joinpath(engine), root, "--emit")
        demand(code == 0 and not err, f"engine baseline {engine}: {code} {err!r}", HarnessError)
        baselines.append(out)
    return baselines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".")
    parser.add_argument("--replayed", action="store_true", help="use both certified replays from standard input")
    args = parser.parse_args()
    try:
        try:
            root = physical_path(args.root)
            physical_path(__file__, file=True)
            for name in FILES:
                physical_path(root.joinpath(name), file=True)
            temp = temp_location(root)
        except OSError as error:
            raise UnsafeLocation("cannot inspect paths") from error
        if args.replayed:
            lhs, sep, rhs = sys.stdin.buffer.read().partition(b"\0")
            demand(bool(sep), "two replay baselines required", UnsafeLocation)
            baselines = [lhs, rhs]
        else:
            baselines = full_baselines(root)
        with TemporaryDirectory(prefix="group-core-mutations-", dir=temp) as scratch:
            report = run_suite(root, Path(scratch), baselines)
        sys.stdout.buffer.write(dump(report))
        return 0
    except UnsafeLocation as error:
        print("GUARD-REJECT", error)
        return 12
    except ChildTimeout as error:
        print("TIMEOUT", error)
        return 13
    except CertificateAuditError as error:
        print("CERT-REJECT", error)
        return 11
    except HarnessError as error:
        print("CRASH harness", type(error).__name__, file=sys.stderr)
        return 1
    except AuditError as error:
        print("MATH-REJECT", error)
        return 10


if __name__ == "__main__":
    sys.exit(main())
