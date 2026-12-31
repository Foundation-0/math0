#!/usr/bin/env python3
"""Challenge both verifiers with paired source changes and certificate mutations."""
import argparse
import copy
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

PROGRAMS = ("verify_hagihara_positivity.py", "independent_oracle.py")
CERT = "positivity_certificate.json"
# Each triple is (old expression, new expression, expected semantic rejection).
SOURCE_CASES = (
    ("threshold coefficient",
     ("p = (1 + t)**3 - 27*t*t", "p = (1 + t)**3 - 26*t*t", "threshold-polynomial"),
     ("t*(t - 24)", "t*(t - 23)", "necessity-factor")),
    ("coefficient in phi",
     ("phi = (1 + r)*(1 + r + t*r*r)", "phi = (1 + r)*(1 + 2*r + t*r*r)", "phi"),
     ("return (r+1)*(t*r*r+r+1)", "return (r+1)*(t*r*r+2*r+1)", "phi")),
    ("constant in saddle polynomial",
     ("g = r*phi.derivative(\"r\") - phi", "g = r*phi.derivative(\"r\") - phi + 1",
      "saddle-polynomial"),
     ("saddle = r*phi_r-phi", "saddle = r*phi_r-phi+1", "saddle-polynomial")),
    ("cubic radial coefficient",
     ("radial = (1 + t)*r*r + 2*t*c*r**3 - 1", "radial = (1 + t)*r*r + 3*t*c*r**3 - 1",
      "radial-r-derivative"),
     ("return r*r*(1+t+2*t*c*r)-1", "return r*r*(1+t+3*t*c*r)-1", "radial-r-derivative")),
    ("radial constant",
     ("radial = (1 + t)*r*r + 2*t*c*r**3 - 1", "radial = (1 + t)*r*r + 2*t*c*r**3 - 2",
      "contour-real"),
     ("return r*r*(1+t+2*t*c*r)-1", "return r*r*(1+t+2*t*c*r)-2", "contour-real")),
    ("radial derivative coefficient",
     ("b0 = 1 + t + 3*t*c*r", "b0 = 1 + t + 2*t*c*r", "radial-r-derivative"),
     ("b = 1+t+3*t*r*c", "b = 1+t+2*t*r*c", "radial-r-derivative")),
    ("quadratic coefficient of lambda",
     ("+ t*r**3*unit**2", "+ 2*t*r**3*unit**2", "contour-real"),
     ("quadratic = t*r**3", "quadratic = 2*t*r**3", "contour-real")),
    ("real contour coefficient",
     ("scaled_lambda = (c - i*y) + 2*r", "scaled_lambda = (c - i*y) + 3*r", "contour-real"),
     ("return (inverse[0]+2*r+", "return (inverse[0]+3*r+", "contour-real")),
    ("reciprocal on the unit circle",
     ("scaled_lambda = (c - i*y)", "scaled_lambda = (c + i*y)", "contour-imaginary"),
     ("inverse = (c, -1)", "inverse = (c, 1)", "contour-imaginary")),
    ("constant in first square",
     ("squares = (1 + t*c*r**3)**2", "squares = (2 + t*c*r**3)**2", "contour-squares"),
     ("sos = (1+t*c*r**3)**2", "sos = (2+t*c*r**3)**2", "contour-squares")),
    ("second-square multiplier",
     ("+ t*t*r**6*(1 - c*c)", "+ 2*t*t*r**6*(1 - c*c)", "contour-squares"),
     ("+(t*r**3)**2*(1-c*c)", "+2*(t*r**3)**2*(1-c*c)", "contour-squares")),
    ("second-square sign",
     ("+ t*t*r**6*(1 - c*c)", "+ t*t*r**6*(1 + c*c)", "contour-squares"),
     ("+(t*r**3)**2*(1-c*c)", "+(t*r**3)**2*(1+c*c)", "contour-squares")),
    ("necessity saddle multiplier",
     ("necessary_difference = p - 27*t*t*g", "necessary_difference = p - 26*t*t*g",
      "necessity-factor"),
     ("difference = threshold(t)-27*t*t*saddle", "difference = threshold(t)-26*t*t*saddle",
      "necessity-factor")),
    ("necessity squared factor",
     ("necessary_product = (1 + t + 3*t*r)**2", "necessary_product = (1 + t + 4*t*r)**2",
      "necessity-factor"),
     ("factorization = (1+t+3*t*r)**2", "factorization = (1+t+4*t*r)**2", "necessity-factor")),
    ("necessity last factor",
     ("necessary_product = (1 + t + 3*t*r)**2*(1 + t - 6*t*r)",
      "necessary_product = (1 + t + 3*t*r)**2*(1 + t - 5*t*r)", "necessity-factor"),
     ("factorization = (1+t+3*t*r)**2*(1+t-6*t*r)",
      "factorization = (1+t+3*t*r)**2*(1+t-5*t*r)", "necessity-factor")),
    ("derivative at lower endpoint",
     ("endpoint = r*r_times_negative_lambda.derivative",
      "endpoint = -r*r_times_negative_lambda.derivative", "endpoint-derivative"),
     ("end_derivative_times_r2 = negative_phi-r*negative_phi_r",
      "end_derivative_times_r2 = negative_phi+r*negative_phi_r", "endpoint-derivative")),
    ("crossover B coefficient",
     ("b = s*s + 22*s + 1", "b = s*s + 21*s + 1", "crossover-expansion"),
     ("b = 1 + s*(22 + s)", "b = 1 + s*(21 + s)", "crossover-expansion")),
    ("crossover C constant",
     ("cc = 22*s*s + 22*s + 4", "cc = 22*s*s + 22*s + 5", "crossover-expansion"),
     ("c = 4 + 22*s*(s + 1)", "c = 5 + 22*s*(s + 1)", "crossover-expansion")),
    ("crossover cubic multiplier",
     ("cross = b**3*s*(4*s + 1) - 4*cc**3", "cross = b**3*s*(4*s + 1) - 3*cc**3",
      "crossover-expansion"),
     ("(4*s*s + s)*b**3 - 4*c**3", "(4*s*s + s)*b**3 - 3*c**3", "crossover-expansion")),
    ("characteristic coefficient",
     ("chi = 4*t*x**3 + (t*t - 22*t + 1)", "chi = 4*t*x**3 + (t*t - 21*t + 1)",
      "characteristic-discriminant"),
     ("a, b, c, d = 4*t, t*t-22*t+1", "a, b, c, d = 4*t, t*t-21*t+1",
      "characteristic-discriminant")),
    ("ramified chart D coefficient",
     ("numerator_phi = phi.substitute(\"t\", -half)",
      "numerator_phi = phi.substitute(\"t\", -half) + half*r*r", "branch-numerator"),
     ("2*phi_value(Q(-1, 2), w) for w", "2*phi_value(Q(-1, 2), w)+w*w for w", "branch-numerator")),
    ("ramified chart E coefficient",
     ("denominator_f = -(r*numerator_phi.derivative", "denominator_f = -(2*r*numerator_phi.derivative",
      "branch-denominator"),
     ("(1-j)*coeff for j", "(1-2*j)*coeff for j", "branch-denominator")),
    ("ramified chart order",
     ("z_numerator = reverse(r)", "z_numerator = reverse(Polynomial(1))", "branch-order"),
     ("order = degree - 1", "order = degree", "branch-order")),
    ("binomial index",
     ("row = [choose(2*n-k, n+k)*choose(n, k)",
      "row = [choose(2*n-k, n+k-(k>0))*choose(n, k)", "constant-term"),
     ("pascal[2*n-k][n-2*k] for k", "pascal[2*n-k][n-2*k+(k>0)] for k", "constant-term")),
    ("constant-term multiplicity",
     ("steps = ((-1, 1),", "steps = ((-1, 2),", "constant-term"),
     ("summed[j+k] += copies*2**zero", "summed[j+k] += copies*2**(zero+minus)", "constant-term")),
    ("Hankel indexing",
     ("[[values[i+j] for j in range(m)]", "[[values[abs(i-j)] for j in range(m)]", "hankel-positive"),
     ("matrix = [moments[i:i+size] for i in range(size)]",
      "matrix = [[moments[abs(i-j)] for j in range(size)] for i in range(size)]", "hankel-positive")),
    ("Hankel determinant orientation",
     ("det = determinant([[values[i+j]", "det = -determinant([[values[i+j]", "hankel-positive"),
     ("numerator = fraction_free(matrix)", "numerator = -fraction_free(matrix)", "hankel-positive")),
    ("witness coefficient",
     ("result += term\n    return result", "result -= term\n    return result", "witness-row"),
     ("second_coefficient = q + a", "second_coefficient = q - a", "witness-row")),
)
CERTIFICATE_CASES = (
    (("p_coefficients", 2), -23),
    (("alpha_bracket", 0), "-3/20"),
    (("root_intervals", 2, 1), "25"),
    (("crossover_coefficients", 6), -36705),
    (("crossover_bracket", 1), "70"),
    (("branch", "f_linear"), "1/3"),
    (("branch", "z_order"), 3),
    (("coefficient_rows", 24, 12), 0),
    (("hankel", 0, "determinants", 7), "0"),
    (("hankel", 3, "determinants", 1), "-1"),
    (("sign_witnesses", 0, "terms", 1, "value"), "-5476/8"),
    (("sign_witnesses", 2, "terms", 1, "sign"), 1),
)
EXCEPTIONS = ("ValueError", "TypeError", "KeyError", "RuntimeError", "ZeroDivisionError", "OSError")


def check_child(script, certificate):
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-O")
    if "error" in sys.warnoptions:
        flags.extend(("-W", "error"))
    try:
        return subprocess.run([sys.executable, *flags, str(script), "--check",
                               "--certificate", str(certificate)],
                              capture_output=True, timeout=90, check=False)
    except (subprocess.TimeoutExpired, OSError):
        return None


def classify(result, expected_rejection):
    if result is None or result.stderr:
        return "crash"
    if result.returncode == 0 and result.stdout.startswith(b"PASS "):
        return "survived"
    if result.returncode == 2 and re.fullmatch(rb"REJECT [a-z][a-z0-9_-]*\n", result.stdout):
        if result.stdout == f"REJECT {expected_rejection}\n".encode():
            return "killed"
        return "unexpected_rejection"
    return "crash"


def single_edit(source, old, new):
    if source.count(old) != 1:
        raise RuntimeError(f"mutation anchor must be unique: {old!r}")
    return source.replace(old, new, 1)


def encoding(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":"))+"\n").encode()


def mutate(root):
    reference = root / CERT
    programs = [root / name for name in PROGRAMS]
    for program in programs:
        if classify(check_child(program, reference), None) != "survived":
            raise RuntimeError(f"baseline failed: {program.name}")
    sources = [program.read_text(encoding="utf-8") for program in programs]
    data = json.loads(reference.read_bytes())
    source_kills = [0, 0]
    certificate_refusals = [0, 0]
    issues = []
    crash_as_kill = 0
    crash_controls = 0
    # This scratch directory is a sibling of other temporary copies, never
    # a child of the certificate tree or the caller's current directory.
    candidates = [os.getenv("TMPDIR"), str(Path(os.sep)/"tmp"), str(Path(os.sep)/"var"/"tmp")]
    scratch_base = next((path for path in (Path(item).resolve() for item in candidates if item)
                         if not path.is_relative_to(root) and path.is_dir()
                         and os.access(path, os.W_OK | os.X_OK)), None)
    if scratch_base is None:
        raise RuntimeError("no writable temporary directory outside the bundle")
    with tempfile.TemporaryDirectory(prefix="hagihara-mutations-", dir=scratch_base) as scratch:
        temporary = Path(scratch)
        clone = temporary / "candidate.py"
        altered = temporary / CERT

        def checked_status(result, expected):
            nonlocal crash_as_kill
            status = classify(result, expected)
            if status == "killed" and (result is None or result.stderr or result.returncode != 2):
                crash_as_kill += 1
            return status

        def observe(i, name, result, expected, counts):
            status = checked_status(result, expected)
            if status == "killed":
                counts[i] += 1
            else:
                output = b"" if result is None else result.stdout
                issues.append((name, PROGRAMS[i], status, output.decode("utf-8", errors="replace")))

        for name, *changes in SOURCE_CASES:
            for i, (old, new, expected) in enumerate(changes):
                clone.write_text(single_edit(sources[i], old, new), encoding="utf-8")
                observe(i, name, check_child(clone, reference), expected, source_kills)

        for path, value in CERTIFICATE_CASES:
            changed = copy.deepcopy(data)
            target = changed
            for key in path[:-1]:
                target = target[key]
            if target[path[-1]] == value:
                raise RuntimeError("certificate mutation left the field unchanged")
            target[path[-1]] = value
            altered.write_bytes(encoding(changed))
            for i, program in enumerate(programs):
                observe(i, repr(path), check_child(program, altered), path[0], certificate_refusals)

        # Format controls supplement the edits to individual certificate fields.
        for payload in (b"{}\n", b"null\n"):
            altered.write_bytes(payload)
            for program in programs:
                if checked_status(check_child(program, altered), "certificate-object") != "killed":
                    issues.append(("empty object control", program.name, "control_failed", ""))

        for i, source in enumerate(sources):
            for error in EXCEPTIONS:
                # Even forged semantic stdout cannot turn a traceback into a kill.
                injection = ('import sys\n    import traceback\n'
                             '    def fail_as_rejection(kind, value, trace):\n'
                             '        traceback.print_exception(kind, value, trace)\n'
                             '        raise SystemExit(2)\n'
                             '    sys.excepthook = fail_as_rejection\n'
                             '    print("REJECT contour-squares", flush=True)\n'
                             f'    raise {error}("control")')
                clone.write_text(single_edit(source, "raise SystemExit(main())", injection),
                                 encoding="utf-8")
                result = check_child(clone, reference)
                status = checked_status(result, "contour-squares")
                label = "control" if error != "KeyError" else "'control'"
                if (status == "crash" and result is not None and result.returncode == 2
                        and f"{error}: {label}".encode() in result.stderr):
                    crash_controls += 1
                else:
                    issues.append((error, PROGRAMS[i], "control_failed", status))

    source_total = len(SOURCE_CASES)
    certificate_total = len(CERTIFICATE_CASES)
    report = {
        "semantic_mutants": source_total,
        "paired_source_mutants": source_total,
        "certificate_mutants": certificate_total,
        "primary_killed": source_kills[0],
        "oracle_killed": source_kills[1],
        "primary_certificate_refused": certificate_refusals[0],
        "oracle_certificate_refused": certificate_refusals[1],
        "crashes": sum(item[2] == "crash" for item in issues),
        "survived": sum(item[2] == "survived" for item in issues),
        "unexpected_rejections": sum(item[2] == "unexpected_rejection" for item in issues),
        "crash_as_kill": crash_as_kill,
        "crash_controls": crash_controls,
    }
    print(encoding(report).decode(), end="")
    if issues:
        print(encoding(issues).decode(), end="", file=sys.stderr)
    return 0 if (not issues and source_total >= 28 and source_kills == [source_total]*2
                 and certificate_refusals == [certificate_total]*2
                 and crash_as_kill == 0 and crash_controls == 2*len(EXCEPTIONS)) else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    return mutate(parser.parse_args().root.resolve())


if __name__ == "__main__":
    raise SystemExit(main())
