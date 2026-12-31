"""Exercise each verifier on its own semantic mutants and on altered data."""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

PRIMARY = "verify_conj33_dichotomy.py"
ORACLE = "independent_oracle.py"
CERT = "CERTIFICATE.json"
FLAGS = ["-I"] + ["-O"]*sys.flags.optimize + ["-B"]
if "error" in sys.warnoptions:
    FLAGS += ["-W", "error"]

# Each row edits a computation in each implementation. The checks and
# the previously computed certificate stay in place.
MUTANTS = (
    ("recurrence head", "return c + p", "return 2*c + p", "[q(n),P(n),1]", "[q(n),P(n),2]"),
    ("recurrence P", "c + p * b", "c - p * b", "[q(n),P(n),1]", "[q(n),-P(n),1]"),
    ("recurrence Q", "p * b + q * a", "p * b - q * a", "[q(n),P(n),1]", "[-q(n),P(n),1]"),
    ("comparison Q", "d = step(a, b, c, 1, -l)", "d = step(a, b, c, 1, l)", "[-L,1,1]", "[L,1,1]"),
    ("comparison P", "e = step(b, c, d, 1, -l)", "e = step(b, c, d, 2, -l)", "[-L,1,1]", "[-L,2,1]"),
    ("critical point", "aa = (1+s)*F(1, 3)", "aa = (1+s)*F(1, 2)", "critical = (s+1)*Fraction(1,3)", "critical = (s+1)*Fraction(1,2)"),
    ("limit threshold", "limit_factor = (1+s)**2*s**3*(s-2)", "limit_factor = (1+s)**2*s**3*(s+2)", "limit_product = (s-2)*s**3*(s+1)**2", "limit_product = (s+2)*s**3*(s+1)**2"),
    ("triple scale", "27*step(a0, a1, a2, p, q)", "26*step(a0, a1, a2, p, q)", "3*entry for entry in row", "2*entry for entry in row"),
    ("triple A", "triple_A = 9*p+27*q+2", "triple_A = 9*p-27*q+2", "A0, B0 = 9*p+27*q+2,9*p+3", "A0, B0 = 9*p-27*q+2,9*p+3"),
    ("triple B", "triple_B = 9*p+3", "triple_B = 9*p+2", "A0, B0 = 9*p+27*q+2,9*p+3", "A0, B0 = 9*p+27*q+2,9*p+2"),
    ("Euler shift", "(0, 1+x, x*(1+x))", "(0, 1+x, x*(2+x))", "[[1,1,0],[0,1,1],[x**3*A,x**2*B,1]]", "[[1,1,0],[0,1,2],[x**3*A,x**2*B,1]]"),
    ("Euler bottom", "(x*(1+x)**2*A, x*(1+x)**2*B", "(-x*(1+x)**2*A, x*(1+x)**2*B", "[x**3*A,x**2*B,1]", "[-x**3*A,x**2*B,1]"),
    ("indicial shift", "shifted = tau**3-(1+B)*tau-(A+B)", "shifted = tau**3+(1+B)*tau-(A+B)", "shifted = tau*(tau*tau-S)-C", "shifted = tau*(tau*tau+S)-C"),
    ("discriminant", "disc = 4*(1+B)**3-27*C**2", "disc = -4*(1+B)**3-27*C**2", "discriminant = -27*lo*hi", "discriminant = 27*lo*hi"),
    ("lower cubic bound", "return -2 * t**3 <= c <= 2 * t**3", "return c <= 2 * t**3", "return upper_extremum >= 0 >= lower_extremum", "return upper_extremum >= 0"),
    ("upper cubic bound", "return -2 * t**3 <= c <= 2 * t**3", "return -2 * t**3 <= c", "return upper_extremum >= 0 >= lower_extremum", "return 0 >= lower_extremum"),
    ("cubic boundary", "C = 1+9*p2, 9*p2+9*p3+27*q3", "C = 1+9*p2, 9*p2-9*p3+27*q3", "s,C = 9*p2+1,9*(p2+p3+3*q3)", "s,C = 9*p2+1,9*(p2-p3+3*q3)"),
    ("double alpha", "qq = q0+a**3*alpha-a**3*beta", "qq = q0-a**3*alpha-a**3*beta", "[q0+a**3*(A-B),p0+a*a*B,1]", "[q0-a**3*(A+B),p0+a*a*B,1]"),
    ("double k", "K = 3-Laurent(a)**-1", "K = 2-Laurent(a)**-1", "[A,B,1-k]]), untransform", "[A,B,1+k]]), untransform"),
    ("mu", "mu = -beta * ki**3 + alpha * ki**4", "mu = beta * ki**3 + alpha * ki**4", "mu = ik**3*(A*ik-B)", "mu = ik**3*(A*ik+B)"),
    ("nu", "nu = alpha * ki", "nu = -alpha * ki", "nu = A*ik", "nu = -A*ik"),
    ("B_p", "bp = -beta * ki + alpha * ki**2", "bp = beta * ki + alpha * ki**2", "pressure = (A*ik-B)*ik", "pressure = (A*ik+B)*ik"),
    ("B_v", "bv = beta - alpha * ki", "bv = beta + alpha * ki", "velocity = B-A*ik", "velocity = B+A*ik"),
    ("next nu", "nu_next = alpha_next * ki", "nu_next = alpha * ki", "nun = AN*ik", "nun = A*ik"),
    ("observable", "observable = (1+nu*ki**2)*y0-ki*y1", "observable = (1+nu*ki**2)*y0+ki*y1", "untransform = [[1,-ik,ik**2]", "untransform = [[1,ik,ik**2]"),
    ("middle right cancellation",
     "(k-1)*(mu-mun)-bv*mu*ki", "(k-1)*(mu+mun)-bv*mu*ki",
     "(k-1)*(mu-mun)-velocity*mu*ik", "(k-1)*(mu+mun)-velocity*mu*ik"),
    ("Euler slow scaling",
     "(1+x)*euler[1][1]", "(1-x)*euler[1][1]",
     "diagonal(1,x),diagonal(1,1+x)", "diagonal(1,x),diagonal(1,1-x)"),
    ("threshold offset",
     'threshold_b = numerator.substitute("q2",0)', 'threshold_b = numerator.substitute("q2",1)',
     'threshold_b = (numerator.evaluate("q2",0)', 'threshold_b = (numerator.evaluate("q2",1)'),
    ("square root scaling", "ratio = unit_root_jet(h*h,2)", "ratio = unit_root_jet(h*h,4)",
     "diagonal(1,unit_root_jet(h*h,2)", "diagonal(1,unit_root_jet(h*h,4)"),
    ("rotation", "sh = -c*F(1,4)", "sh = c*F(1,4)",
     "shear = -c*Form(eta)", "shear = c*Form(eta)"),
    ("Euler gap", "euler_gap = -p1*F(1,4)", "euler_gap = p1*F(1,4)",
     "euler_gap = abs_lambda-abs_rho", "euler_gap = abs_lambda+abs_rho"),
    ("square root gap", "square_gap = -p1*F(1,4)-a1*F(1,8)", "square_gap = -p1*F(1,4)+a1*F(1,8)",
     "square_gap = abs_lambda-abs_rho", "square_gap = abs_lambda+abs_rho"),
    ("plane orientation", "plane_det = (L*ee-D*bb)*(L*ii-E*cc)-(L*ff-D*cc)*(L*hh-E*bb)", "plane_det = (L*ee-D*bb)*(L*ii-E*cc)+(L*ff-D*cc)*(L*hh-E*bb)", "[-D,L,0],[-E,0,L]", "[D,L,0],[-E,0,L]"),
    ("forcing sign", "forcing = b+(1-k)*b*ki-b*ki", "forcing = b+(1+k)*b*ki-b*ki", "cancelled = k*b-(k-1)*b-b", "cancelled = k*b+(k+1)*b-b"),
    ("coupling upper coefficient", "F(beta1, k**3)-F(alpha1, k**4)", "F(beta1, k**3)+F(alpha1, k**4)",
     "Fraction(beta1*k-alpha1, k**4)", "Fraction(beta1*k+alpha1, k**4)"),
    ("coupling lower coefficient", "lower = beta1-F(2*alpha1, k)", "lower = beta1-F(alpha1, k)",
     "Fraction(beta1*k-2*alpha1, k)", "Fraction(beta1*k-alpha1, k)"),
    ("coupling order", "order = F(left+right,4)", "order = F(left+right,5)",
     "order = Fraction(left+right,4)", "order = Fraction(left+right,5)"),
    ("integer type", "isinstance(value, int) and not isinstance(value, bool)", "isinstance(value, int)", "return type(value) is int", "return isinstance(value, int)"),
)


def run(script):
    return subprocess.run([sys.executable, *FLAGS, str(script)], capture_output=True,
                          check=False, timeout=15)


def classification(result):
    if result.returncode == 3 and not result.stderr:
        rejection = re.fullmatch(rb"REJECT (algebra|certificate) [ -~]+\n", result.stdout)
        if rejection:
            return rejection[1].decode("ascii")
    if (result.returncode == 0 and not result.stderr and
            re.fullmatch(rb"(?:primary|oracle) PASS \([0-9]+ exact checks\)\n",result.stdout)):
        return "accepted"
    return "crash"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    root = Path(__file__).absolute().parent
    supplied = root.joinpath(CERT)
    require(not supplied.is_symlink() and supplied.is_file(), "certificate file type")
    original = supplied.read_bytes()
    algebra_counts, tamper_counts = Counter(), Counter()
    crash_as_kill = 0
    crash_controls = 0
    checked = root.resolve()
    system = Path("/").joinpath("tmp").resolve()
    location = checked.parent if system.is_relative_to(checked) else system
    require(not location.is_relative_to(checked), "no external temporary directory")
    with tempfile.TemporaryDirectory(prefix="dichotomy-mutations-", dir=location) as temporary:
        tmp = Path(temporary)
        cert = tmp.joinpath(CERT)
        cert.write_bytes(original)
        for column, source, entry in ((1,PRIMARY,"certificate"),(3,ORACLE,"derive")):
            code = root.joinpath(source).read_text()
            script = tmp.joinpath(source)
            script.write_text(code)
            require(classification(run(script)) == "accepted", f"baseline {source}")
            for row in MUTANTS:
                label, before, after = row[0], row[column], row[column+1]
                require(code.count(before) == 1, f"mutation anchor {source} {label}")
                script.write_text(code.replace(before,after,1))
                result = run(script)
                kind = classification(result)
                require(kind == "algebra", f"{source} {label}: {kind}")
                algebra_counts[source] += 1
            for exception in (ValueError,TypeError,KeyError,RuntimeError,ZeroDivisionError,OSError):
                # The call to this function is inside the verifier's rejection handler.
                anchor = f"def {entry}():"
                injected = anchor + f'\n    raise {exception.__name__}("REJECT algebra injected")'
                require(code.count(anchor) == 1, f"crash anchor {source}")
                script.write_text(code.replace(anchor, injected, 1))
                result = run(script)
                crash_as_kill += int(result.returncode == 3 and not result.stderr)
                require(result.returncode == 1 and not result.stdout and
                        re.search(rb"(?m)^"+exception.__name__.encode()+rb": ",result.stderr) and
                        classification(result) == "crash", f"crash control {source}")
                crash_controls += 1
            script.write_text(code)
            altered = json.loads(original, parse_float=Fraction, parse_constant=Fraction)
            altered["order"] = False
            changed_value = json.loads(original, parse_float=Fraction, parse_constant=Fraction)
            changed_value["witnesses"]["upper_disc"] *= -1
            changed_matrix = json.loads(original, parse_float=Fraction, parse_constant=Fraction)
            changed_matrix["checks"].remove("refined matrix 12")
            for payload in (b"{}\n", b"null\n", b"{\n", original.rstrip(),
                            *(json.dumps(v,indent=2,sort_keys=True).encode()+b"\n"
                              for v in (altered,changed_value,changed_matrix))):
                cert.write_bytes(payload)
                require(classification(run(script)) == "certificate", f"tamper {source}")
                require(cert.read_bytes() == payload, "tampered certificate changed")
                tamper_counts[source] += 1
            cert.unlink()
            target = tmp.joinpath("target.json")
            target.write_bytes(original)
            cert.symlink_to(target.name)
            require(classification(run(script)) == "certificate", f"linked certificate {source}")
            require(cert.is_symlink() and target.read_bytes()==original, "linked certificate changed")
            tamper_counts[source] += 1
            cert.unlink()
            cert.write_bytes(original)
    require(crash_as_kill == 0, "crash matched the rejection status")
    print(json.dumps({
        "source_logic_kills": {"primary":algebra_counts[PRIMARY],"oracle":algebra_counts[ORACLE]},
        "certificate_tamper_refusals": {"primary":tamper_counts[PRIMARY],"oracle":tamper_counts[ORACLE]},
        "crash_as_kill":crash_as_kill, "injected_crash_controls":crash_controls,
    },sort_keys=True))


if __name__ == "__main__":
    main()
