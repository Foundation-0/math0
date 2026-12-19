"""Single-site source mutations on finite algebra and decoder operations.

Each experiment replaces one expression in one function. Calls from that
function still use the original helpers. In particular, a polynomial defect
cannot stall a long-division loop in another test. Only changed return values
and explicit rejections of valid probes count as kills.
"""

import ast
import inspect
import sys
from collections import Counter
from copy import deepcopy
from pathlib import Path
from textwrap import dedent

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import binary
import field
import rs


def calls(*inputs):
    """Give both implementations fresh copies, including mutable coefficients."""
    return lambda fn: [fn(*deepcopy(args)) for args in inputs]


MATRICES = (
    [[1, 23, 157], [88, 4, 2], [2, 1, 8]],
    [[0, 2], [1, 77]],
    [[1, 1], [1, 1]],
    [[7, 2], [11, 81]],
)


def field_mutants():
    yield field.product_mod, calls((135, 213, 0x11B), (128, 2, 0x11D), (3, 255, 0x101)), [
        ("raw = 0", "raw = 1"),
        ("b & 1", "b & 2"),
        ("raw ^= a", "raw |= a"),
        ("a <<= 1", "a <<= 2"),
        ("b >>= 1", "b >>= 2"),
        ("raw.bit_length() >=", "raw.bit_length() >"),
    ]
    yield field.orbit, calls((3, 0x11B), (2, 0x101)), [
        ("x = 1", "x = a"),
        ("powers.append(x)", "powers.append(a)"),
        ("product_mod(x, a,", "product_mod(x, x,"),
    ]
    yield field.inv, calls((1,), (19,), (255,)), [
        ("index(1)", "index(0)"),
        ("MUL[a]", "MUL[1]"),
    ]
    yield field.det_prime, calls(*((m, 17) for m in MATRICES)), [
        ("return 0", "return det"),
        ("det = -det", "det = +det"),
        ("det * a[col][col]", "a[col][col]"),
        ("-1, p", "1, p"),
        ("col + 1", "col + 2"),
        ("x - scale", "x + scale"),
    ]
    yield field.prime_record, calls(()), [
        ("pow(i - j", "pow(j - i"),
        ("-x % p", "x % p"),
        ("(-1)**sum", "1**sum"),
        ("prod(b-a", "prod(a-b"),
        ("prod(a-b", "prod(a+b"),
        ("prod(x-y", "prod(x+y"),
    ]


def polynomial_mutants():
    yield rs.trim, calls(([3, 0, 1, 0, 0],), ([2, 9],)), [
        ("while a", "if a"),
        ("a[-1] == 0", "a[-1] != 0"),
    ]
    yield rs.add, calls(([3, 1, 17], [7, 2, 17]), ([1], [5, 7])), [
        ("^= x", "|= x"),
        ("out[i]", "out[-1-i]"),
        ("return trim(out)", "return out"),
    ]
    yield rs.scale, calls(([3, 4], 99), ([1, 7], 0)), [
        ("MUL[c][x]", "MUL[x][x]"),
        ("trim([", "list(["),
    ]
    yield rs.multiply, calls(([12, 3, 2], [5, 8]), ([], [1, 3])), [
        ("i + j", "i - j"),
        ("^= row[y]", "|= row[y]"),
        ("row[y]", "row[x]"),
        ("return trim(out)", "return out"),
    ]
    yield rs.divide, calls(([7, 2, 5, 193], [13, 4]), ([1, 2], [1, 2])), [
        ("len(r) >= len(b)", "len(r) > len(b)"),
        ("return q, r", "return r, q"),
    ]
    yield rs.evaluate, calls(([8, 3, 15], 181), ([4, 9, 2], 38)), [
        ("v = 0", "v = 1"),
        ("reversed(a)", "a"),
        ("MUL[x][v]", "MUL[x][c]"),
        ("^ c", "| c"),
    ]
    yield rs.locator, calls(([3, 5, 9],)), [
        ("[1, x]", "[x, 1]"),
        ("[1, x]", "[1, inv(x)]"),
        ("[1, x]", "[0, x]"),
    ]
    yield rs.dot, calls(([23, 9, 7], [33, 195, 4])), [
        ("MUL[x][y]", "MUL[x][x]"),
        ("MUL[x][y]", "(x ^ y)"),
        (", 0)", ", 1)"),
    ]
    yield rs.product, calls(([7, 18, 127],)), [
        ("acc = 1", "acc = 0"),
        ("MUL[acc][x]", "acc ^ x"),
    ]
    yield rs.determinant, calls(*((m,) for m in MATRICES)), [
        ("return 0", "return det"),
        ("MUL[det][a[j][j]]", "a[j][j]"),
        ("inv(a[j][j])", "a[j][j]"),
        ("j + 1", "j + 2"),
        ("^= row", "|= row"),
    ]


def decoder_mutants():
    # A six-moment boundary with three errors and a leading-zero discrepancy.
    full = [14, 198, 111, 186, 153, 180]
    late = [0, 2, 4, 14, 16, 50, 84]
    solvers = calls((full,), (late,), ([53, 0, 4, 7],), ([1, 1],))
    yield rs.berlekamp_massey, solvers, [
        ("delta = symbol", "delta = 0"),
        ("range(1, min", "range(2, min"),
        ("s[i - j]", "s[i]"),
        ("delta ^=", "delta |="),
        ("shift += 1\n            continue", "shift += 2\n            continue"),
        ("inv(last)", "last"),
        ("old = c", "old = previous"),
        ("scale(previous,", "scale(c,"),
        ("2 * length <=", "2 * length <"),
        ("old, delta", "old, last"),
        ("i + 1 - length", "i - length"),
        ("else:\n            shift += 1", "else:\n            shift = 1"),
    ]
    yield rs.sugiyama, solvers, [
        ("[0] * m", "[0] * (m + 1)"),
        ("u, v = [], [1]", "u, v = [1], [1]"),
        ("(len(b) - 1) >= m", "(len(b) - 1) > m"),
        ("multiply(q, v)", "multiply(q, u)"),
        ("add(u,", "add(v,"),
        ("inv(v[0])", "v[0]"),
        ("scale(v, factor)", "v"),
        ("scale(b, factor)", "b"),
    ]
    lam, omega = [1, 132, 167, 95], [14, 191, 16]
    yield rs.valid_key, calls((full, lam, omega), (full, lam, [14, 191, 17]), ([], [1], [])), [
        ("lam[0] == 1", "lam[0] == 0"),
        ("len(omega) <", "len(omega) =="),
        ("[:len(s)]", "[:len(s)+1]"),
        ("== omega", "!= omega"),
    ]

    def matrices(constructor):
        code = rs.ReedSolomon.__new__(rs.ReedSolomon)
        constructor(code, 12, 5)
        return code.g, code.h

    yield rs.ReedSolomon.__init__, matrices, [
        ("inv(product(a ^ b", "int(product(a ^ b"),
        ("rows = [self.weights]", "rows = [self.x]"),
        ("MUL[w][x]", "MUL[x][x]"),
        ("rows[-1]", "rows[0]"),
        ("inv(product(x ^ y", "int(product(x ^ y"),
        ("product(z ^ x", "product(z | x"),
        ("inv(x ^ z)", "(x ^ z)"),
        ("int(i == j)", "int(i != j)"),
    ]

    code = rs.ReedSolomon(12, 5)
    sent = code.encode([35, 96, 210, 19, 59])
    inputs = []
    for errors, erased in (
        ({1: 21, 4: 203, 11: 59}, []),
        ({0: 5, 2: 196, 3: 99, 7: 107, 9: 70}, [2, 3, 9]),
        ({5: 39, 6: 123}, [3, 6]),
    ):
        received = sent.copy()
        for index, magnitude in errors.items():
            received[index] ^= magnitude
        if code.decode(received, erased).word != tuple(sent):
            raise RuntimeError("original decoder failed a valid probe")
        inputs.append((code, received, erased))
    yield rs.ReedSolomon.decode, calls(*inputs), [
        ("erased = list(erasures)", "erased = []"),
        ("locator(self.x[i]", "locator(inv(self.x[i])"),
        ("multiply(s, gamma)", "s"),
        ("[e:self.r]", "[0:self.r]"),
        ("[e:self.r]", "[e:self.r-1]"),
        ("multiply(gamma, bm)", "bm"),
        ("multiply(s, lam)", "multiply(s, bm)"),
        ("- e > self.r", "+ e > self.r"),
        ("evaluate(lam, inv(x))", "evaluate(lam, x)"),
        ("enumerate(self.x)", "enumerate(self.x[:-1])"),
        ("i % 2", "i % 2 == 0"),
        ("c if i % 2 else 0", "c"),
        ("z = inv(x)", "z = x"),
        ("MUL[x][evaluate(omega, z)]", "evaluate(omega, z)"),
        ("MUL[w][evaluate(derivative, z)]", "evaluate(derivative, z)"),
        ("and i not in erased", "and i in erased"),
        ("inv(denominator)", "denominator"),
        ("word[i] ^= magnitude", "word[i] |= magnitude"),
    ]


def binary_mutants():
    yield binary._multiple, calls((0xFFF, 0xAE3), (43, 0x1D1)), [
        ("message & 1", "message & 2"),
        ("result ^=", "result |="),
        ("message >>= 1", "message >>= 2"),
        ("generator <<= 1", "generator <<= 2"),
    ]
    yield binary._remainder, calls((0xAE3, 0xAE3), (0x1321, 0x1D1)), [
        ("value.bit_length() >=", "value.bit_length() >"),
        ("return value", "return divisor"),
    ]
    yield binary._extend, calls((0xAE3, 23), (0x63, 23)), [
        ("& 1", "& 0"),
        ("<< n", "<< (n - 1)"),
    ]
    yield binary.golay_syndrome, calls((0x800063,), (0xAE3,)), [
        ("word & 0x7FFFFF", "word"),
        ("<< 11", "<< 10"),
    ]
    yield binary.golay_decode, calls((0x63,), (0x800AE2,), (0xAE3,), (1,)), [
        ("word ^ correction", "word | correction"),
        ("None if correction", "word if correction"),
    ]
    yield binary.hamming_encode, calls((11, 7), (1499, 15)), [
        ("message >>= 1", "message >>= 2"),
        ("check >> i", "check >> (i+1)"),
        ("position & (position - 1)", "position & 1"),
    ]
    yield binary.hamming_syndrome, calls((5, 7), (137, 15)), [
        ("result ^=", "result |="),
        ("low_bit.bit_length()", "low_bit.bit_length() - 1"),
    ]
    yield binary.hamming_decode, calls((1, 7), (137, 15)), [
        ("word ^", "word |"),
        ("index - 1", "index"),
    ]
    yield binary._gf16_product, calls((7, 13), (8, 2)), [
        ("b & 1", "b & 2"),
        ("result ^=", "result |="),
        ("a ^= 0x13", "a ^= 0x19"),
        ("a & 16", "a & 8"),
    ]
    yield binary._bch_record, calls((5,), (7,)), [
        ("range(4)", "range(3)"),
        ("[0] + coefficients", "coefficients + [0]"),
        ("product[i] ^=", "product[i] |="),
        ("bit << i", "bit << (i + 1)"),
    ]


def compile_function(fn, source):
    # Use the same imports and globals, without modifying the loaded module.
    scope = dict(fn.__globals__)
    exec(compile(source, f"<{fn.__qualname__}>", "exec"), scope)
    return scope[fn.__name__]


def main():
    seen = set()
    totals = Counter()
    rejected = 0
    survivors = []
    for group in (field_mutants, polynomial_mutants, decoder_mutants, binary_mutants):
        for fn, probe, changes in group():
            source = dedent(inspect.getsource(fn))
            original = ast.dump(ast.parse(source))
            expected = probe(fn)
            if probe(compile_function(fn, source)) != expected:
                raise RuntimeError(f"recompilation changed {fn.__qualname__}")
            for anchor, replacement in changes:
                label = f"{fn.__qualname__}: {anchor!r} -> {replacement!r}"
                if source.count(anchor) != 1:
                    raise RuntimeError(f"missing or ambiguous site in {label}")
                modified = source.replace(anchor, replacement)
                tree = ast.dump(ast.parse(modified))
                if tree == original or (fn, tree) in seen:
                    raise RuntimeError(f"empty or duplicate mutation in {label}")
                seen.add((fn, tree))
                mutant = compile_function(fn, modified)
                try:
                    observed = probe(mutant)
                except (ValueError, RuntimeError) as error:
                    # Incidental failures (e.g. strict zip lengths) are suite errors.
                    trace = error.__traceback__
                    while trace.tb_next:
                        trace = trace.tb_next
                    checks = (field.require.__code__, binary._require.__code__)
                    if not isinstance(error, rs.DecodeError) and trace.tb_frame.f_code not in checks:
                        raise
                    rejected += 1
                else:
                    if observed == expected:
                        survivors.append(label)
                totals[group.__name__.removesuffix("_mutants")] += 1
    if survivors:
        raise RuntimeError("surviving mutations\n" + "\n".join(survivors))
    if len(seen) < 100:
        raise RuntimeError("too few distinct mutations")
    summary = " ".join(f"{name}={count}" for name, count in totals.items())
    print(f"mutations killed={len(seen)}/{len(seen)} changed={len(seen)-rejected} "
          f"rejected={rejected} {summary}")


if __name__ == "__main__":
    main()
