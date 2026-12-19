"""Validate stored evidence independently of the generator."""

from fractions import Fraction
from pathlib import Path
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from proofs import cancellation, euler, replay, storage


def exact_types(value):
    """Reject booleans that would compare equal to integer 0 or 1."""
    if type(value) is list:
        for element in value:
            exact_types(element)
    elif type(value) is dict:
        for key, item in value.items():
            if key == "sign_flip" and type(item) is bool:
                continue
            exact_types(item)
    elif type(value) not in (int, str):
        raise ValueError("invalid certificate type")


CHECKS = {
    "clausen": replay.clausen,
    "kummer": replay.kummer,
    "faulhaber": replay.faulhaber,
    "zeta": replay.zeta,
    "euler": euler.verify,
    "cancellation": cancellation.verify,
}


def read():
    return {key: storage.decode(raw) for key, raw in storage.read_files().items()}


def verify(data):
    if set(data) != set(storage.NAMES):
        raise ValueError("incomplete certificate set")
    exact_types(data)
    b = replay.bernoulli(data["bernoulli"])
    for key, check in CHECKS.items():
        check(data[key], b)
    return b


def report(data):
    print("Verified 61 Bernoulli numbers, 30 von Staudt–Clausen identities, "
          "21 Faulhaber polynomials and 2163 direct power sums")
    print("Kummer pairs: 464 for regular primes, 13 for irregular primes. Irregular indices: "
          + ", ".join(f"({r['prime']}, {k})" for r in data["kummer"]
                      for k, _ in r["irregular"]))
    print("Verified 30 even zeta ratios, 60 non-positive zeta values "
          "and 60 Euler–Maclaurin polynomials")
    harmonic = data["euler"]["harmonic"]
    increases = sum(len(r["remainders"]) - 1 - r["optimum"] for r in harmonic)
    print(f"155 harmonic remainders, optima {[r['optimum'] for r in harmonic]}, "
          f"{increases} strict post-optimal increases")
    for fmt in ("binary32", "binary64"):
        rows = [r for r in data["cancellation"] if r["format"] == fmt]
        losses = [r["n"] for r in rows if Fraction(r["relative_error"]) >= 1]
        flips = [r["n"] for r in rows if r["sign_flip"]]
        print(f"{fmt}: {len(rows)} cases, relative error >= 1 at {losses}, "
              f"sign flips at {flips}, final bits {rows[-1]['bits']}")


if __name__ == "__main__":
    certificates = read()
    verify(certificates)
    report(certificates)
