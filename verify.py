"""Reproduce the certificate corpus and compare every native output byte."""

import argparse
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from src import corpus, native, oracle, proofs


def regenerate():
    with tempfile.TemporaryDirectory(dir=corpus.DATA.parent) as directory:
        path = Path(directory) / corpus.DATA.name
        with path.open("wb") as stream:
            for row in corpus.records():
                line = corpus.encode(row)
                corpus.parse(line)
                stream.write(line)
        path.replace(corpus.DATA)


def verify_native():
    lib = native.load()
    paths = native.paths(lib)
    print("Dispatch", ", ".join(native.NAMES[isa] for isa in paths))
    for n in oracle.CHECKPOINTS:
        table = oracle.sieve(n)
        for isa in paths:
            batch = native.SieveBatch(lib, n)
            batch.run(isa)
            batch.check(table)
    print(f"Sieve through {n}, pi={table.pi}, M={table.mertens}, sum(phi)={table.summatory}")
    values = oracle.candidates()
    flags = bytes(proofs.is_prime64(n, 7) for n in values)
    if flags != bytes(proofs.is_prime64(n, 12) for n in values):
        raise ValueError("Python Miller-Rabin base sets disagree")
    if flags[:65536] != bytes((table.bits[k >> 3] >> (k & 7)) & 1 for k in range(65536)):
        raise ValueError("Miller-Rabin disagrees with the linear sieve")
    for bases in (7, 12):
        for isa in paths:
            batch = native.PrimeBatch(lib, values)
            batch.run(isa, bases)
            batch.check(flags)
    print(f"Miller-Rabin {len(values)} inputs per base set, {sum(flags)} primes")
    print("Differing output bits 0")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the corpus only")
    args = parser.parse_args()
    if args.write:
        regenerate()
        return
    with corpus.DATA.open("rb") as stream:
        counts = corpus.check(stream, corpus.records())
    print("Verified", sum(counts.values()), "records")
    print(" ".join(f"{k}={v}" for k, v in counts.items()))
    verify_native()


if __name__ == "__main__":
    main()
