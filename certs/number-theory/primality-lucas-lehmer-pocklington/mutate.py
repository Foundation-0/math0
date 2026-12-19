"""Fail closed on structural damage and on false mathematical premises."""

import runpy
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory

# Isolated mode omits the script directory from the module search path.
verifier = runpy.run_path(str(Path(__file__).with_name("verify.py")))
Invalid = verifier["Invalid"]
check = verifier["Checker"]()
data = verifier["DATA"]
read_data = verifier["read_data"]
rejections = 0


def reject(function, *args, reason=None):
    global rejections
    try:
        function(*args)
    except Invalid as exc:
        if reason and str(exc) != reason:
            raise RuntimeError(f"expected {reason}, got {exc}") from exc
        rejections += 1
        return
    raise RuntimeError(f"accepted corruption in {function.__name__}")


def wire_tests():
    with TemporaryDirectory() as tmp:
        dest = Path(tmp) / "data"
        shutil.copytree(data, dest)
        manifest = dest / "SHA256SUMS"
        sums = manifest.read_bytes()
        manifest.write_bytes(sums[1:])
        reject(read_data, dest, reason="SHA256SUMS")
        manifest.write_bytes(sums)
        path = dest / "pratt.jsonl"
        # Same number of records, different but still valid JSON.
        payload = path.read_bytes()
        path.write_bytes(payload.replace(b'"a":0', b'"a":1', 1))
        reject(read_data, dest, reason="SHA256SUMS")
        path.unlink()
        reject(read_data, dest, reason="file set")
    for payload in (b'{"x":1,"x":2}\n', b'{"a": 2}\n', b'{"a":2}', b'{\n', b'\xff\n'):
        reject(verifier["parse"], payload)


def damage_tree(tree, verify, row):
    # Recheck the entire containing record after each individual change.
    witness = tree["a"]
    tree["a"] = 1
    reject(verify, row)
    tree["a"] = witness
    for pair in tree["factors"]:
        exponent = pair[0]
        pair[0] = 0
        reject(verify, row)
        pair[0] = exponent
        damage_tree(pair[1], verify, row)


def semantic_tests(corpus):
    for name, rows in corpus.items():
        for wrong in (rows[1:], rows + rows[-1:], rows[::-1]):
            reject(verifier["coverage"], name, wrong)
        verify = getattr(check, name)
        for row in rows:
            reject(verify, dict(row, extra=1))
            for key, value in row.items():
                damaged = row.copy()
                del damaged[key]
                reject(verify, damaged)
                if type(value) is int:
                    damaged[key] = False
                    reject(verify, damaged)
                    damaged[key] = -1
                else:
                    damaged[key] = value[:-1] if value else [0]
                reject(verify, damaged)
            if name in ("pratt", "pocklington"):
                damage_tree(row, verify, row)
            if name == "mersenne":
                for child in row["factors"]:
                    damage_tree(child, verify, row)
                for i in range(len(row["residues"])):
                    row["residues"][i] ^= 1
                    reject(verify, row)
                    row["residues"][i] ^= 1


def near_misses(corpus):
    # Fermat passes, but the base is not a primitive root.
    reject(check.pratt, dict(corpus["pratt"][2], a=4), reason="primitive order")
    two, five = corpus["pratt"][0], corpus["pratt"][2]
    reject(check.pratt, dict(n=5, a=2, factors=[[1, two], [1, two]]), reason="prime power")
    reject(check.pratt, dict(n=5, a=2, factors=[[1, two]]), reason="incomplete factored part")
    # 561 passes Fermat at 5. Both order residues differ from 1, yet
    # gcd(66,561)=33 and gcd(255,561)=51, so non-equality alone is unsafe.
    reject(check.pocklington, dict(n=561, a=5, f=80, r=7, factors=[[4, two], [1, five]]),
           reason="Pocklington gcd")
    row = corpus["pocklington"][0]
    reject(check.pocklington, dict(row, f=33, r=64), reason="Pocklington bound or coprimality")
    reject(check.pocklington, dict(row, f=96, r=22), reason="Pocklington bound or coprimality")
    reject(check.pocklington, dict(row, a=4), reason="Pocklington gcd")
    reject(check.mersenne, dict(corpus["mersenne"][0], perfect=56, sigma=112),
           reason="even perfect number")
    # The negated square root is still nontrivial but absent from this chain.
    reject(check.carmichael, dict(corpus["carmichael"][0], x=561-67), reason="MR chain")
    reject(check.carmichael, dict(corpus["carmichael"][0], n=45, factors=[3, 3, 5]),
           reason="squarefree, at least three primes")
    reject(check.carmichael, dict(corpus["carmichael"][0], n=105, factors=[3, 5, 7]),
           reason="Korselt divisibility")
    reject(check.pseudoprime, dict(corpus["pseudoprime"][-1], reject=13), reason="MR bases")


if __name__ == "__main__":
    original = read_data(data)
    wire_tests()
    semantic_tests(original)
    near_misses(original)
    print(f"Python mutations rejected={rejections} PASS")
