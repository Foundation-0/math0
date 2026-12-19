"""Exercise the native reader and mathematical rejection paths by subprocess."""

from pathlib import Path
import subprocess
import sys


def examples(tokens):
    """Extract the cyclic and noncommutative groups of order six and one action."""
    start = 1
    groups = {}
    for _ in range(tokens[0]):
        n = tokens[start]
        classes = start + 2 + n*n + 1
        index = classes + 1 + 3*tokens[classes]
        rows = tokens[index]
        index += 1
        for _ in range(rows):
            _, power, count = tokens[index:index+3]
            index += 3 + (power+1)*count
        if n == 6:
            groups.setdefault(tokens[classes] == n, tokens[start:index])
        start = index
    start += 1
    degree, order = tokens[start:start+2]
    return groups[True], groups[False], tokens[start:start+4+order*(degree+1)]


def encode(group, action):
    return " ".join(map(str, [1, *group, 1, *action])).encode("ascii")


def change(items, index, value):
    mutated = items.copy()
    mutated[index] = value
    return mutated


def faults(cyclic, dihedral, action):
    base = encode(cyclic, action)
    yield base + b" 0", "trailing data or read error"
    yield base[:-1], "expected integer"
    yield b"1-" + base, "invalid separator"
    yield b"9"*25 + base, "integer above bound"
    yield encode(change(cyclic, 1, 1), action), "identity"
    yield encode(change(cyclic, 9, 1), action), "cancellation"

    # A 2x2 trade preserves cancellation, identity and all inverses.
    traded = cyclic.copy()
    for row in (1, 4):
        for column in (1, 4):
            cell = 2 + 6*row + column
            traded[cell] = (cyclic[cell] + 3) % 6
    yield encode(traded, action), "associativity"

    yield encode(change(cyclic, 38, 5), action), "class equation or Sylow arithmetic"
    yield encode(change(cyclic, 41, 2), action), "class or centralizer"
    yield encode(change(cyclic, 42, 5), action), "class or centralizer"
    yield encode(change(cyclic, 43, cyclic[40]), action), "overlapping classes"
    p = 40 + 3*cyclic[39] + 1
    yield encode(change(cyclic, p, 4), action), "prime divisor"
    yield encode(change(cyclic, p+1, 4), action), "maximal prime power"
    yield encode(change(cyclic, p+3, 5), action), "normalizer"
    yield encode(change(cyclic, p+4, cyclic[p+5]), action), "repeated subgroup element"
    yield encode(change(cyclic, p+4, 1), action), "missing subgroup identity"
    yield encode(change(cyclic, p+5, 1), action), "subgroup closure"
    yield encode(cyclic[:p-1]+[0], action), "missing prime"

    # Remove two of three order-two subgroups. The resulting count of one
    # satisfies both counting conditions but violates the normalizer index.
    q = 40 + 3*dihedral[39] + 1
    truncated = dihedral[:q+2]+[1]+dihedral[q+3:q+6]+dihedral[q+12:]
    yield encode(truncated, action), "class equation or Sylow arithmetic"
    duplicate = dihedral.copy()
    duplicate[q+6:q+9] = dihedral[q+3:q+6]
    yield encode(duplicate, action), "duplicate subgroup"

    yield encode(cyclic, change(action, 2, 1)), "integer below bound"
    yield encode(cyclic, change(action, 3, 1)), "Burnside"
    yield encode(cyclic, change(action, 4, action[5])), "permutation"
    yield encode(cyclic, change(action, 4+action[0], 1)), "fixed count"
    duplicate = action.copy()
    size = action[0]+1
    duplicate[4+size:4+2*size] = action[4:4+size]
    yield encode(cyclic, duplicate), "duplicate action"


def main():
    executable = Path(sys.argv[1]).resolve()
    records = examples(list(map(int, Path(sys.argv[2]).read_bytes().split())))
    for group in records[:2]:
        subprocess.run([executable], input=encode(group, records[2]),
                       stdout=subprocess.DEVNULL, check=True)
    count = 0
    for payload, reason in faults(*records):
        result = subprocess.run([executable], input=payload, capture_output=True, check=False)
        if result.returncode != 1 or result.stderr != f"native rejection: {reason}\n".encode():
            raise RuntimeError(f"wrong rejection for {reason}: {result.stderr!r}")
        count += 1
    print(f"native input mutations={count} PASS")


if __name__ == "__main__":
    main()
