"""Count common neighbours and edges in induced neighbourhoods with integer masks."""

from math import comb
from pathlib import Path
from re import findall
from sys import argv

N = 35


def decode(buf):
    if len(buf) != N * (N + 1):
        raise ValueError("wrong byte count")
    masks = [[0] * N for _ in range(4)]
    for offset, code in enumerate(buf):
        x, y = divmod(offset, N + 1)
        if y == N:
            if code != 10:
                raise ValueError("missing newline")
        elif x == y:
            if code != 45:
                raise ValueError("loop")
        elif 48 <= code <= 51:
            masks[code - 48][x] |= 1 << y
        else:
            raise ValueError("unknown colour")
    for graph in masks:
        for v, neighbours in enumerate(graph):
            transpose = sum(((m >> v) & 1) << u for u, m in enumerate(graph))
            if neighbours != transpose:
                raise ValueError("edge disagrees with reverse edge")
    return masks


def indices(bits):
    while bits:
        top = bits.bit_length() - 1
        yield top
        bits ^= 1 << top


def obstructions(graphs):
    diagonals = 0
    for layer in graphs[:3]:
        for x in range(N):
            for y in range(x):
                ways = (layer[x] & layer[y]).bit_count()
                diagonals += ways * (ways - 1) // 2
    black = graphs[-1]
    complete = 0
    for a, adj in enumerate(black):
        for b in indices(adj & ((1 << a) - 1)):
            common = adj & black[b] & ((1 << b) - 1)
            for c in indices(common):
                complete += (common & black[c] & ((1 << c) - 1)).bit_count()
    if diagonals % 2:
        raise ArithmeticError("unpaired cycle diagonals")
    return diagonals // 2, complete


def run():
    here = Path(__file__).with_name
    if len(argv) not in (1, 2):
        raise SystemExit("supply a single file or use the default")
    buf = bytearray((here("colouring.txt") if len(argv) == 1 else Path(argv[1])).read_bytes())
    graphs = decode(buf)
    result = obstructions(graphs)
    if result != (0, 0):
        raise SystemExit(f"forbidden counts {result}")
    proof = here("Quadrilateral.lean").read_bytes()
    constants = findall(rb"\| \.(\w+) => 0x([0-9a-f]+)", proof)
    if [key for key, _ in constants] != [b"red", b"green", b"blue", b"black"]:
        raise SystemExit("cannot read colour planes")
    for layer, (_, digits) in zip(graphs, constants, strict=True):
        value = int(digits, 16)
        for mask in layer:
            value, low = divmod(value, 1 << N)
            if low != mask:
                raise SystemExit("wrong colour plane")
        if value:
            raise SystemExit("out-of-range bit")
    for new, counts in [(51, (0, 71)), (48, (3, 0))]:
        buf[N + 1] = buf[1] = new
        if obstructions(decode(buf)) != counts:
            raise SystemExit("altered matrix did not give the required obstruction counts")
    sizes = " ".join(str(sum(map(int.bit_count, layer)) >> 1) for layer in graphs)
    print(f"vertices {N} edges {sizes}")
    print(f"four-sets {comb(N, 4)} forbidden cycles {result[0]} black cliques {result[1]}")
    print("Lean masks match and both edge mutations rejected")


if __name__ == "__main__":
    run()
