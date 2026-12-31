"""Use neighbourhood intersections, counting a square at both diagonals."""
import os
import sys
from math import comb


def require(condition, reason):
    if not condition:
        raise SystemExit(reason)


home = os.path.dirname(os.path.abspath(__file__))
require(len(sys.argv) in (1, 2), "one optional matrix expected")
filename = sys.argv[-1] if sys.argv[1:] else os.path.join(home, "colouring.txt")
with open(filename, encoding="ascii", newline="") as stream:
    graph = []
    for vertex in range(36):
        record = stream.read(37)
        require(len(record) == 37 and record.endswith("\n"), "malformed record")
        require(record[vertex] == "-", "malformed diagonal")
        links = {symbol: set() for symbol in "0123"}
        for pos in range(36):
            if pos == vertex:
                continue
            symbol = record[pos]
            require(symbol in links, "malformed alphabet")
            links[symbol].add(pos)
        graph.append(links)
    require(stream.read() == "", "malformed trailer")

sizes = []
for colour in "0123":
    directed = 0
    for u, neighbourhood in enumerate(graph):
        for v in neighbourhood[colour]:
            require(u in graph[v][colour], "malformed transpose")
            directed += 1
    sizes.append(directed // 2)

violations = []
for colour in "012":
    diagonals = 0
    for right, row in enumerate(graph):
        for left in range(right):
            shared = row[colour].intersection(graph[left][colour])
            diagonals += comb(len(shared), 2)
    require(diagonals % 2 == 0, "unpaired diagonals")
    violations.append(diagonals // 2)

# A unique descending chain visits each black clique.
black = [entry["3"] for entry in graph]
clique_count = 0
for top, adjacent in enumerate(black):
    for second in adjacent:
        if second >= top:
            continue
        both = adjacent & black[second]
        for third in both:
            if third < second:
                clique_count += sum(last < third for last in both & black[third])
violations.append(clique_count)
require(sum(violations) == 0, "forbidden counts " + " ".join(str(v) for v in violations))

with open(os.path.join(home, "SquareClique.lean"), encoding="utf-8") as source:
    content = source.read()
require(content.split("def size : Nat := ")[1].splitlines()[0] == str(len(graph)),
        "different size")
section = content.partition("def board : Colour → Nat\n")[2].split("\n\n", 1)[0]
definitions = section.splitlines()
require(len(definitions) == 4, "different board count")
for digit, definition, hue in zip("0123", definitions, ["red", "green", "blue", "black"]):
    prefix, separator, literal = definition.strip().partition(" => 0x")
    require(prefix == "| ." + hue and separator, "different board label")
    value = int(literal, 16)
    for outgoing in graph:
        value, line = divmod(value, 1 << 36)
        decoded = set()
        while line:
            bit = line & -line
            decoded.add(bit.bit_length() - 1)
            line -= bit
        require(decoded == outgoing[digit], "different witness for colour " + digit)
    require(value == 0, "different board width")
print("edges", *sizes, "violations", *violations)
