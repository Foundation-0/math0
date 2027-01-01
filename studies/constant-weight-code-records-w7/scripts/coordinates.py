"""Read supports as coordinate lists and merge sorted lists for the distance."""
import math
import os


def evaluate(length, cardinality, record):
    folder = os.path.join(os.path.dirname(os.path.realpath(__file__)), "..", "data")
    blocks = []
    with open(os.path.join(folder, "code%d.txt" % length),
              encoding="ascii", newline="") as source:
        for index, line in enumerate(source):
            positions = []
            if len(line) != length + 1 or line[-1] != "\n":
                raise RuntimeError("line length", index)
            for column in range(length):
                if line[column] == "1":
                    positions.append(column)
                elif line[column] != "0":
                    raise RuntimeError("alphabet", index)
            if len(positions) != 7:
                raise RuntimeError("support", index)
            blocks.append(positions)
    if len(blocks) != cardinality or len(blocks) < record + 1:
        raise RuntimeError("unexpected number of lines")
    counts = {}
    pairs = 0
    for j, right in enumerate(blocks):
        for i in range(j):
            left = blocks[i]
            u = v = different = 0
            while u < 7 and v < 7:
                if left[u] == right[v]:
                    u += 1
                    v += 1
                elif left[u] < right[v]:
                    different += 1
                    u += 1
                else:
                    different += 1
                    v += 1
            different += (7-u) + (7-v)
            if different <= 7:
                raise RuntimeError("collision or short distance", i, j)
            pairs += 1
            counts[different] = 1 + counts.get(different, 0)
    if min(counts) != 8 or pairs != math.comb(cardinality, 2):
        raise RuntimeError("incomplete distance check")
    print(length, len(blocks), pairs, *(counts.get(k, 0) for k in (8, 10, 12, 14)))
    return pairs


def main():
    print("n words pairs d8 d10 d12 d14")
    checked = 0
    for params in [(37, 924, 918), (38, 1099, 1080), (39, 1308, 1266),
                   (40, 1561, 1512), (41, 1861, 1851), (42, 2181, 2109),
                   (43, 2297, 2250)]:
        checked += evaluate(*params)
    print("total", checked)


if __name__ == "__main__":
    main()
