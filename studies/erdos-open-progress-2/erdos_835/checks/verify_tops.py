"""Independent check of the partial colouring via 17-element supersets."""
from collections import Counter
from pathlib import Path

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def parse(name, rows):
    data = Path(__file__).resolve().parent.parent.joinpath("data", "partial", name).read_text(encoding="ascii").splitlines()
    require(len(data) == len(rows), "wrong height")
    grid = []
    for line, width in zip(data, rows, strict=True):
        items = line.split()
        require(len(items) == width, "wrong width")
        require(all(s in {str(v) for v in range(17)} for s in items), "invalid symbol")
        grid.append(tuple(int(v) for v in items))
    return grid

p = parse("seed.txt", [8] * 15 + [105])
q = parse("triples.txt", [108] * 11)
require(q[0] == (0, 1, 2) + p[-1], "bad seed table")
fixed = tuple(range(17, 32))
ground = set(range(32))
lookup = {}
for line in q:
    x, y, z = line[:3]
    require(x < y < z, "unordered triple")
    for b in range(17):
        key = tuple(sorted(((x+b)%17, (y+b)%17, (z+b)%17)))
        require(key not in lookup, "duplicate orbit")
        lookup[key] = (b, line[3:])

def catalogue():
    for x in range(17):
        yield (x,) + fixed, x
        for y in range(x+1, 17):
            span = y-x
            short = min(span, 17-span)
            first = x if span < 9 else y
            for i in range(15):
                yield (x,y) + fixed[:i] + fixed[i+1:], (first+p[i][short-1])%17
            for z in range(y+1, 17):
                if (x,y,z) not in lookup:
                    continue
                b, line = lookup[x,y,z]
                for i in range(14):
                    for j in range(i+1,15):
                        idx = 105 - (15-i)*(14-i)//2 + j-i-1
                        rest = fixed[:i] + fixed[i+1:j] + fixed[j+1:]
                        yield (x,y,z)+rest, (b+line[idx])%17

def supersets(block):
    for point in ground.difference(block):
        yield bytes(sorted(block+(point,)))

def test():
    buckets = {}
    freq = Counter()
    store = {}
    for left, colour in catalogue():
        for block in (left, tuple(sorted(ground.difference(left)))):
            require(block not in store and len(set(block)) == 16, "bad block")
            store[block] = colour
            freq[colour] += 1
            for top in supersets(block):
                mark = 1 << colour
                before = buckets.get(top,0)
                require(before & mark == 0, "repeated colour at a top")
                buckets[top] = before + mark
    require(len(store)==43384 and set(freq.values()) == {2552}, "coverage")
    h = Counter(n.bit_count() for n in buckets.values())
    require(sum(h.values())==300952 and h[17]==3197, "top counts")
    print("blocks", len(store), "tops", sum(h.values()), "complete", h[17])
    print("top histogram",sorted(h.items()))
    # Replace the old contribution at all tops of a changed block.
    caught = 0
    for i in range(15):
        for side in range(2):
            block = (i,i+1)+fixed[:i]+fixed[i+1:]
            if side:
                block = tuple(sorted(ground.difference(block)))
            corrupt = i+side
            old = store[block]
            require(corrupt != old, "control unchanged")
            clashes = [t for t in supersets(block)
                       if ((buckets[t] - (1<<old)) >> corrupt) & 1]
            require(bool(clashes), "missed mutation")
            caught += 1
    print("mutations rejected", caught, "of 30")
test()
