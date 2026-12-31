"""Check the graph construction for a group and each possible remainder."""


def check():
    for r in range(12):
        a, b = divmod(r, 3)
        d = 8 - 2*a
        edges = set()

        def cycle(vertices):
            return {tuple(sorted((i, j))) for i, j in
                    zip(vertices, vertices[1:] + vertices[:1])}

        def number(i, j):
            return tuple(sorted((i, j)))

        for i in range(12):
            for step in range(1, d//2 + 1):
                edges.add(number(i, (i+step) % 12))
        if b == 1:
            for i in range(0, 12, 3):
                edges.remove((i, i+1))
        if b == 2:
            if d == 2:
                edges = cycle([2, 5, 8, 11])
            else:
                for edge in cycle([0, 1, 3, 4, 6, 7, 9, 10]):
                    edges.remove(edge)
        for j in range(r):
            excluded = j % 3 if j < 3*a else 2
            for i in range(12):
                if i % 3 != excluded:
                    edges.add((i, 12+j))
        for i in range(12+r):
            if sum(i in edge for edge in edges) != 8:
                raise ValueError(f"wrong gain for remainder {r}, team {i}")
    print("balanced construction passed all 12 remainders")


if __name__ == "__main__":
    check()
