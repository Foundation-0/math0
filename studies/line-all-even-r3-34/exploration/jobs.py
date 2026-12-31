from itertools import product


def job(name, A, m, C=None, lim=36, G=None):
    if C is None:
        C = A
    if G is None:
        G = list(product(*(range(min(z) - m, max(z) + m + 1) for z in zip(*A, *C))))
    print(
        name, lim, *[i for L in (A, C, G) for i in [len(L), *(u for p in L for u in p)]]
    )


if __name__ == "__main__":
    for m in [4, 5, 6]:
        for i, A in enumerate(
            [
                [(0, 0), (2, 0), (0, 2), (-2, -2)],
                [(0, 0), (2, 0), (0, 2), (2, 4)],
                [(0, 0), (2, 0), (0, 2), (4, 0)],
                [(0, 0), (2, 0), (0, 2), (6, 0)],
            ]
        ):
            job(f"test{i}_{m}", A, m)
