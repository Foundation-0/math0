"""Enumerate necessary prime cycle types, not permutations or colourings."""
from math import comb, isqrt


K = 16


def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def run():
    print("p ground_cycles fixed_points colour_cycles fixed_colours status")
    for p in filter(prime, range(3, 2 * K + 1)):
        for a in range(1, 2 * K // p + 1):
            f = 2 * K - p * a
            for b in range((K + 1) // p + 1):
                h = K + 1 - p * b
                if any(b != a - j for j in range(a + 1)
                       if 0 <= K - 1 - p * j <= f):
                    continue
                if not b:
                    status = "excluded: colour kernel"
                elif a % 2 == 0 and f % 2 == 0 and h == f // 2 + 1 and f // 2 > 1 and (f // 2) % 2:
                    status = "excluded: odd middle-layer slice"
                else:
                    status = "not excluded"
                print(p, a, f, b, h, status)
    v = comb(32, 16)
    print("orbit lower bounds without / with complement:", (v+20)//21, (v+41)//42)


if __name__ == "__main__":
    run()
