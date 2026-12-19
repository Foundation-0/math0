"""Largest positive-index factorial fibre modulo 5171, by a direct scan.

Confirms that the nine central cuts form the whole fibre of residue 1 and
that no other nonzero residue occurs more often. Exact integers only.
"""

P = 5171
CUTS = (1, 21, 867, 1571, 2585, 3599, 4303, 5149, 5169)


def fibres(p):
    table = {}
    value = 1
    for n in range(1, p):
        value = value * n % p
        table.setdefault(value, []).append(n)
    return table


def main():
    if any(P % d == 0 for d in range(2, 72)):
        raise ValueError("5171 is not prime")
    table = fibres(P)
    sizes = sorted((len(v) for v in table.values()), reverse=True)
    if tuple(table[1]) != CUTS:
        raise ValueError("fibre of 1 differs from the central cuts")
    if sizes[0] != 9 or sizes[1] >= 9:
        raise ValueError("unexpected maximum fibre")
    print(f"p={P} max_fibre={sizes[0]} residue=1 next={sizes[1]}")
    print("indices=" + ",".join(map(str, table[1])))


if __name__ == "__main__":
    main()
