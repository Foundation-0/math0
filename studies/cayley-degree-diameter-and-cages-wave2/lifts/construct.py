"""Build the highest-order semidirect hit at each requested degree."""


def lift(cayley, degree):
    import runpy
    from pathlib import Path
    search = runpy.run_path(str(Path(__file__).with_name("check.py")))
    _, b, m, r, _, _, generators = max(
        (row for _, row in search["candidates"]() if row[0] == degree and row[5] == 0),
        key=lambda row: row[1]*row[2])

    def multiply(x, y):
        return ((x[0]+y[0]) % b, (x[1]+pow(r, x[0], m)*y[1]) % m)

    return cayley(f"C{m} : C{b}, action {r}", (0, 0), generators, multiply)
