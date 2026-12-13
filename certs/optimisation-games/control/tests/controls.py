"""A fixed negative corpus, separate from internal fault injection."""
from corpus import examples, grid
from faults import omissions, state_faults


def mathematical():
    yield from state_faults()
    for row in grid():
        yield row[:-1] + ("0" if row[-1] == "1" else "1")
    for row in examples():
        tag, *rest = row.split()
        if tag in ("CT", "DT", "EDGE"):
            yield row[:-1] + ("0" if row[-1] == "1" else "1")
        if tag in ("BOX", "SEG", "DIP"):
            stop = len(rest) - (3 if tag == "BOX" else 0)
            for j in range(stop-4, stop):
                fields = rest.copy()
                fields[j] = str(1-int(fields[j]))
                yield " ".join([tag, *fields])
        if tag == "FLIP":
            for j in range(len(rest)):
                fields = rest.copy()
                fields[j] = str(1 + int(fields[j])) if j >= 5 else "0"
                yield " ".join([tag, *fields])
    yield from (
        "CT 1 1 0 0", "DT 1 1 0 1", "DT 1 1 1 1",
        "BOX 3 0 2 2 1 2 3 3 2 1 1 0 1 15 3 1",
        "BOX 3 1 2 2 1 2 3 3 2 1 1 0 1 16 3 1",
        "BOX 3 1 2 2 1 2 3 3 2 1 1 0 1 15 1 1",
        "BOX 3 1 2 2 1 2 3 3 2 1 1 0 1 15 3 2",
        "BOX 3 1 2 2 1 2 3 3 2 1 1 0 1 15 0 1",
        "BOX 3 1 2 2 1 2 3 3 2 1 1 0 1 15 3 0",
        "BOX 3 3 2 2 1 2 3 3 2 1 1 0 1 15 3 1",
        "SEG 1 2 2 1 5 3 3 9/8 3 1 1 0 1",
        "DIP 1 2 2 1 5 3 3 9/8 383/128 1 1 0 1",
        "SEG 1 2 2 1 3/2 3 3 2 3 1 1 1 1",
    )


def groups():
    # Deletion is tested on one fixed instance per schema. In a stream of
    # unrelated records an altered dimension can denote a different problem.
    samples = {}
    for row in examples():
        samples.setdefault(row.split()[0], row)
    yield "false_claims", list(dict.fromkeys(mathematical()))
    yield "omissions", [bad for row in samples.values() for bad in omissions(row)]
    malformed = ["", "UNKNOWN", "ct 1 1 1 1", " CT 1 1 1 1", "CT  1 1 1 1",
                 "DT 1 0 1 1 ", "CT 1 1 1 1 0", "CT 1 1 1\t1", "CT 1 1 1 1\r",
                 "CT 0 1 1", "CT 11 1 1", "CT 1 1 1 2", "DT 1 1 1 false",
                 "CT 1 1 1 1\x00", "CT 1 1 1 " + "1"*16384]
    for token in ("00", "-0", "+1", "01", "1/01", "1/0", "0/2", "2/2", "1/1",
                  "1/00", "1/-1", "1.0", "1e0", "NaN", "true", "0x1", str(2**127)):
        malformed.append(f"CT 1 {token} 1 1")
    # Respell both accepted and rejected evidence.
    for row in (*samples.values(), *state_faults()):
        fields = row.split()
        for i in range(1, len(fields)):
            bad = fields.copy()
            bad[i] = ("-0" + bad[i][1:]) if bad[i].startswith("-") else "0" + bad[i]
            malformed.append(" ".join(bad))
    yield "malformed", malformed
