"""Negative controls. Each state record has full arity and exact numeric syntax."""

from collections.abc import Iterator


def omissions(line: str) -> Iterator[str]:
    """Delete each field once, including the tag. Equal neighbors can give repeats."""
    fields = line.split()
    for i in range(len(fields)):
        yield " ".join(fields[:i] + fields[i + 1:])


def state_faults() -> Iterator[str]:
    """Yield false state certificates without line endings."""
    # diag(1,2), B=e1, C=e2^T. Both Kalman ranks are 1, but the PBH
    # pairs are (2,1), (1,2). Corrupt one claim at a time.
    system = "SYS 2 1 1 1 0 0 2 1 0 0 1 1 2"
    for ranks in ("2 1 2 1 1 2", "1 2 2 1 1 2", "1 1 1 1 1 2",
                  "1 1 2 2 1 2", "1 1 2 1 2 2", "1 1 2 1 1 1"):
        yield f"{system} {ranks}"
    # Correct full ranks cannot excuse a missing eigenvalue or wrong multiplicity.
    yield "SYS 2 1 1 1 0 0 2 1 1 1 1 1 1 2 2 2 2 2 2"
    yield "SYS 2 1 1 0 1 0 0 0 1 1 0 0 1 2 2 2 2 2 2"

    # Invalid obstruction by stable mode, zero vector, visible mode, wrong
    # eigenvalue, or a right eigenvector that is not a left eigenvector.
    yield "OBSTRUCT 1 1 -1 0 -1 1"
    yield "OBSTRUCT 1 1 1 0 1 0"
    yield "OBSTRUCT 1 2 1 0 1 1 1"
    yield "OBSTRUCT 1 1 1 0 2 1"
    yield "OBSTRUCT 2 1 1 2 0 -1 0 1 1 1 0"

    # Wrong gain entries, nonmonic target and an uncontrollable realization
    # whose open-loop polynomial happens to coincide with the target.
    yield "PLACE 2 0 1 0 0 0 1 2 3 1 -2 3"
    yield "PLACE 2 0 1 0 0 0 1 2 3 1 2 -3"
    yield "PLACE 2 0 1 0 0 0 1 2 3 2 2 3"
    yield "PLACE 2 1 0 0 1 1 0 1 -2 1 0 0"

    # Each scalar family first spoils one reported equality. Then exact
    # Riccati equalities hold with a forbidden P, Q or R, respectively.
    yield "CARE 1 1 0 1 2 1 1 1 1"
    yield "CARE 1 1 0 1 1 1 1 -1 1"
    yield "CARE 1 1 0 1 1 1 1 1 2"
    yield "CARE 1 1 0 1 1 1 -1 -1 -1"
    yield "CARE 1 1 1/2 1 0 1 1 1 1"
    yield "CARE 1 1 -1 1 1 -1 1 -1 1"
    yield "DARE 1 1 1 1 1 1 1 1/2 1"
    yield "DARE 1 1 1 1 1/2 1 1 -1/2 1"
    yield "DARE 1 1 1 1 1/2 1 1 1/2 2"
    yield "DARE 1 1 1 1 1 2 -1 -1 -1"
    yield "DARE 1 1 2 1 0 1 3 3/2 3"
    yield "DARE 1 1 1 1 1 0 1 1 1"

    # The upper triangle alone conceals asymmetry of Q, R and P.
    yield "CARE 2 1 -1 0 0 -1 0 0 2 0 1 2 1 1 0 0 1 0 0 1 1"
    yield "DARE 1 2 0 0 0 1 1 0 1 1 1 0 0 1"
    yield "BRL 2 1 1 -1 0 0 -1 0 0 0 0 1 1 0 1 1 1 1 2 2"

    # Zero final residual pivot after a strictly positive one. Then an
    # indefinite residual, invalid gamma, negative storage and false pivots.
    yield "BRL 2 1 1 -1 0 0 -1 0 1 0 1 1 1 0 0 1 1 1 2 0"
    yield "BRL 2 1 1 -1 0 0 -1 0 1 0 2 1 1 0 0 1 1 1 2 -3"
    yield "BRL 1 1 1 -2 1 1 -1 1 1 2"
    yield "BRL 1 1 1 -2 0 1 0 1 1 3"
    yield "BRL 1 1 1 2 1 1 1 -1 -1 2"
    yield "BRL 1 1 1 -2 1 1 1 1 2 2"
    yield "BRL 1 1 1 -2 1 1 1 1 1 3"
