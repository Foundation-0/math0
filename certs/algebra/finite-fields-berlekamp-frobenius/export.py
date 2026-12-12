"""Project the JSON witnesses to the native verifier's unsigned integer stream."""

import json
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"


def rows(name):
    with (DATA / name).open(encoding="ascii") as stream:
        yield from map(json.loads, stream)


def main():
    for field in rows("fields.jsonl"):
        print(field["p"], field["n"], field["modulus"])
        for _, inverse, _, trace, norm in field["elements"]:
            print(inverse, trace, norm)
    cases = list(rows("factors.jsonl"))
    print(len(cases))
    for case in cases:
        print(case["p"], len(case["f"]) - 1, len(case["basis"]))
        print(*case["f"])
        for row in case["Q"] + case["basis"]:
            print(*row)


if __name__ == "__main__":
    main()
