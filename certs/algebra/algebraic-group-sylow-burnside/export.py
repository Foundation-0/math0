"""Translate the corpus to whitespace-delimited native input without arithmetic."""


def records(data):
    yield [len(data["groups"])]
    for group in data["groups"]:
        sylow = [s for s in data["sylow"] if s["name"] == group["name"]]
        yield [len(group["table"]), 0]
        yield from group["table"]
        yield [len(group["center"]), len(group["classes"])]
        for c in group["classes"]:
            yield [c["members"][0], len(c["members"]), len(c["centralizer"])]
        yield [len(sylow)]
        for s in sylow:
            yield [s["p"], s["power"], s["count"]]
            for subgroup, normalizer in zip(s["subgroups"], s["normalizers"], strict=True):
                yield [len(normalizer), *subgroup]

    yield [sum(len(action["counts"]) for action in data["actions"])]
    for action in data["actions"]:
        for case in action["counts"]:
            yield [action["degree"], len(action["perms"]), case["k"], case["orbits"]]
            for perm, fixed in zip(action["perms"], case["fixed"], strict=True):
                yield [*perm, fixed]


def write(data, path):
    with path.open("w", encoding="ascii", newline="\n") as stream:
        for fields in records(data):
            print(*fields, file=stream)
