"""Validate certificate input types before integer operations or comparison."""


def fields(row, *keys):
    # Equality alone would allow True in place of 1 or 0.0 in place of 0.
    def valid(value):
        if type(value) is list:
            return all(valid(item) for item in value)
        return value is None or type(value) is int

    if (type(row) is not dict or not all(valid(v) for v in row.values())
            or not all(type(row.get(k)) is int for k in keys)):
        raise ValueError("invalid certificate fields")
    return tuple(row[k] for k in keys)
