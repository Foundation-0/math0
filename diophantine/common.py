"""Validation shared by the Python readers."""


def require(condition, message="invalid certificate"):
    if not condition:
        raise ValueError(message)
