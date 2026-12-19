"""Validation is independent of interpreter optimization flags."""


class Invalid(ValueError):
    """A mathematical invariant or a certificate check failed."""


def require(condition, message):
    if not condition:
        raise Invalid(message)
