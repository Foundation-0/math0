"""Checks stay active under optimized Python."""


class Rejected(ValueError):
    """An exact identity, data file or domain check failed."""


def require(condition, message):
    if not condition:
        raise Rejected(message)


def expect_rejection(check, *args):
    try:
        check(*args)
    except Rejected:
        return 1
    raise RuntimeError(f"undetected mutation in {check.__name__}")
