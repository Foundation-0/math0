"""Use a binary polynomial for each ruler. Shift by each marked position."""
import re
import sys


def audit(args):
    rows, gaps, m = map(int, args[:3])
    if not (1 <= rows <= 25 and 5 <= gaps <= 9 and 1 <= m <= 1000):
        return None
    pattern = re.compile(rb'0(?: [1-9][0-9]{0,3}){' + str(gaps).encode() + rb'}\n')
    union = span_sum = 0
    with open(args[-1], 'rb') as source:
        for _ in range(rows):
            line = source.readline(64)
            if pattern.fullmatch(line) is None:
                return None
            points = list(map(int, line.split()))
            if sorted(set(points)) != points or points[-1] > m:
                return None
            span_sum += points[-1]
            polynomial = sum(1 << i for i in points)
            for i in points:
                stripe = polynomial >> (1+i)
                if stripe & union:
                    return None
                union |= stripe
        if source.read(1):
            return None
    if union.bit_length() != m or union.bit_count()*2 != rows*gaps*(gaps+1):
        return None
    missing = ((1 << m) - 1) ^ union
    out = [rows, gaps, m, span_sum, union.bit_count()]
    while missing:
        low = missing & -missing
        out.append(low.bit_length())
        missing ^= low
    return ' '.join(map(str, out))


arguments = sys.argv[1:]
if not arguments or len(arguments) % 4:
    sys.exit(2)
failed = False
while arguments:
    try:
        answer = audit(arguments[:4])
    except (OSError, ValueError):
        answer = None
    arguments = arguments[4:]
    if answer is None:
        failed = True
    print(answer or 'INVALID')
sys.exit(int(failed))
