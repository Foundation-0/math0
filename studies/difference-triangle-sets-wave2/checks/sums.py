"""Accumulate every nonempty contiguous interval of consecutive gaps."""
import sys
from pathlib import Path


def inspect(n, k, limit, file):
    if n not in range(1, 26) or k not in range(5, 10) or not 0 < limit <= 1000:
        raise ValueError
    lines = Path(file).read_bytes().split(b'\n')
    if len(lines) != n + 1 or lines.pop():
        raise ValueError
    locations = {}
    lengths = []
    for i, line in enumerate(lines):
        fields = line.split(b' ')
        if len(fields) != k+1 or fields[0] != b'0':
            raise ValueError
        increments = []
        previous = 0
        for token in fields[1:]:
            if not token.isdigit() or token.startswith(b'0'):
                raise ValueError
            value = int(token)
            if not previous < value <= limit:
                raise ValueError
            increments.append(value - previous)
            previous = value
        lengths.append(sum(increments))
        for left in range(k):
            acc = 0
            for right in range(left, k):
                acc += increments[right]
                if acc in locations:
                    raise ValueError
                locations[acc] = (i, left, right)
    if max(lengths) != limit or len(locations) != n*k*(k+1)//2:
        raise ValueError
    holes = [v for v in range(1, limit+1) if v not in locations]
    print(n, k, limit, sum(lengths), len(locations), *holes)


if len(sys.argv) < 5 or (len(sys.argv)-1) % 4:
    sys.exit(2)
status = 0
for offset in range(1, len(sys.argv), 4):
    try:
        inspect(*map(int, sys.argv[offset:offset+3]), sys.argv[offset+3])
    except (ValueError, OSError):
        print('INVALID')
        status = 1
sys.exit(status)
