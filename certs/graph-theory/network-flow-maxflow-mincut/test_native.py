"""Black-box checks of the native decimal reader and certificate rejection."""

from pathlib import Path
import subprocess
import sys


FLOW = '4 3 1 1  0 1 1 1  1 2 2 1  2 3 2 1'
BOARD = '3 3 4 1 3 1  1 1  1 0  6 4'
MAX = 2**63 - 1


def stream(flow=FLOW, board=BOARD):
    return f'1 1\n{flow}\n{board}\n'


def corruptions():
    overflow = 'integer out of range'
    syntax = 'expected unsigned decimal integer'
    invalid = 'invalid certificate'
    yield '', syntax
    yield '0 1', 'expected positive count'
    yield '131073 1', overflow
    yield stream().rstrip()[:-1], syntax
    yield stream() + '0', 'trailing input'
    yield stream().replace('4 3', '4.0 3'), 'invalid integer'
    yield stream().replace('4 3', '4 -3'), syntax
    yield stream('1 0 0 1'), 'identical terminals'
    yield stream('61 0 0 1'), overflow
    yield stream('4 4097'), overflow
    yield stream('2 0 0 4'), overflow
    yield stream('2 0 ' + '9' * 100 + ' 1'), overflow
    yield stream(f'2 2 0 1  0 1 {MAX} 0  1 0 1 0'), overflow
    yield stream('2 1 0 1  0 2 1 0'), overflow
    yield stream('2 1 0 1  0 1 0 0'), 'loop or zero capacity'
    yield stream('2 1 0 1  1 1 2 0'), 'loop or zero capacity'
    yield stream('2 1 0 1  0 1 1 -1'), syntax
    yield stream(f'2 1 1 1  0 1 1 {MAX}'), invalid
    yield stream(FLOW.replace('1 2 2 1', '1 2 2 2')), invalid  # interior only
    yield stream(FLOW.replace('4 3 1 1', '4 3 1 3')), invalid  # unsaturated cut
    yield stream('3 2 0 1  0 1 1 1  1 0 1 1'), invalid  # backward flow
    yield stream(board='3 3 8 1 3 1'), overflow
    yield stream(board=BOARD[:-1] + '8'), overflow
    yield stream(board=BOARD[:-1] + '6'), invalid  # two matches in a row
    yield stream(board=BOARD.replace('1 0', '1 1')), invalid  # reused right vertex
    yield stream(board=BOARD.replace('4 1 3 1', '4 2 3 1')), invalid  # uncovered
    yield stream(board=BOARD.replace('4 1 3 1', '4 1 5 1')), invalid  # Hall deficit


def main(executable):
    def run(data, reason=None):
        result = subprocess.run([executable], input=data, text=True, capture_output=True,
                                timeout=10, check=False)
        if reason is None:
            ok = (result.returncode == 0 and not result.stderr
                  and 'differing_bits=0' in result.stdout)
        else:
            ok = result.returncode == 1 and f'native: {reason}' in result.stderr
        if (not ok or 'Sanitizer' in result.stderr or 'runtime error:' in result.stderr):
            raise RuntimeError(f'input {data!r}, expected {reason!r}, got {result!r}')

    run(stream())
    run(stream(f'2 1 {MAX} 1  0 1 {MAX} {MAX}'))
    run(stream('60 0 0 1', '1 60 1 0 0 0 ' + str(1 << 59) + ' ' + str(1 << 59)))
    count = 0
    for bad, reason in corruptions():
        run(bad, reason)
        count += 1
    print(f'Native input valid=3 mutations={count} PASS')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
