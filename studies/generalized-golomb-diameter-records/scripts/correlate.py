"""Independent validation by binary autocorrelation of one-based sets."""
import sys
from pathlib import Path

# Each list is indexed by the number of marks minus its initial order.
# Entries give interval size, then the previous diameter and modular comparison.
GRIDS = (
    (2, 20, [149, 167], [162, 174], [156, 174]),
    (3, 19, [84, 95, 106, 118, 131, 146, 160, 178, 192, 210],
     [87, 116, 122, 129, 144, 150, 161, 189, 197, 216],
     [87, 116, 119, 129, 144, 150, 161, 189, 197, 216]),
)


def read_number(word):
    if not word.isdigit() or (word.startswith(b"0") and len(word) != 1):
        raise RuntimeError("invalid unsigned integer")
    return int(word)


def intervals(stream):
    examined = slots = tested = 0
    for cap, first, sizes, printed, computed in GRIDS:
        for index, width in enumerate(sizes):
            cardinality = first + index
            raw = stream.readline()
            if not raw.endswith(b"\n"):
                raise RuntimeError("missing row or final newline")
            fields = [read_number(word) for word in raw[:-1].split(b" ")]
            if fields[:3] != [cap, cardinality, width-1] or len(fields) != cardinality+4:
                raise RuntimeError("wrong parameters or cardinality")
            if fields[3] > 0xffffffff or width > min(printed[index], computed[index]):
                raise RuntimeError("invalid seed or comparison")
            bits = 0
            for mark in fields[4:]:
                position = mark + 1
                if position > width or position < bits.bit_length():
                    raise RuntimeError("mark outside the interval or out of order")
                bits |= 1 << position
            if bits.bit_count() != cardinality or bits.bit_length() != width+1 or bits & 3 != 2:
                raise RuntimeError("wrong population or boundary")
            counts = [(bits & (bits >> shift)).bit_count() for shift in range(1, width)]
            if max(counts) != cap or 2*sum(counts) != cardinality*(cardinality-1):
                raise RuntimeError("autocorrelation violation")
            tested += len(counts)
            holes = ((1 << (width+1))-2) ^ bits
            while holes:
                point = holes & -holes
                union = bits | point
                for offset in range(1, width):
                    if (union & (union >> offset)).bit_count() > cap:
                        break
                else:
                    raise RuntimeError("a further mark fits")
                holes ^= point
                slots += 1
            examined += 1
    if stream.read(1):
        raise RuntimeError("trailing input")
    print(f"Autocorrelation verified for {examined} rulers, {tested} shifts, {slots} vacancies")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        path = Path(__file__).resolve().parent.parent / "data" / "rulers.txt"
    else:
        _, path = sys.argv
    with open(path, "rb") as binary:
        intervals(binary)
