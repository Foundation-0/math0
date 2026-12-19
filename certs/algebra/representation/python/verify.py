"""Generate the unique record stream or compare a file with its reconstruction."""

import hashlib
from pathlib import Path
import sys

# Isolated mode omits the script directory from the import path.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from groups import groups
from molien import molien
from young import young


class Corpus:
    def __init__(self, stream, generate):
        self.stream = stream
        self.generate = generate
        self.hasher = hashlib.sha256()
        self.records = 0

    def emit(self, tag, *values):
        if any(type(v) is not int for v in values):
            raise ValueError("expected integer witness")
        record = (tag + " " + " ".join(map(str, values)) + "\n").encode("ascii")
        self.records += 1
        if self.generate:
            self.stream.write(record)
        elif self.stream.readline(len(record) + 1) != record:
            raise ValueError(f"record {self.records} differs from expected {tag}")
        self.hasher.update(record)

    def digest(self):
        self.emit("CERT", 1)
        groups(self.emit)
        young(self.emit)
        molien(self.emit)
        self.emit("END", self.records)
        if not self.generate and self.stream.read(1):
            raise ValueError("trailing data")
        return self.hasher.hexdigest()


def main(args):
    generate = len(args) == 2 and args[0] == "--generate"
    if len(args) != 1 and not generate:
        raise ValueError("usage: verify.py [--generate] FILE")
    with open(args[-1], "wb" if generate else "rb") as stream:
        digest = Corpus(stream, generate).digest()
    print(digest)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (ValueError, OSError) as error:
        sys.exit(f"reject: {error}")
