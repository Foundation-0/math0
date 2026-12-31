"""Compute all positive lags of the sums of binary autocorrelations."""
import os
import re
import sys

# Filename maps to number of marks, rulers, previous scope, and new scope.
SPEC = {
    "n14k7.txt": (8, 14, 498, 497),
    "n13k7.txt": (8, 13, 461, 460),
    "n11k7.txt": (8, 11, 391, 389),
    "n10k7.txt": (8, 10, 351, 350),
    "n9k7.txt": (8, 9, 317, 316),
    "n13k6.txt": (7, 13, 322, 320),
    "n11k6.txt": (7, 11, 273, 271),
    "n10k6.txt": (7, 10, 247, 245),
    "n9k6.txt": (7, 9, 221, 219),
    "n8k6.txt": (7, 8, 196, 194),
    "n7k6.txt": (7, 7, 170, 169),
    "n6k6.txt": (7, 6, 144, 143),
}


def audit(folder):
    if sorted(os.listdir(folder)) != sorted(SPEC):
        return "file list"
    certified = 0
    for filename, (width, height, reference, length) in SPEC.items():
        with open(os.path.join(folder, filename), "rb") as source:
            payload = source.read()
        form = rb"(?:0(?: [1-9][0-9]{0,2}){" + str(width - 1).encode() + rb"}\n){" + str(height).encode() + rb"}"
        if not re.fullmatch(form, payload):
            return "format, normalization or dimensions"
        words = []
        for record in payload.rstrip(b"\n").split(b"\n"):
            word = 0
            for token in record.split(b" "):
                mark = int(token)
                if mark < word.bit_length():
                    return "nonincreasing marks"
                word |= 1 << mark
            if word.bit_count() != width:
                return "weight"
            words.append(word)
        if max(words).bit_length() != length + 1 or length >= reference:
            return "scope"
        occupied = 0
        for lag in range(1, length + 1):
            count = sum(((bits >> lag) & bits).bit_count() for bits in words)
            if count > 1:
                return f"correlation at lag {lag}"
            occupied += count
        if occupied * 2 != height * width * (width - 1):
            return "pair total"
        certified += occupied
    print("Shift audit passed for", len(SPEC), "cells and", certified, "lags in use")
    return None


if __name__ == "__main__":
    location = sys.argv[-1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "..", "data")
    try:
        reason = audit(location)
    except OSError as problem:
        sys.exit(f"Shift audit rejected file, {problem}")
    if reason:
        sys.exit("Shift audit rejected " + reason)
