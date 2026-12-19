"""Materialize the Holt-Royle graph6 records in the order used by the certificates.

Usage: python3 -I -B catalog.py ARCHIVE_DIR OUTPUT_DIR
Each alltransN.tar is checked against a pinned SHA-256 before extraction.
"""
from pathlib import Path
from hashlib import sha256
from sys import argv
import tarfile
import gzip

PINNED = [
    (21, "2068e0e91f3b0e12d66061867aa5c9ff87b604432ed5a937a2562a9e6de2713c"),
    (25, "c328e9195c730e71d883f63105837a4489a722e739d8a13ee015e14e46045e05"),
    (27, "3a3a841ce361b4e4b76c4cd0e823adc2dda4e849ad89f2d85d70900186f314fc"),
    (33, "c0f0cdf68c5b983e311a7c6da98a559fe073c85e0180babfe2c21e81ecee6854"),
    (35, "a35d8c9fd056020fdd5a1dac8527be3cdb870657444f66d3db21c75a8fd1503b"),
    (39, "cf310576e168afbe8db8e12d51dc3bea0e7e18eca41c98772b54fae2e745554f"),
    (45, "c6c639c535a34610bd4b30ef7dc5624e6c05c0d440922374a9bc6462ad538d51"),
    (47, "4b271721e7d319a0018b5e5e5af7f5b73fb3e64547a85a499b7aad3d4004f58b"),
]


def main():
    if len(argv) != 3:
        raise SystemExit("usage: catalog.py ARCHIVE_DIR OUTPUT_DIR")
    source, target = Path(argv[1]), Path(argv[2])
    for n, expected in PINNED:
        archive = source.joinpath(f"alltrans{n}.tar")
        if sha256(archive.read_bytes()).hexdigest() != expected:
            raise ValueError(f"checksum mismatch: {archive.name}")
        with tarfile.open(archive, "r:") as tar, open(target.joinpath(f"{n}.g6"), "wb") as out:
            members = [f"alltrans{n}_k={d:02d}.gz" for d in range(0, n, 2)]
            if sorted(tar.getnames()) != members:
                raise ValueError(f"unexpected members in {archive.name}")
            for m in members:
                out.write(gzip.decompress(tar.extractfile(m).read()))
    print("catalogue archives match pinned SHA-256 values")


if __name__ == "__main__":
    main()
