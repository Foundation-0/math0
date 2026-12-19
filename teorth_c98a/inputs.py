"""Fetch and authenticate the exterior table and Tiruviluamala's checker."""
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
URL = ("https://raw.githubusercontent.com/theslyprofessor/no-three-in-line-c98a/"
       "48557d072e1b41fdf676e5b7a3856cfcd0dcb4df/")
FILES = {
    "v96_c98a_record.dat": "f1a6d53554df77e30b2fc91056174dcd0058b105259b0fb18fa77b19f2109a8c",
    "verify_c98a.py": "ef25dc3b91439a6c47fd0a6aff1c8444b424e0774da0801da4206fb888aa5d62",
}


def fetch():
    for name, digest in FILES.items():
        path = HERE / name
        if path.is_file():
            data = path.read_bytes()
        else:
            with urlopen(URL + name, timeout=60) as response:
                data = response.read()
        if sha256(data).hexdigest() != digest:
            raise ValueError(name + " checksum")
        if not path.exists():
            with path.open("xb") as output:
                output.write(data)
        print("OK", name)


if __name__ == "__main__":
    fetch()
