"""Extract the neighbouring orders in the public graph archives to stdout."""
import sys
import zipfile
import re

for filename in sys.argv[1:]:
    with zipfile.ZipFile(filename) as z:
        for member in z.namelist():
            match = re.fullmatch(
                r'(?:iter[12](?:Up|Down)Xtra_150|new-bounds-and-exact-values/results/girth5/'
                r'(?:certs|no_literature))/n([0-9]+)(?:_e[0-9]+)?\.g6', member)
            if match and 185 <= int(match[1]) <= 210:
                for line in z.read(member).splitlines():
                    sys.stdout.buffer.write(line+b'\n')
