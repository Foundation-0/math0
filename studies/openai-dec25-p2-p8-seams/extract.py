"""Extract byte-for-byte line intervals and index all topic hits in both TeX sources."""
from hashlib import sha256
from pathlib import Path
import re
import sys

T0 = Path(__file__).resolve().parents[2] / 'raw_t0' / 'dec25_tex'
DATA = (
 (2, 'Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch',
  37905, '4451ae992822dce548aab3df5862002a4883bafec0f4478838a4e368aac8f36f',
  '819-870 1810-1859 1893-1953 2023-2032 2152-2190 2266-2311 2372-2397 2423-2474 '
  '2491-2539 2559-2581 4802-4812 5623-5866 6075-6094 6130-6160 6424-6451 7930-8001 '
  '8072-8126 8240-8254 8485-8660 8674-8740 8767-8821 8825-8860 8894-8951 8960-8979 '
  '9188-9520 16447-16484 16814-16823 22982-23024 35880-36020',
  r'triangle|cycle|guard|\bdet\b|matching|three[- ]ax|three[- ]cut|three[- ]edge|Euler characteristic|triple slot|rrslot|feedback|width polynomial|int:forest'),
 (8, 'Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture',
  18051, '889a1afc9872aa783b6d3a0b364709e44f27f34dfe6f414ed85879bacedcd347',
  '118-136 646-674 837-841 2792-2813 4251-4281 6037-6042 8515-8529 8613-8626 '
  '8682-9012 9094-9112 9144-9153 9234-9243 9383-9522 14283-14323 14386-14421 '
  '14446-14568 14601-14636 14860-14896 15502-15510 15611-15623 16821-16823 16986-16988',
  r'p\s*(?:[=<>]|\\(?:ne|neq|gt|ge))\s*2\b|\b2-adic|dyadic|\btwo\b|\$2\$|Kato|\bsign\w*|phase|parity|cyclotomic|glu(?:e|ing)|Smith form|Hadamard|Walsh|character table|equivariant|congruence'),
)

def extract(folder):
    out = bytearray()
    for tag, stem, n, digest, spans, terms in DATA:
        path = folder / (stem + '-December-25-2026.tex')
        raw = path.read_bytes()
        lines = raw.splitlines(keepends=True)
        if len(lines) != n or sha256(raw).hexdigest() != digest:
            raise ValueError('T0 length or digest changed for ' + path.name)
        scan = re.compile(terms,re.I)
        hits = [str(i) for i,line in enumerate(lines,1) if scan.search(line.decode())]
        out.extend((f'=== P{tag} {path.name} | {n} lines | SHA256 {digest} ===\n'
                    f'Full-file search (case insensitive) {terms}\n'
                    f'{len(hits)} matching lines, one-based\n' + ' '.join(hits)+'\n').encode())
        for span in spans.split():
            start, end = map(int, span.split('-'))
            out.extend(f'\n=== P{tag} L{start}-L{end} inclusive ===\n'.encode())
            out.extend(b''.join(lines[start-1:end]))
    return out

if __name__ == '__main__':
    sys.stdout.buffer.write(extract(Path(sys.argv[1]) if len(sys.argv)>1 else T0))
