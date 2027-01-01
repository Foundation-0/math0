"""Convert a heht24 witness JSON to a plain whitespace text file for hverify.cpp."""
import json, sys
with open(sys.argv[1]) as fh:
    d = json.load(fh)
out = [f"{d['n']} {d['t']} {d['ks'][0]} {len(d['ks'])} {len(d['generators'])} {len(d['orbit_colors'])}"]
if not (len(set(d['ks'])) == 1):
    raise SystemExit("check failed: len(set(d['ks'])) == 1")
for g in d['generators']:
    out.append(' '.join(map(str, g)))
out.append(' '.join(map(str, d['orbit_colors'])))
with open(sys.argv[2], 'w') as fh:
    fh.write('\n'.join(out) + '\n')
