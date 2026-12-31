# Union-closed three-set classification

See REPORT.md. Run from this directory: python3 -I -B verify_union_closed_exact.py (about 30 s).
fibre_pricing.py is a library module with no stdout. The four UnionClosedTriples*.lean files compile with plain lean and have no sorry.
The three Python modes give identical stdout and exit 0.

R4 (SHA-256 of stdout of verify_union_closed_exact.py): 34a4097d0c9a3494b172d03c51ddcea2ec15b9a0a2c447b3e9dd2bf506a7e8e4

The 27/55 and 23/47 pair controls reproduce [#311](https://github.com/Foundation-0/math0/pull/311); compare [#304](https://github.com/Foundation-0/math0/pull/304) for overlapping FC triple certificates.
