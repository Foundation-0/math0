#!/usr/bin/env python3
"""Independent verifier (shares no code with classify_multipartite_rigidity.py).

Oracle: the PRIMAL rigidity matrix R_d(K,p) (the producer used Gale matrices).
Exact int / Fraction / modular arithmetic only.  No floats, no assert statements.
usage: verify_multipartite_rigidity.py [--only S1,S2,...] [--dmax D] [--data FILE]

S0 primes, AST hygiene          S1 windows by brute force          S2 violators and exception lists
S3 minimal bases (both ways)    S4 reduction certificates          S5 exceptions: ranks and criteria (S5c: criteria only)
S6 rank formulas                S7 wedge and split stresses        S8 surplus table, extensions, families
S9 table digests                S10 Split-Q gap identity           S11 scope: singletons, parts larger than m
"""
import ast
import hashlib
import json
import os
import random
import sys
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd
from multiprocessing import Pool

Q1 = 2305843009213693951
Q2 = 2147483647
HERE = os.path.dirname(os.path.abspath(__file__))
PROCS = min(10, os.cpu_count() or 1)
QDMAX = 13                     # exact rational primal rank for every exception up to here
SEALED_DMAX = 16               # the dataset is sealed through here; --dmax must stay within 2..SEALED_DMAX
EXTENDED_DMAX = 20             # producer-only extension that is present in the dataset
SECTIONS = ("S0", "S1", "S2", "S3", "S4", "S5", "S5c", "S6", "S7", "S8", "S9", "S10", "S11")
RQ_DMAX = 13                   # pinned independently of QDMAX: every exception up to here must get an exact
RQ_EXTRA = {15: ((17, 7, 4, 4, 2),),                            # rational primal rank; beyond RQ_DMAX only
            16: ((17, 8, 6, 5), (18, 6, 5, 5, 2), (19, 6, 6, 4, 2), (20, 7, 5, 4, 2), (20, 9, 5, 5),
                 (23, 8, 4, 4, 2))}                             # these pinned tuples may get one
RQ_COUNT = {8: 1, 9: 4, 10: 11, 11: 22, 12: 45, 13: 87, 14: 0, 15: 1, 16: 6}
WINDOW = {8: 74255, 9: 384575, 10: 2009875, 11: 10615530, 12: 56627218, 13: 304790690, 14: 1653652276,
          15: 9035811640, 16: 49686252284, 2: 2, 3: 9, 4: 78, 5: 503, 6: 2744, 7: 14386}
VIOL = {2: 0, 3: 0, 4: 3, 5: 12, 6: 36, 7: 87, 8: 191, 9: 383, 10: 715, 11: 1268, 12: 2183, 13: 3628,
        14: 5835, 15: 9170, 16: 14166}
NEXC = {8: 1, 9: 4, 10: 11, 11: 22, 12: 45, 13: 87, 14: 157, 15: 256, 16: 432}
MINDIM_K = {3: 8, 4: 11, 5: 13, 6: 15, 7: 17}
ESCAPE_O = {
    13: [(15, 6, 5, 4), (16, 7, 4, 4), (17, 7, 4, 4)],
    14: [(17, 6, 5, 5), (18, 6, 5, 5), (18, 6, 6, 4), (19, 6, 6, 4), (19, 7, 5, 4),
         (20, 7, 5, 4), (22, 8, 4, 4), (23, 8, 4, 4)],
    15: [(17, 7, 4, 4, 2), (20, 6, 6, 5), (20, 7, 5, 5), (21, 6, 6, 5), (21, 7, 5, 5),
         (22, 6, 6, 5), (22, 7, 5, 5), (23, 7, 5, 5), (23, 7, 6, 4), (24, 7, 6, 4),
         (25, 8, 5, 4), (26, 8, 5, 4), (29, 9, 4, 4), (30, 9, 4, 4)],
    16: [(17, 8, 6, 5), (18, 6, 5, 5, 2), (18, 6, 6, 4, 2), (19, 6, 6, 4, 2), (19, 7, 5, 4, 2),
         (20, 7, 5, 4, 2), (20, 9, 5, 5), (22, 6, 6, 6), (22, 8, 4, 4, 2), (23, 6, 6, 6),
         (23, 7, 6, 5), (23, 8, 4, 4, 2), (24, 6, 6, 6), (24, 7, 6, 5), (25, 6, 6, 6),
         (25, 7, 6, 5), (25, 8, 5, 5), (26, 6, 6, 6), (26, 7, 6, 5), (26, 8, 5, 5),
         (27, 7, 6, 5), (27, 8, 5, 5), (28, 7, 7, 4), (28, 8, 5, 5), (29, 7, 7, 4),
         (29, 8, 5, 5), (29, 8, 6, 4), (30, 8, 6, 4), (32, 9, 5, 4), (33, 9, 5, 4),
         (37, 10, 4, 4), (38, 10, 4, 4)]}
ESCAPE_ALL = {15: [(17, 7, 4, 4, 2)],
              16: [(17, 8, 6, 5), (18, 6, 5, 5, 2), (19, 6, 6, 4, 2), (20, 7, 5, 4, 2), (20, 9, 5, 5), (23, 8, 4, 4, 2)]}
ESCAPE_HER = {16: [(17, 8, 6, 5), (20, 9, 5, 5)]}
# cumulative sha256 prefixes of the exception table and of the base-certificate table, dimensions 2..d
DIGESTS = {2: ("e3b0c44298fc1c149afbf4c8996fb924", "e3b0c44298fc1c149afbf4c8996fb924"),
           3: ("e3b0c44298fc1c149afbf4c8996fb924", "f0494af00363064c26a519ac7845aa25"),
           4: ("e3b0c44298fc1c149afbf4c8996fb924", "6c48c231fa7cda0f4bb3039f278b231e"),
           5: ("e3b0c44298fc1c149afbf4c8996fb924", "6c9e0f13eac22c9c418c75f6958b2a4c"),
           6: ("e3b0c44298fc1c149afbf4c8996fb924", "bcefa150686dfa58b700ef63b9382d51"),
           7: ("e3b0c44298fc1c149afbf4c8996fb924", "988f6a60e2ad2c975b671eae9e3ce775"),
           8: ("eca76a2ec512a3986b8d0928a25638b4", "c9fe681f9d544e84e5b867d56dc70eb4"),
           9: ("86726bda04765013bed2ca25996d794f", "dd60ffe623084047c5e322ed6eb52e30"),
           10: ("03f0cf3a217442f924601c592dc1d62f", "171f2b0ac7be048eba5aaba9db4a62b2"),
           11: ("fa0af3f1f416997523b7b14736d56ce2", "1c55500cc9d8047d9de442c15720256f"),
           12: ("d242a350424d09cc5d86fb9a70fad4aa", "80cd60172f422e29a0cb54b4a30ea190"),
           13: ("abceb625026050fbdf0dfe6729f55872", "c5a563d1c2120411dc3c3636f2ef7ee6"),
           14: ("cfe5febfb8dde8ecc05d2d86a00a21c0", "6f60fb7d1a508b3a41f4b09606902793"),
           15: ("c8102317c49147b62802617c46558819", "66ed9907a50b6b05faa5de8d9b7677f5"),
           16: ("463f58c9ab95719e5d43e133278b26c1", "88429e7f14a1bf7eaccf5888e1e26661")}
SPLITPASS10 = [(11, 7, 6), (13, 8, 5)]
# exceptions that keep singleton parts and pass Maxwell, P, O and every whole split
RAW_ESCAPE = {
    14: [(15, 6, 5, 4, 1), (17, 7, 4, 4, 1)],
    15: [(15, 6, 5, 4, 1, 1), (16, 7, 4, 4, 1, 1), (17, 7, 4, 4, 1, 1), (18, 6, 5, 5, 1), (19, 6, 6, 4, 1),
         (20, 7, 5, 4, 1), (23, 8, 4, 4, 1)],
    16: [(15, 6, 5, 4, 1, 1, 1), (16, 7, 4, 4, 1, 1, 1), (17, 6, 5, 5, 1, 1), (17, 7, 4, 4, 1, 1, 1), (17, 7, 4, 4, 2, 1),
         (18, 6, 5, 5, 1, 1), (18, 6, 6, 4, 1, 1), (19, 6, 6, 4, 1, 1), (19, 7, 5, 4, 1, 1), (20, 7, 5, 4, 1, 1),
         (22, 6, 6, 5, 1), (22, 8, 4, 4, 1, 1), (23, 7, 5, 5, 1), (23, 8, 4, 4, 1, 1), (24, 7, 6, 4, 1),
         (26, 8, 5, 4, 1), (30, 9, 4, 4, 1)]}
# pinned: the Proposition 6 family members inside the sealed range d <= 16 (d, parts, surplus)
FAM_SEALED = [(10, (17, 6, 6), 5), (10, (17, 6, 6), 5), (12, (27, 7, 7), 13), (14, (27, 7, 7, 2), 12),
              (14, (39, 8, 8), 23), (16, (53, 9, 9), 35)]
# pinned: centres and nonzero truncation corrections per dimension over the S10 job set (centre itself excluded);
# totals at dmax=16 are 156825 centres and 50447 corrections, of which 4174 are at dimension 2
GAP_CEN_D = {1: 8263, 2: 8259, 3: 8252, 4: 8245, 5: 4559, 6: 4576, 7: 4639, 8: 4806, 9: 867, 10: 1695,
             11: 3135, 12: 5619, 13: 9708, 14: 16159, 15: 26237, 16: 41806}
GAP_CORR_D = {1: 5853, 2: 4174, 3: 2877, 4: 1849, 5: 379, 6: 110, 7: 6, 8: 36, 9: 123, 10: 331,
              11: 754, 12: 1552, 13: 2961, 14: 5310, 15: 9104, 16: 15028}
SPLITPASS = {8: 0, 9: 0, 10: 2, 11: 5, 12: 10, 13: 25, 14: 47, 15: 88, 16: 151}
# pinned independently of the computation: the exact standalone whole-split-pass list for every d
SPLITPASS_LIST = {
    8: (),
    9: (),
    10: (
        (11, 7, 6), (13, 8, 5),
    ),
    11: (
        (13, 6, 5, 2), (15, 7, 4, 2), (15, 7, 7), (16, 8, 6), (19, 9, 5),
    ),
    12: (
        (13, 8, 5, 2), (13, 8, 8), (13, 9, 7), (14, 9, 7), (17, 6, 6, 2), (18, 7, 5, 2), (20, 8, 7), (21, 8, 4, 2),
        (22, 9, 6), (26, 10, 5),
    ),
    13: (
        (11, 10, 9), (13, 6, 5, 2, 2), (13, 8, 5, 3), (13, 10, 8), (14, 7, 4, 2, 2), (14, 7, 7, 2), (14, 8, 6, 2),
        (15, 7, 4, 2, 2), (15, 7, 7, 2), (15, 8, 6, 2), (16, 8, 6, 2), (16, 9, 8), (17, 9, 8), (18, 9, 8), (18, 10, 7),
        (19, 9, 5, 2), (19, 10, 7), (20, 10, 7), (22, 7, 6, 2), (24, 8, 5, 2), (25, 8, 8), (26, 9, 7), (28, 9, 4, 2),
        (29, 10, 6), (34, 11, 5),
    ),
    14: (
        (13, 8, 5, 2, 2), (13, 8, 8, 2), (13, 9, 7, 2), (13, 11, 9), (14, 7, 7, 3), (14, 9, 7, 2), (15, 7, 4, 3, 2),
        (15, 7, 7, 3), (15, 8, 6, 3), (15, 10, 9), (16, 6, 6, 2, 2), (16, 8, 6, 3), (16, 10, 9), (17, 6, 6, 2, 2),
        (17, 7, 5, 2, 2), (17, 8, 7, 2), (17, 11, 8), (18, 7, 5, 2, 2), (18, 8, 7, 2), (18, 11, 8), (19, 8, 7, 2),
        (19, 9, 5, 3), (19, 9, 6, 2), (20, 8, 4, 2, 2), (20, 8, 7, 2), (20, 9, 6, 2), (21, 8, 4, 2, 2), (21, 9, 6, 2),
        (21, 9, 9), (22, 9, 6, 2), (22, 9, 9), (22, 10, 8), (23, 9, 9), (23, 10, 8), (24, 10, 8), (25, 11, 7),
        (26, 10, 5, 2), (26, 11, 7), (27, 7, 7, 2), (27, 11, 7), (28, 8, 6, 2), (31, 9, 5, 2), (31, 9, 8), (33, 10, 7),
        (36, 10, 4, 2), (37, 11, 6), (43, 12, 5),
    ),
    15: (
        (13, 8, 5, 3, 2), (13, 10, 8, 2), (13, 11, 11), (13, 12, 10), (14, 7, 7, 2, 2), (14, 8, 6, 2, 2), (14, 9, 7, 3),
        (15, 7, 4, 2, 2, 2), (15, 7, 7, 2, 2), (15, 7, 7, 4), (15, 8, 6, 2, 2), (15, 9, 8, 2), (15, 11, 10),
        (16, 8, 6, 2, 2), (16, 8, 6, 4), (16, 9, 8, 2), (16, 10, 10), (16, 12, 9), (17, 6, 6, 3, 2), (17, 7, 4, 4, 2),
        (17, 8, 7, 3), (17, 9, 8, 2), (17, 10, 10), (17, 11, 9), (18, 7, 5, 3, 2), (18, 8, 7, 3), (18, 9, 8, 2),
        (18, 10, 7, 2), (18, 10, 10), (18, 11, 9), (19, 8, 7, 3), (19, 9, 5, 2, 2), (19, 9, 5, 4), (19, 9, 6, 3),
        (19, 10, 7, 2), (19, 10, 10), (19, 11, 9), (20, 8, 7, 3), (20, 9, 6, 3), (20, 10, 7, 2), (20, 10, 10), (20, 11, 9),
        (21, 7, 6, 2, 2), (21, 8, 4, 3, 2), (21, 9, 6, 3), (21, 10, 10), (21, 11, 9), (22, 7, 6, 2, 2), (22, 8, 8, 2),
        (22, 9, 6, 3), (22, 11, 9), (23, 8, 5, 2, 2), (23, 8, 8, 2), (23, 9, 7, 2), (24, 8, 5, 2, 2), (24, 8, 8, 2),
        (24, 9, 7, 2), (24, 12, 8), (25, 8, 8, 2), (25, 9, 7, 2), (25, 12, 8), (26, 9, 7, 2), (26, 10, 5, 3),
        (26, 10, 6, 2), (27, 9, 4, 2, 2), (27, 10, 6, 2), (27, 10, 9), (28, 9, 4, 2, 2), (28, 10, 6, 2), (28, 10, 9),
        (29, 10, 6, 2), (29, 10, 9), (29, 11, 8), (30, 11, 8), (31, 11, 8), (33, 8, 7, 2), (33, 12, 7), (34, 11, 5, 2),
        (34, 12, 7), (35, 9, 6, 2), (35, 12, 7), (37, 9, 9), (38, 10, 8), (39, 10, 5, 2), (41, 11, 7), (45, 11, 4, 2),
        (46, 12, 6), (53, 13, 5),
    ),
    16: (
        (13, 8, 5, 2, 2, 2), (13, 8, 8, 2, 2), (13, 11, 9, 2), (13, 12, 12), (14, 9, 7, 2, 2), (14, 14, 10),
        (15, 7, 7, 3, 2), (15, 8, 6, 3, 2), (15, 10, 9, 2), (15, 12, 11), (15, 13, 10), (16, 6, 6, 2, 2, 2),
        (16, 8, 6, 3, 2), (16, 8, 7, 2, 2), (16, 9, 8, 3), (16, 10, 9, 2), (16, 11, 11), (16, 12, 10), (17, 6, 6, 2, 2, 2),
        (17, 7, 5, 2, 2, 2), (17, 8, 6, 5), (17, 8, 7, 2, 2), (17, 9, 8, 3), (17, 11, 8, 2), (17, 11, 11), (17, 12, 10),
        (18, 6, 5, 5, 2), (18, 7, 5, 2, 2, 2), (18, 8, 7, 2, 2), (18, 8, 7, 4), (18, 9, 8, 3), (18, 9, 9, 2),
        (18, 10, 7, 3), (18, 10, 8, 2), (18, 11, 8, 2), (18, 11, 11), (18, 12, 10), (19, 6, 6, 4, 2), (19, 8, 7, 2, 2),
        (19, 8, 7, 4), (19, 9, 5, 3, 2), (19, 9, 5, 5), (19, 9, 6, 2, 2), (19, 9, 9, 2), (19, 10, 7, 3), (19, 10, 8, 2),
        (19, 11, 11), (19, 12, 10), (20, 7, 5, 4, 2), (20, 8, 4, 2, 2, 2), (20, 8, 7, 2, 2), (20, 8, 7, 4), (20, 9, 5, 5),
        (20, 9, 6, 2, 2), (20, 9, 6, 4), (20, 9, 9, 2), (20, 10, 7, 3), (20, 10, 8, 2), (20, 12, 10), (21, 8, 4, 2, 2, 2),
        (21, 9, 6, 2, 2), (21, 9, 6, 4), (21, 9, 9, 2), (21, 10, 8, 2), (22, 7, 6, 3, 2), (22, 8, 8, 3), (22, 9, 6, 2, 2),
        (22, 9, 6, 4), (22, 9, 9, 2), (22, 10, 8, 2), (22, 11, 10), (23, 8, 4, 4, 2), (23, 8, 8, 3), (23, 9, 7, 3),
        (23, 9, 9, 2), (23, 10, 8, 2), (23, 11, 10), (23, 13, 9), (24, 8, 5, 3, 2), (24, 8, 8, 3), (24, 9, 7, 3),
        (24, 10, 8, 2), (24, 11, 10), (24, 12, 9), (25, 8, 8, 3), (25, 9, 7, 3), (25, 11, 7, 2), (25, 11, 10), (25, 12, 9),
        (26, 7, 7, 2, 2), (26, 9, 7, 3), (26, 10, 5, 2, 2), (26, 10, 5, 4), (26, 10, 6, 3), (26, 11, 7, 2), (26, 11, 10),
        (26, 12, 9), (27, 7, 7, 2, 2), (27, 8, 6, 2, 2), (27, 10, 6, 3), (27, 11, 7, 2), (27, 11, 10), (27, 12, 9),
        (28, 8, 6, 2, 2), (28, 9, 4, 3, 2), (28, 9, 8, 2), (28, 10, 6, 3), (28, 12, 9), (29, 9, 8, 2), (29, 10, 6, 3),
        (29, 12, 9), (30, 9, 5, 2, 2), (30, 9, 8, 2), (30, 10, 7, 2), (31, 9, 5, 2, 2), (31, 9, 8, 2), (31, 10, 7, 2),
        (32, 10, 7, 2), (32, 13, 8), (33, 10, 7, 2), (33, 10, 10), (33, 13, 8), (34, 10, 10), (34, 11, 5, 3),
        (34, 11, 6, 2), (34, 11, 9), (35, 10, 4, 2, 2), (35, 10, 10), (35, 11, 6, 2), (35, 11, 9), (36, 10, 4, 2, 2),
        (36, 11, 6, 2), (36, 11, 9), (37, 11, 6, 2), (37, 12, 8), (38, 12, 8), (39, 8, 8, 2), (39, 12, 8), (40, 9, 7, 2),
        (42, 13, 7), (43, 10, 6, 2), (43, 12, 5, 2), (43, 13, 7), (44, 10, 9), (44, 13, 7), (46, 11, 8), (48, 11, 5, 2),
        (50, 12, 7), (55, 12, 4, 2), (56, 13, 6), (64, 14, 5),
    ),
}
# minimal dimension of an exception with surplus s = 0..24; 99 means "none with d <= 16"
MINDIM_S = {3: [8, 10, 9, 10, 9, 10, 10, 10, 11, 10, 12, 11, 12, 11, 11, 11, 13, 12, 12, 13, 12, 13, 12, 14, 13],
            4: [12, 11, 12, 11, 12, 12, 12, 13, 12, 14, 13, 14, 13, 13, 13, 15, 14, 14, 15, 14, 15, 14, 16, 15, 16],
            "5+": [13, 14, 13, 14, 14, 14, 15, 14, 16, 15, 16, 15, 15, 15, 99, 16, 16, 99, 16, 99, 16, 99, 99, 99, 16]}
# (d, parts, direction assignments, dim of wedge span = dim of all self-stresses, dim of the split-stress space)
W3 = [(1, 0), (0, 1), (-1, -1)]
W4 = [[(1, 0), (0, 1), (1, 1), (1, c)] for c in (-1, 2, -2, 3)]
WEDGE = [
    (8, (10, 6, 4), [W3], 1, 1),
    (9, (12, 6, 5), [W3], 2, 2),
    (10, (11, 7, 6), [W3], 1, 0),
    (10, (13, 8, 5), [W3], 5, 4),
    (11, (13, 7, 7), [W3], 3, 2),
    (13, (11, 10, 9), [W3], 1, 0),
    (13, (13, 10, 8), [W3], 3, 0),
    (13, (17, 7, 4, 4), W4[:2], 3, 3),
    (16, (17, 8, 6, 5), W4[:2], 2, 0)]

# pinned independently of WEDGE: the exact ordered case identifiers and the direction-assignment count of each
WEDGE_IDS = [(8, (10, 6, 4)), (9, (12, 6, 5)), (10, (11, 7, 6)), (10, (13, 8, 5)), (11, (13, 7, 7)),
             (13, (11, 10, 9)), (13, (13, 10, 8)), (13, (17, 7, 4, 4)), (16, (17, 8, 6, 5))]
WEDGE_NASSIGN = {(8, (10, 6, 4)): 1, (9, (12, 6, 5)): 1, (10, (11, 7, 6)): 1, (10, (13, 8, 5)): 1,
                 (11, (13, 7, 7)): 1, (13, (11, 10, 9)): 1, (13, (13, 10, 8)): 1, (13, (17, 7, 4, 4)): 2,
                 (16, (17, 8, 6, 5)): 2}


# ---------------------------------------------------------------- predicates
def pos_binom(delta):
    """C(delta+2,2) for delta>=0, else 0."""
    return (delta + 2) * (delta + 1) // 2 if delta >= 0 else 0


def maxwell(d, t):
    n = sum(t)
    edges = (n * n - sum(x * x for x in t)) // 2
    return edges - d * n + d * (d + 1) // 2


def star(d, t):
    """max over centres i of sum_j (C(delta_ij+2,2)-n_j)_+ - n_i."""
    slack = d - sum(t)
    best = None
    for i, a in enumerate(t):
        w = 0
        for j, b in enumerate(t):
            if j != i:
                e = pos_binom(slack + a + b) - b
                if e > 0:
                    w += e
        if best is None or w - a > best:
            best = w - a
    return best


def triangle(d, t):
    """TRI excess for t sorted descending.  Triples whose two smallest parts have z<=0 are skipped: there TRI
    is implied by STAR at the largest part (report, Lemma E), so max(star, triangle) is unaffected; S10 checks it."""
    n = sum(t)
    slack = d - n
    best = -n
    for i in range(len(t)):
        for j in range(i):
            ab = slack + t[i] + t[j]
            if ab < 0:
                continue
            for l in range(j):
                x = ab, slack + t[i] + t[l], slack + t[j] + t[l]
                s = t[i] + t[j] + t[l]
                v = sum(map(pos_binom, x)) - pos_binom(s - 2 * (n - d - 1) - 1) - s
                best = max(best, v)
    return best


def deficit(d, t):
    return max(0, star(d, t), triangle(d, t))


def good(d, t, memo={}):
    """PHI: predicted generic rigidity (t sorted descending; singletons are coned off)."""
    key = d, t
    if key not in memo:
        while d > 1 and t and t[-1] == 1:
            d, t = d - 1, t[:-1]
        if sum(t) <= d + 1:
            r = not t or t[0] == 1
        elif d == 1:
            r = len(t) > 1
        else:
            r = len(t) > 1 and maxwell(d, t) >= 0 and star(d, t) <= 0 and triangle(d, t) <= 0
        memo[key] = r
    return memo[key]


def pairs_ok(d, t):
    n = sum(t)
    for a, b in combinations(t, 2):
        e = d - n + a + b
        if e >= 2 and (min(a, b) < e + 1 or a + b < pos_binom(e)):
            return False
    return True


def lemma_o_excess(d, t):
    """sibling Lemma O, literal ordered-chain form, over all subsets of <=3 parts."""
    m = sum(t) - d - 1
    tri_n = lambda x: x * (x + 1) // 2 if x > 0 else 0
    best = -10 ** 9
    for size in (1, 2, 3):
        for sub in set(combinations(t, size)):
            ub = tri_n(m)
            for o in set((sub, sub[::-1], sub[1:] + sub[:1])):
                a = [min(x, m) for x in o]
                tot = 0
                for s in range(size):
                    z = [a[s] + a[j] - m for j in range(s)]
                    g = max([tri_n(x) for x in z] + [0])
                    if s == 2:
                        g = max(g, tri_n(z[0]) + tri_n(z[1]) - tri_n(sum(a) - 2 * m))
                    tot += tri_n(a[s]) - g
                ub = min(ub, tot)
            best = max(best, sum(comb(x, 2) for x in sub) - ub)
    return best


def split_values(d, t):
    """[(F, F-s, a, b)] for all 2^(k-1)-1 whole-part bipartitions."""
    n, k, s = sum(t), len(t), maxwell(d, t)
    out = []
    for mask in range(1, 1 << (k - 1)):
        a = sum(t[i] for i in range(k) if mask >> i & 1)
        f = max(0, a - d - 1) * max(0, n - a - d - 1)
        out.append((f, f - s, mask))
    return out


def split_excess(d, t):
    return max([y for f, y, _ in split_values(d, t) if f > 0], default=-10 ** 9)


def hereditary_split_excess(d, t):
    best = -10 ** 9
    for size in range(2, len(t) + 1):
        for sub in set(combinations(t, size)):
            e = d - sum(t) + sum(sub)
            if e >= 2:
                best = max(best, split_excess(e, sub))
    return best


# ---------------------------------------------------------------- enumeration
def partitions(n, cap):
    """partitions of n into parts 2..cap, ascending recursion, returned descending."""
    if n == 0:
        return [()]
    res = []

    def go(rem, low, acc):
        if low <= rem <= cap:
            res.append((rem,) + acc)
        for x in range(low, min(cap, rem // 2) + 1):
            go(rem - x, x, (x,) + acc)
    go(n, 2, ())
    return res


def violating(d):
    """every Maxwell-passing tuple (parts>=2) with deficit>0; see report Lemma E."""
    found = []
    for rho in range(0, d + 1):
        for rest in partitions(rho, rho):
            top = rest[0] if rest else 2
            b = max(2, top)
            while True:
                if b > d and b >= pair_mass(d, (b, b) + rest):
                    break
                a = b
                while a <= d or a < pair_mass(d, (a, b) + rest):
                    t = (a, b) + rest
                    if sum(t) >= d + 2 and maxwell(d, t) >= 0 and (star(d, t) > 0 or triangle(d, t) > 0):
                        found.append(t)
                    a += 1
                b += 1
    return sorted(found)


def near_critical(d):
    """parts in [2,d], k>=2, d+3 <= N <= 4d+4, 0 <= surplus <= m (contains every tuple whose top deletion fails Maxwell)."""
    cands = set()
    for n in range(d + 3, 4 * d + 5):
        m = n - d - 1
        lo, hi = m * (m - 1) // 2, m * (m + 1) // 2

        def rec(rem, cap, c, acc):
            if c > hi:
                return
            if rem == 0:
                if c >= lo and len(acc) > 1:
                    cands.add(acc)
                return
            for x in range(min(cap, rem), 1, -1):
                if c + (rem // x) * (x * (x - 1) // 2) + (rem % x) * (rem % x - 1) // 2 < lo:
                    break
                rec(rem - x, x, c + x * (x - 1) // 2, acc + (x,))
        rec(n, d, 0, ())
    return cands


def find_bases(d, viol_d, viol_prev):
    """(minimal bases, number of good candidates): the exact set of good tuples with parts in [2,d] and no good
    vertex deletion; see report Lemma E."""
    cands = near_critical(d)
    for v in viol_d:
        for j in range(len(v)):
            cands.add(tuple(sorted([x + (i == j) for i, x in enumerate(v)], reverse=True)))
    for v in viol_prev:
        cands.add(v + (2,))
    ok = [t for t in cands if t[0] <= d and good(d, t)]
    return {t for t in ok if not any(good(d, shrink(t, i)) for i in range(len(t)))}, len(ok)


# ---------------------------------------------------------------- reduction certificates
def valid_ids(ids, k):
    """a JSON list of distinct genuine ints in [0,k): no bools, no negative (wrap-around) or out-of-range index."""
    if type(ids) is not list or any(type(i) is not int for i in ids):
        return False
    return all(0 <= i for i in ids) and all(i < k for i in ids) and len(set(ids)) == len(ids)


def reduce_by(t, kind, ids):
    """tuple obtained by merging the two parts ids, or by removing one vertex from each part in ids."""
    if kind == "merge":
        r = [x for i, x in enumerate(t) if i not in ids] + [sum(t[i] for i in ids)]
    else:
        r = [x - (i in ids) for i, x in enumerate(t)]
    return tuple(sorted(r, reverse=True))


def cert_ok(d, t, kind, ids):
    """is (kind, ids) a well-formed and valid reduction of the good tuple t in dimension d?"""
    n, k = sum(t), len(t)
    if kind == "witness":
        return ids == []
    if kind not in ("merge", "contract") or not valid_ids(ids, k):
        return False
    g = len(ids)
    if kind == "merge" and g != 2 or g < 2:
        return False
    r = reduce_by(t, kind, ids)
    if kind == "merge":
        return len(r) == k - 1 >= 2 and sum(r) == n and good(d, r)
    return (len(r) == k and sum(r) == n - g and d + 1 - g >= 1 and sum(t[i] - 1 for i in ids) <= n - d - 1
            and n - d - 2 >= 1 and good(d + 1 - g, r))


# ---------------------------------------------------------------- Split-Q gap identity
def gap_sides(d, t, i):
    """(G, F-s, gap) at centre i for the split V_i | rest.
    G = sum_{j!=i} (D(z_ij)-n_j) - n_i is the STAR expression with no outer truncation (D itself is truncated);
    gap = (k-2)p(p-1)/2 - sum_{j!=i} D(p-n_j-1) + cp - max(0,c)max(0,p), p = m-n_i, c = n_i-d-1."""
    n, k, a = sum(t), len(t), t[i]
    p, c = n - d - 1 - a, a - d - 1
    rest = t[:i] + t[i + 1:]
    lhs = sum(pos_binom(d - n + a + x) - x for x in rest) - a
    split = max(0, a - d - 1) * max(0, n - a - d - 1) - maxwell(d, t)
    gap = (k - 2) * (p * (p - 1) // 2) - sum(pos_binom(p - x - 2) for x in rest)
    return lhs, split, gap + c * p - max(0, c) * max(0, p)


def star_at(d, t, i):
    n = sum(t)
    return sum(max(0, pos_binom(d - n + t[i] + x) - x) for j, x in enumerate(t) if j != i) - t[i]


def triangle_literal(d, t):
    """TRI maximum over all triples, no shortcut."""
    m = sum(t) - d - 1
    return max([pos_binom(a + b - m - 1) + pos_binom(a + c - m - 1) + pos_binom(b + c - m - 1)
                - pos_binom(a + b + c - 2 * m - 1) - a - b - c for a, b, c in combinations(t, 3)], default=-sum(t))


def gap_job(d, ts):
    """count failures of the gap statements over a list of tuples; returns (centres, corrected, failures)."""
    cen = corr = 0
    bad = []
    for t in ts:
        n = sum(t)
        if max(star(d, t), triangle(d, t)) != max(star(d, t), triangle_literal(d, t)) and t[0] <= n - d - 1:
            bad.append((d, t, "triangle shortcut"))
        for i in range(len(t)):
            if i and t[i] == t[i - 1]:
                continue
            g, y, gap = gap_sides(d, t, i)
            cen += 1
            if g - y != gap:
                bad.append((d, t, i, "identity"))
            p = n - d - 1 - t[i]
            if t[i] >= d + 1 and p >= 0:
                # the correction sum runs over the OTHER parts j != i only; the centre itself is never counted
                corr += any(p - t[j] >= 2 for j in range(len(t)) if j != i)
                if gap < 0 or (gap == 0) != (len(t) == 2 or p <= 1):
                    bad.append((d, t, i, "sign"))
                # STAR at i is the maximum of G over sub-families {i} u J; it dominates every split V_i | V_J whose
                # sub-family dimension e = d - (omitted vertices) is a genuine dimension e >= 1
                rest = t[:i] + t[i + 1:]
                best, arg = -t[i], 1
                for size in range(1, len(rest) + 1):
                    for sub in set(combinations(rest, size)):
                        u = (t[i],) + sub
                        e = d - n + sum(u)
                        g, y, _ = gap_sides(e, u, 0)
                        if e >= 1 and (y > g or (p <= 1 and y != g)):
                            bad.append((d, t, i, "domination"))
                        if g > best:
                            best, arg = g, e
                if best != star_at(d, t, i) or (best > 0 and arg < 1):
                    bad.append((d, t, i, "sub-family maximum"))
    return cen, corr, bad


def all_partitions(n, cap):
    if n == 0:
        yield ()
        return
    for a in range(min(n, cap), 0, -1):
        for r in all_partitions(n - a, a):
            yield (a,) + r


def pair_mass(d, t):
    slack = d - sum(t)
    return sum(pos_binom(slack + x + y) for x, y in combinations(t, 2))


def window_count(d):
    """|W_d| from the generating function prod 1/(1-x^j y^C(j,2)), big-integer packed."""
    h = 7 if d == 2 else (d + 2) * (d + 1) // 2
    slot = 64
    top = (h - 1 - d) * (h - 2 - d) // 2 + 1        # keep y-exponents <= C(h-1-d,2)
    mask = (1 << (slot * top)) - 1
    poly = [0] * h
    poly[0] = 1
    for j in range(2, h):
        sh = slot * (j * (j - 1) // 2)
        for n in range(j, h):
            if poly[n - j]:
                poly[n] = (poly[n] + (poly[n - j] << sh)) & mask
    total = 0
    for n in range(d + 2, h):
        lim = (n - d) * (n - d - 1) // 2
        v = poly[n] & ((1 << (slot * (lim + 1))) - 1)
        while v:
            total += v & ((1 << slot) - 1)
            v >>= slot
    return total


def scan_window(args):
    """brute force over W_d restricted to a given first part."""
    d, first, basekeys = args
    h = 7 if d == 2 else (d + 2) * (d + 1) // 2
    win, viol, orphan = 0, [], []
    known = set(basekeys)
    stack = [((first,), first, first * (first - 1))]
    while stack:
        t, n, c2 = stack.pop()
        for x in range(2, min(t[-1], h - 1 - n) + 1):
            stack.append((t + (x,), n + x, c2 + x * (x - 1)))
        if n < d + 2 or c2 > (n - d) * (n - d - 1):
            continue
        win += 1
        m = n - d - 1
        if len(t) > 1 and t[0] + t[1] > m:
            if star(d, t) > 0 or triangle(d, t) > 0:
                viol.append(t)
                continue
        if t[0] <= d and t not in known:
            # a deletion predecessor must exist
            if not any(good(d, shrink(t, i)) for i in range(len(t)) if i == 0 or t[i] != t[i - 1]):
                orphan.append(t)
    return win, viol, orphan


def shrink(t, i):
    r = [x - (i == j) for j, x in enumerate(t)]
    return tuple(sorted([x for x in r if x], reverse=True))


# ---------------------------------------------------------------- linear algebra (primal)
def labels(t):
    return [i for i, x in enumerate(t) for _ in range(x)]


def points(d, t, tag, bound):
    rng = random.Random("multipartite-verify/%s/%d/%s" % (tag, d, "-".join(map(str, t))))
    return [[rng.randint(-bound, bound) for _ in range(d)] for _ in range(sum(t))]


def edge_rows(d, t, pts):
    lab = labels(t)
    for u in range(len(lab)):
        for v in range(u):
            if lab[u] != lab[v]:
                row = {}
                for a in range(d):
                    x = pts[u][a] - pts[v][a]
                    if x:
                        row[u * d + a] = x
                        row[v * d + a] = -x
                yield row


def rank_mod(rows, q, low):
    """rank mod q; columns >= low (largest part) are eliminated sparsely, the tail with shrinking lists."""
    piv, tail = {}, {}
    for row in rows:
        row = {k: x % q for k, x in row.items() if x % q}
        while row:
            c = max(row)
            if c < low:
                break
            f = row.pop(c)
            p = piv.get(c)
            if p is None:
                inv = pow(f, -1, q)
                piv[c] = {k: x * inv % q for k, x in row.items()}
                row = None
                break
            for k, x in p.items():
                y = (row.get(k, 0) - f * x) % q
                if y:
                    row[k] = y
                elif k in row:
                    del row[k]
        if not row:
            continue
        vec = [row.get(k, 0) for k in range(max(row) + 1)]
        while vec:
            f = vec.pop()
            if f:
                p = tail.get(len(vec))
                if p is None:
                    inv = pow(f, -1, q)
                    tail[len(vec)] = [x * inv % q for x in vec]
                    break
                vec = [(x - f * y) % q for x, y in zip(vec, p)]
    return len(piv) + len(tail)


def rank_rational(rows):
    """exact rank over Q: integer cross-multiplication elimination, content removed."""
    piv = {}
    for row in rows:
        row = dict(row)
        while row:
            c = max(row)
            p = piv.get(c)
            if p is None:
                piv[c] = row
                break
            f, h = row[c], p[c]
            g = gcd(f, h)
            f, h = f // g, h // g
            new = {k: x * h for k, x in row.items()}
            for k, x in p.items():
                y = new.get(k, 0) - f * x
                if y:
                    new[k] = y
                elif k in new:
                    del new[k]
            g = 0
            for x in new.values():
                g = gcd(g, x)
                if g == 1:
                    break
            row = {k: x // g for k, x in new.items()} if g > 1 else new
    return len(piv)


def target(d, t):
    return d * sum(t) - d * (d + 1) // 2


def th1(d, t, q):
    """Theorem 1 rank formula: the exact rank when t[0] >= d+1 and q = sum(t)-t[0] >= d+1."""
    return target(d, t) - max(0, sum(max(0, pos_binom(d - q + x) - x) for x in t[1:]) - t[0])


def primal_mod(d, t, q, tag):
    # parts in ascending order: the largest part (an independent set) is eliminated first, limiting fill-in
    return rank_mod(edge_rows(d, t[::-1], points(d, t, tag, 10 ** 6)), q, d * (sum(t) - t[0]))


def nullspace_q(mat, n):
    """rational nullspace basis (Fractions, reduced echelon)."""
    rows, piv = [], []
    for r in mat:
        r = [Fraction(x) for x in r]
        for c, p in zip(piv, rows):
            if r[c]:
                f = r[c]
                r = [x - f * y for x, y in zip(r, p)]
        c = next((i for i, x in enumerate(r) if x), None)
        if c is None:
            continue
        r = [Fraction(x) / Fraction(r[c]) for x in r]
        for i, p in enumerate(rows):
            if p[c]:
                f = p[c]
                rows[i] = [x - f * y for x, y in zip(p, r)]
        rows.append(r)
        piv.append(c)
    out = []
    for free in range(n):
        if free not in piv:
            v = [Fraction(0)] * n
            v[free] = Fraction(1)
            for c, p in zip(piv, rows):
                v[c] = -p[free]
            out.append(v)
    return out


def wedge_family(d, t, pts, ws):
    """exact wedge stresses  Omega_uv = det(w_i,w_j)(l_u m_v - m_u l_v), as edge dicts."""
    lab = labels(t)
    n = len(lab)
    hat = [p + [1] for p in pts]
    mat = [[ws[lab[v]][e] * hat[v][a] for v in range(n)] for e in (0, 1) for a in range(d + 1)]
    lam = nullspace_q(mat, n)
    out = []
    for l, mu in combinations(lam, 2):
        om = {}
        for u in range(n):
            for v in range(u):
                det = ws[lab[u]][0] * ws[lab[v]][1] - ws[lab[u]][1] * ws[lab[v]][0]
                x = det * (l[u] * mu[v] - mu[u] * l[v])
                if x:
                    om[(u, v)] = x
        out.append(om)
    return len(lam), out


def is_stress(d, t, pts, om):
    lab = labels(t)
    n = len(lab)
    acc = [[Fraction(0)] * d for _ in range(n)]
    for (u, v), x in om.items():
        if lab[u] == lab[v]:
            return False
        for a in range(d):
            y = x * (pts[u][a] - pts[v][a])
            acc[u][a] += y
            acc[v][a] -= y
    return not any(any(r) for r in acc)


def span_rank(oms):
    rows = []
    for om in oms:
        den = 1
        for x in om.values():
            den = den * x.denominator // gcd(den, x.denominator)
        rows.append({u * 1000 + v: int(x * den) for (u, v), x in om.items()})
    return rank_rational(rows)


# ---------------------------------------------------------------- worker jobs
def job(a):
    kind, d, t = a[:3]
    if kind == "scan":
        return scan_window((d, t, a[3]))
    if kind == "viol":
        return violating(d)
    if kind == "wcount":
        return window_count(d)
    if kind == "rigid":
        return primal_mod(d, t, Q1, "A"), primal_mod(d, t, Q2, "B")
    if kind == "excq":
        pts = points(d, t, "Q", 3)
        return (rank_rational(edge_rows(d, t[::-1], pts)), primal_mod(d, t, Q1, "A"), primal_mod(d, t, Q2, "B"))
    if kind == "excm":
        return None, None, primal_mod(d, t, Q2, "B")
    if kind == "mod":
        return primal_mod(d, t, Q1, "A")
    if kind == "wedge":
        ws_list = a[3]
        pts = points(d, t, "W", 4)
        dims, single, allo, ok = [], [], [], True
        for ws in ws_list:
            e, oms = wedge_family(d, t, pts, ws)
            dims.append(e)
            single.append(span_rank([o for o in oms if o]))
            allo += oms
            ok = ok and all(is_stress(d, t, pts, o) for o in oms)
        # two directions: the wedges of the bipartition A|B span Lambda_A (x) Lambda_B
        sdim, sspan, sall = [], [], []
        for mask in range(1, 1 << (len(t) - 1)):
            e, oms = wedge_family(d, t, pts, [(1, 0) if mask >> i & 1 else (0, 1) for i in range(len(t))])
            oms = [o for o in oms if o]
            ok = ok and all(is_stress(d, t, pts, o) for o in oms)
            sdim.append(e)
            sspan.append(span_rank(oms))
            sall += oms
        allo = [o for o in allo if o]
        return dims, ok, single, span_rank(allo), sdim, sspan, span_rank(sall), span_rank(allo + sall), rank_mod(
            edge_rows(d, t, pts), Q1, d * sum(t))
    if kind == "gap":
        return gap_job(d, a[3])
    if kind == "raw":
        return primal_mod(d, t, Q1, "A"), primal_mod(d, t, Q2, "B")
    return None


class Report:
    def __init__(self):
        self.n = self.bad = 0

    def ok(self, cond, msg):
        self.n += 1
        if not cond:
            self.bad += 1
            print("FAIL:", msg)

    def sec(self, name, text):
        print("[%s] %s" % (name, text))


def is_prime(n):
    if n < 2 or any(n % p == 0 and n != p for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)):
        return False
    s, r = 0, n - 1
    while r % 2 == 0:
        r //= 2
        s += 1
    for b in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        x = pow(b, r, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def genuine_int(x):
    """True only for a genuine Python int: bool, float, str and None are all rejected."""
    return type(x) is int


def no_dup_object(pairs):
    """JSON object hook that rejects duplicate keys instead of silently keeping the last value."""
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError("duplicate key %r" % (k,))
        out[k] = v
    return out


def validate_data(data):
    """Fail-closed validation of the whole dataset before any normalization; returns an error string or None."""
    if type(data) is not dict or set(data) != {"dims", "extended_dmax", "sealed_dmax"}:
        return "top-level keys must be exactly dims, extended_dmax, sealed_dmax"
    if not genuine_int(data["sealed_dmax"]) or data["sealed_dmax"] != SEALED_DMAX:
        return "sealed_dmax is %r, expected the sealed constant %d" % (data["sealed_dmax"], SEALED_DMAX)
    if not genuine_int(data["extended_dmax"]) or data["extended_dmax"] != EXTENDED_DMAX:
        return "extended_dmax is %r, expected %d" % (data["extended_dmax"], EXTENDED_DMAX)
    dims = data["dims"]
    if type(dims) is not dict or set(dims) != set(str(d) for d in range(2, EXTENDED_DMAX + 1)):
        return "dims must have exactly the keys '2'..'%d'" % EXTENDED_DMAX
    for d in range(2, EXTENDED_DMAX + 1):
        rec = dims[str(d)]
        if type(rec) is not dict or set(rec) != {"bases", "exceptions", "violators"}:
            return "dimension %d must have exactly the keys bases, exceptions, violators" % d
        v = rec["violators"]
        if not genuine_int(v) or v < 0:
            return "violators count at d=%d is %r, not a genuine non-negative int" % (d, v)
        if d <= SEALED_DMAX and v != VIOL[d]:
            return "violators count at d=%d is %d, sealed constant %d" % (d, v, VIOL[d])
        for name in ("bases", "exceptions"):
            rows = rec[name]
            if type(rows) is not list:
                return "%s at d=%d is not a list" % (name, d)
            if name == "exceptions" and d <= SEALED_DMAX and len(rows) != NEXC.get(d, 0):
                return "exception count at d=%d is %d, sealed constant %d" % (d, len(rows), NEXC.get(d, 0))
            seen = set()
            for r in rows:
                if type(r) is not list or len(r) != 3:
                    return "%s record at d=%d must have exactly 3 fields, got %r" % (name, d, r)
                parts = r[0]
                if (type(parts) is not list or not parts
                        or any(not genuine_int(x) or x < 2 for x in parts)
                        or parts != sorted(parts, reverse=True)):
                    return "%s parts at d=%d are %r" % (name, d, parts)
                key = tuple(parts)
                if key in seen:
                    return "duplicate %s record at d=%d: %s" % (name, d, key)
                seen.add(key)
                if name == "bases":
                    if type(r[1]) is not str or r[1] not in ("merge", "contract", "witness"):
                        return "base certificate kind at d=%d is %r" % (d, r[1])
                    ids = r[2]
                    if not (type(ids) is list and all(genuine_int(i) for i in ids)):
                        return "certificate indices at d=%d are %r, not a list of genuine ints" % (d, ids)
                else:
                    if not genuine_int(r[1]) or not genuine_int(r[2]):
                        return "exception surplus/deficit at d=%d are %r, not genuine ints" % (d, r[1:])
                    if r[1] < 0 or r[2] < 1:
                        return "exception surplus/deficit at d=%d out of range: %r" % (d, r[1:])
    return None


def parse_cli(argv):
    """Fail-closed command line.  Returns (only, dmax, path) or an error string."""
    only, dmax, path = None, SEALED_DMAX, os.path.join(HERE, "multipartite_rigidity_data.json")
    seen = set()
    i = 0
    while i < len(argv):
        a = argv[i]
        if a not in ("--only", "--dmax", "--data"):
            return "unknown option %r (usage: [--only S1,S2,...] [--dmax D] [--data FILE])" % a
        if a in seen:
            return "repeated option %r" % a
        seen.add(a)
        if i + 1 >= len(argv):
            return "option %r needs a value" % a
        v = argv[i + 1]
        if a == "--only":
            names = v.split(",")
            if any(n not in SECTIONS for n in names) or len(set(names)) != len(names):
                return "unknown or repeated --only section in %r (valid: %s)" % (v, ",".join(SECTIONS))
            only = names
        elif a == "--dmax":
            if not v.isascii() or not v.isdigit():
                return "--dmax needs a plain integer, got %r" % v
            dmax = int(v)
            if not 2 <= dmax <= SEALED_DMAX:
                return "--dmax %d is outside the sealed range 2..%d" % (dmax, SEALED_DMAX)
        else:
            path = v
        i += 2
    return only, dmax, path


def cli_fail(msg):
    """Every input or usage error is a clean verification failure, never a pass and never a crash."""
    print("FAIL:", msg)
    print("checks: 0 failures: 1")
    print("RESULT: FAIL")
    return 1


def fraction_div(node):
    """True iff the node is exactly Fraction(...) / Fraction(...); every other true division is inexact."""
    def is_fraction_call(x):
        return (isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id == "Fraction"
                and len(x.args) == 1 and not x.keywords)
    return (isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div)
            and is_fraction_call(node.left) and is_fraction_call(node.right))


def main(argv):
    parsed = parse_cli(argv)
    if isinstance(parsed, str):
        return cli_fail(parsed)
    only, dmax, path = parsed
    want = lambda s: only is None or s in only
    R = Report()
    try:
        with open(path) as fh:
            data = json.load(fh, object_pairs_hook=no_dup_object)
    except (OSError, ValueError) as e:
        return cli_fail("cannot load dataset %s: %s" % (path, e))
    err = validate_data(data)
    if err is not None:
        return cli_fail("dataset rejected: " + err)
    dims = data["dims"]
    B = {d: [(tuple(b[0]), b[1], b[2]) for b in dims[str(d)]["bases"]] for d in range(2, dmax + 1)}
    E = {d: [(tuple(e[0]), e[1], e[2]) for e in dims[str(d)]["exceptions"]] for d in range(2, dmax + 1)}
    pool = Pool(PROCS) if PROCS > 1 else None

    def pmap(jobs):
        if pool is None or len(jobs) < 3:
            return [job(j) for j in jobs]
        order = sorted(range(len(jobs)), key=lambda z: -(sum(jobs[z][2]) if isinstance(jobs[z][2], tuple) else 1000))
        res = pool.map(job, [jobs[z] for z in order], chunksize=1)
        out = [None] * len(jobs)
        for z, r in zip(order, res):
            out[z] = r
        return out

    if want("S0"):
        R.ok(is_prime(Q1) and is_prime(Q2) and min(Q1, Q2) > 10 ** 9 and Q1 != Q2, "primes")
        files = ("classify_multipartite_rigidity.py", "verify_multipartite_rigidity.py", "mutate_multipartite_rigidity.py", "run_r4.py")
        na = nf = nd = 0
        for f in files:
            p = os.path.join(HERE, f)
            R.ok(os.path.exists(p), "missing script " + f)
            if os.path.exists(p):
                with open(p) as fh:
                    nodes = list(ast.walk(ast.parse(fh.read())))
                a = sum(isinstance(x, ast.Assert) for x in nodes)
                b = sum(isinstance(x, ast.Constant) and isinstance(x.value, (float, complex)) for x in nodes)
                d = sum(isinstance(x, ast.BinOp) and isinstance(x.op, ast.Div) and not fraction_div(x)
                        for x in nodes)
                R.ok(a == 0, "assert in " + f)
                R.ok(b == 0, "float literal in " + f)
                R.ok(d == 0, "raw true division in " + f)
                na, nf, nd = na + a, nf + b, nd + d
        R.sec("S0", "primes p1=2^61-1, p2=2^31-1 certified; AST scan of %d scripts: %d asserts, %d float literals, "
              "%d raw true divisions (only Fraction(...)/Fraction(...) is exact)" % (len(files), na, nf, nd))

    viol = None
    if want("S1") or want("S2") or want("S3") or want("S10"):
        ds = list(range(2, dmax + 1))
        viol = dict(zip(ds, pmap([("viol", d, None) for d in ds])))

    if want("S1"):
        lim = min(10, dmax)
        jobs = []
        for d in range(2, lim + 1):
            h = 7 if d == 2 else (d + 2) * (d + 1) // 2
            keys = [b[0] for b in B[d]]
            jobs += [("scan", d, f, keys) for f in range(2, h)]
        res = pmap(jobs)
        for d in range(2, lim + 1):
            sel = [r for j, r in zip(jobs, res) if j[1] == d]
            win = sum(r[0] for r in sel)
            vs = sorted(v for r in sel for v in r[1])
            orph = sorted(v for r in sel for v in r[2])
            wc = window_count(d)
            R.ok(win == wc, "window count d=%d scan %d gf %d" % (d, win, wc))
            R.ok(win == WINDOW[d], "window constant d=%d" % d)
            R.ok(vs == viol[d], "brute violators != structured enumeration d=%d" % d)
            R.ok(not orph, "tuples without predecessor or base d=%d: %s" % (d, orph[:3]))
            R.sec("S1", "d=%d brute scan |W_d|=%d violators=%d orphans=%d" % (d, win, len(vs), len(orph)))
        ds = list(range(11, dmax + 1))
        for d, w in zip(ds, pmap([("wcount", d, None) for d in ds])):
            R.ok(w == WINDOW[d], "window constant d=%d: %d" % (d, w))
            R.sec("S1", "d=%d generating function |W_d|=%d" % (d, w))

    if want("S2"):
        for d in range(2, dmax + 1):
            R.ok(len(viol[d]) == len(set(viol[d])) == dims[str(d)]["violators"] == VIOL[d], "violator count d=%d" % d)
            ex = [t for t in viol[d] if pairs_ok(d, t)]
            R.ok(ex == sorted(e[0] for e in E[d]), "exception list d=%d" % d)
            R.ok(all(t[0] >= 7 and t[0] <= sum(t) - d - 1 for t in viol[d]), "violator with parts <= 6 or n_1 > m, d=%d" % d)
            R.ok(len(ex) == NEXC.get(d, 0), "exception count d=%d: %d" % (d, len(ex)))
            ks = {}
            for t in ex:
                ks[len(t)] = ks.get(len(t), 0) + 1
            R.sec("S2", "d=%d violators=%d exceptions(Maxwell+P pass, flexible)=%d by k: %s" % (
                d, len(viol[d]), len(ex), " ".join("%d:%d" % x for x in sorted(ks.items())) or "-"))

    if want("S3"):
        for d in range(2, dmax + 1):
            keys = {b[0] for b in B[d]}
            R.ok(len(keys) == len(B[d]), "duplicate base")
            mini, seen = find_bases(d, viol[d], viol[d - 1] if d > 2 else [])
            missing, extra = sorted(mini - keys), sorted(keys - mini)
            R.ok(not missing, "bases missing d=%d %s" % (d, missing[:3]))
            R.ok(not extra, "listed base not minimal or not good d=%d %s" % (d, extra[:3]))
            R.sec("S3", "d=%d residual candidates checked=%d minimal bases=%d missing=%d non-minimal=%d" % (
                d, seen, len(mini), len(missing), len(extra)))

    if want("S4"):
        junk = [[-1, 0], [0, -1], [-3, -2], [0, 3], [0, 0], [True, 0], [Fraction(1), 0], ["0", 1], [None, 0], (0, 1), "01", None]
        for ids in junk:
            R.ok(not valid_ids(ids, 3) and not cert_ok(5, (5, 5, 2), "merge", ids)
                 and not cert_ok(5, (5, 5, 2), "contract", ids), "malformed index list accepted: %r" % (ids,))
        R.ok(valid_ids([2, 0], 3) and reduce_by((5, 5, 2), "merge", [2, 0]) == (7, 5)
             and reduce_by((5, 5, 2), "contract", [2, 0]) == (5, 4, 1), "well-formed index list")
        R.ok(good(5, (6, 6, 5)) and not any(cert_ok(5, (6, 6, 6), kind, ids) for kind in ("merge", "contract") for ids in ([], [0]))
             and not cert_ok(8, (6, 6, 6), "merge", [0, 1, 2]) and not cert_ok(5, (5, 5, 2), "other", []), "certificate arity or kind")
        R.sec("S4", "index validation: %d malformed index lists rejected as merge and as contraction" % len(junk))
        wit = []
        for d in range(2, dmax + 1):
            cnt = {"merge": 0, "contract": 0, "witness": 0}
            for t, kind, ids in B[d]:
                R.ok(kind in cnt and all(type(x) is int and x >= 2 for x in t) and list(t) == sorted(t, reverse=True),
                     "base record %d %s %s" % (d, t, kind))
                R.ok(cert_ok(d, t, kind, ids), "%s certificate %d %s %s" % (kind, d, t, ids))
                if kind in cnt:
                    cnt[kind] += 1
                if kind == "witness":
                    wit.append((d, t))
            R.sec("S4", "d=%d merge=%d contract=%d witness=%d" % (d, cnt["merge"], cnt["contract"], cnt["witness"]))
        res = pmap([("rigid", d, t) for d, t in wit])
        for (d, t), (r1, r2) in zip(wit, res):
            R.ok(r1 == r2 == target(d, t), "witness rank %d %s: %d %d vs %d" % (d, t, r1, r2, target(d, t)))
        R.sec("S4", "primal full-rank witnesses verified mod p1 and p2 (two configurations): %d" % len(wit))

    if want("S5") or want("S5c"):                 # S5c: the criteria only, without the rank computations
        full = want("S5")
        jobs = [("excq" if d <= QDMAX or t in ESCAPE_ALL.get(d, []) else "excm", d, t)
                for d in range(8, dmax + 1) for t, _, _ in E[d]] if full else []
        ranks = dict(zip([(j[1], j[2]) for j in jobs], pmap(jobs))) if full else {}
        nq = 0
        for d in range(8, dmax + 1):
            esc_o, esc_s, esc_all, esc_her, lines = [], [], [], [], []
            for t, s, de in E[d]:
                R.ok(maxwell(d, t) == s >= 0, "surplus %d %s" % (d, t))
                R.ok(pairs_ok(d, t), "P %d %s" % (d, t))
                R.ok(deficit(d, t) == de > 0, "deficit %d %s" % (d, t))
                want_rank = target(d, t) - de
                if full:
                    # full-rank mode: every comparison needs a real computation, never a skipped or fabricated value
                    rq, r1, r2 = ranks[(d, t)]
                    need_q = d <= RQ_DMAX or t in RQ_EXTRA.get(d, ())
                    R.ok(genuine_int(r2) and r2 == want_rank, "p2 rank %d %s" % (d, t))
                    R.ok((rq is not None) == need_q and (r1 is not None) == need_q,
                         "rational rank coverage %d %s" % (d, t))
                    if need_q:
                        R.ok(genuine_int(rq) and genuine_int(r1) and rq == want_rank and r1 == want_rank,
                             "rational rank %d %s: %s vs %d" % (d, t, rq, want_rank))
                        nq += 1
                n = sum(t)
                for f, y, mask in split_values(d, t):
                    a = sum(t[i] for i in range(len(t)) if mask >> i & 1)
                    if min(a, n - a) >= d + 2:
                        inner = n + maxwell(d, t) + target(d, t) - a * (n - a)
                        R.ok((y > 0) == (inner < comb(d + 2, 2)), "split identity %d %s" % (d, t))
                        R.ok(y <= de, "split bound exceeds deficit %d %s" % (d, t))
                o, sp, he = lemma_o_excess(d, t) > 0, split_excess(d, t) > 0, hereditary_split_excess(d, t) > 0
                R.ok(o == (triangle_literal(d, t) > 0), "O differs from TRI on a Maxwell+P tuple %d %s" % (d, t))
                R.ok(he or not sp, "hereditary weaker than whole %d %s" % (d, t))
                if not o:
                    esc_o.append(t)
                if not sp:
                    esc_s.append(t)
                if not o and not sp:
                    esc_all.append(t)
                if not o and not he:
                    esc_her.append(t)
                flags = ("" if sp else "*") + ("" if o else "o")
                lines.append((("%s:%d/%d" % ("-".join(map(str, t)), want_rank, target(d, t))) if full
                              else "-".join(map(str, t))) + flags)
            R.ok(sorted(esc_o) == ESCAPE_O.get(d, []), "O-escape list d=%d %s" % (d, esc_o))
            R.ok(sorted(esc_all) == ESCAPE_ALL.get(d, []), "all-escape list d=%d %s" % (d, esc_all))
            R.ok(sorted(esc_her) == ESCAPE_HER.get(d, []), "hereditary escape list d=%d %s" % (d, esc_her))
            R.ok(d != 10 or sorted(esc_s) == SPLITPASS10, "split-pass list d=10 %s" % esc_s)
            R.ok(sorted(esc_s) == sorted(SPLITPASS_LIST.get(d, ())), "split-pass list d=%d %s" % (d, esc_s))
            R.ok(len(esc_s) == SPLITPASS[d], "split-pass count d=%d: %d" % (d, len(esc_s)))
            R.sec("S5", "d=%d exceptions=%d pass-Split-Q(*)=%d pass-O(o)=%d pass-O+Split-Q=%s pass-O+hereditary-Split=%s" % (
                d, len(E[d]), len(esc_s), len(esc_o), sorted(esc_all), sorted(esc_her)))
            if d <= 13:
                print("     " + " ".join(lines))
        if full:
            expect = sum(RQ_COUNT.get(d, 0) for d in range(8, dmax + 1))
            R.ok(nq == expect > 0, "exact rational rank count %d, expected %d (non-zero in the sealed range)" % (nq, expect))
            R.sec("S5", "exact rational primal ranks: %d; every exception also at a second configuration mod p2" % nq)
        else:
            R.sec("S5c", "criteria only (Maxwell, P, deficit, split identities, O): no rank computations were run")

    if want("S6"):
        exp, clash = {}, 0

        def put(d, t, e):
            nonlocal clash
            clash += exp.setdefault((d, t), e) != e
        for d in range(2, 7):
            for n in range(2 * d + 2, 2 * d + (9 if d < 5 else 6)):
                for t0 in partitions(n, n):
                    for ones in (0, 1, 2):
                        t = t0 + (1,) * ones
                        q = sum(t) - t[0]
                        if t[0] >= d + 1 and q >= d + 1:
                            put(d, t, th1(d, t, q))
        # p = q-d-1 large against n_j: the untruncated binomial would be wrong here
        for d, t in ((3, (4, 4, 4, 4)), (3, (4, 2, 2, 2, 2, 1)), (3, (5, 3, 3, 3, 3)), (4, (5, 5, 5, 5)), (5, (6, 6, 6)),
                     (5, (6, 6, 1, 1, 1, 1)), (3, (4, 4, 1)), (4, (5, 4, 1))):
            put(d, t, th1(d, t, sum(t) - t[0]))
        nth = len(exp)
        for d in range(2, 6):                                # Bolker-Roth: overlaps the list above on purpose
            for a, b in product(range(d + 1, d + 7), repeat=2):
                if a >= b:
                    x, y = a - d - 1, b - d - 1
                    put(d, (a, b), a * b - x * y - max(0, a + b - comb(d + 2, 2)))
        nbr = len(exp) - nth
        for d in range(2, 6):                                # q <= d: the edges are independent
            for q in range(1, d + 1):
                for r in all_partitions(q, q):
                    for a in range(max(r[0], d + 2 - q, 2), d + 4):
                        t = (a,) + r
                        put(d, t, maxwell(d, t) + target(d, t))
                        R.ok((maxwell(d, t) == 0) == (q == d and r[0] == 1) and maxwell(d, t) <= 0, "small q %d %s" % (d, t))
        nsq = len(exp) - nth - nbr
        keys = sorted(exp)
        res = pmap([("mod", d, t) for d, t in keys])
        neg = sum(exp[x] < target(*x) for x in keys[:])
        R.ok(clash == 0, "Theorem 1, Bolker-Roth and small-q predictions disagree: %d" % clash)
        for (d, t), r in zip(keys, res):
            R.ok(r == exp[(d, t)], "Theorem 1 rank formula %d %s: %d vs %d" % (d, t, r, exp[(d, t)]))
        R.sec("S6", "rank formulas agree with the primal rank on %d distinct graphs (%d flexible): "
              "Theorem 1 %d, further Bolker-Roth %d, q<=d %d" % (len(keys), neg, nth, nbr, nsq))

    if want("S7"):
        cases = [c for c in WEDGE if c[0] <= dmax]
        ids = [(c[0], tuple(c[1])) for c in cases]
        R.ok(ids == [x for x in WEDGE_IDS if x[0] <= dmax],
             "wedge case identifiers %s, pinned %s" % (ids, [x for x in WEDGE_IDS if x[0] <= dmax]))
        R.ok(len(set(ids)) == len(ids), "duplicate wedge case in %s" % (ids,))
        for c in cases:
            R.ok(len(c[2]) == WEDGE_NASSIGN.get((c[0], tuple(c[1])), -1),
                 "wedge assignment count %d %s: %d" % (c[0], c[1], len(c[2])))
        res = pmap([("wedge", d, t, ws) for d, t, ws, _, _ in cases])
        for (d, t, ws, ex, exs), (dl, okk, one, rk, sd, sr, srk, joint, prk) in zip(cases, res):
            tot = maxwell(d, t) + deficit(d, t)
            R.ok(okk, "wedge stress equilibrium %d %s" % (d, t))
            R.ok(prk == target(d, t) - deficit(d, t), "this placement does not attain the generic rank %d %s: %d" % (d, t, prk))
            R.ok(len(dl) == len(ws) >= 1 and all(x == sum(t) - 2 * d - 2 for x in dl), "dim Lambda %d %s %s" % (d, t, dl))
            R.ok(rk == ex and ex == tot, "wedge span %d %s: %d, claimed %d, all stresses %d" % (d, t, rk, ex, tot))
            R.ok(all(0 < y <= x * (x - 1) // 2 for x, y in zip(dl, one)), "single-assignment span %d %s %s" % (d, t, one))
            vals = split_values(d, t)
            sides = [sum(t[i] for i in range(len(t)) if mask >> i & 1) for _, _, mask in vals]
            R.ok(sd == [max(0, a - d - 1) + max(0, sum(t) - a - d - 1) for a in sides], "two-direction Lambda %d %s" % (d, t))
            R.ok(sr == [f for f, _, _ in vals], "two-direction wedge span is not Lambda_A x Lambda_B %d %s" % (d, t))
            R.ok(srk == exs, "split-stress space %d %s: %d, claimed %d" % (d, t, srk, exs))
            R.ok(joint == tot, "wedge and split stresses together %d %s: %d of %d" % (d, t, joint, tot))
            R.sec("S7", "d=%d %s wedge stresses exact over Q: dim Lambda=%s, assignments=%d, span each=%s, total span=%d of %d; "
                  "split-stress space=%d%s" % (d, t, dl[:1], len(ws), one, rk, tot, srk, "  -> every wedge stress is split"
                  if srk == tot else "  -> no split stress at all" if srk == 0 else "  -> some wedge stresses are not split"))
        R.ok(sum(f for f, _, _ in split_values(10, (11, 7, 6))) == 0, "K_11,7,6 split-free")

    if want("S8"):
        tab = {}
        for d in range(8, dmax + 1):
            for t, _, _ in E[d]:
                k, s = len(t), maxwell(d, t)
                for key in ((k, s), ("5+", s) if k >= 5 else (k, s), (k, "any")):
                    tab.setdefault(key, d)
                    tab[key] = min(tab[key], d)
        for k, d in MINDIM_K.items():
            R.ok(tab.get((k, "any")) == (d if d <= dmax else None), "min d for k=%s" % k)
        for k in (3, 4, "5+"):
            R.sec("S8", "min d of an exception, k=%s, s=0..24: %s" % (
                k, " ".join(str(tab.get((k, s), ">%d" % dmax)) for s in range(25))))
            R.ok([tab.get((k, s)) for s in range(25)] == [x if x <= dmax else None for x in MINDIM_S[k]], "surplus row k=%s" % k)
        R.ok(max([len(e[0]) for d in range(8, dmax + 1) for e in E[d]], default=0) < 7, "7-part exception with d<=16")
        ext = 0
        for d in range(8, dmax - 1):
            nxt = {e[0]: e for e in E[d + 2]}
            for t, s, de in E[d]:
                u = t + (2,)
                if s >= 1:
                    ext += 1
                    R.ok(u in nxt and nxt[u][1] == s - 1 and nxt[u][2] >= de, "2-part extension %d %s" % (d, t))
        R.sec("S8", "2-part extension (d,t,s)->(d+2,t+{2},s-1) checked on %d exceptions" % ext)
        # exceptions with any number of parts: three-part family of unbounded surplus, then its 2-part extensions
        fam = [(2 * x - 2, (x * (x - 3) - 1, x, x), x * x - 5 * x - 1) for x in range(6, 41)]
        fam += [(4 * k - 2, (k * k + 3 * k - 1, k + 3, k + 3) + (2,) * (k - 3), k * k - 4) for k in range(3, 41)]
        sealed = []
        for d, t, s in fam:
            n = sum(t)
            R.ok(maxwell(d, t) == s >= 0 and pairs_ok(d, t) and star(d, t) == star_at(d, t, 0) == 1 and t[0] >= d + 1
                 and n - t[0] >= d + 1 and t[-1] >= 2, "unbounded family %d %s" % (d, t))
            # every member, in or out of the sealed range, is verified genuinely: Theorem 1 gives deficit exactly 1
            R.ok(target(d, t) - th1(d, t, n - t[0]) == 1, "family deficit is not one %d %s" % (d, t))
            if d <= dmax:
                sealed.append((d, t, s))
                R.ok((t, s, 1) in E[d], "family member not listed %d %s" % (d, t))
        R.ok(sorted(sealed) == sorted(x for x in FAM_SEALED if x[0] <= dmax),
             "sealed family members %s, pinned %s" % (sorted(sealed), sorted(x for x in FAM_SEALED if x[0] <= dmax)))
        far = [(10, (17, 6, 6), 234), (14, (27, 7, 7, 2), None), (18, (39, 8, 8, 2, 2), None), (17, (15, 7, 4, 2, 2, 2, 2), 424)]
        far = [x for x in far if x[0] <= max(dmax, 14) or dmax == 16]
        for (d, t, e), (r1, r2) in zip(far, pmap([("raw", d, t) for d, t, _ in far])):
            R.ok(r1 == r2 == target(d, t) - 1 and e in (None, r1) and maxwell(d, t) >= 0 and pairs_ok(d, t),
                 "far exception %d %s: %d %d of %d" % (d, t, r1, r2, target(d, t)))
            R.sec("S8", "d=%d %s k=%d primal rank %d/%d (p1 and p2)" % (d, t, len(t), r1, target(d, t)))
        R.sec("S8", "families: %d members each verified symbolically (Maxwell, P, STAR, Theorem 1 deficit 1); "
              "%d listed in the sealed range d<=%d, %d beyond it verified by the rank formula alone"
              % (len(fam), len(sealed), dmax, len(fam) - len(sealed)))

    if want("S9"):
        h, hb = hashlib.sha256(), hashlib.sha256()
        for d in range(2, dmax + 1):
            for t, s, de in sorted(E[d]):
                h.update(("%d|%s|%d|%d\n" % (d, ",".join(map(str, t)), s, de)).encode())
            for t, kind, ids in sorted(B[d], key=lambda b: b[0]):
                hb.update(("%d|%s|%s|%s\n" % (d, ",".join(map(str, t)), kind, ids)).encode())
            got = h.hexdigest()[:32], hb.hexdigest()[:32]
            R.ok(got == DIGESTS[d], "cumulative digest d<=%d: %s" % (d, got))
        R.sec("S9", "exception table sha256 (d<=%d) %s" % (dmax, h.hexdigest()))
        R.sec("S9", "base certificate table sha256 (d<=%d) %s" % (dmax, hb.hexdigest()))

    if want("S10"):
        box = [(d, [t for n in range(d + 2, 21 if d < 5 else 19) for t in all_partitions(n, n)])
               for d in range(1, min(8, dmax) + 1)]
        jobs = [("gap", d, None, ts[c::8]) for d, ts in box + [(d, viol[d]) for d in range(4, dmax + 1)] for c in range(8)]
        res = pmap(jobs)
        for j, r in zip(jobs, res):
            R.ok(not r[2], "gap statements d=%d: %s" % (j[1], r[2][:2]))
        # the correction must be genuinely exercised in every dimension in scope (d=3 only when dmax allows it)
        need = [d for d in (2, 3) if d <= dmax]
        R.ok(all(any(r[1] for j, r in zip(jobs, res) if j[1] == d) for d in need),
             "the truncation correction is never exercised in dimension %s" % need)
        R.ok(gap_sides(16, (18, 11, 8, 2), 0) == (-1, -12, 11), "K_18,11,8,2: G, F-s, gap")
        R.ok(gap_sides(2, (3, 1, 1), 0)[2] == gap_sides(2, (3, 1, 1), 0)[0] - gap_sides(2, (3, 1, 1), 0)[1], "p<0 case")
        cen, corr = {}, {}
        for j, r in zip(jobs, res):
            cen[j[1]] = cen.get(j[1], 0) + r[0]
            corr[j[1]] = corr.get(j[1], 0) + r[1]
        R.ok(all(cen[d] == GAP_CEN_D.get(d) and corr[d] == GAP_CORR_D.get(d) for d in cen),
             "gap centre/correction counts by dimension: centres %s corrections %s" % (cen, corr))
        R.sec("S10", "Split-Q gap identity with truncated D: %d centres (all tuples with parts>=1, d<=8, and all violators d<=%d), "
              "%d with a nonzero correction and n_1>=d+1" % (sum(r[0] for r in res), dmax, sum(r[1] for r in res)))
        R.sec("S10", "centres/nonzero-corrections by dimension: %s"
              % " ".join("d=%d:%d/%d" % (d, cen[d], corr[d]) for d in sorted(cen)))
        R.sec("S10", "K_18,11,8,2 d=16: G=-1, F-s=-12, gap 11 = 2*C(4,2) - D(1)")

    if want("S11"):
        # raw tuples, singletons allowed: necessity needs n_i <= m; the criterion is applied after coning
        raw = [(d, t) for d, top in ((2, 10), (3, 11), (4, 12)) for n in range(d + 2, top + 1) for t in all_partitions(n, n)]
        big = outside = 0
        for (d, t), (r1, r2) in zip(raw, pmap([("raw", d, t) for d, t in raw])):
            m, full = sum(t) - d - 1, target(d, t)
            R.ok(r1 == r2 and (r1 == full) == good(d, t), "raw tuple %d %s: rank %d of %d" % (d, t, r1, full))
            need = [star_at(d, t, i) for i in range(len(t)) if t[i] <= m]
            small = tuple(x for x in t if x <= m)
            need += [triangle_literal(d - sum(t) + sum(small), small)] if len(small) > 2 else []
            R.ok(r1 <= full - max([0] + need), "necessity with n_i<=m %d %s" % (d, t))
            R.ok(t[-1] < 2 or maxwell(d, t) < 0 or t[0] <= m, "reduced + Maxwell must give n_1<=m %d %s" % (d, t))
            big += t[0] > m
            outside += t[0] > m and star_at(d, t, 0) > 0 and r1 == full
        R.ok(outside > 0, "no rigid tuple with n_1>m and positive raw STAR excess")
        R.ok(star_at(2, (3, 1, 1), 0) == 1 and good(2, (3, 1, 1)) and primal_mod(2, (3, 1, 1), Q1, "A") == 7 == target(2, (3, 1, 1)),
             "K_3,1,1 in the plane")
        R.sec("S11", "raw tuples with singletons: %d graphs, criterion after coning = primal rank; %d have n_1>m, "
              "of which %d are rigid with raw STAR excess > 0 (e.g. K_3,1,1, d=2)" % (len(raw), big, outside))
        for d in range(9, dmax + 1):
            left = []
            for e in range(1, d - 7):
                for t, _, _ in E[d - e]:
                    u = t + (1,) * e
                    if lemma_o_excess(d, u) <= 0 and split_excess(d, u) <= 0:
                        left.append(u)
            R.ok(sorted(left) == RAW_ESCAPE.get(d, []), "unreduced escape list d=%d %s" % (d, sorted(left)))
            if left:
                R.sec("S11", "d=%d exceptions WITH singletons that pass Maxwell, P, O and every whole split: %s" % (d, sorted(left)))
        if dmax >= 14:
            t = (15, 6, 5, 4, 1)
            R.ok(maxwell(14, t) == 0 and pairs_ok(14, t) and primal_mod(14, t, Q1, "A") == primal_mod(14, t, Q2, "B") == 328
                 and target(14, t) == 329, "K_15,6,5,4,1 in dimension 14")
            R.sec("S11", "K_15,6,5,4,1 d=14: rank 328/329; its cone reduction K_15,6,5,4 d=13 is a listed exception")

    if pool is not None:
        pool.close()
        pool.join()
    if R.n == 0:
        return cli_fail("no checks executed: an empty run must never return PASS")
    print("checks: %d failures: %d" % (R.n, R.bad))
    print("RESULT: %s" % ("FAIL" if R.bad else "PASS"))
    return 1 if R.bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
