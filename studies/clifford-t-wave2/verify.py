#!/usr/bin/env python3
"""Verify full-width Clifford+T circuits against pinned DotQC sources.

Standard library only. Neither generated signatures nor synthesis code are
trusted. A split file gives two gate counts per line. Each pair of slices has
to implement the same operator on independent inputs, and the slices must
consume both files completely. No clean, dead, or borrowed wire assumptions.

With no positional arguments, require all pinned stems, check every extra
variant named STEM__SUFFIX, and run the corruption tests. TSV goes to stdout.
An omega entry k means candidate = exp(i pi k/4) times the full reference.
Depth is the maximum number of T or T* gates on a wire-dependency path.
Failure to close a path sum rejects the proof, even for a valid circuit.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import hashlib
from io import StringIO
from itertools import combinations, islice, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
# meamy/feynman at cbf70f6ba1dd743c929f838cf1482f83407ee170.
# SHA-256 of benchmarks/qc/*.qc, keyed by filename without ".qc".
PINS = {
    "adder_8": "a1853896f8f51ed4829fc8d0d529fc727c4988dd19740644af40c8ba0763cb5a",
    "barenco_tof_10": "d814308c0d467a1b39aba659988dd0cf06af9fde4eb1ef89cd9072336cc585ce",
    "barenco_tof_3": "a9da7bd5e06c530f40ddc7ff039d01174480d2e0f6b5da07fe49bf1603fa15b0",
    "barenco_tof_4": "70b275c1b9955b3a1a637585a4ee9e51fa2daea6afa26e81d921b78a76a2c64b",
    "barenco_tof_5": "4a80dd02decea89f1694ef32551ba3cce670420673d12dcb1d8f856ed344c90c",
    "csla_mux_3": "c7efd4da4994e05dc1f8e797ae26090cb3d8e626338dc93db5ab7d3d0eb64de0",
    "csum_mux_9": "cce08cd1773fb8eee05c9e6fea124038d1d0605c120646fd58e94ce613112a7a",
    "cycle_17_3": "dcbaf48670689496fed69d010afa7d535ceb52d56193c288e44047ece2adc255",
    "fprenorm": "0c13dd6555d1a389e861716877f6a28c2e21e15e7660d477effac269bea5a01c",
    "gf2^10_mult": "b9831bb0a11e6658ac44f7ebed97198d4f8b88c9f421c09e0839aeb102df8ae6",
    "gf2^128_mult": "892b5ae4a89a68ce27a8a9bfa1c0f223c442739907608228108b3e06bdf27afe",
    "gf2^16_mult": "c80f41f14a9b1b2a62ec485a966352f4185f5ca7bff3eb580f8affa0ccbaa907",
    "gf2^256_mult": "8dc4d9fd51204faf66b4550470c2b4d6421a9e617d2f9c89411a6e9b535459b3",
    "gf2^32_mult": "f929bc373b7c0b63c44885f28243cebcf0e427c51786abf3b5b25f1639619aa7",
    "gf2^4_mult": "18a65bfd1da21420667677af10b5d900d6897918dd4258626ae9c5d6d011d285",
    "gf2^5_mult": "b2f132b8f67fad9226d881b42da47f4cc6bd06047d53e014cc77ea9070246f48",
    "gf2^64_mult": "77d2e2d8de76cc4264d6e9b8262f71d0c0279652182ef33e787acc5929f7cc0f",
    "gf2^6_mult": "f5257ff4d676a620965cee583aca512c79431adcd4df2949b9f1e2f28e3af094",
    "gf2^7_mult": "e67ac1b4b5d249a89e20d57fdaff5f5b40192c9a5f31a76acccbbd938e91856c",
    "gf2^8_mult": "dd76f74551df269b7b1274b405105d353d82ba67a75930c1dc35ca8c41c6a4a6",
    "gf2^9_mult": "259918a7b607a31d7273c020ecaf995604da596d16d211a4b0bf6b76ce5e65f2",
    "grover_5": "15f3feb2788ef65e5c8e221be02f7fa8995c97da30a2d43be899eea6a610ff95",
    "ham15-high": "600736d41b08af7ab2fdec1f224ba33704c6b3863fd84090f0fb5275ca769812",
    "ham15-low": "8894bfbebc21b42bcf473bea53225c7f6a9b30ac58f43ee67e319c8c08e1c77e",
    "ham15-med": "f542c1d7363ce0955e285823468de84270fe8c2b7fb262be0ed190277c551b95",
    "hwb10": "bf3f34c0dcd3625dccaa0155d362a02e4574770f52856d05349c58496e767233",
    "hwb11": "954ae9fc3c7d963b62e1c09f1471733c0391292906b738b39242e64d4089c745",
    "hwb12": "fe87c5e8ff3ad5da59f0b9ab3a5f68d43ebedebc073095fd1212f9ec8f327496",
    "hwb6": "d9539d1e74bc70cae190c0243c69492f75d8372188a17d42f4397ea4c22c33fc",
    "hwb8": "26971cde288e304fc155ebe0a80fd5b40df6d4ebe72a77cde177376fe3c3b45c",
    "mod5_4": "40bb75955526922fb348421a151119e6284739872492a260b9acf39f2dedf0d4",
    "mod_adder_1024": "411ea82a45faec665042b008f42e4483e21c840c23884d77922cd7d29211b63d",
    "mod_adder_1048576": "45fdf291c1a780e59170b2fbbd9bd81a0dc91365df1f72e0563d68e354fb8819",
    "mod_mult_55": "353063b69de6db4c1902611c2480fa47851a9a5ec946bc7747161ccae4d8121f",
    "mod_red_21": "03601fcdd43164d7fe52855a853cd3eaadca948fed67c92b6b51fb582bccfb82",
    "qcla_adder_10": "a52d55356226f622962c7556cec0d8b4fedb0dabb7c0804e221fd752a8354bdb",
    "qcla_com_7": "5665bb5381f1af582a3d667a23f6719ba0acc3835f28f6404389b50e3f44c4e6",
    "qcla_mod_7": "296f126942aeecb75fa4a34deced6dde6cee9bc1db3608c8a11577424ca9829b",
    "qft_4": "4637ef09983f9b54c3d4d51baaf3603f77493a24d9b236b5a9f3590a43f6b175",
    "rc_adder_6": "1e9ec1c095cfe62143259c58e76f9494fa21ad248d5dd60ec0dce4f68aa1d246",
    "tof_10": "b704f60f63d867b5f09b13f63ad6008c7b8e89a1697e46cce84fa09b2782a6b9",
    "tof_3": "191b2524f586e14d89701d4b37e9493dae5d36fdf725696ec0cf5425b4470892",
    "tof_4": "58605d2fffaafb70a38d80e70a8b20a8bc755270edd603d791837d7506ddf754",
    "tof_5": "400340d009c53812c186824ccc33e7fd1935549f04c5f70c2185f9502367b8b9",
    "vbe_adder_3": "61f426d2225192d384a3a561b70fb8ed76d6d4babb0f27817ef4d1a5f3c7bc7c",
}
PRIMITIVES = {"H":1, "S":1, "S*":1, "T":1, "T*":1, "X":1, "Y":1, "Z":1, "CNOT":2}
ANGLE = {"S":2, "S*":-2, "T":1, "T*":-1, "Z":4}
REFERENCE = {("tof",2):"CNOT", ("tof",3):"CCX", ("Z",3):"CCZ",
             ("Zd",3):"CCZ", ("P",1):"S", ("P*",1):"S*"}


class Invalid(ValueError):
    pass


def need(ok, message):
    if not ok:
        raise Invalid(message)


def rows(stream):
    for raw in stream:
        parts = raw.split("#", 1)[0].split()
        if parts:
            yield parts


class Circuit:
    """Check the interface and syntax, and count on the actual gate stream."""
    def __init__(self, src, reference=False):
        self.ref = reference
        self.lines = rows(src)
        top = next(self.lines, [])
        need(len(top) > 1 and top[0] == ".v", "wire declaration")
        self.wires = top[1:]
        self.width = len(self.wires)
        self.index = {w:i for i,w in enumerate(self.wires)}
        need(len(self.index) == self.width, "duplicate wire")
        declared = set()
        for row in self.lines:
            if row == ["BEGIN"]:
                break
            key, *args = row
            need(key in (".i", ".o", ".c") and key not in declared, "header")
            declared.add(key)
            if key == ".c":
                need(reference and set(args) <= {"0"}, "input restriction")
            elif reference:
                need(set(args) <= self.index.keys() and len(set(args)) == len(args),
                     "unknown or repeated header wire")
            else:
                need(args == self.wires, "missing or permuted wire")
        else:
            raise Invalid("missing BEGIN")
        need(".i" in declared, "missing .i")
        self.count = Counter()
        self.clock = [0] * self.width
        self.gates = self.read()

    def read(self):
        for row in self.lines:
            if row == ["END"]:
                need(next(self.lines, None) is None, "trailing data")
                return
            # Fast path for the millions of two-wire Clifford instructions in
            # large multipliers. Retain full syntax checks and both DAG edges.
            if len(row) == 3 and row[0] == "CNOT":
                x,y = self.index.get(row[1]),self.index.get(row[2])
                need(x is not None and y is not None and x != y, "operand")
                self.clock[x] = self.clock[y] = max(self.clock[x],self.clock[y])
                self.count["CNOT"] += 1
                yield "CNOT",(x,y)
                continue
            op, *args = row
            if self.ref and (op,len(args)) in REFERENCE:
                op = REFERENCE[op,len(args)]
            else:
                need(PRIMITIVES.get(op) == len(args), "gate or arity")
            # Two source files contain repeated factors in diagonal monomials.
            # x*x=x on bits. Never allow aliased operands in emitted circuits.
            need((op == "CCZ" or len(set(args)) == len(args)) and
                 all(x in self.index for x in args), "operand")
            q = tuple(self.index[x] for x in args)
            self.count[op] += 1
            # Each wire contributes a predecessor edge, even for Clifford gates.
            d = max(self.clock[i] for i in q) + (op in ("T", "T*"))
            for i in q:
                self.clock[i] = d
            yield op, q
        raise Invalid("missing END")

    @property
    def cost(self):
        c = self.count
        return c["T"] + c["T*"] + 7*(c["CCX"] + c["CCZ"])


def indices(v):
    """Bit zero denotes the constant 1."""
    while v:
        u = v & -v
        yield u.bit_length()-1
        v ^= u


class Paths:
    """An H contributes 2^(-1/2) omega^(4*old*fresh).

    Path variables are indexed by wire and its local H number. All wire labels
    are affine. The phase is a multilinear polynomial modulo eight. A parity
    has degree-d coefficients (-2)^(d-1), hence d>=4 vanishes.
    """
    def __init__(self, n, gates, basis=None):
        self.n = n
        self.form = [1 << i for i in range(1,n+1)]
        self.nh = [0] * n
        self.pairs = []
        self.phase = defaultdict(int)
        self.dense = []
        if basis is not None:
            self.hadamard(basis)
        for op,q in gates:
            k = q[-1]
            val = self.form[k]
            if op == "H":
                self.hadamard(k)
            elif op == "CNOT":
                self.form[k] ^= self.form[q[0]]
            elif op in ("X", "Y"):
                if op == "Y":  # Y = i X Z
                    self.phase[()] += 2
                    self.rotate(val, 4)
                self.form[k] ^= 1
            elif op in ("CCZ", "CCX"):
                if op == "CCX":
                    self.hadamard(k)
                need(len(self.phase) < 1000000 and
                     max(self.form[i].bit_count() for i in q) <= 64,
                     "source phase expansion limit, use shorter slices")
                for factors in product(*(indices(self.form[i]) for i in q)):
                    self.phase[tuple(sorted(set(factors) - {0}))] += 4
                if op == "CCX":
                    self.hadamard(k)
            else:
                self.rotate(val, ANGLE[op])
        if self.dense:
            self.expand_dense()
        self.phase = {k:v%8 for k,v in self.phase.items() if v%8}

    def hadamard(self, k):
        self.nh[k] += 1
        y = self.n*self.nh[k]+k+1
        if not self.nh[k]%2:
            self.pairs.append((y-self.n,y))
        for i in indices(self.form[k]):
            self.phase[tuple(sorted((i,y))) if i else (y,)] += 4
        self.form[k] = 1 << y

    def rotate(self, val, angle):
        if val & 1:
            self.phase[()] += angle
            angle = -angle
            val ^= 1
        if self.n >= 64:
            self.dense.append((val, angle))
            return
        xs = list(indices(val))
        need(len(xs) <= 160 and len(self.phase) < 1000000,
             "phase expansion limit, use shorter slices")
        for i in xs:
            self.phase[i,] += angle
        if angle % 4:
            for p in combinations(xs,2):
                self.phase[p] -= 2*angle
        if angle % 2:
            for t in combinations(xs,3):
                self.phase[t] += 4

    def expand_dense(self):
        """Column c contributes c*c^T to slice i exactly when c_i is set.
        XOR the packed outer products on each slice. A triple with a 1+2
        split between the two parts is read on the singleton's slice. For
        triples entirely in one part, read only the smallest index's slice.
        Linear and quadratic coefficients retain their full Z8 weights.
        """
        odd = []
        negative = 0
        support = 0
        clifford = defaultdict(int)
        for mask, coeff in self.dense:
            for i in indices(mask):
                self.phase[i,] += coeff
                if coeff in (-2,2):
                    clifford[i] ^= mask
            if coeff%2:
                if coeff < 0:
                    negative |= 1 << len(odd)
                odd.append(mask)
                support |= mask
        # Both signs of S contribute +4 to each unordered pair modulo 8.
        for i, partners in clifford.items():
            for j in indices(partners >> (i+1)):
                self.phase[i,i+1+j] += 4
        # Every triple has a pair within one of two parts. Store only the
        # upper triangle for each part, packing row suffixes into bytes.
        labels = list(indices(support))
        n = len(labels)
        size = max(1,(n+1)//2)
        span = (size+7)//8
        offsets = [(i%size)//8 for i in range(n)]
        blank = [bytes(span-o) for o in offsets]
        pieces = [0]*n
        incidence = [0]*n
        for t, mask in enumerate(odd):
            active = [i for i,x in enumerate(labels) if (mask>>x)&1]
            dense = sum(1 << i for i in active)
            cols = [(dense & ((1 << size)-1)).to_bytes(span,'little'),
                    (dense >> size).to_bytes(span,'little')]
            chunks = blank.copy()
            for j in active:
                chunks[j] = cols[j//size][offsets[j]:]
            outer = int.from_bytes(b"".join(chunks),"little")
            bit = 1 << t
            for i in active:
                incidence[i] |= bit
                pieces[i] ^= outer
        for (i,x),(j,y) in combinations(zip(labels,incidence),2):
            common = x & y
            q = 2*(common.bit_count()-2*(common&negative).bit_count())
            if q%8:
                self.phase[i,j] -= q
        length = sum(span-o for o in offsets)
        for i,piece in enumerate(pieces):
            raw = piece.to_bytes(length,'little')
            pos = 0
            for j,o in enumerate(offsets):
                end = pos+span-o
                if j>i or i//size != j//size:
                    tail = int.from_bytes(raw[pos:end],'little') >> (1+(j%size)%8)
                    for k in indices(tail):
                        key = tuple(sorted((labels[i],labels[j],labels[j+1+k])))
                        self.phase[key] += 4
                pos = end
            need(len(self.phase) <= 1250000, "dense phase outside memory limit")
        self.dense.clear()

    def eliminate(self):
        """Sum each opening bit u against omega^(u*(4v+g)).

        Require g to be a multiple of four, either termwise or after
        substitution on all inputs. The two H factors cancel exactly. The
        delta fixes v=g/4, with all variables on the right already defined.
        No selector may survive in the ket or another selector's constraint.
        """
        need(not any(v%2 for v in self.nh), "unpaired Hadamards")
        selectors = {u:[] for u,_ in self.pairs}
        residual = {}
        for term,value in self.phase.items():
            used = [i for i in term if i in selectors]
            if not used:
                residual[term] = value
            else:
                need(len(used) == 1, "coupled selectors")
                u = used[0]
                selectors[u].append((tuple(i for i in term if i != u),value))
        equations = []
        known = set(range(self.n+1))
        for u,v in self.pairs:
            terms = selectors[u]
            need(((v,),4) in terms, "missing delta pivot")
            terms.remove(((v,),4))
            need(all(i in known for t,_ in terms for i in t), "noncausal delta")
            equations.append((v,terms))
            known.add(v)
        outs = [tuple(indices(v)) for v in self.form]
        need(all(i in known for xs in outs for i in xs), "live selector")
        return equations, outs, residual


def anf_product(x, y):
    if x == y:
        return x
    if len(x) == len(y) == 1:
        return frozenset([next(iter(x)) | next(iter(y))])
    need(len(x)*len(y) <= 4000000, "ANF product limit, use shorter slices")
    z = set()
    for p in x:
        for q in y:
            z.symmetric_difference_update((p|q,))
    return frozenset(z)


def add_packed(digits, bits, w):
    """Add w times each Boolean input bit to three simultaneous bitplanes."""
    for j in range(3):
        if w & (1 << j):
            carry = bits
            for i in range(j,3):
                digits[i], carry = digits[i]^carry, digits[i]&carry


def weighted_anf(items):
    """Lift XORs of Boolean monomials to their multilinear Z8 polynomials."""
    coeff = defaultdict(int)
    for terms, w in items:
        for d in (1,2,3):
            if w % 8:
                need(len(terms)**d <= 8000000, "phase expansion limit")
                for subset in combinations(terms,d):
                    mask = 0
                    for t in subset:
                        mask |= t
                    coeff[mask] += w
            w *= -2
    return coeff


def evaluate(system, seed, one, times):
    variables = dict(enumerate([one, *seed]))
    zero = one ^ one

    def monomial(xs):
        if not xs:
            return one
        bit = variables[xs[0]]
        for i in xs[1:]:
            bit = times(bit, variables[i])
        return bit

    def parity(values):
        if isinstance(one,int):
            value = 0
            for bit in values:
                value ^= bit
            return value
        # Avoid copying a growing ANF after each product in a wide sum.
        terms = set()
        for bit in values:
            terms.symmetric_difference_update(bit)
        return frozenset(terms)

    equations, outs, residual = system
    for y, terms in equations:
        if all(w == 4 for _,w in terms):
            variables[y] = parity(monomial(t) for t,_ in terms)
        elif isinstance(one,int):
            digits = [0,0,0]
            for t,w in terms:
                add_packed(digits,monomial(t),w)
            need(digits[:2] == [0,0], "non-Fourier selector after substitution")
            variables[y] = digits[2]
        else:
            coeff = weighted_anf((monomial(t),w) for t,w in terms)
            need(all(w%4 == 0 for w in coeff.values()), "non-Fourier selector after substitution")
            variables[y] = frozenset(m for m,w in coeff.items() if w%8)
    result = [parity(variables[i] for i in form) for form in outs]
    angles = Counter()
    for t, v in residual.items():
        bit = monomial(t)
        if bit != zero:
            angles[bit] += v
    return result, angles


def relative_phase(angles, one, packed):
    """Reduce the entire relative phase and require a constant residue."""
    items = [(bits,w%8) for bits,w in angles.items() if w%8]
    if packed:
        digits = [0,0,0]
        for bits,w in items:
            add_packed(digits,bits,w)
        need(all(d in (0,one) for d in digits), "nonconstant relative phase")
        return sum(1<<i for i,d in enumerate(digits) if d)
    coeff = weighted_anf(items)
    need(not any(m and w%8 for m,w in coeff.items()), "nonconstant relative phase")
    return coeff[0]%8


@lru_cache(maxsize=3)
def columns(size):
    """Immutable packed inputs can be reused across independent slices."""
    low = []
    for j in range(size):
        z = ((1 << (1 << j))-1) << (1 << j)
        for i in range(j+1,size):
            z |= z << (1 << i)
        low.append(z)
    return (1 << (1 << size))-1, tuple(low)


def compare(a,b):
    """Produce a phase offset k satisfying candidate = omega^k reference."""
    if a.nh == b.nh and a.form == b.form:
        ca, cb = a.phase.pop((),0), b.phase.pop((),0)
        same = a.phase == b.phase
        if same:
            return "paths", (cb-ca)%8
        a.phase[()] = ca
        b.phase[()] = cb
    left, right = a.eliminate(), b.eliminate()
    n = a.n
    # Prefer sparse ANF on small independent slices and on large domains.
    # For dense 26- and 28-bit carries partition all columns into consecutive chunks.
    weighted = any(w != 4 for system in (left,right) for _,terms in system[0] for _,w in terms)
    if (n > 20 and n not in (26,28)) or (not weighted and len(a.pairs)+len(b.pairs) <= 24):
        seed = [frozenset([1 << j]) for j in range(n)]
        one = frozenset([0])
        x, f = evaluate(left,seed,one,anf_product)
        y, g = evaluate(right,seed,one,anf_product)
        need(x == y, "output function mismatch")
        g.subtract(f)
        return "delta+ANF", relative_phase(g,one,False)
    # Bit x of a Python integer is the value on input column (high,x).
    size = min(n,20)
    one, low = columns(size)
    offsets = set()
    for high in range(1 << (n-size)):
        seed = low + tuple(one if high & (1 << j) else 0 for j in range(n-size))
        x, f = evaluate(left,seed,one,int.__and__)
        y, g = evaluate(right,seed,one,int.__and__)
        need(x == y, "output function mismatch")
        g.subtract(f)
        offsets.add(relative_phase(g,one,True))
    need(len(offsets) == 1, "inconsistent global phase")
    return "delta+bits", offsets.pop()


def rotate(row, k):
    """Multiply by omega^k in basis 1, omega, omega^2, omega^3."""
    k %= 8
    if k >= 4:
        row = tuple(-x for x in row)
        k -= 4
    return tuple(-x for x in row[4-k:]) + row[:4-k]


def cyclotomic(n, left, right):
    """Evaluate the complete matrix R^dagger C for genuinely quantum inputs.

    Four Python integers per row encode coefficients of Z[omega]. Column b
    has place value 2^(b*stride). After dropping all h Hadamard denominators,
    each coefficient is bounded by 2^h. Thus the signed digits in a matrix
    difference have magnitude strictly less than half the radix. Equality of
    packed integers is equivalent to equality in every column.
    """
    dagger = {"T":"T*", "T*":"T", "S":"S*", "S*":"S"}
    gates = list(right) + [(dagger.get(op,op),q) for op,q in reversed(list(left))]
    h = sum(op == "H" for op,q in gates)
    stride = h+4
    dim = 1 << n
    need(dim*dim*stride <= 140000000, "matrix size limit")
    mat = [(1 << (b*stride),0,0,0) for b in range(dim)]
    for op,q in gates:
        mask = sum(1 << b for b in set(q))
        target = 1 << q[-1]
        for i in range(dim):
            if (i & mask) != mask:
                continue
            j = i ^ target
            a,b = mat[j],mat[i]
            if op == "H":
                mat[j] = tuple(x+y for x,y in zip(a,b))
                mat[i] = tuple(x-y for x,y in zip(a,b))
            elif op in ("X", "CNOT", "CCX"):
                mat[j],mat[i] = b,a
            elif op == "Y":
                mat[j],mat[i] = rotate(b,-2),rotate(a,2)
            else:
                mat[i] = rotate(b,4 if op == "CCZ" else ANGLE[op])
    # sqrt(2) = omega - omega^3.
    v = 1 << (h//2)
    factor = (0,v,0,-v) if h%2 else (v,0,0,0)
    k = next((k for k in range(8) if mat[0] == rotate(factor,k)), None)
    need(k is not None, "non-scalar miter")
    for i,row in enumerate(mat):
        need(row == tuple(x << (i*stride) for x in mat[0]), "non-scalar miter")
    return "cyclotomic", k


def take(stream, length):
    for _ in range(length):
        item = next(stream, None)
        need(item is not None, "slice past EOF")
        yield item


def prove(name, a, b, split=None):
    need(a.wires == b.wires, "width or wire order")
    n = a.width
    if split is None:
        if name in ("grover_5", "qft_4"):
            return cyclotomic(n,a.gates,b.gates)
        if n <= 9:
            ref, candidate = list(a.gates), list(b.gates)
            how, k = compare(Paths(n,ref), Paths(n,candidate))
            need(k == cyclotomic(n,ref,candidate)[1], "phase methods disagree")
            return how+"+cyclotomic", k
        # Multiplying both operators on the right by H_c5 is invertible.
        basis = a.index["c5"] if name == "qcla_com_7" else None
        return compare(Paths(n,a.gates,basis), Paths(n,b.gates,basis))
    methods = Counter()
    offset = 0
    for block,row in enumerate(rows(split),1):
        need(len(row) == 2 and all(x.isdecimal() for x in row), "split syntax")
        na,nb = map(int,row)
        need(na+nb > 0, "empty pair")
        try:
            how,k = compare(Paths(n,take(a.gates,na)), Paths(n,take(b.gates,nb)))
        except Invalid as e:
            raise Invalid(f"slice {block} ({na},{nb}) {e}") from e
        methods[how] += 1
        offset += k
    need(methods and next(a.gates,None) is None and next(b.gates,None) is None,
         "incomplete split coverage")
    return ",".join(f"{k}*{v}" for k,v in sorted(methods.items())), offset%8


def source(folder, name):
    data = (folder / (name+".qc")).read_bytes()
    need(hashlib.sha256(data).hexdigest() == PINS[name], "reference SHA-256")
    return Circuit(StringIO(data.decode("ascii")),True)


def verify(root, folder, splits, stem):
    name = stem.split("__")[0]
    need(name in PINS, "unknown circuit")
    a = source(root,name)
    cut = splits / (stem+".tsv")
    lines = cut.read_text("ascii").splitlines() if cut.exists() else None
    with (folder/(stem+".qc")).open(encoding="ascii") as stream:
        b = Circuit(stream)
        method,k = prove(name,a,b,lines)
    return [stem, b.width, a.cost, b.cost, max(b.clock), b.count["CNOT"],
            b.count["H"], method, k]


def attacks(root, folder):
    """Semantic attacks bypass file digests, expected metrics and split hints."""
    name = "mod_mult_55"
    raw = (folder/(name+".qc")).read_text("ascii")
    lines = list(rows(StringIO(raw)))
    top = lines[:lines.index(["BEGIN"])+1]
    body = lines[len(top):-1]
    wires = top[0][1:]
    t = next(i for i,g in enumerate(body) if g[0] == "T")
    h = next(i for i,g in enumerate(body) if g[0] == "H")
    cx = next(i for i,g in enumerate(body) if g[0] == "CNOT")
    _,u,v = body[cx]
    z = next(x for x in wires if x not in (u,v))
    p = body[t][1]
    alt = next(x for x in wires if x != p)

    def change(i,*gate):
        return body[:i]+([list(gate)] if gate else [])+body[i+1:]

    def check(header,ops,tail=None,matrix=False):
        data = header+ops+[["END"]]+(tail or [])
        b = Circuit(StringIO("\n".join(" ".join(r) for r in data)))
        a = source(root,name)
        need(b.wires == a.wires, "width or wire order")
        if matrix:
            return cyclotomic(a.width,a.gates,b.gates)[1]
        return compare(Paths(a.width,a.gates),Paths(b.width,b.gates))[1]

    k = check(top,body)
    for use_matrix in (False,True):
        need(check(top,body+[["X",u],["Z",u]]*2,matrix=use_matrix) == (k+4)%8,
             "global phase control")
    semantic = [
        ("delete T",change(t)),
        ("reverse T",change(t,"T*",p)),
        ("move T",change(t,body[t][0],alt)),
        ("change CNOT target",change(cx,"CNOT",u,z)),
        ("exchange CNOT wires",change(cx,"CNOT",v,u)),
        ("delete H",change(h)),
        ("relative phase",body+[["Z",u]]),
        ("flip output",body+[["X",v]]),
        ("dirty control",[["CNOT","y0","x0"]]+body),
        ("Y insertion",body+[["Y",u]])]
    malformed = [
        ("macro",["tof",u,v,z]), ("CCZ",["CCZ",u,v,z]),
        ("measurement",["measure",u]), ("reset",["reset",v]),
        ("alias",["CNOT",u,u]), ("unknown wire",["H","spare"]),
        ("wrong arity",["Z",u,v,z]), ("hidden clean input",[".c","0"])]
    extra = [r+["spare"] if r[0] in (".v",".i",".o") else r for r in top]
    cases = [(label,top,ops,None) for label,ops in semantic]
    cases += [(label,top,body+[row],None) for label,row in malformed]
    cases += [("extra ancilla",extra,body,None), ("after END",top,body,[["T",v]])]
    for i,(label,header,ops,tail) in enumerate(cases):
        # A failed path reduction alone could be inconclusive. Every
        # well-formed mutant must independently fail the complete miter.
        for use_matrix in ((False,True) if i < len(semantic) else (False,)):
            try:
                check(header,ops,tail,matrix=use_matrix)
            except Invalid as exc:
                if use_matrix:
                    need(str(exc) == "non-scalar miter","wrong miter failure")
                continue
            raise Invalid("accepted " + label)
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference",type=Path,default=HERE/"reference/qc")
    parser.add_argument("--circuits",type=Path,default=HERE/"circuits")
    parser.add_argument("--splits",type=Path,default=HERE/"splits")
    parser.add_argument("--expect",type=Path,help="require exact match to TSV output")
    parser.add_argument("stems",nargs="*",help="restrict verification to these circuit stems")
    args = parser.parse_args()
    stems = sorted(p.stem for p in args.circuits.glob("*.qc"))
    if args.stems:
        need(set(args.stems) <= set(stems), "missing circuit")
        stems = sorted(set(args.stems))
    else:
        need(set(PINS) <= set(stems), "incomplete suite")
        need(not any(p.stem not in stems for p in args.splits.glob("*.tsv")),
             "orphaned split file")
    result = []
    def emit(cols):
        row = "\t".join(map(str,cols))
        print(row,flush=True)
        result.append(row+"\n")
    emit(["name","width","raw_T","T","depth","CX","H","method","omega"])
    for stem in stems:
        try:
            emit(verify(args.reference,args.circuits,args.splits,stem))
        except Invalid as e:
            raise Invalid(f"{stem} {e}") from e
    if args.expect:
        need("".join(result).encode("ascii") == args.expect.read_bytes(), "metric mismatch")
    if not args.stems:
        n = attacks(args.reference,args.circuits)
        print(f"REJECTED {n}/{n} mutations, accepted global phase",file=sys.stderr)
    print(f"PASS {len(stems)} exact full-width unitaries",file=sys.stderr)


if __name__ == "__main__":
    try:
        main()
    except (Invalid,OSError,UnicodeError) as exc:
        sys.exit(f"FAIL {exc}")
