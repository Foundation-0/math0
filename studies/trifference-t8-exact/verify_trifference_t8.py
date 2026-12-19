"""Replay the full trifference search and reproduce the certificate.

Run with isolated Python and a C++20 compiler. Only their standard libraries
are used. The source below is fixed. Certificate data never enters the compiler.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import json
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def search():
    with TemporaryDirectory() as directory:
        binary = str(Path(directory) / "enumerate")
        subprocess.run(
            ["c++", "-std=c++20", "-O3", "-march=native", "-pthread",
             "-x", "c++", "-", "-o", binary],
            input=SOURCE, text=True, check=True,
        )
        result = subprocess.run([binary], text=True, check=True, stdout=subprocess.PIPE)
    return [list(map(int, line.split())) for line in result.stdout.splitlines()]


def rainbow(triple):
    return any(len(set(c)) == 3 for c in zip(*triple))


def distances(words):
    return sorted(sum(i != j for i, j in zip(x, y)) for x, y in combinations(words, 2))


def check_words(words, n, m):
    require(len(words) == len(set(words)) == m, "size or repetition")
    require(all(len(x) == n and set(x) <= set("012") for x in words), "alphabet")
    require(all(map(rainbow, combinations(words, 3))), "unseparated triple")


def witnesses(seven):
    nine = ["".join(str(t % 3) for t in (z, y, y+z, y-z, x, x+z, x-z, x+y, x-y))
            for x, y, z in product(range(3), repeat=3)]
    codes = [
        "0 1 2".split(),
        "00 01 12 22".split(),
        "000 011 102 121 212 220".split(),
        "0000 0111 0222 1021 1102 1210 2012 2120 2201".split(),
        "01000 02222 10222 11021 11102 11210 20111 22012 22120 22201".split(),
        ("000000 011111 022222 102211 110221 111022 121102 "
         "122110 201122 211220 212201 220112 222011").split(),
        ["".join(str(i // 3**j % 3) for j in range(7)) for i in seven],
        ("00000000 00001111 00110212 00220021 01021202 "
         "11112112 11122002 11202011 11210020 02011120 "
         "12102100 12121121 02200222 02211201 12222210 "
         "20022210 20112201 20120121 21002222 21011020").split(),
        nine,
    ]
    sizes = [3, 4, 6, 9, 10, 13, 16, 20, 27]
    for n, (code, m) in enumerate(zip(codes, sizes), 1):
        check_words(code, n, m)
    return codes


def box_profile(code):
    """Maximum surviving count after omitting one symbol in each chosen column."""
    n = len(code[0])
    masks = [[sum(1 << i for i, x in enumerate(code) if x[j] != a)
              for a in "012"] for j in range(n)]
    maxima = [0] * (n + 1)

    def visit(first, pool, depth):
        maxima[depth] = max(maxima[depth], pool.bit_count())
        for j in range(first, n):
            for m in masks[j]:
                visit(j + 1, pool & m, depth + 1)

    visit(0, (1 << len(code)) - 1, 0)
    bounds = [2, 3, 4, 6, 9, 10, 13, 16, 20]
    require(all(maxima[j] <= bounds[n-j] for j in range(1, n+1)), "slice")
    return maxima


def canonical(matrix):
    return min("".join(sorted("".join(str(row[i]) for i in p) for row in grid))
               for grid in (matrix, tuple(zip(*matrix))) for p in permutations(range(3)))


def matrices():
    # Completing the upper left square enforces all six margins.
    result = Counter()
    for a, b, c, d in product(range(8), repeat=4):
        grid = ((a, b, 7-a-b), (c, d, 7-c-d), (7-a-c, 7-b-d, a+b+c+d-7))
        if min(map(min, grid)) >= 0 and max(map(max, grid)) <= 6:
            result[canonical(grid)] += 1
    require(len(result) == 25, "matrix orbits")
    return result


def branches(rows):
    require(len(rows) == 15, "truncated search")
    require(rows[:5] == [[10], [38, 25, 3, 2, 1], [944, 269, 55, 5, 0],
                         [63781, 4832, 93, 3, 0], [2164, 3, 0]], "base census")
    require(rows[6] == [487024], "unbalanced splits")
    orbits = matrices()
    last = Counter()
    totals = {}
    for r in range(3, 7):
        q = r + 7
        counts, sizes = rows[2*r+1:2*r+3]
        require(len(counts) == 6 and len(sizes) % 4 == 0, "malformed counts")
        require(sum(sizes[3::4]) == counts[-1] > 0, "last-cell total")
        totals[str(r)] = dict(zip(("generated", "retained", "pairs", "cell_cap",
                                    "labelled", "last_cell"), counts))
        for i in range(0, len(sizes), 4):
            u, v, h, number = sizes[i:i+4]
            grid = ((h, u-h, 7-u), (v-h, q-u-v+h, u-r), (7-v, v-r, r))
            key = canonical(grid)
            require(key in orbits and max(map(max, grid)) == r, "unlisted transition")
            last[key] += number
    return dict(census=rows[:5], unbalanced_splits=rows[6][0], balanced=totals,
                labelled_tables=sum(orbits.values()),
                profiles={k: [orbits[k], last[k]] for k in sorted(orbits)})


def relaxation(n, x, y):
    # -K_j for the harmonic rows. Multiply the box row by 2^n.
    def kraw(i, j):
        return sum((-1)**h * 2**(j-h) * comb(i, h) * comb(n-i, j-h)
                   for h in range(j+1))

    b = [kraw(0, j) for j in range(1, n+1)] + [2**n]
    matrix = [[-kraw(i, j) for i in range(1, n+1)] for j in range(1, n+1)]
    matrix.append([2**(n-i) for i in range(1, n+1)])
    require(min(x+y) >= 0 and len(x) == n and len(y) == n+1, "LP domain")
    require(all(sum(a*z for a, z in zip(row, x)) <= rhs
                for row, rhs in zip(matrix, b)), "primal")
    require(all(sum(a*z for a, z in zip(col, y)) >= 1 for col in zip(*matrix)), "dual")
    require(sum(x) == sum(a*z for a, z in zip(y, b)), "duality")
    return dict(primal=list(map(str, x)), dual=list(map(str, y)), size=str(1+sum(x)))


def pair_tests():
    x = [Q(t, 215) for t in (0, 0, 0, 0, 6448, 592, 0, 1088)]
    y = [Q(t, 215) for t in (41, 5, 0, 0, 0, 0, 0, 0, 27)]
    eight = relaxation(8, x, y)
    x = [Q(t, 65) for t in (0, 0, 0, 0, 954, 2196, 0, 0, 448)]
    y = [Q(t, 585) for t in (127, 17, 0, 0, 0, 0, 0, 0, 0, 54)]
    nine = relaxation(9, x, y)
    opposite = []
    for n in range(1, 4):
        words = ["".join(t) for t in product("012", repeat=n)]
        seen = {}
        for x, y in combinations(words[1:], 2):
            triple = ["0"*n, x, y]
            key = tuple(distances(triple))
            if key in seen and rainbow(seen[key]) != rainbow(triple):
                opposite = [seen[key], triple]
                break
            seen[key] = triple
        require(bool(opposite) == (n == 3), "minimal distance ambiguity")
    seed = "21202110 10201120 02212111 20200201 10102101 11222221 12202012".split()
    code = ["".join(str((int(a)+i) % 3) for a in w) for w in seed for i in range(3)]
    require(all(all(c.count(a) == 7 for a in "012") for c in zip(*code)), "balance")
    require(min(distances(code)) >= 4, "distance")
    require(all(sum(2**sum(i == j for i, j in zip(x, y)) for y in code if y != x)
                <= 256 for x in code), "pointwise box")
    failures = sum(not rainbow(t) for t in combinations(code, 3))
    require(failures > 0, "pair counterexample")
    return dict(lp8=eight, lp9=nine, first_ambiguity=opposite, translate_seed=seed,
                failed_triples=failures, histogram=sorted(Counter(distances(code)).items()))


def weight(word):
    return sum(c != "0" for c in word)


def row(code):
    """Row sum of 3^-distance from the first word of the code to all others."""
    return sum(Q(1, 3**sum(a != b for a, b in zip(code[0], y))) for y in code[1:])


def growth(code):
    """Probability that some other word agrees with the first outside the omitted set.

    Each coordinate is omitted independently with probability 1/3.
    """
    x, n = code[0], len(code[0])
    return sum(Q(1, 3)**sum(om)*Q(2, 3)**(n-sum(om))
               for om in product((0, 1), repeat=n)
               if any(all(o or a == b for o, a, b in zip(om, x, y)) for y in code[1:]))


def further(prefixes):
    """Leading cost of every row beyond a normal form, from the weights of its prefixes.

    A prefix of weight w scales the cost of its tails by 3^-w. A class of several rows has
    tail cost at most 1/2 up to the small term, or the flat 2/3 when two classes compete.
    A singleton costs at most 1.
    """
    w = [Q(1, 3**weight(p)) for p in prefixes]
    if len(w) == 1:
        return w[0]/2
    require(len(w) == 2, "at most two prefixes")
    return max(Q(2, 3)*sum(w), w[0]+w[1]/2, w[1]+w[0]/2)


def moment(six):
    prefixes, lead = {}, {}
    for family, expected in (("00 11 22", []), ("00 11 12", ["20"]),
                             ("000 110 120 201", ["202"]),
                             ("000 110 201 022", ["121", "212"])):
        words = family.split()
        require(all(map(rainbow, combinations(words, 3))), "normal form")
        allowed = ["".join(t) for t in product("012", repeat=len(words[0]))
                   if all(rainbow((x, y, t)) for x, y in combinations(words, 2))]
        require(allowed == expected, "residual prefixes")
        prefixes[family] = allowed
        if len(words) == 4:
            require(words[0] == "000" and all(weight(w) == 2 for w in words[1:]),
                    "neighbours at distance two")
            # The prefix weight is measured from zero, so the bound is derived here.
            lead[family] = (row(words)+further(allowed), growth(words))
    repeated_row, repeated_growth = lead["000 110 120 201"]
    triangle_row, triangle_growth = lead["000 110 201 022"]
    require(repeated_row == Q(7, 18) and repeated_growth == Q(5, 27), "repeated support")
    require(triangle_row == Q(7, 18) and triangle_growth == Q(7, 27), "triangle values")
    h = repeated_row-repeated_growth/3
    require(h == Q(53, 162), "row constant")
    require(triangle_row-triangle_growth/3 <= h, "triangle")
    # Bounds for (row, growth) with zero, one, two or three neighbours at distance two.
    rows = [(Q(j, 9)+(1-Q(j, 4))*Q(8, 27), Q(int(j > 0), 9)) for j in range(3)]
    tail_triangle = Q(1, 3)+Q(1, 27)+Q(1, 8)*Q(16, 81)
    rows += [(repeated_row, repeated_growth), (tail_triangle, triangle_growth)]
    require(all(r-p/3 <= h for r, p in rows[:2]), "short rows")
    require(Q(2, 9)+Q(3, 27)+Q(1, 8)*Q(16, 81)-Q(5, 81) <= h, "two distinct supports")
    repeated = max(Q(5, 27)+r/3-Q(2, 27)*p for r, p in rows)
    require(repeated == Q(439, 1458) and repeated <= h, "two neighbours on one support")
    require(Q(7, 18)-Q(4, 27) <= h and (Q(7, 18)+h)/2-Q(4, 81) <= h, "partners")
    # The small terms stay within delta_m = 1/(6*3^(m-5)) once the tail code has size m-3
    # (or m-5 inside the tail of two neighbours on one support).
    for m in range(13, 60):
        delta = Q(1, 6*3**(m-5))
        require(Q(1, 9)*Q(1, 6*3**(m-6)) <= delta, "small term, repeated support")
        require(Q(1, 3)*Q(1, 9)*Q(1, 6*3**(m-8)) <= delta, "small term, shared prefix")
    require(Q(8, 3)*Q(6, 7) <= 2+h, "small size")
    require(all((Q(5, 2)+Q(1, 6*3**(m-3)))*(1-Q(1, m)) <= 2+h
                for m in range(8, 13)), "middle sizes")
    require(12 < 6*3**8 and 2+h < Q(190, 81), "absorption")
    # A trifferent code of length ten with 17 words whose excess exceeds the earlier 49/162
    # plus delta_17, so no argument can bound this case by that constant.
    require(six[0] == "0"*6 and len(six) == 13, "length six witness")
    example = ["0"*10, "1100000000", "1200000000", "2010000000", "2020000001"]
    example += ["202"+d+"2" for d in six[1:]]
    check_words(example, 10, 17)
    excess = row(example)-growth(example)/3
    delta = Q(1, 6*3**12)
    require(excess > Q(49, 162)+delta, "earlier constant")
    require(excess <= h+delta/3, "corrected constant")
    return dict(prefixes=prefixes, repeated=str(repeated), row=str(h), leading=str(2+h),
                example=dict(row=str(row(example)), growth=str(growth(example)),
                             excess=str(excess)))


def reproduce():
    rows = search()
    tree = branches(rows)
    codes = witnesses(rows[5])
    return dict(exact_through_eight=list(map(len, codes[:8])), lower_at_nine=len(codes[8]),
                witnesses=codes, boxes=[box_profile(code) for code in codes],
                refutation=tree, pair_information=pair_tests(), moment=moment(codes[5]))


def main():
    require(sys.argv[1:] in ([], ["--emit"]), "use no argument or --emit")
    result = reproduce()
    raw = (json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()
    if len(sys.argv) == 1:
        here = Path(__file__)
        name = here.stem.removeprefix("verify_").upper() + "_CERT.json"
        require(here.with_name(name).read_bytes() == raw, "certificate mismatch")
    sys.stdout.buffer.write(raw)


SOURCE = r"""
// Exact ternary extension search. All masks use the low bit for index zero.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <iostream>
#ifndef _WIN32
#include <pthread.h>
#endif
#include <set>
#include <stdexcept>
#include <thread>
#include <vector>
using namespace std;
using Code = vector<int>;
using List = set<Code>;
using U = uint64_t;
using Count = long long;

int power(int n) {
    int r = 1;
    while (n--)
        r *= 3;
    return r;
}
int weight(int x) {
    return popcount(unsigned(x));
}
int take(int &x) {
    int i = countr_zero(unsigned(x));
    x &= x - 1;
    return i;
}

template <int N> struct Mask {
    static constexpr int blocks = (N + 63) / 64;
    U v[blocks];
    void put(int i) { v[i / 64] |= U(1) << (i % 64); }
    bool has(int i) const { return (v[i / 64] >> (i % 64)) & 1; }
    Mask &operator&=(const Mask &b) {
        for (int i = 0; i < blocks; i++)
            v[i] &= b.v[i];
        return *this;
    }
    int size() const {
        int s = 0;
        for (U x : v)
            s += popcount(x);
        return s;
    }
};
template <int N> struct Cube {
    using Bits = Mask<N>;
    int n;
    array<array<int, 7>, N> word{};
    Bits all{}, letter[7][3]{};
    int packed[N]{};
    vector<Bits> table;
    Cube(int d) : n(d), table(1 << (2 * n)) {
        if (power(n) != N)
            throw logic_error("dimension");
        for (int i = 0; i < N; i++) {
            all.put(i);
            for (int t = i, j = 0; j < n; j++, t /= 3) {
                word[i][j] = t % 3;
                letter[j][t % 3].put(i);
                packed[i] |= (1 + t % 3) << (2 * j);
            }
        }
        // With nonzero two-bit letters, XOR is zero or the missing letter.
        for (int i = 0; i < (1 << (2 * n)); i++)
            for (int j = 0; j < n; j++) {
                int a = (i >> (2 * j)) & 3;
                if (a)
                    for (int h = 0; h < Bits::blocks; h++)
                        table[i].v[h] |= letter[j][a - 1].v[h];
            }
    }
    const Bits &good(int x, int y) const { return table[packed[x] ^ packed[y]]; }
};

// A column key sorts its three (class size, multiset of prefixes) records.
// Minimise that key recursively, branching at all tied columns and letters.
// Only actual isometries can identify two inputs.
Code normal(Code C, int n) {
    int m = int(C.size()), a[16][7]{}, prefix[16]{};
    for (int i = 0; i < m; i++)
        for (int j = 0, x = C[i]; j < n; j++, x /= 3)
            a[i][j] = x % 3;
    Code best;
    auto rec = [&](auto &&self, int left) -> void {
        if (!left) {
            Code out(prefix, prefix + m);
            sort(out.begin(), out.end());
            if (best.empty() || out < best)
                best = out;
            return;
        }
        array<array<int, 17>, 3> least{};
        least[0][0] = 100;
        int ties[7], len = 0;
        array<int, 3> order[7];
        for (int s = left; s;) {
            int j = take(s);
            array<array<int, 17>, 3> sig{};
            for (int i = 0; i < m; i++) {
                auto &r = sig[a[i][j]];
                r[++r[0]] = prefix[i];
            }
            for (auto &r : sig)
                sort(r.begin() + 1, r.begin() + 1 + r[0]);
            array<int, 3> p{0, 1, 2};
            sort(p.begin(), p.end(), [&](int x, int y) { return sig[x] < sig[y]; });
            auto key = sig;
            for (int i = 0; i < 3; i++)
                key[i] = sig[p[i]];
            if (key < least) {
                least = key;
                len = 0;
            }
            if (key == least) {
                ties[len++] = j;
                order[j] = p;
            }
        }
        for (int t = 0; t < len; t++) {
            int j = ties[t];
            array<int, 3> p{0, 1, 2};
            do {
                int r[3];
                bool ok = true;
                for (int h = 0; h < 3; h++) {
                    if (least[p[h]] != least[h]) {
                        ok = false;
                        break;
                    }
                    r[order[j][h]] = p[h];
                }
                if (!ok)
                    continue;
                for (int i = 0; i < m; i++)
                    prefix[i] = prefix[i] * 3 + r[a[i][j]];
                self(self, left ^ (1 << j));
                for (int i = 0; i < m; i++)
                    prefix[i] /= 3;
            } while ((least[0] == least[1] || least[1] == least[2]) &&
                     next_permutation(p.begin(), p.end()));
        }
    };
    rec(rec, (1 << n) - 1);
    return best;
}
template <int N> struct Base {
    using Bits = Mask<N>;
    const Cube<N> &cube;
    const Code &b;
    int q;
    Bits link[N];
    bool seen[N]{};
    Base(const Cube<N> &c, const Code &B) : cube(c), b(B), q(int(B.size())) {}
    const Bits &near(int x) {
        if (!seen[x]) {
            Bits z = cube.all;
            for (int i : b)
                z &= cube.good(x, i);
            link[x] = z;
            seen[x] = true;
        }
        return link[x];
    }
    // Increasing combinations. Keep compatibility with every old row and
    // require every triple internal to the added class.
    template <class F> void add(Bits s, int k, int *chosen, int depth, F &emit) {
        if (depth >= 8 || k < 1)
            throw logic_error("invalid recursion depth");
        for (int h = 0; h < Bits::blocks; h++)
            while (s.v[h]) {
                int x = 64 * h + countr_zero(s.v[h]);
                s.v[h] &= s.v[h] - 1;
                chosen[depth] = x;
                if (k == 1)
                    emit(chosen);
                else {

                    Bits v = s;
                    v &= near(x);
                    for (int i = 0; i < depth; i++)
                        v &= cube.good(x, chosen[i]);
                    if (v.size() >= k - 1)
                        add(v, k - 1, chosen, depth + 1, emit);
                }
            }
    }
    // The first row breaks the complement symmetry. Every pair on a
    // common side needs a suffix rainbow with each proposed addition.
    template <class F> void splits(int k, int a, int d, int i, Bits s, F &visit) {
        if (i == q) {
            visit(a, s);
            return;
        }
        for (int side : {a, d}) {
            if (weight(side) >= (q - k))
                continue;
            Bits v = s;
            for (int l = side; l;)
                v &= cube.good(b[i], b[take(l)]);
            if (v.size() >= k)
                splits(k, a + (side == a ? (1 << i) : 0), d + (side == d ? (1 << i) : 0), i + 1,
                       v, visit);
        }
    }
    template <class F> void lifts(int k, Bits allowed, F visit) {
        int row[8];
        auto go = [&](int a, Bits s) {
            auto done = [&](int *x) { visit(a, x); };
            add(s, k, row, 0, done);
        };
        splits(k, 1, 0, 1, allowed, go);
    }
    Code image(int a, int k, const int *x) {
        Code out;
        for (int i = 0; i < q; i++)
            out.push_back(b[i] + N * ((a >> i) & 1));
        for (int i = 0; i < k; i++)
            out.push_back(x[i] + 2 * N);
        return out;
    }
};
using Profile = array<int, 3>;
Profile sorted(int x, int y, int z) {
    Profile p{x, y, z};
    sort(p.begin(), p.end());
    return p;
}
List start() {
    Cube<27> c(3);
    List result;
    Code cur{0};
    auto walk = [&](auto &&self, int lo) -> void {
        if (cur.size() >= 4)
            result.insert(normal(cur, 3));
        if (cur.size() >= 6)
            return;
        for (int x = lo; x < 27; x++) {
            bool ok = true;
            for (int i : cur)
                for (int j : cur)
                    if (i < j && !c.good(i, j).has(x))
                        ok = false;
            if (ok) {
                cur.push_back(x);
                self(self, x + 1);
                cur.pop_back();
            }
        }
    };
    walk(walk, 1);
    return result;
}

constexpr int workers = 6;
// The recursive search keeps large arrays on the stack, which overflows the
// small default stack of secondary threads on macOS. Ask for the same 8 MiB
// stack the main thread gets on Linux.
constexpr size_t worker_stack = size_t(8) << 20;
template <class F> void distribute(const List &prev, F task) {
    vector<const Code *> jobs;
    for (auto &b : prev)
        jobs.push_back(&b);
    atomic<size_t> index{0};
#ifndef _WIN32
    struct Worker {
        const vector<const Code *> *jobs;
        atomic<size_t> *index;
        F *task;
        int id;
        static void *run(void *raw) {
            Worker &self = *static_cast<Worker *>(raw);
            for (;;) {
                size_t i = self.index->fetch_add(1);
                if (i >= self.jobs->size())
                    return nullptr;
                (*self.task)(self.id, *(*self.jobs)[i]);
            }
        }
    };
    Worker args[workers];
    pthread_t pool[workers];
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) || pthread_attr_setstacksize(&attr, worker_stack))
        throw logic_error("worker stack");
    for (int w = 0; w < workers; w++) {
        args[w] = Worker{&jobs, &index, &task, w};
        if (pthread_create(&pool[w], &attr, Worker::run, &args[w]))
            throw logic_error("worker thread");
    }
    pthread_attr_destroy(&attr);
    for (auto &p : pool)
        pthread_join(p, nullptr);
#else
    thread pool[workers];
    for (int w = 0; w < workers; w++)
        pool[w] = thread([&, w]() {
            for (;;) {
                size_t i = index++;
                if (i >= jobs.size())
                    break;
                task(w, *jobs[i]);
            }
        });
    for (auto &p : pool)
        p.join();
#endif
}
template <int N> List build(Cube<N> &c, const List &prev, int lo, int hi) {
    List local[workers], result;
    distribute(prev, [&](int w, const Code &b) {
        Base<N> base(c, b);
        int q = base.q;
        for (int m = max(q + 1, lo); m <= hi && 2 * (m - q) <= q; m++) {
            int k = m - q;
            auto allowed = c.all;
            int counts[7][3]{};
            for (int i : b)
                for (int j = 0; j < c.n; j++)
                    counts[j][c.word[i][j]]++;
            bool least = (m == 15);
            if (least && k == 5)
                for (int j = 0; j < c.n; j++)
                    for (int t = 0; t < 3; t++) {
                        if (counts[j][t] > 5)
                            allowed = {};
                        if (counts[j][t] == 5)
                            for (int h = 0; h < Mask<N>::blocks; h++)
                                allowed.v[h] &= ~c.letter[j][t].v[h];
                    }
            if (allowed.size() < k)
                continue;
            base.lifts(k, allowed, [&](int a, int *x) {
                if (m == hi && m != 9)
                    throw logic_error("upper bound failure");
                auto profile = sorted(k, weight(a), q - weight(a));
                for (int j = 0; j < c.n; j++) {
                    int r[3] = {counts[j][0], counts[j][1], counts[j][2]};
                    for (int h = 0; h < k; h++)
                        r[c.word[x[h]][j]]++;
                    auto other = sorted(r[0], r[1], r[2]);
                    if (least ? other < profile : other > profile)
                        return;
                }
                local[w].insert(normal(base.image(a, k, x), c.n + 1));
            });
        }
    });
    for (auto &part : local)
        result.merge(part);
    for (int m = lo; m <= hi; m++) {
        int count = 0;
        for (auto &b : result)
            count += (int(b.size()) == m);
        cout << count << " ";
        if (!count && m < hi)
            throw logic_error("empty level");
    }
    cout << endl;
    return result;
}

// In a balanced code choose two classes with largest intersection r.
// A lift gives the binary split of the core and the new suffixes.
using Six = Cube<729>;
using Bits = Mask<729>;
struct Lift {
    int a;
    array<int, 4> x{};
};
struct Totals {
    Count by_size[8][8][8]{};
    Count raw = 0, lifts = 0, pairs = 0, cells = 0, crosses = 0, finals = 0;
    void absorb(const Totals &t) {
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++)
                for (int h = 0; h < 8; h++)
                    by_size[i][j][h] += t.by_size[i][j][h];
        raw += t.raw;
        lifts += t.lifts;
        pairs += t.pairs;
        cells += t.cells;
        crosses += t.crosses;
        finals += t.finals;
    }
    void print() const {
        cout << raw << " " << lifts << " " << pairs << " " << cells << " " << crosses << " "
             << finals << endl;
    }
};
struct Join {
    const Six &c;
    const Code &b;
    int q, k, r, f;
    Base<729> base;
    vector<Lift> lifts;
    Totals &count;
    int index[729]{};
    vector<unsigned short> clash;
    int width = 1;
    int conflicts(int x, int y) {
        auto &slot = clash[index[x] * width + index[y]];
        if (!slot) {
            int val = 0;
            const Bits &g = c.good(x, y);
            for (int i = 0; i < q; i++)
                val |= int(!g.has(b[i])) << i;
            slot = val + 1;
        }
        return slot - 1;
    }
    int freq[6][3]{};
    int labels[14][16]{}, top[14]{};
    Join(const Six &C, const Code &B, Totals &t)
        : c(C), b(B), q(int(B.size())), k(14 - q), r(q - 7), f((1 << q) - 1), base(c, b),
          count(t) {
        for (int x : b)
            for (int j = 0; j < 6; j++)
                freq[j][c.word[x][j]]++;
        for (int a = k; a <= 7; a++)
            for (int p = 0; p < (1 << k); p++)
                if (weight(p) + a == 7)
                    labels[a][top[a]++] = p;
    }
    void keep(int a, int *x) {
        count.raw++;
        Lift L{a, {}};
        for (int i = 0; i < k; i++)
            L.x[i] = x[i];
        // The missing seven words can add at most r to a suffix class.
        for (int j = 0; j < 6; j++) {
            int row[3] = {freq[j][0], freq[j][1], freq[j][2]};
            for (int h = 0; h < k; h++)
                row[c.word[x[h]][j]]++;
            for (int n : row)
                if (n < k || n > 7 || n > 2 * r)
                    return;
        }
        count.lifts++;
        lifts.push_back(L);
    }
    void run() {
        for (auto &row : freq)
            for (int n : row)
                if (n > 7 || n > 2 * r)
                    return;
        if (r == 3) {
            int class_mask[18]{};
            for (int i = 0; i < q; i++)
                for (int j = 0; j < 6; j++)
                    class_mask[3 * j + c.word[b[i]][j]] |= 1 << i;
            for (int i = 0; i < 18; i++)
                for (int j = 0; j < i; j++)
                    if (weight(class_mask[i] & class_mask[j]) > r)
                        return;
            auto go = [&](int a, Bits pool) {
                for (int m : class_mask)
                    if (weight(a & m) > 3 || weight((f ^ a) & m) > 3)
                        return;
                int row[8];
                auto done = [&](int *x) { keep(a, x); };
                base.add(pool, k, row, 0, done);
            };
            base.splits(k, 1, 0, 1, c.all, go);
        } else
            base.lifts(k, c.all, [&](int a, int *x) { keep(a, x); });
        if (lifts.size() < 2)
            return;
        for (auto &L : lifts)
            for (int i = 0; i < k; i++)
                if (!index[L.x[i]])
                    index[L.x[i]] = width++;
        clash.resize(width * width);
        for (size_t i = 0; i < lifts.size(); i++)
            for (size_t j = 0; j < i; j++)
                test(lifts[i], lifts[j]);
    }
    // The two binary splits cannot coincide because q>2r.
    // Their order is immaterial under exchange of the two coordinates.
    void test(const Lift &L, const Lift &D) {
        int a = L.a, d = D.a;
        count.pairs++;
        if (weight(a & d) > r || weight(a & ~d) > r || weight(d & ~a) > r ||
            weight(f ^ (a | d)) > r)
            return;
        count.cells++;
        int u = weight(a), v = weight(d);
        // Failures with a core word force a forbidden pair of binary labels.
        for (int h = 0; h < top[v]; h++) {
            int p = labels[v][h];
            int forced = 0, zeros = 0;
            for (int j = 0; j < k; j++) {
                int mask = 0;
                for (int i = 0; i < k; i++) {
                    mask |= conflicts(L.x[i], D.x[j]) & (((p >> i) & 1) ? d : (f ^ d));
                }
                if (mask & a)
                    zeros |= 1 << j;
                if (mask & (f ^ a))
                    forced |= 1 << j;
                if (zeros & forced)
                    break;
            }
            if (zeros & forced)
                continue;
            for (int l = 0; l < top[u]; l++) {
                int s = labels[u][l];
                if (!(s & zeros) && !(~s & forced))
                    finish(L, D, p, s);
            }
        }
    }
    // L adds positions (2,p_i), D adds (s_j,2). Build the last
    // candidate pool by intersecting over all unseparated pairs.
    void finish(const Lift &L, const Lift &D, int p, int s) {
        count.crosses++;
        Bits z = c.all;
        for (int i = 0; i < k; i++)
            for (int j = 0; j < i; j++) {
                if (((p >> i) & 1) == ((p >> j) & 1)) {
                    const Bits &g = c.good(L.x[i], L.x[j]);
                    for (int h = 0; h < k; h++)
                        if (!g.has(D.x[h]))
                            return;
                    z &= g;
                }
                if (((s >> i) & 1) == ((s >> j) & 1)) {
                    const Bits &g = c.good(D.x[i], D.x[j]);
                    for (int h = 0; h < k; h++)
                        if (!g.has(L.x[h]))
                            return;
                    z &= g;
                }
            }
        for (int i = 0; i < k; i++) {
            for (int h = ((p >> i) & 1) ? D.a : (f ^ D.a); h;)
                z &= c.good(L.x[i], b[take(h)]);
            for (int h = ((s >> i) & 1) ? L.a : (f ^ L.a); h;)
                z &= c.good(D.x[i], b[take(h)]);
            // A word at (2,2) gets no help with (2,p) and (s,2).
            for (int h = 0; h < k; h++)
                z &= c.good(L.x[i], D.x[h]);
            if (z.size() < r)
                return;
        }
        for (int i = 0; i < q; i++)
            for (int j = 0; j < i; j++)
                if (!((((L.a >> i) ^ (L.a >> j)) | ((D.a >> i) ^ (D.a >> j))) & 1))
                    z &= c.good(b[i], b[j]);
        if (z.size() < r)
            return;
        count.finals++;
        count.by_size[weight(L.a)][weight(D.a)][weight(L.a & D.a)]++;
        int row[8];
        auto done = [&](int *w) {
            for (int i = 0; i < r; i++)
                for (int j = 0; j < i; j++) {
                    const Bits &g = c.good(w[i], w[j]);
                    for (int h = 0; h < k; h++)
                        if (!g.has(L.x[h]) || !g.has(D.x[h]))
                            return;
                }
            throw logic_error("balanced extension");
        };
        base.add(z, r, row, 0, done);
    }
};

int main() {
    Cube<27> c3(3);
    auto a = start();
    cout << a.size() << endl;
    auto b = build(c3, a, 5, 9);
    Cube<81> c4(4);
    auto d = build(c4, b, 7, 11);
    Cube<243> c5(5);
    auto e = build(c5, d, 10, 14);
    Cube<729> c6(6);
    auto f = build(c6, e, 15, 17);
    for (auto &B : f)
        if (B.size() == 16) {
            for (int i : B)
                cout << i << " ";
            cout << endl;
            break;
        }
    Cube<2187> c7(7);
    Count trials[workers]{};
    distribute(f, [&](int w, const Code &B) {
        Base<2187> base(c7, B);
        int k = 21 - base.q;
        auto visit = [&](int, Mask<2187> s) {
            trials[w]++;
            int row[8];
            auto fail = [](int *) { throw logic_error("unbalanced extension"); };
            base.add(s, k, row, 0, fail);
        };
        base.splits(k, 1, 0, 1, c7.all, visit);
    });
    Count sum = 0;
    for (auto n : trials)
        sum += n;
    cout << sum << endl;
    Totals parts[workers][4]{};
    distribute(e, [&](int w, const Code &B) { Join(c6, B, parts[w][B.size() - 10]).run(); });
    for (int j = 0; j < 4; j++) {
        Totals total;
        for (auto &part : parts)
            total.absorb(part[j]);
        total.print();
        for (int u = 0; u < 8; u++)
            for (int v = 0; v < 8; v++)
                for (int h = 0; h < 8; h++)
                    if (total.by_size[u][v][h])
                        cout << u << " " << v << " " << h << " " << total.by_size[u][v][h] << " ";
        cout << endl;
    }
}
"""

if __name__ == "__main__":
    main()
