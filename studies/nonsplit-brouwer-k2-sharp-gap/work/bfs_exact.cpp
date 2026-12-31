// Exact finite search for Step 6: connected graphs H grown one edge at a time from K2,
// d1 <= D1, d2 <= D2, d3 <= D3, pruned only when m(H) - S_2(H) > 2 - sqrt(2) is PROVED.
//
// Graphs are stored as weighted quotients by independent twin classes: c classes, multiplicity
// m[i], class adjacency a[i] (bit mask).  L(H) has the eigenvalues d_i (m_i - 1 times each) and
// those of R, R_ii = d_i, R_ij = -m_j for i ~ j.  With D = diag(m) and K = D R (symmetric, integer)
// and q = p/r, r > 0, the integer matrix M(q) = p D - r K has
//     neg(M(q))  = #{eigenvalues of R  > q},   neg + zero = #{eigenvalues of R >= q}.
// Every decision below rests on inertia of M(q), computed by fraction-free (Bareiss) symmetric
// elimination over multiprecision integers, and on integer comparisons.  Floating point (Jacobi)
// only proposes q.  A wrong proposal can cost time or keep a graph; it cannot prune one.
// Any capacity overflow, inexact division or uncertified retained non-split graph aborts, rc != 0.
//
// Usage: bfs_exact D1 D2 D3 Mmax        Output is deterministic.
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <mutex>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>
using std::vector;
typedef uint64_t u64;
typedef uint32_t u32;
typedef int64_t i64;
typedef unsigned __int128 u128;
typedef __int128 i128;

[[noreturn]] static void die(const char* what) {
    std::fprintf(stderr, "ABORT %s\n", what);
    std::fflush(stderr);
    std::_Exit(2);
}

// ---------------------------------------------------------------- multiprecision integers
struct Big {                       // sign * magnitude, little-endian limbs, n == 0 iff value 0
    static constexpr int CAP = 40; // 2560 bits; exceeding it aborts
    int s = 0, n = 0;
    u64 v[CAP];
    Big() {}
    explicit Big(i128 x) {
        if (x == 0) return;
        s = x < 0 ? -1 : 1;
        u128 y = x < 0 ? -(u128)x : (u128)x;
        while (y) { v[n++] = (u64)y; y >>= 64; }
    }
    Big(const Big& o) : s(o.s), n(o.n) { std::copy(o.v, o.v + o.n, v); }
    Big& operator=(const Big& o) {
        if (this == &o) return *this;  // M[i][i] = M[i][i] = Big(x) assigns to itself; std::copy forbids that
        s = o.s; n = o.n;
        std::copy(o.v, o.v + o.n, v);
        return *this;
    }
};
static void trim(Big& a) {
    while (a.n && a.v[a.n - 1] == 0) a.n--;
    if (!a.n) a.s = 0;
}
static Big mul(const Big& a, const Big& b) {
    Big r;
    if (!a.s || !b.s) return r;
    if (a.n + b.n > Big::CAP) die("integer capacity");
    r.n = a.n + b.n;
    r.s = a.s * b.s;
    std::fill(r.v, r.v + r.n, 0);
    for (int i = 0; i < a.n; i++) {
        u64 cy = 0;
        for (int j = 0; j < b.n; j++) {
            u128 t = (u128)a.v[i] * b.v[j] + r.v[i + j] + cy;
            r.v[i + j] = (u64)t;
            cy = (u64)(t >> 64);
        }
        r.v[i + b.n] = cy;
    }
    trim(r);
    return r;
}
static int cmpmag(const Big& a, const Big& b) {
    if (a.n != b.n) return a.n < b.n ? -1 : 1;
    for (int i = a.n - 1; i >= 0; i--)
        if (a.v[i] != b.v[i]) return a.v[i] < b.v[i] ? -1 : 1;
    return 0;
}
static Big add(const Big& a, const Big& b, int sb) { // a + sb*b, sb = +-1
    int bs = b.s * sb;
    if (!bs) return a;
    if (!a.s) { Big r = b; r.s = bs; return r; }
    Big r;
    if (a.s == bs) {
        const Big &x = a.n >= b.n ? a : b, &y = a.n >= b.n ? b : a;
        if (x.n + 1 > Big::CAP) die("integer capacity");
        u64 cy = 0;
        for (int i = 0; i < x.n; i++) {
            u128 t = (u128)x.v[i] + (i < y.n ? y.v[i] : 0) + cy;
            r.v[i] = (u64)t;
            cy = (u64)(t >> 64);
        }
        r.n = x.n;
        if (cy) r.v[r.n++] = cy;
        r.s = a.s;
        return r;
    }
    int c = cmpmag(a, b);
    if (!c) return r;
    const Big &x = c > 0 ? a : b, &y = c > 0 ? b : a;
    u64 bw = 0;
    for (int i = 0; i < x.n; i++) {
        u128 t = (u128)x.v[i] - (i < y.n ? y.v[i] : 0) - bw;
        r.v[i] = (u64)t;
        bw = (u64)(t >> 64) & 1;
    }
    r.n = x.n;
    r.s = c > 0 ? a.s : bs;
    trim(r);
    return r;
}
// Divisor prepared for exact division: odd part and inverse of its low limb mod 2^64.
struct Div { Big d; int limb = 0, bit = 0; u64 inv = 1; };
static Big shr(const Big& a, int limb, int bit) {
    Big r;
    if (!a.s) return r;
    if (a.n <= limb) die("inexact division");
    for (int i = 0; i < limb; i++) if (a.v[i]) die("inexact division");
    if (bit && (a.v[limb] & ((1ULL << bit) - 1))) die("inexact division");
    r.s = a.s;
    r.n = a.n - limb;
    for (int i = 0; i < r.n; i++) {
        r.v[i] = a.v[i + limb] >> bit;
        if (bit && i + 1 < r.n) r.v[i] |= a.v[i + limb + 1] << (64 - bit);
    }
    trim(r);
    return r;
}
static Div prep(const Big& d) {
    if (!d.s) die("zero divisor");
    Div q;
    while (d.v[q.limb] == 0) q.limb++;
    q.bit = __builtin_ctzll(d.v[q.limb]);
    q.d = shr(d, q.limb, q.bit);
    u64 x = q.d.v[0], y = x;                 // x*y = 1 mod 8; Newton doubles the precision
    for (int i = 0; i < 5; i++) y *= 2 - x * y;
    if (x * y != 1) die("limb inverse");
    q.inv = y;
    return q;
}
// a / d, limb by limb from the bottom.  A nonzero remainder aborts, so the quotient is verified.
static Big divexact(const Big& a, const Div& q) {
    Big t = shr(a, q.limb, q.bit), r;
    if (!t.s) return r;
    const Big& d = q.d;
    if (t.n < d.n) die("inexact division");
    r.n = t.n - d.n + 1;
    r.s = t.s * d.s;
    for (int k = 0; k < r.n; k++) {
        u64 x = t.v[k] * q.inv, cy = 0, bw = 0;
        r.v[k] = x;
        for (int j = 0; j < d.n; j++) {
            u128 z = (u128)x * d.v[j] + cy;
            cy = (u64)(z >> 64);
            u128 w = (u128)t.v[k + j] - (u64)z - bw;
            t.v[k + j] = (u64)w;
            bw = (u64)(w >> 64) & 1;
        }
        for (int j = k + d.n; j < t.n && (cy || bw); j++) {
            u128 w = (u128)t.v[j] - cy - bw;
            t.v[j] = (u64)w;
            cy = 0;
            bw = (u64)(w >> 64) & 1;
        }
        if (cy || bw) die("inexact division");
    }
    for (int i = 0; i < t.n; i++) if (t.v[i]) die("inexact division");
    trim(r);
    return r;
}

// ---------------------------------------------------------------- graphs
constexpr int MAXC = 32;
struct W { int c; int m[MAXC]; u32 a[MAXC]; };

static int deg(const W& g, int i) {
    int d = 0;
    for (int j = 0; j < g.c; j++) if (g.a[i] >> j & 1) d += g.m[j];
    return d;
}
static void norm(W& g) { // merge independent twin classes
    for (bool ch = true; ch;) {
        ch = false;
        for (int i = 0; i < g.c && !ch; i++)
            for (int j = i + 1; j < g.c && !ch; j++)
                if (g.a[i] == g.a[j]) { // equal masks imply non-adjacent (no loops)
                    g.m[i] += g.m[j];
                    int l = g.c - 1;
                    for (int t = 0; t < g.c; t++) g.a[t] &= ~(1u << j);
                    if (l != j) {
                        g.m[j] = g.m[l];
                        g.a[j] = g.a[l];
                        for (int t = 0; t < g.c; t++)
                            if (g.a[t] >> l & 1) g.a[t] = (g.a[t] & ~(1u << l)) | (1u << j);
                    }
                    g.m[l] = 0;
                    g.a[l] = 0;
                    g.c--;
                    ch = true;
                }
    }
}
static bool split(const W& g) { // Hammer-Simeone degree criterion, exact
    vector<int> d;
    for (int i = 0; i < g.c; i++) d.insert(d.end(), g.m[i], deg(g, i));
    std::sort(d.rbegin(), d.rend());
    int w = 0, n = (int)d.size(), a = 0, b = 0;
    for (int i = 0; i < n; i++) w += d[i] >= i;
    for (int i = 0; i < n; i++) (i < w ? a : b) += d[i];
    return a == w * (w - 1) + b;
}
typedef vector<unsigned char> Key; // c, multiplicities, lower-triangle bits: determines the graph
typedef std::array<u64, MAXC> Col;
static Key canon(const W& g) {     // individualization-refinement, lexicographically least key
    const int n = g.c;
    auto rel = [&](Col& c) {
        vector<u64> u(c.begin(), c.begin() + n);
        std::sort(u.begin(), u.end());
        u.erase(std::unique(u.begin(), u.end()), u.end());
        for (int i = 0; i < n; i++) c[i] = (u64)(std::lower_bound(u.begin(), u.end(), c[i]) - u.begin());
        return (int)u.size();
    };
    auto ref = [&](Col& c) {
        for (int k = rel(c);;) {
            Col s{};
            for (int i = 0; i < n; i++) {
                u64 h = 0;
                for (int j = 0; j < n; j++) if (g.a[i] >> j & 1) {
                    u64 x = (c[j] + 1) * 0x9E3779B97F4A7C15ULL;
                    x ^= x >> 31; x *= 0xBF58476D1CE4E5B9ULL; x ^= x >> 29;
                    h += x;
                }
                s[i] = (c[i] << 56) | (h >> 8);
            }
            int k2 = rel(s);
            c = s;
            if (k2 == k) return;
            k = k2;
        }
    };
    Col c0{};
    for (int i = 0; i < n; i++) c0[i] = (u64)(deg(g, i) * 1000 + g.m[i]);
    ref(c0);
    Key best;
    std::function<void(const Col&)> rec = [&](const Col& c) {
        int cnt[MAXC + 1] = {0}, t = -1;
        for (int i = 0; i < n; i++) cnt[c[i]]++;
        for (int i = 0; i < n; i++) if (cnt[i] > 1) { t = i; break; }
        if (t < 0) {
            int pos[MAXC] = {0}, b = 0, x = 0;
            for (int i = 0; i < n; i++) pos[c[i]] = i;
            Key k;
            k.push_back((unsigned char)n);
            for (int i = 0; i < n; i++) {
                if (g.m[pos[i]] > 255) die("multiplicity");
                k.push_back((unsigned char)g.m[pos[i]]);
            }
            for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) {
                x = x * 2 + (int)(g.a[pos[i]] >> pos[j] & 1);
                if (++b == 8) { k.push_back((unsigned char)x); b = x = 0; }
            }
            k.push_back((unsigned char)x);
            if (best.empty() || k < best) best = k;
            return;
        }
        vector<int> done;
        for (int i = 0; i < n; i++) if ((int)c[i] == t) {
            bool tw = false; // skip i when swapping it with an earlier choice is an automorphism
            for (int d : done) {
                u32 mk = ~((1u << i) | (1u << d));
                if ((g.a[i] & mk) == (g.a[d] & mk) && g.m[i] == g.m[d]) { tw = true; break; }
            }
            if (tw) continue;
            done.push_back(i);
            Col e{};
            for (int j = 0; j < n; j++) e[j] = c[j] * 2 + 1;
            e[i]--;
            ref(e);
            rec(e);
        }
    };
    rec(c0);
    return best;
}
static W dec(const Key& k) {
    W g{};
    g.c = k[0];
    for (int i = 0; i < g.c; i++) g.m[i] = k[1 + i];
    int p = 1 + g.c, T = g.c * (g.c - 1) / 2, ix = 0;
    for (int i = 0; i < g.c; i++) for (int j = 0; j < i; j++, ix++) {
        int by = ix / 8, inb = by == T / 8 ? T % 8 : 8;
        if (k[p + by] >> (inb - 1 - ix % 8) & 1) g.a[i] |= 1u << j, g.a[j] |= 1u << i;
    }
    return g;
}
struct KH {
    size_t operator()(const Key& k) const {
        u64 h = 1469598103934665603ULL;
        for (auto x : k) h = (h ^ x) * 1099511628211ULL;
        return h ^ (h >> 32);
    }
};

// ---------------------------------------------------------------- UNTRUSTED floating hint
struct Hint { double l1, l2; };
static Hint jacobi(const W& g) {
    const int n = g.c;
    double M[MAXC][MAXC];
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) M[i][j] = (g.a[i] >> j & 1) ? -std::sqrt((double)g.m[i] * g.m[j]) : 0;
        M[i][i] = deg(g, i);
    }
    for (int sw = 0; sw < 40; sw++) {
        double off = 0;
        for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) off += M[p][q] * M[p][q];
        if (off < 1e-20) break;
        for (int p = 0; p < n; p++) for (int q = p + 1; q < n; q++) {
            double x = M[p][q];
            if (std::fabs(x) < 1e-14) continue;
            double th = (M[q][q] - M[p][p]) / (2 * x);
            double t = (th >= 0 ? 1 : -1) / (std::fabs(th) + std::sqrt(th * th + 1));
            double c = 1 / std::sqrt(t * t + 1), z = t * c;
            for (int i = 0; i < n; i++) { double u = M[i][p], v = M[i][q]; M[i][p] = c * u - z * v; M[i][q] = z * u + c * v; }
            for (int i = 0; i < n; i++) { double u = M[p][i], v = M[q][i]; M[p][i] = c * u - z * v; M[q][i] = z * u + c * v; }
        }
    }
    Hint h{0, 0};
    for (int i = 0; i < n; i++) {
        double x = M[i][i];
        if (x > h.l1) h.l2 = h.l1, h.l1 = x; else if (x > h.l2) h.l2 = x;
    }
    return h;
}

// ---------------------------------------------------------------- exact inertia
struct Inertia { int neg = 0, zero = 0; };
// Inertia of M(p/r).  Pivot k is the leading minor of a unimodular congruent copy of M, so its sign
// times the sign of the previous minor is the sign of the k-th diagonal entry of an LDL^T form.
// Zero diagonal: symmetric swap; if the whole remaining diagonal is zero but some entry b is not
// (the 2x2 block [[0,b],[b,0]]), the congruence row/col i += row/col j makes the diagonal 2b.
static Inertia inertia(const W& g, i64 p, i64 r) {
    if (r <= 0) die("denominator");
    const int n = g.c;
    static thread_local Big M[MAXC][MAXC];
    for (int i = 0; i < n; i++) for (int j = 0; j <= i; j++) {
        i128 x = 0;
        if (i == j) x = (i128)g.m[i] * ((i128)p - (i128)r * deg(g, i));
        else if (g.a[i] >> j & 1) x = (i128)r * g.m[i] * g.m[j];
        M[i][j] = M[j][i] = Big(x);
    }
    Inertia R;
    Big prev((i128)1);
    for (int k = 0; k < n; k++) {
        int d = -1;
        for (int i = k; i < n && d < 0; i++) if (M[i][i].s) d = i;
        if (d < 0) {
            int x = -1, y = -1;
            for (int i = k; i < n && x < 0; i++) for (int j = k; j < i; j++) if (M[i][j].s) { x = i; y = j; break; }
            if (x < 0) { R.zero += n - k; return R; }
            for (int j = k; j < n; j++) M[x][j] = add(M[x][j], M[y][j], 1);
            for (int j = k; j < n; j++) M[j][x] = add(M[j][x], M[j][y], 1);
            d = x;
            if (!M[d][d].s) die("pivot");
        }
        if (d != k) {
            for (int j = k; j < n; j++) std::swap(M[d][j], M[k][j]);
            for (int j = k; j < n; j++) std::swap(M[j][d], M[j][k]);
        }
        if (M[k][k].s * prev.s < 0) R.neg++;
        Div q = prep(prev);
        const bool unit = prev.n == 1 && prev.v[0] == 1 && prev.s == 1;
        for (int i = k + 1; i < n; i++) for (int j = k + 1; j <= i; j++) {
            Big t = add(mul(M[i][j], M[k][k]), mul(M[i][k], M[k][j]), -1);
            M[i][j] = unit ? t : divexact(t, q);
            if (i != j) M[j][i] = M[i][j];
        }
        prev = M[k][k];
    }
    return R;
}

// ---------------------------------------------------------------- certified bounds
// top-two sum (numerator over Q) of {x1/Q, x2/Q} together with the repeated degrees
static i64 toptwo(const W& g, i64 x1, i64 x2, i64 Q) {
    if (x2 > x1) std::swap(x1, x2);
    auto put = [&](i64 x) { if (x > x1) x2 = x1, x1 = x; else if (x > x2) x2 = x; };
    for (int i = 0; i < g.c; i++) for (int t = 1; t < std::min(3, g.m[i]); t++) put((i64)deg(g, i) * Q);
    return x1 + x2;
}
// On success U/Q >= S_2(H) is proved.
static bool upperS2(const W& g, const Hint& h, i64 Q, i64& U) {
    for (int bump = 0; bump < 3; bump++) {
        i64 p1 = (i64)std::ceil(h.l1 * (double)Q + 0.01) + bump, p2 = (i64)std::ceil(h.l2 * (double)Q + 0.01) + bump;
        Inertia a = inertia(g, p2, Q);
        if (a.neg + a.zero > 1) continue;                       // need lambda_2(R) < p2/Q
        a = inertia(g, p1, Q);
        if (a.neg + a.zero > 0) continue;                       // need lambda_1(R) < p1/Q
        U = toptwo(g, p1, p2, Q);
        return true;
    }
    return false;
}
// On success L/Q <= S_2(H) is proved.
static bool lowerS2(const W& g, const Hint& h, i64 Q, i64& L) {
    for (int bump = 0; bump < 3; bump++) {
        i64 p1 = (i64)std::floor(h.l1 * (double)Q - 0.01) - bump, p2 = (i64)std::floor(h.l2 * (double)Q - 0.01) - bump;
        if (inertia(g, p2, Q).neg < 2 || inertia(g, p1, Q).neg < 1) continue;
        L = toptwo(g, p1, p2, Q);
        return true;
    }
    return false;
}
// sign of (x/Q) - sqrt(2), exact and never zero
static int vsSqrt2(i64 x, i64 Q) { return x <= 0 || (i128)x * x < (i128)2 * Q * Q ? -1 : 1; }
// e - S/Q > 2 - sqrt(2)  <=>  2 + S/Q - e < sqrt(2)
static bool above(i64 e, i64 S, i64 Q) { return vsSqrt2((2 - e) * Q + S, Q) < 0; }

constexpr i64 QMAX = 1000000000;
static i64 rung(double margin) {
    i64 Q = 10;
    while (Q < QMAX && 3.0 / (double)Q > margin) Q *= 10;
    return Q;
}

// ---------------------------------------------------------------- SHA-256 of the frontier
struct Sha {
    u32 h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    unsigned char b[64] = {0};
    size_t n = 0;
    u64 len = 0;
    void block() {
        static const u32 K[64] = {
            0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
            0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
            0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
            0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
            0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
            0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
            0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
            0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
        auto ro = [](u32 x, int k) { return x >> k | x << (32 - k); };
        u32 w[64], s[8];
        for (int i = 0; i < 16; i++) w[i] = (u32)b[4 * i] << 24 | (u32)b[4 * i + 1] << 16 | (u32)b[4 * i + 2] << 8 | b[4 * i + 3];
        for (int i = 16; i < 64; i++)
            w[i] = w[i - 16] + w[i - 7] + (ro(w[i - 15], 7) ^ ro(w[i - 15], 18) ^ w[i - 15] >> 3) + (ro(w[i - 2], 17) ^ ro(w[i - 2], 19) ^ w[i - 2] >> 10);
        std::copy(h, h + 8, s);
        for (int i = 0; i < 64; i++) {
            u32 t = s[7] + (ro(s[4], 6) ^ ro(s[4], 11) ^ ro(s[4], 25)) + ((s[4] & s[5]) ^ (~s[4] & s[6])) + K[i] + w[i];
            u32 v = (ro(s[0], 2) ^ ro(s[0], 13) ^ ro(s[0], 22)) + ((s[0] & s[1]) ^ (s[0] & s[2]) ^ (s[1] & s[2]));
            for (int j = 7; j > 0; j--) s[j] = s[j - 1];
            s[4] += t;
            s[0] = t + v;
        }
        for (int i = 0; i < 8; i++) h[i] += s[i];
    }
    void raw(unsigned char x) { b[n++] = x; if (n == 64) { block(); n = 0; } }
    void put(unsigned char x) { len += 8; raw(x); }
    std::string hex() {
        u64 l = len;
        raw(0x80);
        while (n != 56) raw(0);
        for (int i = 7; i >= 0; i--) raw((unsigned char)(l >> (8 * i)));
        std::string o;
        char t[9];
        for (u32 x : h) { std::snprintf(t, sizeof t, "%08x", x); o += t; }
        return o;
    }
};
static std::string digest(const vector<Key>& L) { // sorted keys, each preceded by its length byte
    Sha s;
    for (auto& k : L) { s.put((unsigned char)k.size()); for (auto x : k) s.put(x); }
    return s.hex();
}
static std::string hexkey(const Key& k) {
    std::string o;
    char t[3];
    for (auto x : k) { std::snprintf(t, sizeof t, "%02x", x); o += t; }
    return o.empty() ? "none" : o;
}

// ---------------------------------------------------------------- search
struct Best { // least exact value over QMAX, ties by key
    i64 v = INT64_MAX;
    Key k;
    void take(i64 x, const Key& y) { if (x < v || (x == v && y < k)) v = x, k = y; }
};
struct Stats {
    i64 child = 0, pruned = 0, retained = 0, nonsplit = 0, certified = 0, below = 0, undecided = 0;
    std::map<i64, i64> rungs;
    Best gap, near;
    vector<Key> und;
    void merge(const Stats& o) {
        child += o.child; pruned += o.pruned; retained += o.retained; nonsplit += o.nonsplit; certified += o.certified; below += o.below; undecided += o.undecided;
        for (auto& x : o.rungs) rungs[x.first] += x.second;
        if (!o.gap.k.empty()) gap.take(o.gap.v, o.gap.k);
        if (!o.near.k.empty()) near.take(o.near.v, o.near.k);
        und.insert(und.end(), o.und.begin(), o.und.end());
    }
};
static int peel(W& h, int i) { // class index of a single vertex taken out of class i
    if (h.m[i] == 1) return i;
    h.m[i]--;
    int n = h.c++;
    h.m[n] = 1;
    h.a[n] = h.a[i];
    for (int j = 0; j < n; j++) if (h.a[i] >> j & 1) h.a[j] |= 1u << n;
    return n;
}
static void children(const W& g, vector<W>& out) { // all one-edge extensions, up to isomorphism
    out.clear();
    if (g.c + 3 > MAXC - 1) die("class capacity");
    for (int i = 0; i < g.c; i++) {
        W h = g;
        int x = peel(h, i), n = h.c++; // pendant edge at class i
        h.m[n] = 1;
        h.a[n] = 1u << x;
        h.a[x] |= 1u << n;
        out.push_back(h);
        for (int j = i; j < g.c; j++) { // edge between two non-adjacent existing vertices
            if (i == j ? g.m[i] < 2 : (g.a[i] >> j & 1) != 0) continue;
            W f = g;
            int s = peel(f, i), t = i == j && f.m[i] == 1 ? i : peel(f, j);
            f.a[s] |= 1u << t;
            f.a[t] |= 1u << s;
            out.push_back(f);
        }
    }
}
static bool degreesOK(const W& h, int D1, int D2, int D3) {
    int t[3] = {0, 0, 0};
    for (int i = 0; i < h.c; i++) for (int s = 0, x = deg(h, i); s < std::min(3, h.m[i]); s++) {
        if (x > t[0]) t[2] = t[1], t[1] = t[0], t[0] = x;
        else if (x > t[1]) t[2] = t[1], t[1] = x;
        else if (x > t[2]) t[2] = x;
    }
    return t[0] <= D1 && t[1] <= D2 && t[2] <= D3;
}
static double hintS2(const W& g, const Hint& h) {
    double a = h.l1, b = h.l2;
    for (int i = 0; i < g.c; i++) for (int t = 1; t < std::min(3, g.m[i]); t++) {
        double x = deg(g, i);
        if (x > a) b = a, a = x; else if (x > b) b = x;
    }
    return a + b;
}
static bool tryPrune(const W& h, int m, Stats& st) { // true only with an exact certificate
    const Hint hn = jacobi(h);
    const double margin = m - hintS2(h, hn) - (2 - std::sqrt(2.0));
    if (margin < 1e-9) return false; // keep
    for (i64 Q = rung(margin); Q <= QMAX; Q *= 10) {
        i64 U = 0;
        if (!upperS2(h, hn, Q, U) || !above(m, U, Q)) continue;
        st.pruned++;
        st.rungs[Q]++;
        if (margin < 1e-3) {
            if (!upperS2(h, hn, QMAX, U)) die("near-boundary bound");
            st.near.take(m * QMAX - U, canon(h));
        }
        return true;
    }
    return false;
}
static void certifyKept(const Key& k, int m, Stats& st) {
    const W g = dec(k);
    const Hint hn = jacobi(g);
    i64 L = 0, U = 0;
    // classification only: prove m - S_2 < 2 - sqrt(2), otherwise list the graph as undecided
    bool ok = false;
    const double margin = (2 - std::sqrt(2.0)) - (m - hintS2(g, hn));
    for (i64 Q = rung(margin); Q <= QMAX && !ok; Q *= 10) ok = lowerS2(g, hn, Q, L) && !above(m, L, Q);
    if (ok) st.below++; else { st.undecided++; st.und.push_back(k); }
    if (split(g)) return;
    st.nonsplit++;
    if (!upperS2(g, hn, QMAX, U) || !above(m + 3, U, QMAX)) die("retained non-split graph not certified");
    st.certified++;
    st.gap.take((m + 3) * QMAX - U, k);
}

int main(int argc, char** argv) {
    if (argc != 5) die("usage: bfs_exact D1 D2 D3 Mmax");
    const int D1 = std::atoi(argv[1]), D2 = std::atoi(argv[2]), D3 = std::atoi(argv[3]), Mmax = std::atoi(argv[4]);
    if (D1 < 1 || D2 < 1 || D3 < 1 || D1 > 200 || Mmax < 2 || Mmax > 1000) die("arguments");
    W s{};
    s.c = 2; s.m[0] = s.m[1] = 1; s.a[0] = 2; s.a[1] = 1; // K2
    vector<Key> L = {canon(s)};
    const int NS = 256;
    const unsigned NT = std::max(1u, std::thread::hardware_concurrency());
    i64 total = 1;
    size_t maxc = 0;
    Stats all;
    int last = 1;
    std::printf("exact search D1=%d D2=%d D3=%d Mmax=%d, cutoff 2-sqrt(2), bounds over Q=%lld\n", D1, D2, D3, Mmax, (long long)QMAX);
    std::printf("m=1 kept=1 sha256=%s\n", digest(L).c_str());
    for (int m = 2; m <= Mmax && !L.empty(); m++) {
        vector<std::unordered_set<Key, KH>> H(NS);
        vector<std::mutex> mx(NS);
        std::mutex om;
        Stats lv;
        auto pool = [&](size_t n, const std::function<void(size_t, Stats&)>& f) {
            std::atomic<size_t> nx(0);
            vector<std::thread> th;
            for (unsigned t = 0; t < NT; t++) th.emplace_back([&] {
                Stats st;
                for (size_t i; (i = nx.fetch_add(16)) < n;)
                    for (size_t q = i; q < std::min(n, i + 16); q++) f(q, st);
                std::lock_guard<std::mutex> l(om);
                lv.merge(st);
            });
            for (auto& x : th) x.join();
        };
        pool(L.size(), [&](size_t q, Stats& st) {
            static thread_local vector<W> ch;
            children(dec(L[q]), ch);
            for (W& h : ch) {
                norm(h);
                if (!degreesOK(h, D1, D2, D3)) continue;
                st.child++;
                if (tryPrune(h, m, st)) continue;
                st.retained++;
                Key k = canon(h);
                size_t b = KH()(k) >> 7 & (NS - 1);
                std::lock_guard<std::mutex> l(mx[b]);
                H[b].insert(std::move(k));
            }
        });
        L.clear();
        for (auto& h : H) { L.insert(L.end(), h.begin(), h.end()); h.clear(); }
        std::sort(L.begin(), L.end());
        pool(L.size(), [&](size_t q, Stats& st) { certifyKept(L[q], m, st); });
        for (auto& k : L) maxc = std::max(maxc, (size_t)k[0]);
        if (lv.below + lv.undecided != (i64)L.size()) die("bookkeeping");
        std::printf("m=%d kept=%zu nonsplit=%lld children=%lld pruned=%lld below=%lld undecided=%lld maxclasses=%zu mingap>=",
                    m, L.size(), (long long)lv.nonsplit, (long long)lv.child, (long long)lv.pruned, (long long)lv.below,
                    (long long)lv.undecided, maxc);
        if (lv.gap.k.empty()) std::printf("none"); else std::printf("%lld/%lld", (long long)lv.gap.v, (long long)QMAX);
        std::printf(" witness=%s sha256=%s\n", hexkey(lv.gap.k).c_str(), digest(L).c_str());
        std::sort(lv.und.begin(), lv.und.end());
        for (auto& k : lv.und) std::printf("undecided m=%d key=%s\n", m, hexkey(k).c_str());
        if (!lv.near.k.empty()) std::printf("nearest-pruned m=%d m-S2>=%lld/%lld key=%s\n", m, (long long)lv.near.v, (long long)QMAX, hexkey(lv.near.k).c_str());
        std::fflush(stdout);
        total += (i64)L.size();
        all.merge(lv);
        last = m;
    }
    if (!L.empty()) { std::printf("NOT TERMINATED at Mmax=%d\n", Mmax); std::fflush(stdout); return 3; }
    std::printf("prune certificates by denominator:");
    for (auto& x : all.rungs) std::printf(" %lld:%lld", (long long)x.first, (long long)x.second);
    std::printf("\nmin non-split gap_2>=%lld/%lld witness=%s\n", (long long)all.gap.v, (long long)QMAX, hexkey(all.gap.k).c_str());
    const i64 badprune = all.child - all.retained - all.pruned, badgraph = all.nonsplit - all.certified;
    std::printf("children %lld retained %lld pruned-certified %lld pruned-uncertified %lld nonsplit %lld nonsplit-uncertified %lld undecided-kept %lld\n",
                (long long)all.child, (long long)all.retained, (long long)all.pruned, (long long)badprune,
                (long long)all.nonsplit, (long long)badgraph, (long long)all.undecided);
    if (badprune || badgraph) die("uncertified decision");
    std::printf("total %lld frontier-empty-at %d\nCERTIFIED\n", (long long)total, last);
    return 0;
}
