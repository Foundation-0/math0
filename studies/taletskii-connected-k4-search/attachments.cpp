// Connected components of vertices with degree at least four.
// Read headerless graph6 from "geng -cq h" at one order h = 1,...,10.
// See ATTACHMENTS.md for the extension from these finite grids to arbitrary attachments.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
using Wide = __uint128_t;
constexpr int limit = 10;
using Vector = std::array<int, limit>;
constexpr Vector upper{4, 3, 3, 2, 2, 2, 1, 1, 1, 1}; // indexed by internal degree

void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

int bits(int mask) { return __builtin_popcount(static_cast<unsigned>(mask)); }

int choose(int n, int k) {
    int c = 1;
    for (int i = 1; i <= k; ++i) c = c * (n + 1 - i) / i;
    return c;
}

// For every skipped step s -> s+1 check that the growth bound on D
// is strictly smaller than the lower bound on growth of 2^(b/2) Z.
void verify_caps() {
    for (int d = 0; d < limit; ++d) {
        check(upper[d] >= std::max(1, 4 - d) && upper[d] <= std::max(0, 4 - d) + 2,
              "invalid attachment range");
        for (int s = upper[d]; s < 4; ++s) {
            int j = d + s - 3;
            int denom = choose(d, j);
            for (int i = 0; i < j; ++i) denom += 2 * choose(d, i);
            int numer = denom + choose(d, j);
            int t = 2 * (1 + (1 << s));
            check(numer * numer * t * t < 2 * denom * denom * (t - 1) * (t - 1),
                  "unsafe attachment cap");
        }
    }
}

struct Graph {
    int n, m = 0;
    Vector adj{}, low{}, width{}, stride{};

    explicit Graph(const std::string& g) {
        for (unsigned char c : g) check(c >= 63 && c <= 126, "bad graph6 byte");
        check(!g.empty(), "empty graph6 line");
        n = g[0] - 63;
        check(1 <= n && n <= limit, "unsupported order");
        int pairs = n * (n - 1) / 2;
        check(int(g.size()) == 1 + (pairs + 5) / 6, "bad graph6 length");
        if (pairs % 6)
            check(!((g.back() - 63) & (63 >> (pairs % 6))), "bad graph6 padding");
        int bit = 0;
        for (int v = 1; v < n; ++v) {
            for (int u = 0; u < v; ++u, ++bit) {
                if ((g[1 + bit / 6] - 63) & (32 >> (bit % 6))) {
                    adj[v] |= 1 << u;
                    adj[u] |= 1 << v;
                    ++m;
                }
            }
        }
        int seen = 1;
        for (int i = 0; i < n; ++i)
            for (int v = 0; v < n; ++v)
                if (seen & (1 << v)) seen |= adj[v];
        check(seen == (1 << n) - 1, "disconnected input");
    }
};

struct Cell {
    std::uint32_t z; // 2^b Z <= 9^10 (or 17 at order one)
    std::uint16_t D;
    std::uint16_t b;
};
constexpr int max_grid = 59049; // 3^10
std::array<Cell, max_grid> grid;

// Scores omit the factor 2^(2n), constant within a run. For n > 1,
// D^2 2^b <= 2^(5n). Also z <= product_v (2^s_v + 1), and
// (2^s_v+1)^2 2^(d_v/2) <= 204 for each allowed (s_v,d_v).
// So z^2 2^m <= 204^n and cross-products are bounded by (32 * 204)^10 < 2^128.
// The unpruned audit at n <= 6 has exponents <= 36 and <= 75.
struct Score {
    Wide p, q;
    Score() : p(0), q(1) {}
    Score(Cell c, int m) : p(Wide(c.D) * c.D << c.b), q(Wide(c.z) * c.z << m) {}
    bool operator<(Score rhs) const { return p * rhs.q < rhs.p * q; }
};

struct Results {
    int n = 0, graphs = 0, m = 0;
    std::uint64_t full = 0, tested = 0, ge_one = 0;
    Score best;
    std::string graph6, digits;
    Cell winner{};
};

// Independent reference: test each subset against both definitions.
Cell direct(const Graph& g, const Vector& s) {
    int b = 0;
    for (int v = 0; v < g.n; ++v) b += s[v];
    Cell c{0, 0, static_cast<std::uint16_t>(b)};
    for (int T = 0; T < (1 << g.n); ++T) {
        int weight = b;
        bool dom = true, ind = true;
        for (int v = 0; v < g.n; ++v) {
            if (!(T & (1 << v))) continue;
            weight -= s[v];
            if (g.adj[v] & T) ind = false;
            if (bits(g.adj[v] & ~T) + s[v] < 4) dom = false;
        }
        if (dom) ++c.D;
        if (ind) c.z += 1u << weight;
    }
    return c;
}

void audit_full(const Graph& g, int size, Score best) {
    for (int i = 0; i < size; ++i) {
        Vector s{};
        int code = i;
        for (int v = 0; v < g.n; ++v) {
            s[v] = g.low[v] + code % (5 - g.low[v]);
            code /= 5 - g.low[v];
        }
        Cell c = direct(g, s);
        if (c.b) check(!(best < Score(c, g.m)), "unpruned score exceeds maximum");
    }
}

void scan(const std::string& line, bool audit, Results& out) {
    Graph g(line);
    if (audit) check(g.n <= 6, "--audit is limited to orders 1..6");
    if (!out.n) out.n = g.n;
    check(g.n == out.n, "mixed input orders");
    ++out.graphs;
    int size = 1, full = 1, base = 0, fixed = 0;
    for (int v = 0; v < g.n; ++v) {
        int d = bits(g.adj[v]);
        g.low[v] = std::max(0, 4 - d);
        g.width[v] = upper[d] + 1 - g.low[v];
        g.stride[v] = size;
        size *= g.width[v];
        full *= 5 - g.low[v];
        base += g.low[v];
        if (g.width[v] == 1) fixed += g.low[v];
    }
    // No all-zero assignment: each component of the active graph must
    // touch the nonempty passive set in a connected graph.
    int first = (base == 0);
    out.full += full - first;
    out.tested += size - first;
    std::fill_n(grid.begin(), size, Cell{});
    for (int T = 0; T < (1 << g.n); ++T) {
        int threshold = 0, endpoint = 0, power = fixed;
        bool allowed = true, ind = true;
        for (int set = T; set; set &= set - 1) {
            int v = __builtin_ctz(static_cast<unsigned>(set));
            int need = std::max(0, 4 - bits(g.adj[v] & ~T) - g.low[v]);
            if (need >= g.width[v]) allowed = false;
            threshold += need * g.stride[v];
            if (g.adj[v] & T) ind = false;
            endpoint += (g.width[v] - 1) * g.stride[v];
            if (g.width[v] == 1) power -= g.low[v];
        }
        if (allowed) ++grid[threshold].D;
        if (ind) grid[endpoint].z += 1u << power;
    }
    // D is the prefix sum over minimal requirements. For z, variable
    // endpoints store the coefficients for v absent / present. Evaluate
    // 2^s_v * absent + present along each axis. Fixed axes were folded in.
    grid[0].b = static_cast<std::uint16_t>(base);
    for (int v = 0; v < g.n; ++v) {
        int w = g.stride[v], l = g.width[v], block = l * w;
        if (l == 1) continue;
        for (int start = 0; start < size; start += block) {
            for (int offset = 0; offset < w; ++offset) {
                Cell* a = &grid[start + offset];
                auto absent = a[0].z, present = a[block - w].z;
                a[0].z = (absent << g.low[v]) + present;
                for (int j = 1; j < l; ++j) {
                    a[j*w].D += a[(j-1)*w].D;
                    a[j*w].z = (absent << (g.low[v] + j)) + present;
                    a[j*w].b = static_cast<std::uint16_t>(a[0].b + j);
                }
            }
        }
    }
    Score best;
    int arg = first;
    for (int i = first; i < size; ++i) {
        Score score(grid[i], g.m);
        if ((score.p << (2 * g.n)) >= score.q) ++out.ge_one;
        if (best < score) {
            best = score;
            arg = i;
        }
    }
    Vector s{};
    std::string digits;
    for (int v = 0; v < g.n; ++v) {
        s[v] = g.low[v] + arg / g.stride[v] % g.width[v];
        digits += char('0' + s[v]);
    }
    Cell c = direct(g, s);
    check(c.b && c.D == grid[arg].D && c.z == grid[arg].z && c.b == grid[arg].b,
          "maximum replay mismatch");
    if (audit) audit_full(g, full, best);
    if (out.best < best) {
        out.best = best;
        out.graph6 = line;
        out.digits = digits;
        out.winner = c;
        out.m = g.m;
    }
}

std::string decimal(Wide x) {
    if (x < 10) return std::to_string(int(x));
    return decimal(x / 10) + char('0' + x % 10);
}

void report(const Results& out) {
    Wide p = out.best.p << (2 * out.n), q = out.best.q;
    Wide a = p, b = q;
    while (b) {
        Wide r = a % b;
        a = b;
        b = r;
    }
    std::cout << out.n << ' ' << out.graphs << ' ' << out.full << ' '
              << out.tested << ' ' << out.ge_one << ' ' << decimal(p / a)
              << '/' << decimal(q / a) << ' ' << out.graph6 << ' ' << out.digits
              << ' ' << out.m << ' ' << out.winner.b << ' ' << out.winner.D
              << ' ' << out.winner.z << '\n';
}
} // namespace

int main(int argc, char** argv) {
    try {
        bool audit = argc == 2 && std::string(argv[1]) == "--audit";
        check(argc == 1 || audit, "usage: attachments [--audit] < connected.g6");
        verify_caps();
        Results out;
        std::string line;
        while (std::getline(std::cin, line)) scan(line, audit, out);
        check(std::cin.eof() && out.graphs, "missing or unreadable input");
        report(out);
        return out.ge_one ? 1 : 0;
    } catch (const std::exception& e) {
        std::cerr << "attachments: " << e.what() << '\n';
        return 2;
    }
}
