// Read headerless graph6 on stdin. Each run must have one order, at most
// 16 vertices and 64 edges. Count D4 and independent sets exactly.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Mask = unsigned;
using Wide = __uint128_t;
constexpr int limit = 16;
int first(Mask set) { return __builtin_ctz(set); }
int size_of(Mask set) { return __builtin_popcount(set); }

struct Graph {
    int n, m = 0, lo = limit, hi = 0;
    Mask full, free = 0;
    std::array<Mask, limit> adj{};
    std::array<int, limit> cap{};

    explicit Graph(const std::string& line) {
        n = line.empty() ? 0 : line[0] - 63;
        if (n < 1 || n > limit || line.size() != 1u + (n * (n - 1) + 11) / 12)
            throw std::runtime_error("wrong order or graph6 length");
        full = (1u << n) - 1;
        int k = 0;
        for (int v = 1; v < n; ++v) {
            for (int u = 0; u < v; ++u, ++k) {
                const int c = line[1 + k / 6] - 63;
                if (c < 0 || c > 63) throw std::runtime_error("bad graph6 byte");
                if ((c >> (5 - k % 6)) & 1) {
                    adj[u] |= 1u << v;
                    adj[v] |= 1u << u;
                    ++m;
                }
            }
        }
        if (k % 6 && ((line.back() - 63) & ((1 << (6 - k % 6)) - 1)))
            throw std::runtime_error("nonzero graph6 padding");
        if (m > 64) throw std::runtime_error("too many edges");
        for (int v = 0; v < n; ++v) {
            int d = size_of(adj[v]);
            lo = std::min(lo, d);
            hi = std::max(hi, d);
            cap[v] = d - 4;
            if (cap[v] >= 0) free |= 1u << v;
        }
    }

    // A DFS tree edge v--w is a bridge iff w's subtree cannot reach v or
    // an ancestor of v by any back edge.
    int visit(int v, int parent, int* tin, int& time, bool& bridge) const {
        int low = tin[v] = ++time;
        for (Mask a = adj[v]; a; a &= a - 1) {
            int w = first(a);
            if (w == parent) continue;
            if (tin[w]) low = std::min(low, tin[w]);
            else {
                int back = visit(w, v, tin, time, bridge);
                if (back > tin[v]) bridge = true;
                low = std::min(low, back);
            }
        }
        return low;
    }
    bool bridgeless() const {
        int tin[limit]{}, time = 0;
        bool bridge = false;
        visit(0, -1, tin, time, bridge);
        if (time != n) throw std::runtime_error("disconnected input");
        return !bridge;
    }

    unsigned independent(Mask a) const {
        if (!a) return 1;
        int v = first(a);
        a &= a - 1;
        return independent(a) + independent(a & ~adj[v]);
    }

    // chosen is a valid complement of a 4-dominating set. Remove neighbors
    // of each newly saturated vertex from future choices. Each extension is
    // counted by its least added vertex, and the empty extension contributes 1.
    unsigned count(Mask a, Mask chosen = 0) const {
        unsigned total = 1;
        while (a) {
            int v = first(a);
            a &= a - 1;
            Mask touched = chosen & adj[v];
            int used = size_of(touched);
            if (used > cap[v]) continue;
            Mask next = used == cap[v] ? a & ~adj[v] : a;
            while (touched && next) {
                int u = first(touched);
                touched &= touched - 1;
                if (size_of(chosen & adj[u]) + 1 == cap[u]) next &= ~adj[u];
            }
            total += count(next, chosen | (1u << v));
        }
        return total;
    }
};

struct Best {
    std::string code;
    int edges = 0;
    unsigned d = 0, i = 1;
    std::uint64_t multiplicity = 0;
    int shift = 0;

    // Compare (d/i)^2 * 2^shift by cross-multiplication. After common
    // powers cancel, the exponent difference is at most 64. For m>0 each
    // independent count is <2^16, so both products fit unsigned 128 bits.
    void add(const std::string& s, int m, unsigned D, unsigned I, int exponent) {
        int diff = exponent - shift;
        Wide left = (Wide(D) * D * i * i) << std::max(0, diff);
        Wide right = (Wide(d) * d * I * I) << std::max(0, -diff);
        if (left < right) return;
        multiplicity = left > right ? 1 : multiplicity + 1;
        if (left > right || s < code) {
            code = s;
            edges = m;
            d = D;
            i = I;
            shift = exponent;
        }
    }
    void print() const {
        if (code.empty()) std::cout << "\t-";
        else std::cout << '\t' << code << ',' << edges << ',' << d << ','
                       << i << ',' << multiplicity;
    }
};

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string line;
    int order = 0;
    std::uint64_t graphs = 0, eligible = 0, wins = 0, regular = 0, ties = 0;
    std::uint64_t cores = 0, exceptions = 0, excess = 0;
    Best admissible, potential, core;
    while (std::getline(std::cin, line)) {
        Graph g(line);
        if (order && order != g.n) throw std::runtime_error("mixed orders");
        order = g.n;
        ++graphs;
        bool no_bridge = g.bridgeless();
        unsigned i = g.independent(g.full), d = g.count(g.free);
        int shift = 2 * g.n - g.m;
        bool regular4 = g.lo == 4 && g.hi == 4;
        if (regular4 && i != d) throw std::runtime_error("4-regular mismatch");
        if (shift >= 0) {
            ++eligible;
            if (d > i) {
                ++wins;
                std::cerr << "WITNESS " << line << ' ' << d << ' ' << i << '\n';
            }
            regular += regular4;
            ties += (i == d && !regular4);
            if (!regular4) admissible.add(line, g.m, d, i, 0);
        }
        if (regular4 || (order == 6 && g.m == 15)) continue;
        bool in_core = no_bridge && g.lo >= 4 && g.hi <= 6;
        potential.add(line, g.m, d, i, shift);
        if (in_core) {
            ++cores;
            core.add(line, g.m, d, i, shift);
        }
        if ((Wide(d) * d << std::max(0, shift)) >
            (Wide(i) * i << std::max(0, -shift))) {
            ++excess;
            exceptions += in_core;
            std::cerr << "PHI>1 " << line << ' ' << d << ' ' << i << '\n';
        }
    }
    if (!graphs || !std::cin.eof()) throw std::runtime_error("empty or failed input");
    std::cout << order << '\t' << graphs << '\t' << eligible << '\t' << wins
              << '\t' << regular << '\t' << ties << '\t' << cores << '\t'
              << exceptions << '\t' << excess;
    admissible.print();
    potential.print();
    core.print();
    std::cout << '\n';
}
