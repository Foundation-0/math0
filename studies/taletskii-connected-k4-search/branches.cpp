// Pipe headerless graph6 (connected graphs of orders 1..10) on stdin.
// Keep a Pareto frontier of rooted blocks separately for each edge surplus.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Count = std::int64_t;
constexpr int limit = 10;
constexpr int min_e = -limit - 1;
constexpr int max_e = limit * (limit - 1) / 2 - 2 * limit;

struct Profile {
    Count x, y, z, i, t;
    std::string graph;
    int root;

    // All fields are at most 2^10. Cross products fit easily.
    bool dominates(const Profile& b) const {
        return x * b.i >= b.x * i && y * b.i >= b.y * i
            && z * b.i >= b.z * i && t * b.i >= b.t * i;
    }
};

struct Frontier {
    std::vector<Profile> best;

    void add(const Profile& a) {
        for (const auto& b : best)
            if (b.dominates(a)) return;
        best.erase(std::remove_if(best.begin(), best.end(),
                                  [&](const Profile& b) { return a.dominates(b); }),
                   best.end());
        best.push_back(a);
    }
};
Frontier frontier[max_e - min_e + 1];

// Both intrinsics are available in GCC and Clang. first() requires a nonempty set.
int size(int mask) { return __builtin_popcount(static_cast<unsigned>(mask)); }
int first(int mask) { return __builtin_ctz(static_cast<unsigned>(mask)); }

struct Block {
    int adj[limit]{};
    int i = 0, t[limit]{}, d = 0, q[limit]{}, need[limit]{};

    void independent(int s, int avail) {
        ++i;
        for (int b = s; b; b &= b - 1) ++t[first(b)];
        while (avail) {
            const int v = first(avail);
            avail &= avail - 1;
            independent(s | (1 << v), avail & ~adj[v]);
        }
    }

    // s is the complement of a candidate dominating set. A single external
    // neighbour can only rescue a unique vertex in s with exactly three
    // neighbours outside s. Failure persists as s grows.
    void dominating(int s, int avail) {
        int deficient = -1;
        for (int b = s; b; b &= b - 1) {
            const int v = first(b);
            const int support = size(adj[v] & ~s);
            if (support >= 4) continue;
            if (support < 3 || deficient >= 0) return;
            deficient = v;
        }
        if (deficient >= 0) {
            ++need[deficient];
        } else {
            ++d;
            for (int b = s; b; b &= b - 1) ++q[first(b)];
        }
        while (avail) {
            const int v = first(avail);
            avail &= avail - 1;
            dominating(s | (1 << v), avail);
        }
    }

    int process(const std::string& g) {
        const int n = g.at(0) - 63;
        if (n < 1 || n > limit || static_cast<int>(g.size()) != 1 + (n * (n - 1) + 11) / 12)
            throw std::runtime_error("expected graph6 of order 1..10");
        for (unsigned char c : g)
            if (c < 63 || c > 126) throw std::runtime_error("bad graph6 byte");
        int m = 0, k = 0;
        for (int v = 1; v < n; ++v) {
            for (int u = 0; u < v; ++u, ++k) {
                if (((g[1 + k / 6] - 63) >> (5 - k % 6)) & 1) {
                    ++m;
                    adj[u] |= 1 << v;
                    adj[v] |= 1 << u;
                }
            }
        }
        int seen = 1, todo = 1;
        while (todo) {
            const int v = first(todo);
            todo &= todo - 1;
            todo |= adj[v] & ~seen;
            seen |= adj[v];
        }
        if (size(seen) != n) throw std::runtime_error("disconnected block");

        const int all = (1 << n) - 1;
        independent(0, all);
        dominating(0, all);
        for (int v = 0; v < n; ++v) {
            frontier[m - 2 * n - min_e].add({d - q[v], d + need[v], q[v], i, t[v], g, v});
        }
        return n;
    }
};
}  // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Count graphs[limit + 1]{};
    std::string g;
    try {
        while (std::cin >> g) ++graphs[Block{}.process(g)];
        if (!std::cin.eof()) throw std::runtime_error("could not read graph stream");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
    for (int n = 1; n <= limit; ++n) std::cout << "count " << n << ' ' << graphs[n] << '\n';
    for (int e = min_e; e <= max_e; ++e) {
        for (const auto& a : frontier[e - min_e].best) {
            std::cout << e << ' ' << a.x << ' ' << a.y << ' ' << a.z << ' ' << a.i << ' '
                      << a.t << ' ' << a.graph << ' ' << a.root << '\n';
        }
    }
}
