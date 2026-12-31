#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Mask = unsigned;
using Wide = __uint128_t;
constexpr int limit = 16;
inline int first(Mask set) { return __builtin_ctz(set); }
inline int size_of(Mask set) { return __builtin_popcount(set); }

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
