// At most three passive vertices, h=10..12 active vertices.
// Test all incident-count vectors that could occur at m(G)=2n, n=12,13.
#include "graph.hpp"

struct Summary {
    std::uint64_t graphs = 0, usable = 0, vectors = 0, hits = 0;
    Wide num = 0, den = 1;
    std::string graph, digits;
    unsigned edges = 0, sum = 0, d = 0, z = 0;
    int order = 0;

    void record(const Graph& g, const std::string& code, const int* s,
                int b, unsigned D, unsigned Z) {
        ++vectors;
        Wide p = Wide(D) * D << (2 * g.n + b);
        Wide q = Wide(Z) * Z << g.m;
        if (p >= q) {
            ++hits;
            std::cerr << "Q>=1 " << code << ' ';
            for (int i = 0; i < g.n; ++i) std::cerr << s[i];
            std::cerr << '\n';
        }
        // 2h+b <= 29, D <= 2^h, Z <= 2^(h+b), m <= 25.
        // Hence num*den <= 2^(29+24+38+25) < 2^128.
        if (p * den <= num * q) return;
        num = p;
        den = q;
        graph = code;
        digits.clear();
        for (int i = 0; i < g.n; ++i) digits += char('0' + s[i]);
        edges = g.m;
        sum = b;
        d = D;
        z = Z;
    }

    void print() const {
        if (!vectors) throw std::runtime_error("no tested vectors");
        std::cout << order << ' ' << graphs << ' ' << usable << ' '
                  << vectors << ' ' << hits << ' ' << graph << ' ' << digits
                  << ' ' << edges << ' ' << sum << ' ' << d << ' ' << z << '\n';
    }
};

struct Active : Graph {
    int s[limit]{}, low[limit]{}, suffix[limit+1]{};
    const std::string& code;
    Summary& out;

    Active(const std::string& line, Summary& result)
        : Graph(line), code(line), out(result) {
        if (n < 10 || n > 12 || (out.order && n != out.order))
            throw std::runtime_error("expected a single order in 10..12");
        out.order = n;
        ++out.graphs;
        for (int v = n - 1; v >= 0; --v) {
            low[v] = std::max(0, -cap[v]);
            suffix[v] = suffix[v + 1] + low[v];
        }
    }

    // Each independent set S contributes 2^(b-s(S)).
    unsigned weighted(Mask a, int remaining) const {
        unsigned z = 1u << remaining;
        while (a) {
            int v = first(a);
            a &= a - 1;
            z += weighted(a & ~adj[v], remaining - s[v]);
        }
        return z;
    }

    void enumerate(int v, int left, int b, int p) {
        if (v == n) {
            if (left != 0) throw std::runtime_error("sum mismatch");
            out.record(*this, code, s, b, count(full), weighted(full, b));
            return;
        }
        const int base = size_of(adj[v]) - 4;
        const int upper = std::min(p, left - suffix[v+1]);
        const int lower = std::max(low[v], left - (n - v - 1) * p);
        for (int j = lower; j <= upper; ++j) {
            s[v] = j;
            cap[v] = base + j;
            enumerate(v + 1, left - j, b, p);
        }
    }

    void scan() {
        // Store only the largest allowed coordinate cap for each b.
        // At fixed b the larger box includes every smaller one.
        int caps[10]{};
        for (int order : {12, 13}) {
            int p = order - n;
            if (p < 1 || lo + p < 4) continue;
            for (int e = 0; e <= p*(p-1)/2; ++e) {
                int b = 2*order - m - e;
                if (b <= 0 || b < suffix[0] || b + 2*e > 3*p || b + e < p) continue;
                caps[b] = std::max(caps[b], p);
            }
        }
        bool checked = false;
        for (int b = 1; b <= 9; ++b) {
            if (!caps[b]) continue;
            if (!checked) {
                bridgeless();  // also verifies connectedness
                checked = true;
                ++out.usable;
            }
            enumerate(0, b, b, caps[b]);
        }
    }
};

int main() try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Summary out;
    std::string line;
    while (std::getline(std::cin, line)) Active(line, out).scan();
    if (!std::cin.eof()) throw std::runtime_error("input read error");
    out.print();
    return out.hits ? 1 : 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
