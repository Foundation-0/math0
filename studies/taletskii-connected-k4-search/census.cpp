// Read headerless graph6 on stdin. Each run must have one order, at most
// 16 vertices and 64 edges. Count D4 and independent sets exactly.
#include "graph.hpp"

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
