// Exhaustive maximisation for one probe. The input is the validated
// table stream from second.py. Bit zero denotes the first listed vertex.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
using Score = std::int64_t;
using Index = std::uint16_t;
using std::vector;
constexpr Score missing = std::numeric_limits<Score>::min();

void check(bool ok) {
    if (!ok) throw std::runtime_error("invalid probe stream");
}

struct Block {
    unsigned start, width;
    unsigned size() const { return 1u << width; }
    Mask mask() const { return Mask(size() - 1) << start; }
    Mask subset(unsigned k) const { return Mask(k) << start; }

    // Project onto the ordered vertices of a local truth table.
    // Distinct blocks contribute disjoint bits of the table index.
    vector<Index> project(const vector<unsigned>& vertices) const {
        vector<Index> out(size());
        for (unsigned i = 0; i < vertices.size(); ++i) {
            if ((Mask(1) << vertices[i]) & mask()) {
                unsigned bit = 1u << (vertices[i] - start);
                for (unsigned k = 0; k < size(); ++k)
                    if (k & bit) out[k] |= 1u << i;
            }
        }
        return out;
    }

    // Bit i is set if all vertices of mixed triangle i in this block
    // are occupied. An empty intersection satisfies this condition.
    vector<unsigned> signatures(const vector<Mask>& mixed) const {
        vector<unsigned> result(size());
        for (unsigned i = 0; i < mixed.size(); ++i) {
            Mask part = mixed[i] & mask();
            for (unsigned k = 0; k < size(); ++k)
                if ((subset(k) & part) == part) result[k] |= 1u << i;
        }
        return result;
    }
};

struct Table {
    vector<Index> centre, side;
    vector<Score> value;
};

struct Wing {
    Block block;
    vector<Table> terms;
    vector<Mask> forbidden;
    vector<unsigned> signature;

    vector<Score> maxima(unsigned centre, Mask occupied, unsigned groups) const {
        vector<unsigned> legal;
        for (unsigned k = 0; k < block.size(); ++k) {
            Mask candidate = occupied | block.subset(k);
            bool valid = true;
            for (Mask t : forbidden) {
                if ((candidate & t) == t) {
                    valid = false;
                    break;
                }
            }
            if (valid) legal.push_back(k);
        }
        vector<Score> values(legal.size());
        for (const auto& term : terms) {
            unsigned base = term.centre[centre];
            for (unsigned k = 0; k < legal.size(); ++k)
                values[k] += term.value[base | term.side[legal[k]]];
        }
        vector<Score> best(groups, missing);
        for (unsigned k = 0; k < legal.size(); ++k) {
            unsigned s = signature[legal[k]];
            best[s] = std::max(best[s], values[k]);
        }
        return best;
    }
};

int main() {
    std::cin.exceptions(std::ios::badbit | std::ios::failbit);
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    unsigned nc, nl, nr, nt, nf;
    std::cin >> nc >> nl >> nr >> nt >> nf;
    check(nc <= 16 && nl <= 16 && nr <= 16);
    Block centre{0, nc};
    Wing left{{nc, nl}, {}, {}, {}}, right{{nc+nl, nr}, {}, {}, {}};
    vector<Mask> mixed;
    for (unsigned i = 0; i < nt; ++i) {
        Mask t;
        std::cin >> t;
        if (!(t & right.block.mask())) left.forbidden.push_back(t);
        else if (!(t & left.block.mask())) right.forbidden.push_back(t);
        else mixed.push_back(t);
    }
    check(mixed.size() <= 12);
    const auto central = centre.signatures(mixed);
    left.signature = left.block.signatures(mixed);
    right.signature = right.block.signatures(mixed);
    const unsigned groups = 1u << mixed.size();

    // Every partial or complete sum uses at most one entry per table,
    // so the sum of the maximum magnitudes bounds them all.
    Score remaining = std::numeric_limits<Score>::max();
    for (unsigned i = 0; i < nf; ++i) {
        unsigned length;
        std::cin >> length;
        check(length <= 16);
        vector<unsigned> vertices(length);
        Mask support = 0;
        for (auto& v : vertices) {
            std::cin >> v;
            check(v < nc+nl+nr);
            support |= Mask(1) << v;
        }
        // Assign terms on the centre alone to the left exactly once.
        check(!(support & left.block.mask()) || !(support & right.block.mask()));
        Wing& wing = (support & right.block.mask()) ? right : left;
        Table term{centre.project(vertices), wing.block.project(vertices), {}};
        term.value.resize(1u << length);
        Score peak = 0;
        for (auto& v : term.value) {
            std::cin >> v;
            check(v != missing);
            peak = std::max(peak, v < 0 ? -v : v);
        }
        check(remaining >= peak);
        remaining -= peak;
        wing.terms.push_back(std::move(term));
    }

    Score answer = missing;
    for (unsigned c = 0; c < centre.size(); ++c) {
        auto a = left.maxima(c, centre.subset(c), groups);
        auto b = right.maxima(c, centre.subset(c), groups);
        for (unsigned i = 0; i < groups; ++i) {
            if (a[i] == missing) continue;
            for (unsigned j = 0; j < groups; ++j)
                if (b[j] != missing && !(i & j & central[c]))
                    answer = std::max(answer, a[i] + b[j]);
        }
    }
    check(answer != missing);
    std::cout << answer << '\n';
}
