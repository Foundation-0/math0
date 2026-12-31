// Deterministic feasibility search for lower bounds only.
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
using Mask = std::uint64_t;

struct Search {
    int m;
    std::vector<Mask> triples, chosen;
    std::vector<int> load;
    std::uint64_t nodes = 0;
    explicit Search(int rows) : m(rows) {
        for (Mask b=0; b<(Mask{1}<<m); ++b)
            if (std::popcount(b)==3) triples.push_back(b);
        load.resize(triples.size());
    }
    bool insert(Mask b) {
        for (std::size_t i=0;i<triples.size();++i)
            if ((triples[i]&b)==triples[i] && load[i]==4) return false;
        for (std::size_t i=0;i<triples.size();++i)
            load[i] += (triples[i]&b)==triples[i];
        chosen.push_back(b);
        return true;
    }
    void undo() {
        for (std::size_t i=0;i<triples.size();++i)
            load[i] -= (triples[i]&chosen.back())==triples[i];
        chosen.pop_back();
    }
    // Within each run use increasing masks. Repeated columns can also
    // occur in the fixed prefix or across the prefix and the search.
    bool extend(const std::vector<int>& weights, std::size_t p=0, Mask start=0) {
        ++nodes;
        if (p==weights.size()) return true;
        for (Mask b=start; b<(Mask{1}<<m); ++b) {
            if (std::popcount(b)!=weights[p] || !insert(b)) continue;
            bool same = p+1<weights.size() && weights[p+1]==weights[p];
            if (extend(weights,p+1,same? b+1:0)) return true;
            undo();
        }
        return false;
    }
    void emit(const std::vector<int>& weights) {
        if (!extend(weights)) throw std::runtime_error("empty search");
        std::cerr << m << 'x' << chosen.size() << " nodes=" << nodes << '\n';
        std::cout << m << ' ' << chosen.size();
        for (auto b:chosen) std::cout << ' ' << b;
        std::cout << '\n';
    }
};

int main() {
    Search six(6);
    for (Mask b=0;b<64;++b)
        if (std::popcount(b)==4 && !six.insert(b)) return 1;
    six.emit({4,4,4,3,3});
    for (int n=12;n<=15;++n) {
        Search seven(7);
        std::vector<int> weights;
        if (n<=13) {
            if (!seven.insert(63) || !seven.insert(63)) return 1;
            weights.assign(9,5);
            weights.resize(n-2,4);
        } else {
            weights.assign(12,5);
            weights.resize(n,4);
        }
        seven.emit(weights);
    }
}
