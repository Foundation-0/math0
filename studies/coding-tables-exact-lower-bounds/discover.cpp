// Optional replay of the search for orbit representatives. No input data.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using U = std::uint64_t;
using Bits = std::vector<U>;
using Ids = std::vector<int>;
constexpr U low = (U{1} << 56) - 1;
int count(U x) { return __builtin_popcountll(x); }
U shift(U x) {
    U e = x >> 56;
    return ((x & low) >> 1) | ((x & 1) << 55) | ((((e << 1) & 15) | (e >> 3)) << 56);
}

Bits generate(bool extended) {
    Bits groups[8], result;
    for (int i = 0; i < 8; ++i) {
        for (int pattern = 1; pattern < 128; ++pattern) {
            if (count(pattern) != 2 && count(pattern) != 3) continue;
            U m = 0;
            for (int j = 0; j < 7; ++j)
                if ((pattern >> j) & 1) m |= U{1} << (i+8*j);
            groups[i].push_back(m);
        }
    }
    // Every orbit meets point zero. Keep its least mask containing that point.
    for (U e = 0; e < (extended ? 16u : 1u); ++e)
    for (int j = 1; j < 8; ++j)
    for (int k = j+1; k < 8; ++k)
    for (U a : groups[0]) if (a & 1)
    for (U b : groups[j])
    for (U c : groups[k]) {
        U x = a | b | c | (e << 56);
        if (count(x) != 8) continue;
        U y = x;
        bool ok = true;
        for (int h = 1; h < 56; ++h) {
            y = shift(y);
            if (((y & 1) && y <= x) || count(x & y) >= 4) {
                ok = false;
                break;
            }
        }
        if (ok) result.push_back(x);
    }
    return result;
}

// An edge means that no four-subset from one orbit occurs in the other.
// Assign one number to all translates of each four-subset.
std::vector<Bits> graph(const Bits &words) {
    const int m = static_cast<int>(words.size()), width = (m+63)/64;
    std::unordered_map<U, int> label;
    std::vector<Bits> owners;
    std::vector<Ids> labels(m);
    for (int i = 0; i < m; ++i) {
        U x = words[i];
        for (U a = x; a; a &= a-1)
        for (U b = a & (a-1); b; b &= b-1)
        for (U c = b & (b-1); c; c &= c-1)
        for (U d = c & (c-1); d; d &= d-1) {
            U t = (a & -a) | (b & -b) | (c & -c) | (d & -d);
            if (!label.count(t)) {
                int id = static_cast<int>(owners.size());
                owners.emplace_back(width);
                for (int h = 0; h < 56; ++h) {
                    label[t] = id;
                    t = shift(t);
                }
            }
            int id = label.at(t);
            labels[i].push_back(id);
            owners[id][i/64] |= U{1} << (i%64);
        }
    }
    std::vector<Bits> adj(m, Bits(width));
    for (int i = 0; i < m; ++i) {
        Bits &row = adj[i];
        for (int id : labels[i])
            for (int j = 0; j < width; ++j) row[j] |= owners[id][j];
        for (U &x : row) x = ~x;
        if (m%64) row.back() &= (U{1} << (m%64)) - 1;
    }
    return adj;
}

int shape(U x) {
    int mask = 0;
    for (int i = 0; i < 8; ++i)
        if (x & (0x01010101010101ULL << i)) mask |= 1 << i;
    int least = mask;
    for (int j = 1; j < 8; ++j)
        least = std::min(least, ((mask << j) & 255) | (mask >> (8-j)));
    return least;
}

struct Search {
    const Bits &words;
    const std::vector<Bits> &adj;
    const int goal, ordinal;
    std::set<Ids> seen;
    bool edge(int i, int j) const { return (adj[i][j/64] >> (j%64)) & 1; }

    bool finish(Ids &clique, Ids &pool) {
        if (static_cast<int>(clique.size()) == goal) {
            Ids key = clique;
            std::sort(key.begin(), key.end());
            if (seen.insert(key).second && static_cast<int>(seen.size()) == ordinal) {
                for (int i : key) std::cout << std::hex << words[i] << '\n';
                return true;
            }
            return false;
        }
        while (static_cast<int>(clique.size()+pool.size()) >= goal) {
            int a = pool.back();
            pool.pop_back();
            Ids next;
            for (int b : pool) if (edge(a,b)) next.push_back(b);
            clique.push_back(a);
            if (finish(clique, next)) return true;
            clique.pop_back();
        }
        return false;
    }

    void run(bool extended) {
        std::mt19937 rng(extended ? 360 : 123);
        const int width = static_cast<int>(adj[0].size());
        Bits heavy(width), pool(width);
        std::vector<std::pair<int,int>> pairs;
        Ids two;
        if (extended) {
            for (int i = 0; i < static_cast<int>(words.size()); ++i)
                if (count(words[i] >> 56) == 2) {
                    two.push_back(i);
                    heavy[i/64] |= U{1} << (i%64);
                }
        } else {
            std::array<Ids,256> classes;
            for (int i = 0; i < static_cast<int>(words.size()); ++i)
                classes[shape(words[i])].push_back(i);
            for (const auto &part : classes)
                for (int i : part) for (int j : part)
                    if (j > i && edge(i,j)) pairs.emplace_back(i,j);
        }
        Ids partial(width);
        for (int attempt = 1; attempt <= 2000000; ++attempt) {
            Ids chosen;
            int quota = 0;
            if (extended) {
                quota = 2 + rng()%4;
                int a = two[rng()%two.size()];
                chosen = {a};
                pool = adj[a];
            } else {
                auto [a,b] = pairs[rng()%pairs.size()];
                chosen = {a,b};
                for (int j = 0; j < width; ++j) pool[j] = adj[a][j] & adj[b][j];
            }
            while (true) {
                bool restrictTwo = static_cast<int>(chosen.size()) < quota;
                int total = 0;
                for (int j = 0; j < width; ++j) {
                    total += count(pool[j] & (restrictTwo ? heavy[j] : ~U{0}));
                    partial[j] = total;
                }
                if (total == 0) break;
                if (!restrictTwo && total <= (extended ? 150 : 120)) {
                    Ids last;
                    for (int j = 0; j < width; ++j)
                        for (U x = pool[j]; x; x &= x-1)
                            last.push_back(j*64 + __builtin_ctzll(x));
                    if (finish(chosen, last)) {
                        std::cerr << "Found clique " << ordinal << " on attempt " << attempt << '\n';
                        return;
                    }
                    break;
                }
                int skip = rng()%total;
                int j = std::upper_bound(partial.begin(), partial.end(), skip) - partial.begin();
                if (j) skip -= partial[j-1];
                U x = pool[j] & (restrictTwo ? heavy[j] : ~U{0});
                while (skip-- > 0) x &= x-1;
                int a = 64*j + __builtin_ctzll(x);
                chosen.push_back(a);
                for (int h = 0; h < width; ++h) pool[h] &= adj[a][h];
            }
        }
        throw std::runtime_error("search exhausted");
    }
};
}

int main(int argc, char **argv) try {
    if (argc != 2 || (std::string(argv[1]) != "57" && std::string(argv[1]) != "60"))
        throw std::runtime_error("expected 57 or 60");
    bool extended = std::string(argv[1]) == "60";
    auto words = generate(extended);
    std::cerr << words.size() << " orbit representatives\n";
    auto adj = graph(words);
    Search trial{words, adj, extended ? 13 : 8, extended ? 34 : 105, {}};
    trial.run(extended);
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
