// Reproduce the two packings from orbit representatives and a seeded local search.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = std::uint64_t;
using List = std::vector<int>;
constexpr Mask low = (Mask{1} << 56) - 1;
int choose[61][5];

Mask bit(int i) { return Mask{1} << i; }

// Send the leading coefficient to the point at infinity.
std::vector<Mask> makeCore(int n, const std::string &file) {
    std::vector<Mask> rows;
    for (int a = 0; a < 7; ++a)
    for (int b = 0; b < 7; ++b)
    for (int c = 0; c < 7; ++c)
    for (int d = 0; d < 7; ++d) {
        Mask x = bit(49 + d);
        for (int j = 0; j < 7; ++j)
            x |= bit(7*j + (a + j*(b + j*(c + j*d))) % 7);
        rows.push_back(x);
    }
    std::ifstream input(file);
    Mask rep;
    while (input >> std::hex >> rep) {
        if (rep >> n || __builtin_popcountll(rep) != 8 || (n == 57 && rep >> 56))
            throw std::runtime_error("invalid representative");
        Mask points = rep & low, extra = rep >> 56;
        for (int h = 0; h < 56; ++h) {
            Mask x = extra << 56;
            for (int p = 0; p < 56; ++p)
                if (points & bit(p)) x |= bit(7*(p%8) + p/8);
            rows.push_back(x);
            points = (points >> 1) | ((points & 1) << 55);
            extra = ((extra << 1) & 15) | (extra >> 3);
        }
    }
    if (!input.eof() || rows.size() != (n == 57 ? 2849u : 3129u))
        throw std::runtime_error("incomplete orbit file");
    return rows;
}

// Visit the 70 four-subsets in a fixed order.
template<class F> void subsets(Mask x, F use) {
    int p[8];
    for (int &a : p) {
        a = __builtin_ctzll(x);
        x &= x - 1;
    }
    for (int i = 2; i < 8; ++i)
    for (int j = 1; j < i; ++j)
    for (int k = 0; k < j; ++k)
    for (int l = i+1; l < 8; ++l)
        use(p[k], p[j], p[i], p[l]);
}

// For each increasing triple, record its forbidden larger fourth points.
Mask blocked[60][60][60];
void extend(std::vector<Mask> &rows, int *prefix, int depth, Mask pool, Mask word) {
    if (depth == 8) {
        rows.push_back(word);
        return;
    }
    while (__builtin_popcountll(pool) >= 8-depth) {
        int v = __builtin_ctzll(pool);
        pool &= pool - 1;
        Mask available = pool;
        for (int i = 0; i < depth; ++i)
        for (int j = 0; j < i; ++j)
            available &= ~blocked[prefix[j]][prefix[i]][v];
        prefix[depth] = v;
        extend(rows, prefix, depth+1, available, word | bit(v));
    }
}

// Measure exactly what restricting the last step to whole orbits would cost.
Mask nextImage(Mask x, int n) {
    Mask e = x >> 56;
    Mask y = (n == 57 ? e : ((e << 1) & 15) | (e >> 3)) << 56;
    for (int i = 0; i < 56; ++i) if (x & bit(i)) {
        int p = (8*(i%7) + i/7 + 55) % 56;
        y |= bit(7*(p%8) + p/8);
    }
    return y;
}

void orbitAudit(const std::vector<Mask> &rows, int core, int n,
                const std::vector<Mask> &result) {
    std::set<Mask> unused(rows.begin()+core, rows.end());
    std::vector<std::vector<Mask>> allowed;
    while (!unused.empty()) {
        Mask x = *unused.begin();
        std::vector<Mask> orbit;
        bool compatible = true;
        int kept = 0;
        do {
            if (!unused.erase(x)) throw std::runtime_error("incomplete orbit");
            for (Mask y : orbit) if (__builtin_popcountll(x & y) > 3) compatible = false;
            kept += std::binary_search(result.begin(), result.end(), x);
            orbit.push_back(x);
            x = nextImage(x, n);
        } while (x != orbit.front());
        std::cerr << "orbit " << orbit.size() << " compatible " << compatible
                  << " selected " << kept << '\n';
        if (compatible) allowed.push_back(orbit);
    }
    if (allowed.size() > 20) throw std::runtime_error("too many orbit subsets");
    std::size_t maximum = 0;
    for (Mask subset = 0; subset < bit(allowed.size()); ++subset) {
        std::vector<Mask> chosen;
        bool ok = true;
        for (std::size_t i = 0; i < allowed.size(); ++i) if (subset & bit(i))
            for (Mask x : allowed[i]) {
                for (Mask y : chosen) if (__builtin_popcountll(x & y) > 3) ok = false;
                chosen.push_back(x);
            }
        if (ok) maximum = std::max(maximum, chosen.size());
    }
    std::cerr << n << " maximum addition in complete orbits " << maximum << '\n';
    if (maximum != (n == 57 ? 56u : 8u)) throw std::runtime_error("orbit comparison");
}

struct Bag {
    List items, position;
    void init(int size) { position.assign(size, -1); }
    void insert(int x) {
        position[x] = static_cast<int>(items.size());
        items.push_back(x);
    }
    void erase(int x) {
        const int p = position[x];
        position[items.back()] = p;
        items[p] = items.back();
        items.pop_back();
        position[x] = -1;
    }
};

// Maintain the number of selected neighbours of each vertex. Bucket zero
// permits an insertion. Buckets one and two permit small exchanges.
class Packing {
    std::vector<List> edges;
    Bag chosen, bucket[3];
    List conflicts;
    std::mt19937 random{171};

    void change(int j, int delta) {
        int &c = conflicts[j];
        if (c < 3) bucket[c].erase(j);
        c += delta;
        if (c < 3) bucket[c].insert(j);
    }
    void put(int i) {
        bucket[0].erase(i);
        chosen.insert(i);
        for (int j : edges[i]) change(j, 1);
    }
    void drop(int i) {
        chosen.erase(i);
        bucket[0].insert(i);
        for (int j : edges[i]) change(j, -1);
    }
    int pick(int k) {
        const auto &v = bucket[k].items;
        return v[random() % v.size()];
    }
    void fill() {
        while (!bucket[0].items.empty()) put(pick(0));
    }
public:
    Packing(const std::vector<Mask> &rows, int n, int core) {
        int m = static_cast<int>(rows.size());
        edges.resize(m);
        std::vector<List> posting(choose[n][4]);
        auto visit = [&](int i, auto fn) {
            subsets(rows[i], [&](int a, int b, int c, int d) {
                fn(posting[a + choose[b][2] + choose[c][3] + choose[d][4]]);
            });
        };
        for (int i = core; i < m; ++i)
            visit(i, [&](List &v) { v.push_back(i); });
        List seen(m, -1);
        for (int i = core; i < m; ++i) {
            seen[i] = i;
            visit(i, [&](const List &v) {
                for (int j : v) if (seen[j] != i) {
                    seen[j] = i;
                    edges[i].push_back(j);
                }
            });
        }
        conflicts.resize(m);
        chosen.init(m);
        for (auto &b : bucket) b.init(m);
        for (int i = 0; i < m; ++i) bucket[0].insert(i);
        for (int i = 0; i < core; ++i) put(i);
    }
    List solve(int steps) {
        fill();
        List best = chosen.items;
        for (int k = 0; k < steps; ++k) {
            if (chosen.items.size() + 3 < best.size()) {
                while (!chosen.items.empty()) drop(chosen.items.back());
                for (int i : best) put(i);
            }
            int b = random()%100 < 6 ? 2 : 1;
            if (bucket[b].items.empty()) b = 3-b;
            if (bucket[b].items.empty()) break;
            int j = pick(b);
            for (int i : edges[j]) if (chosen.position[i] >= 0) drop(i);
            put(j);
            fill();
            if (chosen.items.size() > best.size()) best = chosen.items;
        }
        return best;
    }
};
}

int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("expected length and orbit file");
    int n = std::stoi(argv[1]);
    if (n != 57 && n != 60) throw std::runtime_error("unsupported length");
    for (int i = 0; i <= n; ++i) {
        choose[i][0] = 1;
        if (i) for (int j = 1; j <= 4; ++j)
            choose[i][j] = choose[i-1][j-1] + choose[i-1][j];
    }
    auto rows = makeCore(n, argv[2]);
    const int core = static_cast<int>(rows.size());
    for (Mask x : rows) subsets(x, [](int a, int b, int c, int d) {
        if (blocked[a][b][c] & bit(d)) throw std::runtime_error("core conflict");
        blocked[a][b][c] |= bit(d);
    });
    int prefix[8];
    extend(rows, prefix, 0, bit(n)-1, 0);
    Packing packing(rows, n, core);
    std::vector<Mask> result;
    for (int i : packing.solve(n == 57 ? 2000 : 1000)) result.push_back(rows[i]);
    std::cerr << n << " core " << core << " candidates " << rows.size()-core
              << " total " << result.size() << '\n';
    std::sort(result.begin(), result.end());
    orbitAudit(rows, core, n, result);
    for (Mask x : result) {
        for (int i = n-1; i >= 0; --i) std::cout << ((x>>i)&1);
        std::cout << '\n';
    }
    return 0;
} catch (const std::exception &err) {
    std::cerr << err.what() << '\n';
    return 1;
}
