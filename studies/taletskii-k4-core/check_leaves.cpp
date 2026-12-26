// Independent labeled replay of the certificate in LEAVES.md.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <exception>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <system_error>

namespace {
using Int = std::int64_t;
using Mask = unsigned;
using Poly = std::array<Int, 8>;
using Table = std::array<std::array<Int, 3>, 4>;
using Vector = std::array<Int, 64>;
constexpr Int scale = 1'000'000;
constexpr Int max_coeff = 2 * scale;
constexpr int keys = 47;
constexpr Mask bit(int i) { return 1u << i; }

// Bounds on absolute coefficient sums, including every partial sum.
constexpr Int table_bound = 37 * max_coeff * 31LL * 31 * 31 * 31 * 31;
constexpr Int derivative_bound = 4 * scale * 4 * 16 * 31LL * 31 * 31 * 31;
static_assert(256 * (11 * table_bound + 6 * derivative_bound) <
              std::numeric_limits<Int>::max());

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

template<int N>
std::array<Int, N> read_row() {
    std::string line, token;
    require(bool(std::getline(std::cin, line)), "missing input row");
    std::istringstream row(line);
    std::array<Int, N> values{};
    for (auto& value : values) {
        require(bool(row >> token), "short input row");
        const char* end = token.data() + token.size();
        auto result = std::from_chars(token.data(), end, value);
        require(result.ec == std::errc{} && result.ptr == end, "invalid integer");
        require(-max_coeff <= value && value <= max_coeff, "coefficient out of range");
    }
    require(!(row >> token), "long input row");
    return values;
}

Table vertex, leaf, flow[5][6][6];
bool present[5][6][6];

void read_table(Table& table) {
    auto row = read_row<12>();
    Int total = 0;
    for (int r = 0; r < 4; ++r) {
        std::copy_n(row.begin() + 3 * r, 3, table[r].begin());
        auto [a, b, c] = table[r];
        total += 6 * a + 3 * b + 2 * c;
    }
    require(total * 2430 < 421 * 24 * scale, "integral too large");
    std::cout << "integral " << total << '/' << 24 * scale << '\n';
}

void read_data() {
    auto [unit, count] = read_row<2>();
    require(unit == scale && count == keys, "wrong scale or flow count");
    read_table(vertex);
    read_table(leaf);
    for (int k = 0; k < keys; ++k) {
        auto row = read_row<15>();
        Int c = row[0], i = row[1], j = row[2];
        require(0 <= c && c <= 4 && 0 <= i && i < j && j <= 5, "bad flow index");
        require(!present[c][i][j], "duplicate flow index");
        present[c][i][j] = present[c][j][i] = true;
        for (int r = 0; r < 4; ++r) {
            for (int h = 0; h < 3; ++h) {
                flow[c][i][j][r][h] = row[3 + 3 * r + h];
                flow[c][j][i][r][h] = -row[3 + 3 * r + h];
            }
        }
    }
    std::cin >> std::ws;
    require(std::cin.eof() && !std::cin.bad(), "extra data or input error");
}

// Multiply by a + b*t, rejecting degree overflow.
Poly multiply(Poly p, Int a, Int b) {
    require(!p[7] || !b, "polynomial degree exceeded");
    for (int i = 7; i > 0; --i) p[i] = a * p[i] + b * p[i - 1];
    p[0] *= a;
    return p;
}

// X^m (D+X)^s (D-X)^f D^(5-m-s-f), X=k+(k+1)t, D=8(1+t).
Poly weight(int k, int m, int s, int f) {
    require(m >= 0 && s >= 0 && f >= 0 && m + s + f <= 5, "invalid powers");
    Poly p{1};
    for (int i = 0; i < m; ++i) p = multiply(p, k, k + 1);
    for (int i = 0; i < s; ++i) p = multiply(p, 8 + k, 9 + k);
    for (int i = 0; i < f; ++i) p = multiply(p, 8 - k, 7 - k);
    for (int i = m + s + f; i < 5; ++i) p = multiply(p, 8, 8);
    return p;
}

Vector transform(const Table& table, int m, int s, int f) {
    Vector v{};
    for (int k = 0; k < 8; ++k) {
        auto [a, b, c] = table[k / 2];
        auto p = weight(k, m, s, f);
        int g = k % 2;  // q = (g + (g+1)t)/(2+2t)
        auto aa = multiply(multiply(p, 2, 2), 2, 2);
        auto ab = multiply(multiply(p, 2, 2), g, g + 1);
        auto bb = multiply(multiply(p, g, g + 1), g, g + 1);
        for (int j = 0; j < 8; ++j) v[8*k+j] = a*aa[j] + b*ab[j] + c*bb[j];
    }
    return v;
}

Vector derivative(int m, int s, int f, Int factor) {
    Vector v{};
    for (int k = 0; k < 8; ++k) {
        auto p = multiply(multiply(weight(k, m, s, f), 1, 1), 1, 1);
        for (int j = 0; j < 8; ++j) v[8*k+j] = factor * p[j];
    }
    return v;
}

struct Terms {
    Vector base, leaves, paired, occupied, correction[5][6][6];
};
Terms cache[6][6][6];

void prepare() {
    for (int m = 0; m <= 5; ++m) {
        for (int s = 0; s <= 5 - m; ++s) {
            for (int f = 0; f <= 5 - m - s; ++f) {
                auto& t = cache[m][s][f];
                t.base = transform(vertex, m, s, f);
                t.leaves = transform(leaf, m, s, f);
                if (m) t.paired = derivative(m - 1, s, f, 2 * scale);
                if (s) t.occupied = derivative(m, s - 1, f, 4 * scale);
                for (int c = 0; c <= 4; ++c)
                    for (int i = 0; i <= 5; ++i)
                        for (int j = 0; j <= 5; ++j)
                            if (present[c][i][j])
                                t.correction[c][i][j] = transform(flow[c][i][j], m, s, f);
            }
        }
    }
}

Int patches = 0, boundaries = 0, completions = 0;
Int minimum = std::numeric_limits<Int>::max();

struct Patch {
    int d, n, trials;
    std::array<Mask, 11> adj{};
    std::array<int, 5> owner{};

    void add(int i, int j) {
        adj[i] |= bit(j);
        adj[j] |= bit(i);
    }

    int state(int i, int j, Mask selected, Mask paired, Mask failed) const {
        Mask exclusive = selected & adj[i] & ~adj[j] & ~bit(j);
        if (selected & bit(i)) {
            if (!(paired & bit(i))) return 3;
            return exclusive ? 5 : 4;
        }
        if ((failed & bit(i)) || (exclusive & paired)) return 2;
        return std::min(2, std::popcount(exclusive));
    }

    void test(int mates, Mask blocked) const {
        ++boundaries;
        require(n + trials <= 8 && n + mates <= 11, "patch too large");
        Vector sum{};
        Int before = completions;
        Mask outside = (bit(mates) - 1) << n;
        for (Mask flags = 0; flags < bit(trials); ++flags) {
            Mask failed = blocked;
            for (int i = 0; i < trials; ++i)
                if (flags & bit(i)) failed |= bit(owner[i]);
            int f = std::popcount(flags), s = trials - f;
            for (Mask inner = 0; inner < bit(n); ++inner) {
                if (inner & failed) continue;
                Mask selected = inner | outside, paired = 0;
                bool admissible = true;
                for (int i = 0; i < n + mates; ++i) {
                    if (!(selected & bit(i))) continue;
                    int degree = std::popcount(adj[i] & selected);
                    if (degree > 1) admissible = false;
                    if (degree == 1) paired |= bit(i);
                }
                if (!admissible) continue;
                int m = std::popcount(paired) / 2;
                int ell = 5 - d;
                bool occupied = inner & bit(d), matched = paired & bit(d);
                require(m + trials <= 5 && (!matched || m > 0), "invalid edge count");
                require(!occupied || s >= ell, "occupied root lacks successes");
                ++completions;
                const auto& t = cache[m][s][f];
                for (int j = 0; j < 64; ++j) {
                    sum[j] += t.base[j] + ell * t.leaves[j];
                    if (matched) sum[j] -= t.paired[j];
                    if (occupied) sum[j] -= ell * t.occupied[j];
                }
                for (int i = 0; i < d; ++i) {
                    int c = std::popcount(adj[d] & adj[i]);
                    int a = state(d, i, selected, paired, failed);
                    int b = state(i, d, selected, paired, failed);
                    if (a == b) continue;
                    require(c <= 4 && present[c][a][b], "missing flow");
                    const auto& correction = t.correction[c][a][b];
                    for (int j = 0; j < 64; ++j) sum[j] += correction[j];
                }
            }
        }
        require(completions > before, "empty boundary");
        minimum = std::min(minimum, *std::min_element(sum.begin(), sum.end()));
        require(minimum >= 0, "negative transformed coefficient");
    }

    // Assign a free, blocked or eligible status. Each eligible vertex
    // attaches to an existing outside mate or creates the next one.
    void enumerate(int i, int mates = 0, Mask blocked = 0) {
        if (i == n) {
            test(mates, blocked);
            return;
        }
        enumerate(i + 1, mates, blocked);
        if (i == d || std::popcount(adj[i]) == 5) return;
        enumerate(i + 1, mates, blocked | bit(i));
        for (int j = 0; j <= mates; ++j) {
            int k = n + j;
            require(k < 11, "too many outside mates");
            add(i, k);
            enumerate(i + 1, std::max(mates, j + 1), blocked);
            adj[k] ^= bit(i);
            adj[i] ^= bit(k);
        }
    }
};

void enumerate_patches(int d) {
    Mask limit = bit(d * (d - 1) / 2);
    for (Mask edges = 0; edges < limit; ++edges) {
        if (d == 5 && edges == limit - 1) continue;  // K6 component
        Patch p{d, d + 1, 5 - d};
        p.owner.fill(d);
        int index = 0, a = -1, b = -1;
        for (int i = 0; i < d; ++i) {
            p.add(i, d);
            for (int j = 0; j < i; ++j) {
                if (edges & bit(index++)) p.add(i, j);
                else { a = i; b = j; }
            }
        }
        if (d != 5 || std::popcount(edges) != 9) {
            ++patches;
            p.enumerate(0);
            continue;
        }
        // The two spare slots can be trials or neighbors. Keep both
        // orientations when exactly one endpoint carries a trial.
        require(a >= 0 && b >= 0, "missing endpoints");
        for (int mode = 0; mode < 6; ++mode) {
            Patch q = p;
            if (mode == 0) {
                q.trials = 2;
                q.owner = {a, b};
            } else if (mode <= 2) {
                q.trials = 1;
                q.owner[0] = mode == 1 ? a : b;
                q.add(mode == 1 ? b : a, q.n++);
            } else if (mode == 3) {
                q.add(a, q.n);
                q.add(b, q.n++);
            } else {
                q.add(a, q.n++);
                q.add(b, q.n++);
                if (mode == 5) q.add(6, 7);
            }
            ++patches;
            q.enumerate(6);
        }
    }
}
} // namespace

int main() {
    try {
        read_data();
        prepare();
        for (int d = 0; d <= 5; ++d) enumerate_patches(d);
        require(patches == 1'149 && boundaries == 560'351 && completions == 5'985'835,
                "unexpected enumeration totals");
        std::cout << patches << " labeled patches, " << boundaries << " boundaries, "
                  << completions << " completions\nminimum coefficient " << minimum << '\n';
    } catch (const std::exception& error) {
        std::cerr << "Audit failed. " << error.what() << '\n';
        return 1;
    }
}
