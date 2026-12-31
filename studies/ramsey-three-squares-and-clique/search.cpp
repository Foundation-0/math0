// Reproduce the 36-vertex witness using the nine parts and a colour rotation.
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using Word = std::uint64_t;
using Wide = __uint128_t;
constexpr int n = 36;
constexpr int steps = 42000;
constexpr std::string_view parts = "AAAAAABBBCCCCCCDDDEEEFFFGGGHHHIIIACD";
static_assert(parts.size() == n);
constexpr std::array<std::string_view, 9> black = {
    "CDFGHI", "CEFHI", "ABDEFI", "ACEG", "BCDGH", "ABCH", "ADEHI", "ABEFG", "ABCG"
};

bool fixed(int a, int b) {
    return black[parts[a] - 'A'].find(parts[b]) != std::string_view::npos;
}

int rotate(int i) {
    return i >= 33 ? i : (i / 3) * 3 + (i + 1) % 3;
}

struct Orbit {
    int a, b;
    int base = 3;
};

struct State {
    // Only the three square colours are mutable.
    Word adj[3][n]{};
    int paths(int x, int y, int k) const {
        int sum = 0;
        for (Word m = adj[k][x]; m; m &= m - 1)
            sum += __builtin_popcountll(adj[k][__builtin_ctzll(m)] & adj[k][y]);
        return sum;
    }

    // Count paths with the edge absent, both before insertion and after deletion.
    int set(Orbit& o, int c) {
        int delta = 0, x = o.a, y = o.b;
        for (int j = 0; j < 3; ++j) {
            if (o.base != 3) {
                int k = (o.base + j) % 3;
                adj[k][x] ^= Word{1} << y;
                adj[k][y] ^= Word{1} << x;
                delta -= paths(x, y, k);
            }
            int k = (c + j) % 3;
            delta += paths(x, y, k);
            adj[k][x] |= Word{1} << y;
            adj[k][y] |= Word{1} << x;
            x = rotate(x);
            y = rotate(y);
        }
        o.base = c;
        return delta;
    }
};

// Use a fixed-point approximation to exp(-d * beta) for uphill moves.
// Starting at (1-z)/(1+z), z = d * beta / 2^25, square 24 times.
Word threshold(unsigned tick, unsigned d) {
    constexpr Word unit = Word{1} << 60;
    const Wide numerator = Wide{d} * (13 * 255 + 60 * tick) * unit;
    constexpr Word denominator = 30 * 255;
    if (numerator >= Wide{23} * denominator * unit) return 0;
    const Word z = static_cast<Word>(numerator / (denominator << 25));
    Word p = static_cast<Word>(Wide{unit - z} * unit / (unit + z));
    for (int i = 0; i < 24; ++i)
        p = static_cast<Word>((Wide{p} * p + unit / 2) >> 60);
    return p >> 28;
}
} // namespace

int main() {
    std::mt19937 rng(1);
    State state;
    std::vector<Orbit> vars;
    bool seen[n][n]{};
    int score = 0;
    for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j) {
        if (fixed(i, j) || seen[i][j]) continue;
        int x = i, y = j;
        for (int h = 0; h < 3; ++h) {
            if (fixed(x, y) || seen[x][y]) throw std::logic_error("invalid orbit");
            seen[x][y] = seen[y][x] = true;
            x = rotate(x);
            y = rotate(y);
        }
        vars.push_back({i, j});
        score += state.set(vars.back(), rng() % 3);
    }
    if (vars.size() != 84) return 2;
    Word cuts[256][128];
    for (int i = 0; i < 256; ++i) for (int j = 0; j < 128; ++j)
        cuts[i][j] = threshold(i, j);

    for (int rep = 0; rep < 150; ++rep) {
        for (auto& o : vars) score += state.set(o, rng() % 3);
        for (int t = 0; t < steps; ++t) {
            auto& o = vars[rng() % vars.size()];
            int old = o.base;
            int next = (old + 1 + (rng() & 1)) % 3;
            int d = state.set(o, next);
            if (d <= 0 || (d < 128 && rng() < cuts[t * 256 / steps][d]))
                score += d;
            else
                state.set(o, old);
            if (score != 0) continue;
            std::cerr << "restart " << rep << ", proposal " << t + 1 << '\n';
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    char c = i == j ? '-' : '3';
                    for (int k = 0; k < 3; ++k)
                        if ((state.adj[k][i] >> j) & 1) c = char('0' + k);
                    std::cout << c;
                }
                std::cout << '\n';
            }
            return 0;
        }
    }
    std::cerr << "no witness in search range\n";
    return 1;
}
