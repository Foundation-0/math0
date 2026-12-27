// Reproduce the successful restart of the search on 35 vertices.
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <utility>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Wide = __uint128_t;
constexpr int n = 35;
constexpr int black = 3;
constexpr Mask unit = Mask{1} << 60;

int rotate(int i) {
    if (i >= 33) return i;
    return i % 3 == 2 ? i - 2 : i + 1;
}

struct Orbit {
    std::vector<std::pair<int, int>> edges;
    int base = -1;
};

struct State {
    std::array<std::array<Mask, n>, 4> nbr{};
    std::array<std::array<int, n>, n> paint{};

    State() {
        for (auto& row : paint) row.fill(-1);
    }

    // The edge x,y must be absent. Count the copies completed by its insertion.
    int copies(int x, int y, int k) const {
        const auto& a = nbr[k];
        int count = 0;
        if (k == black) {
            Mask both = a[x] & a[y];
            while (both) {
                int z = __builtin_ctzll(both);
                both &= both - 1;
                count += __builtin_popcountll(a[z] & both);
            }
        } else {
            for (Mask m = a[x]; m; m &= m - 1)
                count += __builtin_popcountll(a[__builtin_ctzll(m)] & a[y]);
        }
        return count;
    }

    // Sequential edits account for copies using several edges of one orbit.
    int recolour(Orbit& orbit, int base) {
        int delta = 0, next = base;
        for (auto [x, y] : orbit.edges) {
            const int old = paint[x][y];
            if (old >= 0) {
                nbr[old][x] &= ~(Mask{1} << y);
                nbr[old][y] &= ~(Mask{1} << x);
                delta -= copies(x, y, old);
            }
            delta += copies(x, y, next);
            nbr[next][x] |= Mask{1} << y;
            nbr[next][y] |= Mask{1} << x;
            paint[x][y] = paint[y][x] = next;
            if (next != black) next = (next + 1) % 3;
        }
        orbit.base = base;
        return delta;
    }
};

Mask product(Mask x, Mask y) {
    return static_cast<Mask>((Wide{x} * y + unit / 2) >> 60);
}

// Approximate exp(-delta * beta) for the proposal rule only.
// Use (1-z)/(1+z) with z = delta * beta / 2^25, then square 24 times.
// All rounding is specified by integer arithmetic.
Mask threshold(int delta, Mask beta) {
    const Wide x = Wide{static_cast<unsigned>(delta)} * beta;
    if (x >= Wide{23} * unit) return 0;
    const Mask z = static_cast<Mask>(x >> 25);
    Mask p = static_cast<Mask>((Wide{unit - z} * unit) / (unit + z));
    for (int i = 0; i < 24; ++i) p = product(p, p);
    return p >> 28;
}
} // namespace

int main() {
    std::mt19937 rng(3351);
    // Offset of restart 2236 (numbering from zero) in the discovery stream.
    rng.discard(828220355ULL);
    State state;
    std::vector<Orbit> orbits;
    int score = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < i; ++j) {
            if (state.paint[i][j] >= 0) continue;
            Orbit orbit;
            int x = i, y = j;
            do {
                orbit.edges.emplace_back(x, y);
                x = rotate(x);
                y = rotate(y);
            } while (x != i || y != j);
            score += state.recolour(orbit, rng() % 4);
            orbits.push_back(std::move(orbit));
        }
    }

    // Q60 inverse temperature. The multiplier rounds (25/2)^(1/125000).
    Mask beta = 591241797234280501ULL;
    for (int step = 0; step < 125000 && score; ++step) {
        beta = product(beta, 1152944800577153977ULL);
        Orbit& orbit = orbits[rng() % orbits.size()];
        const int old = orbit.base;
        const int next = (old + 1 + rng() % 3) % 4;
        const int delta = state.recolour(orbit, next);
        if (delta <= 0 || rng() < threshold(delta, beta)) {
            score += delta;
        } else {
            state.recolour(orbit, old);
        }
        if (!score) std::cerr << "zero at proposal " << step + 1 << '\n';
    }
    if (score != 0) {
        std::cerr << "residual count " << score << '\n';
        return 1;
    }
    for (const auto& row : state.paint) {
        for (int k : row) std::cout << (k < 0 ? '-' : static_cast<char>('0' + k));
        std::cout << '\n';
    }
}
