// A necessary-condition test when just the K4 colour is cyclic.
#include <array>
#include <cstdint>
#include <iostream>

using Mask = std::uint64_t;
using Graph = std::array<Mask,37>;

static bool triangle(const Graph& black, Mask pool) {
    while (pool) {
        int i = __builtin_ctzll(pool);
        pool &= pool - 1;
        Mask adjacent = pool & black[i];
        while (adjacent) {
            int j = __builtin_ctzll(adjacent);
            adjacent &= adjacent - 1;
            if (black[j] & adjacent) return true;
        }
    }
    return false;
}

// Minimum number of pairs in three bins of combined size k.
static int pairs(int k) {
    int q = k / 3;
    return 3 * q * (q - 1) / 2 + (k % 3) * q;
}

static bool overloaded(const Graph& black) {
    for (int step = 1; step <= 18; ++step) {
        Mask subset = 0;
        for (int i = 0; i < 15; ++i) subset |= Mask{1} << ((step*i)%37);
        int total = 0;
        for (int v = 0; v < 37; ++v) {
            Mask available = subset & ~black[v] & ~(Mask{1} << v);
            total += pairs(__builtin_popcountll(available));
        }
        if (total > 3 * 15 * 14 / 2) return true;
    }
    return false;
}

static bool residual(unsigned mask) {
    // Check whether some multiplication sends the nonblack distances
    // to 1,...,8 and 18, together with their negatives modulo 37.
    for (int u = 1; u <= 18; ++u) {
        bool fits = true;
        for (int d = 1; d <= 18; ++d) {
            int k = d*u%37;
            if (k > 18) k = 37 - k;
            if (bool(mask & (1u << (d-1))) != (9 <= k && k <= 17)) fits = false;
        }
        if (fits) return true;
    }
    return false;
}

int main() {
    int sparse = 0, forbidden = 0, excess = 0, left = 0;
    for (unsigned mask = 0; mask < (1u << 18); ++mask) {
        if (37 * pairs(36 - 2*__builtin_popcount(mask)) > 3*37*36/2) {
            ++sparse;
            continue;
        }
        Graph black{};
        for (int d = 1; d <= 18; ++d) {
            if (!(mask & (1u << (d-1)))) continue;
            for (int i = 0; i < 37; ++i)
                black[i] |= (Mask{1} << ((i+d)%37)) | (Mask{1} << ((i+37-d)%37));
        }
        // Translate one vertex of a putative black K4 to zero.
        if (triangle(black, black[0])) ++forbidden;
        else if (overloaded(black)) ++excess;
        else {
            if (!residual(mask)) return 1;
            ++left;
        }
    }
    std::cout << "whole set " << sparse << ", black K4 " << forbidden
              << ", 15 vertices " << excess << ", remaining " << left << '\n';
    return left != 18;
}
