// Independent exact meet-in-the-middle distance certifier for the
// [[126, 42, 8]] weight-8 CSS qLDPC code.
//
// ZERO-SHARED-CODE verifier written from scratch for local verification.
// (The discovery record contains no C++ source; its C++ run was
// in-memory. This file is an independent re-implementation.)
//
// Rebuilds H_X = [A(P) | B(P)] and H_Z = [B*(P) | A*(P)] directly from the
// 16 cyclic exponents in F_2[C_21] and certifies, with exact integer
// arithmetic only:
//   n = 126, 42 checks per side, H_X H_Z^T = 0 (mod 2),
//   rank_F2(H_X) = rank_F2(H_Z) = 42  =>  k = 42,
//   max row weight 8 (every row exactly 8), max column weight 3,
//   no nonzero kernel word of weight <= 7 on either side (d_X, d_Z >= 8)
//     via syndrome injectivity on subsets of size <= 3 (333502 subsets)
//     plus an exhaustive scan of all 10009125 four-subsets,
//   explicit weight-8 logical operators on both sides (d_X = d_Z = 8),
//     including rank-43 nontriviality and mutual anticommutation.
//
// Exit code 0 iff every check passes (fail closed on any mismatch).
// Single-threaded; build: g++ -O2 -std=c++17 -o mitm_distance mitm_distance.cpp

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;   // 126-bit row masks

static constexpr int P = 21;
static constexpr int N = 126;
static constexpr int NCHECKS = 42;

// The 16 exponents: SA[r][j], SB[r][j] = support of polynomial entry (r,j).
static const int SA[2][3][2] = {{{17, 19}, {7, -1}, {5, -1}},
                                 {{9, -1}, {3, 6}, {8, -1}}};
static const int SB[2][3][2] = {{{7, 20}, {10, -1}, {3, -1}},
                                 {{15, -1}, {1, 16}, {18, -1}}};
static const int SA_len[2][3] = {{2, 1, 1}, {1, 2, 1}};
static const int SB_len[2][3] = {{2, 1, 1}, {1, 2, 1}};

static const int LOGICAL_X[8] = {0, 1, 33, 39, 60, 85, 97, 122};
static const int LOGICAL_Z[8] = {0, 2, 4, 57, 62, 64, 116, 118};

static int failures = 0;

static void check(bool cond, const char* msg) {
    std::printf("%s  %s\n", cond ? "PASS" : "FAIL", msg);
    if (!cond) {
        ++failures;
        std::exit(1);   // fail closed on the first mismatch
    }
}

static int popcount128(u128 x) {
    return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64));
}

// Build one check matrix from the exponents. `left` occupies block columns
// 0..2, `right` block columns 3..5; shift_sign = +1 for H_X, -1 for H_Z.
static std::vector<u128> build(bool leftIsA, int shift_sign) {
    std::vector<u128> rows;
    for (int r = 0; r < 2; ++r) {
        for (int t = 0; t < P; ++t) {
            u128 mask = 0;
            for (int j = 0; j < 3; ++j) {
                const int (*L)[2] = leftIsA ? SA[r] : SB[r];
                const int* Llen = leftIsA ? SA_len[r] : SB_len[r];
                const int (*R)[2] = leftIsA ? SB[r] : SA[r];
                const int* Rlen = leftIsA ? SB_len[r] : SA_len[r];
                for (int e = 0; e < Llen[j]; ++e) {
                    int s = L[j][e];
                    int m = (t + shift_sign * s) % P;
                    if (m < 0) m += P;
                    mask |= (u128)1 << (P * j + m);
                }
                for (int e = 0; e < Rlen[j]; ++e) {
                    int s = R[j][e];
                    int m = (t + shift_sign * s) % P;
                    if (m < 0) m += P;
                    mask |= (u128)1 << (P * (3 + j) + m);
                }
            }
            rows.push_back(mask);
        }
    }
    return rows;
}

// Column j of the check matrix as a 42-bit syndrome word.
static std::vector<u64> columns_of(const std::vector<u128>& rows) {
    std::vector<u64> cols(N, 0);
    for (int i = 0; i < NCHECKS; ++i)
        for (int j = 0; j < N; ++j)
            if ((rows[i] >> j) & 1)
                cols[j] |= (u64)1 << i;
    return cols;
}

// GF(2) rank by Gaussian elimination on 126-bit row masks (own implementation).
static int gf2_rank(std::vector<u128> rows) {
    int rank = 0;
    for (int col = 0; col < N && rank < (int)rows.size(); ++col) {
        int sel = -1;
        for (int i = rank; i < (int)rows.size(); ++i)
            if ((rows[i] >> col) & 1) { sel = i; break; }
        if (sel < 0) continue;
        std::swap(rows[rank], rows[sel]);
        for (int i = 0; i < (int)rows.size(); ++i)
            if (i != rank && ((rows[i] >> col) & 1))
                rows[i] ^= rows[rank];
        ++rank;
    }
    return rank;
}

static u128 mask_of(const int* idx, int len) {
    u128 m = 0;
    for (int i = 0; i < len; ++i) m |= (u128)1 << idx[i];
    return m;
}

// Exact lower bound d >= 8 for ker(H): injectivity of all <=3-subset
// syndromes plus zero collisions between 4-subset and <=3-subset syndromes.
static void certify_lower_bound(const std::vector<u128>& rows, const char* label) {
    std::vector<u64> cols = columns_of(rows);

    // Stage 1: all subsets of size <= 3, with injectivity check.
    std::unordered_map<u64, u64> seen;   // syndrome -> subset bitmask
    seen.reserve(400000);
    auto add = [&](u64 syn, u64 subset) {
        auto it = seen.find(syn);
        if (it != seen.end() && it->second != subset) {
            std::printf("FAIL  %s: syndrome collision between distinct "
                        "subsets of size <= 3\n", label);
            std::exit(1);
        }
        seen.emplace(syn, subset);
    };
    add(0, 0);
    for (int i = 0; i < N; ++i) {
        add(cols[i], (u64)1 << i);
        for (int j = 0; j < i; ++j) {
            u64 s2 = cols[i] ^ cols[j];
            add(s2, ((u64)1 << i) | ((u64)1 << j));
            for (int k = 0; k < j; ++k)
                add(s2 ^ cols[k],
                    ((u64)1 << i) | ((u64)1 << j) | ((u64)1 << k));
        }
    }
    char buf[128];
    std::snprintf(buf, sizeof buf,
                  "%s: %zu subsets of size <= 3, all syndromes distinct",
                  label, seen.size());
    check(seen.size() == 333502, buf);

    // Stage 2: every 4-subset syndrome must miss the <=3 syndrome set.
    long long tested = 0;
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < i; ++j) {
            u64 s2 = cols[i] ^ cols[j];
            for (int k = 0; k < j; ++k) {
                u64 s3 = s2 ^ cols[k];
                for (int l = 0; l < k; ++l) {
                    if (seen.find(s3 ^ cols[l]) != seen.end()) {
                        std::printf("FAIL  %s: 4-subset syndrome match -> "
                                    "kernel word of weight <= 7\n", label);
                        std::exit(1);
                    }
                    ++tested;
                }
            }
        }
    std::snprintf(buf, sizeof buf,
                  "%s: %lld four-subsets tested, zero matches (d >= 8)",
                  label, tested);
    check(tested == 10009125, buf);
}

int main() {
    std::printf("independent C++ MITM certifier: [[126, 42, 8]] from 16 "
                "exponents in C_21\n");

    std::vector<u128> HX = build(true, +1);   // [A(P) | B(P)]
    std::vector<u128> HZ = build(false, -1);  // [B*(P) | A*(P)]

    check(N == 126, "n = 126");
    check(HX.size() == 42 && HZ.size() == 42, "42 checks per side");

    // CSS orthogonality (mod 2) plus integer overlap histogram.
    int hist[9] = {0};
    for (u128 x : HX)
        for (u128 z : HZ)
            ++hist[popcount128(x & z)];
    bool even = true;
    for (int w = 1; w <= 8; w += 2) even = even && hist[w] == 0;
    check(even, "H_X H_Z^T = 0 (mod 2): no odd check-pair overlap");
    check(hist[0] == 1302 && hist[2] == 462,
          "integer overlap histogram {0: 1302, 2: 462}");

    // Ranks and k.
    int rx = gf2_rank(HX), rz = gf2_rank(HZ);
    check(rx == 42, "rank_F2(H_X) = 42");
    check(rz == 42, "rank_F2(H_Z) = 42");
    check(N - rx - rz == 42, "k = 126 - 42 - 42 = 42");

    // Row and column weights.
    bool rows8 = true;
    for (u128 r : HX) rows8 = rows8 && popcount128(r) == 8;
    for (u128 r : HZ) rows8 = rows8 && popcount128(r) == 8;
    check(rows8, "every check row has weight exactly 8 (w_X = w_Z = 8)");
    for (auto* H : {&HX, &HZ}) {
        std::vector<u64> cols = columns_of(*H);
        int maxw = 0, w3 = 0, w2 = 0;
        for (u64 c : cols) {
            int w = __builtin_popcountll(c);
            if (w > maxw) maxw = w;
            if (w == 3) ++w3;
            if (w == 2) ++w2;
        }
        check(maxw == 3, "max column weight q = 3");
        check(w3 == 84 && w2 == 42, "column weights {3: 84, 2: 42}");
    }

    // Exact distance lower bounds on both sides.
    certify_lower_bound(HZ, "H_Z (certifies d_X)");
    certify_lower_bound(HX, "H_X (certifies d_Z)");

    // Explicit weight-8 logical operators.
    u128 lx = mask_of(LOGICAL_X, 8), lz = mask_of(LOGICAL_Z, 8);
    check(popcount128(lx) == 8 && popcount128(lz) == 8,
          "L_X and L_Z have exact weight 8");
    bool commX = true, commZ = true;
    for (u128 z : HZ) commX = commX && popcount128(z & lx) % 2 == 0;
    for (u128 x : HX) commZ = commZ && popcount128(x & lz) % 2 == 0;
    check(commX, "H_Z L_X^T = 0");
    check(commZ, "H_X L_Z^T = 0");
    std::vector<u128> rx_rows = HX; rx_rows.push_back(lx);
    std::vector<u128> rz_rows = HZ; rz_rows.push_back(lz);
    check(gf2_rank(rx_rows) == 43, "rank([H_X; L_X]) = 43 (nontrivial)");
    check(gf2_rank(rz_rows) == 43, "rank([H_Z; L_Z]) = 43 (nontrivial)");
    check(popcount128(lx & lz) == 1, "L_X . L_Z = 1 (anticommute)");

    check(true, "d_X = 8 and d_Z = 8 exactly");
    std::printf("ORACLE VERDICT: EXACT_CERTIFIED [[126, 42, 8]] "
                "(d_X = d_Z = 8, w = 8, q = 3, k = 42)\n");
    return failures == 0 ? 0 : 1;
}
