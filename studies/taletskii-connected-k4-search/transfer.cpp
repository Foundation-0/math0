// Exact local transfer tests for Taletskii k=4. See TRANSFER.md for the proof.
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>

using Count = std::int64_t;
template<std::size_t M, std::size_t N>
using Matrix = std::array<std::array<Count, N>, M>;
using UTable = Matrix<2, 2>;
using VTable = Matrix<3, 3>;

template<std::size_t M, std::size_t K, std::size_t N>
Matrix<M, N> operator*(const Matrix<M, K>& x, const Matrix<K, N>& y) {
    Matrix<M, N> z{};
    for (std::size_t i = 0; i < M; ++i)
        for (std::size_t j = 0; j < N; ++j)
            for (std::size_t k = 0; k < K; ++k)
                z[i][j] += x[i][k] * y[k][j];
    return z;
}

template<std::size_t M, std::size_t N>
bool leq(const Matrix<M, N>& x, const Matrix<M, N>& y, int surplus) {
    for (std::size_t i = 0; i < M; ++i)
        for (std::size_t j = 0; j < N; ++j)
            if (x[i][j] * x[i][j] > (Count{1} << surplus) * y[i][j] * y[i][j])
                return false;
    return true;
}

constexpr UTable A{{{1,1}, {1,0}}};
constexpr VTable B{{{1,1,1}, {1,1,0}, {1,0,0}}};
constexpr Matrix<3, 2> P3{{{3,0}, {1,2}, {0,3}}};
constexpr Matrix<2, 3> Ht{{{1,1,0}, {0,0,1}}};
constexpr UTable scale{{{3,0}, {0,3}}};
constexpr UTable cliqueU{{{5,1}, {1,1}}};
constexpr VTable cliqueV{{{11,1,4}, {1,1,0}, {4,0,0}}};

bool passes_open(const UTable& u, const VTable& v, int s) {
    return leq(B * v * P3 * A, P3 * A * u * A, s);
}

bool passes_close(const UTable& u, const VTable& v, int s) {
    return leq(A * A * Ht * v * P3 * A * A, scale * A * A * u * A * A, s);
}

// A continuation through at least one cell gives a narrower cone.
// This check is needed only if the unrestricted open test failed.
bool passes_interior(const UTable& u, const VTable& v, int s) {
    constexpr UTable rays{{{2,33}, {1,32}}};
    return leq(B * v * P3 * rays, P3 * A * u * rays, s);
}

template<std::size_t N>
Count total(const Matrix<N, N>& t) {
    Count sum = 0;
    for (const auto& row : t)
        for (auto x : row) sum += x;
    return sum;
}

using Interior = std::tuple<UTable, VTable, int>;

void check_pairs(const std::set<Interior>& interior) {
    for (const auto& [u, v, s] : interior) {
        for (const auto& [w, z, t] : interior) {
            const auto uu = u * A * w;
            const auto vv = v * B * z;
            const auto ii = uu * A;
            const auto dd = vv * B;
            const Count i = ii[0][0] + ii[1][1];
            const Count d = dd[0][0] + dd[1][1] + dd[2][2];
            if (!passes_open(uu, vv, s + t) || d*d > (Count{1} << (s + t))*i*i)
                throw std::runtime_error("interior pair test failed");
        }
    }
}

constexpr int max_order = 14;
using Mask = unsigned;
int size_of(Mask m) { return __builtin_popcount(m); }
int first(Mask m) { return __builtin_ctz(m); } // requires m != 0
Mask bit(int i) { return 1u << i; }

struct Graph {
    int n, edges = 0;
    Mask adj[max_order]{};
    explicit Graph(const std::string& row) {
        for (unsigned char c : row)
            if (c < 63 || c > 126) throw std::runtime_error("invalid graph6 byte");
        n = row.empty() ? 0 : row[0] - 63;
        if (n < 5 || n > max_order || row.size() != 1u + (n * (n - 1) + 11) / 12)
            throw std::runtime_error("expected graph6 of order 5..14");
        int k = 0;
        for (int j = 0; j < n; ++j) {
            for (int i = 0; i < j; ++i, ++k) {
                if ((row[1 + k / 6] - 63) & (32 >> (k % 6))) {
                    adj[i] |= bit(j);
                    adj[j] |= bit(i);
                    ++edges;
                }
            }
        }
        if (k % 6 && ((row.back() - 63) & ((1 << (6 - k % 6)) - 1)))
            throw std::runtime_error("nonzero graph6 padding");
        for (int i = 0; i < n; ++i)
            if (size_of(adj[i]) < 4 || size_of(adj[i]) > 6)
                throw std::runtime_error("expected degrees 4..6");
    }
};

// One traversal of subsets of the uncut graph builds tables for every cut.
// 'out' means outside the dominating set, or selected for independence.
// Tight vertices in out have exactly four neighbours outside out, deficient
// vertices have three. Fewer than three can never be repaired by one new edge.
struct Census {
    const Graph& g;
    int independent = 0, valid = 0;
    int selected[max_order]{}, outside[max_order]{}, tight_count[max_order]{};
    int one_edge[max_order][max_order]{}, both[max_order][max_order]{};
    int tight_both[max_order][max_order]{}, one_bad[max_order][max_order]{};
    int two_bad[max_order][max_order]{};

    explicit Census(const Graph& graph) : g(graph) {
        extend(0, bit(g.n) - 1, 0, 0, 0);
    }

    void extend(Mask out, Mask choices, Mask tight, Mask bad, Mask incident) {
        // incident marks vertices on edges induced by out.
        if (!incident) {
            ++independent;
            for (Mask m = out; m; m &= m - 1) ++selected[first(m)];
        } else if (size_of(incident) == 2) {
            int i = first(incident), j = first(incident & (incident - 1));
            ++one_edge[i][j];
            ++one_edge[j][i];
        }
        if (!bad) {
            ++valid;
            for (Mask m = out; m; m &= m - 1) {
                int i = first(m);
                ++outside[i];
                int t = (tight >> i) & 1;
                tight_count[i] += t;
                for (Mask z = g.adj[i] & out; z; z &= z - 1) {
                    int j = first(z);
                    ++both[i][j];
                    tight_both[i][j] += t;
                }
            }
        } else if (size_of(bad) == 1) {
            int i = first(bad);
            for (Mask z = g.adj[i] & out; z; z &= z - 1) ++one_bad[i][first(z)];
        } else {
            int i = first(bad), j = first(bad & (bad - 1));
            ++two_bad[i][j];
            ++two_bad[j][i];
        }
        while (choices) {
            int i = first(choices);
            choices &= choices - 1;
            Mask neighbours = g.adj[i] & out;
            if (neighbours & bad) continue;
            int count = size_of(g.adj[i] & ~out);
            if (count < 3) continue;
            Mask next_bad = bad | (tight & neighbours);
            if (count == 3) next_bad |= bit(i);
            // Only two adjacent endpoints may need repair. Deficits never decrease.
            if (size_of(next_bad) > 2) continue;
            if (size_of(next_bad) == 2 && !(g.adj[first(next_bad)] & next_bad)) continue;
            Mask next_tight = tight & ~neighbours;
            // Previously slack neighbours may become tight.
            for (Mask z = neighbours & ~tight; z; z &= z - 1) {
                int j = first(z);
                if (size_of(g.adj[j] & ~out) == 5) next_tight |= bit(j);
            }
            if (count == 4) next_tight |= bit(i);
            Mask next_incident = neighbours ? incident | neighbours | bit(i) : incident;
            extend(out | bit(i), choices, next_tight, next_bad, next_incident);
        }
    }

    std::pair<UTable, VTable> tables(int i, int j) const {
        const int b = both[i][j];
        const int a = tight_count[i] - tight_both[i][j];
        const int c = tight_count[j] - tight_both[j][i];
        UTable u{{{independent - selected[i] - selected[j], selected[j]},
                  {selected[i], one_edge[i][j]}}};
        VTable v{{{valid - outside[i] - outside[j] + b, outside[j] - b - c, c},
                  {outside[i] - b - a, b, one_bad[j][i]},
                  {a, one_bad[i][j], two_bad[i][j]}}};
        return {u, v};
    }
};

// Slow cross-check. Delete the edge first, enumerate every subset with no
// pruning, then test the endpoint states directly in the resulting graph.
std::pair<UTable, VTable> direct_tables(Graph g, int i, int j) {
    g.adj[i] &= ~bit(j);
    g.adj[j] &= ~bit(i);
    UTable u{};
    VTable v{};
    for (Mask m = 0; m < bit(g.n); ++m) {
        int left = 0, right = 0;
        bool independent = true, valid = true;
        for (int k = 0; k < g.n; ++k) {
            if (!(m & bit(k))) continue;
            if (m & g.adj[k]) independent = false;
            int d = size_of(g.adj[k] & ~m);
            if (d < 3 || (d == 3 && k != i && k != j)) valid = false;
            if (k == i) left = d == 3 ? 2 : 1;
            if (k == j) right = d == 3 ? 2 : 1;
        }
        if (independent) ++u[left != 0][right != 0];
        if (valid) ++v[left][right];
    }
    return {u, v};
}

// A connected example of average degree exactly 4. Two cut K6 cells and
// one cut C6 cell, with terminals 0 and 1 within each. Independently test
// all 2^18 masks of the actual ring against the transfer product.
void check_mixed_ring() {
    constexpr UTable pathU{{{8,5}, {5,3}}};
    constexpr VTable pathV{{{1,0,0}, {0,0,0}, {0,0,0}}};
    const auto ii = cliqueU * A * cliqueU * A * pathU * A;
    const auto dd = cliqueV * B * cliqueV * B * pathV * B;
    Mask adj[18]{};
    auto join = [&](int a, int b) {
        adj[a] |= bit(b);
        adj[b] |= bit(a);
    };
    for (int base : {0, 6})
        for (int a = 0; a < 6; ++a)
            for (int b = a + 1; b < 6; ++b)
                if (!(a == 0 && b == 1)) join(base + a, base + b);
    // Orient the path 12,14,15,16,17,13.
    join(12, 14);
    for (int i = 14; i < 17; ++i) join(i, i + 1);
    join(17, 13);
    join(1, 6);
    join(7, 12);
    join(13, 0);
    int independent = 0, valid = 0;
    for (Mask m = 0; m < bit(18); ++m) {
        bool i_ok = true, d_ok = true;
        for (Mask z = m; z; z &= z - 1) {
            Mask neighbours = adj[first(z)];
            if (neighbours & m) i_ok = false;
            if (size_of(neighbours & ~m) < 4) d_ok = false;
        }
        independent += i_ok;
        valid += d_ok;
    }
    if (independent != 1045 || valid != 452 || ii[0][0] + ii[1][1] != independent
        || dd[0][0] + dd[1][1] + dd[2][2] != valid)
        throw std::runtime_error("mixed ring self-test failed");
}

int main(int argc, char** argv) try {
    bool direct = argc == 2 && std::string(argv[1]) == "--direct";
    if (argc > 1 && !direct) throw std::runtime_error("usage: transfer [--direct] < graphs.g6");
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    const auto uu = cliqueU * A * cliqueU;
    const auto vv = cliqueV * B * cliqueV;
    const auto ii = uu * A;
    const auto dd = vv * B;
    if (!passes_open(cliqueU, cliqueV, 3) || passes_close(cliqueU, cliqueV, 3)
        || !passes_close(uu, vv, 6) || ii[0][0] + ii[1][1] != 57
        || dd[0][0] + dd[1][1] + dd[2][2] != 420)
        throw std::runtime_error("clique self-test failed");

    check_mixed_ring();

    Count graphs = 0, cuts = 0, exceptions = 0, restricted = 0, failures = 0;
    std::set<Interior> interior;
    std::string row;
    while (std::getline(std::cin, row)) {
        Graph g(row);
        ++graphs;
        Census census(g);
        int s = g.edges - 2*g.n;
        for (int i = 0; i < g.n; ++i) {
            for (Mask z = g.adj[i]; z; z &= z - 1) {
                int j = first(z);
                ++cuts;
                auto [u, v] = census.tables(i, j);
                if (direct && std::make_pair(u, v) != direct_tables(g, i, j)) {
                    std::cerr << row << " cut " << i << " " << j << "\n";
                    throw std::runtime_error("table mismatch");
                }
                bool opened = passes_open(u, v, s), closed = passes_close(u, v, s);
                if (g.n == 6 && g.edges == 15 && u == cliqueU && v == cliqueV
                    && opened && !closed) {
                    ++exceptions;
                } else if (!opened && closed && passes_interior(u, v, s)) {
                    // Bound the pair-test intermediates before multiplication.
                    if (total(u) > 256 || total(v) > 256 || s > 5)
                        throw std::runtime_error("interior table exceeds pair-test bounds");
                    if (std::make_pair(u, v) != direct_tables(g, i, j))
                        throw std::runtime_error("interior table mismatch");
                    ++restricted;
                    interior.emplace(u, v, s);
                } else if (!opened || !closed) {
                    if (++failures <= 10)
                        std::cerr << row << " cut " << i << " " << j
                                  << " open=" << opened << " close=" << closed << "\n";
                }
            }
        }
    }
    if (!std::cin.eof() || !graphs) throw std::runtime_error("input error or empty stream");
    check_pairs(interior);
    std::cout << "graphs=" << graphs << " oriented_cuts=" << cuts
              << " direct=" << (direct ? cuts : restricted)
              << " K6_exceptions=" << exceptions
              << " interior=" << restricted << " types=" << interior.size()
              << " failures=" << failures << "\n";
    return failures ? 1 : 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 2;
}
