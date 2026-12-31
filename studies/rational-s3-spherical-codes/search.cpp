#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
using V = std::array<I, 4>;
using Code = std::vector<V>;

I dot(const V &x, const V &y) {
    return std::inner_product(x.begin(), x.end(), y.begin(), I(0));
}

I peak(const Code &c) {
    I m = 0;
    for (size_t i = 0; i < c.size(); ++i)
        for (size_t j = 0; j < i; ++j)
            m = std::max(m, dot(c[i], c[j]));
    return m;
}

V project(V v) {
    I n = dot(v, v), a = 0, b = 1000000000;
    while (b > a + 1) {
        I u = (a + b) / 2;
        if (u * u <= n) a = u;
        else b = u;
    }
    for (auto &t : v) t = t * 100000 / std::max(I(1), a);
    return v;
}

// The integer relaxation only guides the search. Each final row must
// solve a four-square equation with the same prescribed right side.
Code pack16() {
    std::mt19937 engine(2026);
    Code a(16), next(16), seed;
    I best = 1000000;
    for (int trial = 0; trial < 59; ++trial) {
        for (auto &x : a) {
            for (auto &t : x) t = I(engine() % 200001) - 100000;
            x = project(x);
        }
        for (int p = 480; p >= 386; --p) {
            for (int step = 0; step < 120; ++step) {
                I high = 0;
                for (int i = 0; i < 16; ++i) {
                    V grad{};
                    for (int j = 0; j < 16; ++j) if (i != j) {
                        I d = dot(a[i], a[j]) / 100000;
                        high = std::max(high, d);
                        I excess = std::max(I(0), d - p * 100);
                        for (int k = 0; k < 4; ++k) grad[k] -= excess * a[j][k];
                    }
                    for (int k = 0; k < 4; ++k)
                        next[i][k] = a[i][k] + grad[k] / 400000;
                    next[i] = project(next[i]);
                }
                if (high < best) { seed = a; best = high; }
                if (high <= p * 100 + 16) break;
                a.swap(next);
            }
        }
    }
    const I m = 2415, r = m*m, radius = 27;
    Code out;
    for (const auto &target : seed) {
        std::array<int,4> perm{0,1,2,3};
        std::sort(perm.begin(), perm.end(), [&](int a, int b) {
            return std::abs(target[a]) < std::abs(target[b]);
        });
        V y{}, center{}, winner{};
        I score = -1;
        for (int i = 0; i < 4; ++i) {
            y[i] = std::abs(target[perm[i]]);
            center[i] = y[i] * m / 100000;
        }
        for (I u = -radius; u <= radius; ++u)
        for (I v = -radius; v <= radius; ++v)
        for (I w = -radius; w <= radius; ++w) {
            V q{center[0]+u,center[1]+v,center[2]+w,0};
            I n = r - dot(q,q);
            if (n <= 0) continue;
            I l = 0, h = m+1;
            while (h > l+1) {
                I k = (l+h)/2;
                if (k*k <= n) l = k;
                else h = k;
            }
            if (l*l != n) continue;
            q[3] = l;
            if (dot(q,y) > score) { winner = q; score = dot(q,y); }
        }
        if (score < 0) throw std::runtime_error("empty shell window");
        V x{};
        for (int i = 0; i < 4; ++i)
            x[perm[i]] = target[perm[i]] < 0 ? -winner[i] : winner[i];
        out.push_back(x);
    }
    return out;
}

std::array<V,4> frame(V x) {
    auto [a,b,c,d] = x;
    return {x, V{-b,a,-d,c}, V{-c,d,a,-b}, V{-d,-c,b,a}};
}

I between(V x, V y) {
    I m = 0;
    for (V z : frame(y)) m = std::max(m, std::abs(dot(x,z)));
    return m;
}

// A clique of four quaternion frames, one fixed at the identity.
Code pack32() {
    V id{11,0,0,0};
    I cap = 81;
    Code pool, chosen;
    for (I a = 1; a <= 7; ++a)
    for (I b = -a; b <= a; ++b)
    for (I c = -a; c <= a; ++c)
    for (I d = -a; d <= a; ++d) {
        V x{a,b,c,d};
        if (dot(x,x) != 121) continue;
        bool first = true;
        for (V y : frame(x)) {
            if (y[0] < 0) for (auto &z : y) z = -z;
            if (y > x) first = false;
        }
        if (first) pool.push_back(x);
    }
    for (V x : pool) for (V y : pool) {
        if (x >= y || between(x,y) >= cap) continue;
        for (V z : pool) {
            if (y >= z) continue;
            I m = std::max({between(id,x),between(id,y),between(id,z),
                            between(x,y),between(x,z),between(y,z)});
            if (m < cap) { cap = m; chosen = {id,x,y,z}; }
        }
    }
    Code out;
    for (V x : chosen) for (V y : frame(x)) {
        out.push_back(y);
        for (auto &z : y) z = -z;
        out.push_back(y);
    }
    return out;
}

Code pack64() {
    I num = 1, den = 1, large = 0, small = 0;
    for (I c = 2; c <= 150; ++c)
    for (I a = 2; a < c; ++a)
    for (I b = 1; b < a; ++b) {
        if (a*a + 3*b*b != c*c) continue;
        I m = std::max(a*a + b*b, 2*b*(a+b));
        if (m*den < num*c*c) {
            num = m; den = c*c; large = a; small = b;
        }
    }
    Code out;
    for (int pos = 0; pos < 4; ++pos) for (int mask = 0; mask < 16; ++mask) {
        V x{};
        for (int j = 0; j < 4; ++j)
            x[j] = ((mask >> j) & 1 ? -1 : 1) * (pos == j ? large : small);
        out.push_back(x);
    }
    return out;
}

void check(const Code &c, size_t size, I r, I cap) {
    if (c.size() != size) throw std::runtime_error("size");
    for (V x : c) if (dot(x,x) != r) throw std::runtime_error("norm");
    if (peak(c) != cap || cap >= r) throw std::runtime_error("pair");
    std::cerr << size << " rows, " << size*(size-1)/2 << " pairs, peak "
              << cap << "/" << r << "\n";
}

int main() {
    auto a = pack16(), b = pack32(), c = pack64();
    check(a, 16, 5832225, 2288978);
    check(b, 32, 121, 78);
    check(c, 64, 17956, 13906);
    for (const Code *p : {&a,&b,&c})
        for (auto x : *p)
            std::cout << x[0] << " " << x[1] << " " << x[2] << " " << x[3] << "\n";
}
