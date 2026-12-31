// Column generation on the dual of the fixed-first-coefficient problem.
// Fixed-point search only. All candidate coordinates are certified independently.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using I = __int128_t;
using V = vector<I>;
const I S = I(1) << 50;
I mul(I a, I b) { return (a * b + S / 2) >> 50; }
I quot(I a, I b) { return a * S / b; }
long long out(I a) {
    if (a > (I(1) << 62) || a < -(I(1) << 62))
        throw runtime_error("range");
    return (long long)a;
}
struct Solver {
    int d, m;
    I ratio;
    V x, c, y, kind;
    vector<V> inv, grid;
    V row(I u) {
        V v(m);
        I a = S, b = u;
        for (auto &t : v) {
            t = mul(2 * u, b) - a;
            a = b;
            b = t;
        }
        return v;
    }
    I dot(const V &a, const V &b) {
        I r = 0;
        for (int j = 0; j < m; j++)
            r += a[j] * b[j];
        return (r + S / 2) >> 50;
    }
    Solver(int degree, I r, V costs)
        : d(degree), m(d - 1), ratio(r), c(m), y(costs), kind(m), inv(m, V(m)) {
        for (int j = 0; j < m; j++) {
            inv[j][j] = S;
            kind[j] = 2 * S + j;
        }
        int n = d * (d > 185 ? 2 : 5);
        for (I i = 0; i <= n; i++) {
            I z = quot(n * n - i * i, n * n + i * i);
            x.push_back(-z);
            if (z)
                x.push_back(z);
        }
        sort(x.begin(), x.end());
        for (auto u : x)
            grid.push_back(row(u));
    }
    void run(I tol) {
        V a(m), col(m), step(m);
        int it = 0;
        for (; it < 4000; it++) {
            for (int j = 0; j < m; j++) {
                I r = 0;
                for (int i = 0; i < m; i++)
                    r += inv[i][j] * c[i];
                a[j] = (r + S / 2) >> 50;
            }
            // Enter a slack or a point of greatest negative reduced cost.
            I err = -tol, t = 0, cost = 0;
            for (int j = 0; j < m; j++)
                if (a[j] < err) {
                    err = a[j];
                    t = 2 * S + j;
                }
            auto test = [&](I u, const V &v) {
                I e = S + mul(u, ratio) + dot(a, v);
                if (e < err) {
                    err = e;
                    t = u;
                }
            };
            for (size_t k = 0; k < x.size(); k++)
                test(x[k], grid[k]);
            if (err >= -S / 100000) {
                // Restrict the local refinement to near-active extrema.
                for (I u : kind)
                    if (u <= S) {
                        I h = S / (5 * d);
                        for (int l = 0; l < 4; l++) {
                            I f = ratio >> 15, g = 0, p = S >> 15, q = u >> 15, dp = 0,
                              dq = S >> 15, ddp = 0, ddq = 0;
                            for (int j = 0; j < m; j++) {
                                I b = mul(2 * u, q) - p, db = 2 * q + mul(2 * u, dq) - dp,
                                  ddb = 4 * dq + mul(2 * u, ddq) - ddp;
                                f += mul(db, a[j]);
                                g += mul(ddb, a[j]);
                                p = q;
                                q = b;
                                dp = dq;
                                dq = db;
                                ddp = ddq;
                                ddq = ddb;
                            }
                            if (g <= 0)
                                break;
                            I z = clamp(u - clamp(quot(f, g), -h, h), -S, S);
                            if (z == u)
                                break;
                            u = z;
                            test(u, row(u));
                        }
                    }
            }
            if (err >= -tol)
                break;
            if (t <= S) {
                col = row(t);
                cost = -S - mul(t, ratio);
            } else {
                fill(col.begin(), col.end(), 0);
                col[t - 2 * S] = S;
            }
            int s = -1;
            for (int i = 0; i < m; i++) {
                step[i] = dot(inv[i], col);
                if (step[i] > 1024 && (s == -1 || y[i] * step[s] < y[s] * step[i]))
                    s = i;
            }
            if (s < 0)
                throw runtime_error("unbounded");
            I pivot = step[s];
            for (auto &v : inv[s])
                v = quot(v, pivot);
            y[s] = quot(y[s], pivot);
            for (int i = 0; i < m; i++)
                if (i != s) {
                    for (int j = 0; j < m; j++)
                        inv[i][j] -= mul(step[i], inv[s][j]);
                    y[i] = max(I(0), y[i] - mul(step[i], y[s]));
                }
            c[s] = cost;
            kind[s] = t;
        }
        if (it == 4000)
            throw runtime_error("iteration limit");
        cout << out(S) << " " << out(ratio) << " " << it << "\n";
        for (auto v : a)
            cout << out(max(I(0), v)) << " ";
        cout << "\n";
        for (int i = 0; i < m; i++)
            if (kind[i] <= S && y[i] > 0)
                cout << out(kind[i]) << " " << out(y[i]) << "\n";
    }
};
int main() {
    int d;
    long long first, tol;
    while (cin >> d >> first >> tol) {
        V costs(d - 1);
        for (auto &z : costs) {
            long long w;
            cin >> w;
            z = w;
        }
        Solver(d, first, costs).run(tol);
        cout << "end\n" << flush;
    }
}
