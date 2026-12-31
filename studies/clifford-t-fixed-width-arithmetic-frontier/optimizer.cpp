// All-to-all CNOT routing, layered synthesis and binary cubic shifts.
// Pipe protocol used by synthesize.py. No numeric approximations.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using M = uint64_t;
using V = vector<M>;
using E = pair<int, int>;
using Net = vector<E>;
static mt19937 rnd(20261229);
static M bit(int i) { return M(1) << i; }
static int first(M x) { return countr_zero(x); }
static int wt(M x) { return popcount(x); }
#define EACH(i, x)                                                                                 \
    for (M left_##i = (x), i = 0; left_##i && ((i = first(left_##i)), true);                       \
         left_##i &= left_##i - 1)
static V eye(int n) {
    V b;
    for (int i = 0; i < n; i++)
        b.push_back(bit(i));
    return b;
}
static V trans(const V &a) {
    V b(a.size());
    for (int i = 0; i < (int)a.size(); i++)
        EACH(j, a[i]) b[j] |= bit(i);
    return b;
}
static Net backward(Net h) {
    reverse(h.begin(), h.end());
    for (auto &[a, b] : h)
        swap(a, b);
    return h;
}
// PMH-style strip elimination, reducing repeated patterns before ordinary pivots.
// Second pass operates on the transpose of an upper triangular matrix.
static Net strip(V &a, int k) {
    int n = a.size();
    Net h;
    auto add = [&](int i, int j) {
        h.emplace_back(i, j);
        a[j] ^= a[i];
    };
    for (int l = 0; l < n; l += k) {
        int end = min(n, l + k);
        int used[64] = {};
        for (int i = l; i < n; i++) {
            int v = (a[i] >> l) & (bit(end - l) - 1);
            if (!v)
                continue;
            if (used[v])
                add(used[v] - 1, i);
            else
                used[v] = i + 1;
        }
        for (int j = l; j < end; j++) {
            if (!(a[j] & bit(j))) {
                int p = -1;
                for (int i = j + 1; i < n; i++)
                    if (a[i] & bit(j))
                        if (p < 0 || wt(a[i] ^ a[j]) < wt(a[p] ^ a[j]))
                            p = i;
                if (p < 0)
                    throw runtime_error("singular");
                add(p, j);
            }
            for (int i = j + 1; i < n; i++)
                if (a[i] & bit(j))
                    add(j, i);
        }
    }
    return h;
}
static Net clean(V b, int k) {
    Net g;
    // Greedy row improvements retain exact basis.
    for (;;) {
        int gain = 0, p = 0, q = 0;
        for (int j = 0; j < (int)b.size(); j++)
            for (int i = 0; i < (int)b.size(); i++)
                if (j != i) {
                    int d = wt(b[j] ^ bit(j)) - wt(b[j] ^ b[i] ^ bit(j));
                    if (d > gain) {
                        gain = d;
                        p = i;
                        q = j;
                    }
                }
        if (!gain)
            break;
        b[q] ^= b[p];
        g.emplace_back(p, q);
    }
    auto h = strip(b, k);
    g.insert(g.end(), h.begin(), h.end());
    b = trans(b);
    h = backward(strip(b, k));
    g.insert(g.end(), h.begin(), h.end());
    if (b != eye(b.size()))
        throw runtime_error("cleanup");
    return g;
}
struct Result {
    int depth = 0;
    int cx = 0;
    Net ops;
};
static Result run(int n, V todo, vector<int> d, int mode, int trial) {
    // todo holds coordinates relative to the live linear basis. Freeze each
    // pivot of the current independent batch until all its phases are ready.
    Net gates;
    V base = eye(n);
    auto add = [&](int i, int j) {
        gates.emplace_back(i, j);
        base[j] ^= base[i];
        for (M &v : todo)
            if (v & bit(j))
                v ^= bit(i);
        d[i] = d[j] = max(d[i], d[j]);
    };
    int depthBias = (trial % 5) * 6;
    int noise = trial == 0 ? 0 : 1 + trial % 9;
    while (!todo.empty()) {
        M frozen = 0;
        Net batch;
        while (!todo.empty()) {
            int best = 100000000, pick = -1, pivot = -1;
            for (int k = 0; k < (int)todo.size(); k++) {
                M v = todo[k], options = v & ~frozen;
                if (!options)
                    continue;
                int w = wt(v), time = 0;
                EACH(i, v) time = max(time, d[i]);
                int score =
                    (w - 1) * 30 + time * depthBias + (noise ? int(rnd() % (noise * 3)) : 0);
                if (score >= best)
                    continue;
                best = score;
                pick = k;
            }
            if (pick < 0)
                break;
            M v = todo[pick];
            int lowest = 100000000;
            EACH(j, v & ~frozen) {
                int score = 0;
                for (M u : todo)
                    if (u & bit(j)) {
                        int diff = wt(u ^ v ^ bit(j)) - wt(u);
                        score += diff * (wt(u) < 4 ? 5 : 1);
                    }
                M row = 0;
                EACH(i, v) row ^= base[i];
                score += 2 * wt(row ^ bit(j)) + (noise ? int(rnd() % (noise * 2)) : 0);
                if (score < lowest) {
                    pivot = j;
                    lowest = score;
                }
            }
            vector<int> ids;
            EACH(i, v ^ bit(pivot)) ids.push_back(i);
            if (noise)
                shuffle(ids.begin(), ids.end(), rnd);
            if (mode == 0 || trial % 2)
                stable_sort(ids.begin(), ids.end(), [&](int i, int j) { return d[i] < d[j]; });
            for (int i : ids)
                add(i, pivot);
            if (todo[pick] != bit(pivot))
                throw runtime_error("phase");
            if (mode) {
                frozen |= bit(pivot);
                batch.emplace_back(-1, pivot);
            } else {
                gates.emplace_back(-1, pivot);
                d[pivot]++;
            }
            swap(todo[pick], todo.back());
            todo.pop_back();
        }
        for (auto t : batch) {
            gates.push_back(t);
            d[t.second]++;
        }
    }
    auto tail = clean(base, 1 + (trial % 4));
    for (auto [i, j] : tail)
        add(i, j);
    if (base != eye(n))
        throw runtime_error("final frame");
    int cx = 0;
    for (auto [i, j] : gates)
        cx += i >= 0;
    return {*max_element(d.begin(), d.end()), cx, gates};
}
// Exhaust all shortest networks in the 3-wire GL graph up to a cheap bound.
// State dominance on coverage, basis and depth vector is optional at this size.
static void tiny(V rows, int need, int seen, vector<int> d, Net &path, int steps, int limit,
                 map<int, Result> &frontier, int last = -1) {
    int size = path.size();
    for (int i = 0; i < 3; i++)
        if ((need & ~seen) & bit(rows[i])) {
            seen |= bit(rows[i]);
            d[i]++;
            path.emplace_back(-1, i);
        }
    if (rows == eye(3) && seen == need) {
        int depth = *max_element(d.begin(), d.end());
        if (!frontier.count(depth) || frontier[depth].cx > steps)
            frontier[depth] = {depth, steps, path};
    } else if (steps +
                   max(wt(need ^ seen), int((rows[0] != 1) + (rows[1] != 2) + (rows[2] != 4))) <=
               limit) {
        for (int k = 0; k < 6; k++)
            if (k != last) {
                int i = k / 2, j = (i + 1 + k % 2) % 3;
                auto f = d;
                f[i] = f[j] = max(f[i], f[j]);
                rows[j] ^= rows[i];
                path.emplace_back(i, j);
                tiny(rows, need, seen, f, path, steps + 1, limit, frontier, k);
                path.pop_back();
                rows[j] ^= rows[i];
            }
    }
    path.resize(size);
}
// TODD-style binary Waring step. Quotient by d, append one virtual zero.
// A subset shifted by d preserves degree 1,2,3 moments iff its projected
// constant, linear and quadratic sums vanish. Nullspace via column elimination.
using Bits = bitset<256>;
using Quad = bitset<1024>;
static V reduce(V input, int n) {
    if (input.size() >= 256 || n > 42)
        throw runtime_error("TODD size");
    for (;;) {
        V x = input;
        x.push_back(0);
        V best = input;
        V ds;
        for (M a : x)
            for (M b : x)
                if (a > b)
                    ds.push_back(a ^ b);
        sort(ds.begin(), ds.end());
        ds.erase(unique(ds.begin(), ds.end()), ds.end());
        for (M d : ds) {
            M p = d & -d;
            static array<Quad, 1024> col;
            static array<Bits, 1024> solve;
            bitset<1024> used;
            for (int j = 0; j < (int)x.size(); j++) {
                M v = x[j] ^ ((x[j] & p) ? d : 0);
                Bits which;
                which[j] = 1;
                Quad b;
                b[0] = 1;
                EACH(i, v) {
                    b[1 + i] = 1;
                    EACH(k, v & (bit(i) - 1)) b[n + 1 + i * (i - 1) / 2 + k] = 1;
                }
                while (b.any()) {
                    int k = b._Find_first();
                    if (!used[k]) {
                        used[k] = 1;
                        col[k] = b;
                        solve[k] = which;
                        break;
                    }
                    b ^= col[k];
                    which ^= solve[k];
                }
                if (b.none() && which.count() > 2) {
                    V y = x;
                    for (int k = 0; k < (int)x.size(); k++)
                        if (which[k])
                            y[k] ^= d;
                    sort(y.begin(), y.end());
                    V odd;
                    for (M a : y)
                        if (a) {
                            if (!odd.empty() && odd.back() == a)
                                odd.pop_back();
                            else
                                odd.push_back(a);
                        }
                    if (odd.size() < best.size())
                        best = odd;
                }
            }
        }
        if (best.size() >= input.size())
            return input;
        input = best;
    }
}
int main() {
    ios::sync_with_stdio(false);
    string cmd;
    int n, r, trials;
    while (cin >> cmd >> n >> r >> trials) {
        V x(r);
        for (auto &a : x)
            cin >> a;
        if (cmd == "todd") {
            x = reduce(x, n);
            cout << x.size();
            for (M a : x)
                cout << " " << a;
            cout << endl;
            continue;
        }
        vector<int> d(n);
        for (int &a : d)
            cin >> a;
        map<int, Result> bydepth;
        if (n == 3) {
            Net path;
            int mask = 0;
            for (auto a : x)
                mask |= bit(a);
            tiny(eye(n), mask, 0, d, path, 0, 8, bydepth);
        }
        for (int t = 0; t < trials; t++) {
            auto y = run(n, x, d, (t / 5) % 2, t);
            auto k = y.depth;
            if (!bydepth.count(k) || bydepth[k].cx > y.cx)
                bydepth[k] = move(y);
        }
        int ceiling = 100000000;
        for (auto &[k, y] : bydepth)
            if (y.cx < ceiling) {
                ceiling = y.cx;
                cout << k << " " << y.cx << " " << y.ops.size();
                for (auto [i, j] : y.ops)
                    cout << " " << i << " " << j;
                cout << " ";
            }
        cout << "-1" << endl;
    }
}
