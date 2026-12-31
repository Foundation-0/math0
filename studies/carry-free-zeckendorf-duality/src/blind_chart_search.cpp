// Single-threaded exact search. Adapters below construct finite relations.
// The enumeration and scoring routines have no access to chart identities.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using namespace std;
using Row = bitset<128>;
using Graph = vector<Row>;
using Vec = vector<int>;

void require(bool condition) {
    if (!condition) throw logic_error("invalid search instance");
}

template <class Range> void print(const Range &v) {
    cout << '[';
    bool comma = false;
    for (auto x : v) {
        if (comma) cout << ',';
        comma = true;
        cout << x;
    }
    cout << ']';
}

Vec points(Row r) {
    Vec v;
    for (int i = 0; i < 128; i++)
        if (r[i]) v.push_back(i);
    return v;
}

// Enumerate all distinct intersections of rows. Closing the other side
// gives exactly the maximal all-one rectangles, including degenerate ones.
void rectangles(const Graph &g) {
    const int n = g.size();
    Row all;
    for (int i = 0; i < n; i++) all.set(i);
    auto lessRow = [](Row a, Row b) {
        auto x = (a >> 64).to_ullong(), y = (b >> 64).to_ullong();
        return x != y ? x < y : (a << 64 >> 64).to_ullong() < (b << 64 >> 64).to_ullong();
    };
    set<Row, decltype(lessRow)> sides(lessRow);
    sides.insert(all);
    int edges = 0;
    for (auto r : g) {
        edges += r.count();
        for (auto s : sides) sides.insert(r & s);
    }
    int best = 0, ties = 0, balanced = 0;
    Row left, right;
    map<int, int> top;
    for (auto r : sides) {
        Row l;
        for (int i = 0; i < n; i++)
            if ((g[i] & r) == r) l.set(i);
        int a = l.count(), b = r.count();
        if (min(a, b) < 2) continue;
        top[a] = max(top[a], b);
        balanced = max(balanced, min(a, b));
        if (a * b > best) {
            best = a * b;
            ties = 0;
            left = l;
            right = r;
        }
        if (a * b == best) ++ties;
    }
    cout << "{\"edges\":" << edges << ",\"closed\":" << sides.size() << ",\"product\":" << best
         << ",\"ties\":" << ties << ",\"balanced\":" << balanced << ",\"witness\":[";
    print(points(left));
    cout << ',';
    print(points(right));
    cout << "],\"frontier\":[";
    int limit = 0;
    for (auto it = top.rbegin(); it != top.rend(); ++it) {
        if (it->second <= limit) continue;
        if (limit) cout << ',';
        limit = it->second;
        print(Vec{it->first, limit});
    }
    cout << "]}";
}

// Greedy words. A carry is detected by re-encoding the exact sum, including
// the overflow place. Weights may be in a nonmonotone coordinate order.
Vec digits(int x, const Vec &w) {
    Vec order(w.size()), d(w.size());
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int a, int b) { return w[a] > w[b]; });
    for (int i : order) {
        d[i] = x / w[i];
        x %= w[i];
    }
    require(!x);
    return d;
}
Graph relation(int n, const Vec &w) {
    require(n <= 128 && *max_element(w.begin(), w.end()) >= 2 * n - 1);
    vector<Vec> v;
    for (int x = 0; x < 2 * n; x++) v.push_back(digits(x, w));
    Graph g(n);
    for (int a = 0; a < n; a++)
        for (int b = 0; b < n; b++) {
            bool ok = true;
            for (size_t j = 0; j < w.size(); j++)
                if (v[a][j] + v[b][j] != v[a + b][j]) {
                    ok = false;
                    break;
                }
            g[a][b] = ok;
        }
    return g;
}

// Intersection with a three-uniform hypergraph. Branch on the least
// undecided label. All pairs inside a chosen set must be compatible.
struct Progressions {
    int best = 0, ties = 0, first = 0, n;
    vector<Vec> banned;
    Vec adj;
    explicit Progressions(const Graph &g) : n(g.size()), banned(n, Vec(n)), adj(n) {
        require(n <= 20);
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                if (g[i][j]) adj[i] |= 1 << j;
                for (int k = 0; k < n; k++)
                    if (i != j && i != k && j != k &&
                        ((i + j - 2 * k) % n == 0 || (i + k - 2 * j) % n == 0 ||
                         (j + k - 2 * i) % n == 0))
                        banned[i][j] |= 1 << k;
            }
    }
    void visit(int set, int open) {
        int size = __builtin_popcount(set);
        if (size + __builtin_popcount(open) < best) return;
        if (!open) {
            if (size > best) {
                best = size;
                ties = 0;
                first = set;
            }
            if (size == best) {
                ++ties;
                first = min(first, set);
            }
            return;
        }
        int i = __builtin_ctz(open);
        open ^= 1 << i;
        int next = open & adj[i];
        for (int t = set; t; t &= t - 1) next &= ~banned[i][__builtin_ctz(t)];
        visit(set | (1 << i), next);
        visit(set, open);
    }
    void report() {
        visit(0, (1 << n) - 1);
        print(Vec{best, ties, first});
    }
};

using Table = vector<Vec>;
// Construct in ordinary coordinates (zero as last element), reflect later.
Table laver(int n) {
    Table t(n, Vec(n));
    iota(t[0].begin(), t[0].end(), 0);
    for (int a = n - 1; a > 0; --a) {
        t[a][1] = (a + 1) % n;
        for (int b = 2; b <= n; b++) {
            int x = t[a][b - 1];
            require(x == 0 || x > a);
            t[a][b % n] = t[x][(a + 1) % n];
        }
    }
    Table u = t;
    for (int a = 0; a < n; a++)
        for (int b = 0; b < n; b++) u[a][b] = (n - t[(n - a) % n][(n - b) % n]) % n;
    return u;
}

Vec spectrum(int n, bool report) {
    auto t = laver(n);
    Table prev = n == 2 ? Table(1, Vec(1)) : laver(n / 2);
    Vec exponents(n), idem, prefix, maximal;
    Table failures;
    for (int p = 0; p < n; p++) {
        auto comp = [&](int i, int j) { return (t[i][(j + n - 1) % n] + 1) % n; };
        if (comp(p, p) == p) idem.push_back(p);
        require(t[p][n - 1] == (p + n - 1) % n);
        int d = 1;
        while (d < n && t[p][d] != t[p][0]) ++d;
        require(n % d == 0 && (d & (d - 1)) == 0);
        int w = (p + n - 1) % n;
        exponents[w] = __builtin_ctz(d);
        set<int> range;
        for (int q = 0; q < n; q++) {
            require(t[p][q] == t[p][q % d] && !(t[p][q] & ~w));
            range.insert(t[p][q]);
            require(t[p][q] % (n / 2) == prev[p % (n / 2)][q % (n / 2)]);
            for (int r = 0; r < n; r++) {
                int x = t[p][t[q][r]];
                require(x == t[t[p][q]][t[p][r]] && x == t[comp(p, q)][r]);
            }
        }
        require(int(range.size()) == d);
        if (d == (1 << __builtin_popcount(w))) maximal.push_back(w);
        // Does the endomap z -> z & p preserve every product?
        bool ok = true;
        for (int a = 0; a < n && ok; a++)
            for (int b = 0; b < n; b++)
                if ((t[a][b] & p) != t[a & p][b & p]) {
                    ok = false;
                    failures.push_back({p, a, b});
                    break;
                }
        if (ok) prefix.push_back(p);
    }
    if (report) {
        sort(maximal.begin(), maximal.end());
        cout << "{\"rank\":";
        print(exponents);
        cout << ",\"maximal\":";
        print(maximal);
        cout << ",\"idempotents\":";
        print(idem);
        cout << ",\"endomasks\":";
        print(prefix);
        cout << ",\"failures\":[";
        for (size_t i = 0; i < failures.size(); i++) {
            if (i) cout << ',';
            print(failures[i]);
        }
        cout << "]}";
    }
    return exponents;
}

using I = int64_t;
using Mat = array<array<I, 3>, 3>;
using Triple = array<I, 3>;
// Companion with first row c. f(X) = X^d - c[0]X^(d-1) - ... - c[d-1].
Mat advance(Mat x, const Vec &c, int mod = 0) {
    Mat y{};
    for (size_t j = 0; j < c.size(); j++) {
        for (size_t k = 0; k < c.size(); k++) y[0][j] += c[k] * x[k][j];
        if (mod) y[0][j] %= mod;
        for (size_t k = 1; k < c.size(); k++) y[k][j] = x[k - 1][j];
    }
    return y;
}
Triple content(Mat x, int d) {
    Triple g{};
    for (int i = 0; i < d; i++)
        for (int j = 0; j < d; j++) {
            g[0] = gcd(g[0], x[i][j] - (i == j));
            g[1] = gcd(g[1], x[i][j] + (i == j));
            g[2] = gcd(g[2], x[i][j] - (i == j) * x[0][0]);
        }
    return g;
}
I polynomial(I x, I scale, const Vec &c) {
    I y = 1, z = 1;
    for (int a : c) {
        z *= scale;
        y = y * x - a * z;
    }
    return y;
}
int beatty(int t, const Vec &c) {
    if (!t) return 0;
    int lo = 0, hi = 11 * t;
    while (lo + 1 < hi) {
        int mid = (lo + hi) / 2;
        if (polynomial(mid, t, c) <= 0) lo = mid;
        else hi = mid;
    }
    return lo;
}
void lattice(const Vec &c) {
    int d = c.size();
    Mat id{};
    for (int i = 0; i < d; i++) id[i][i] = 1;
    Mat x = id;
    cout << "{\"content\":[";
    for (int n = 1; n <= 18; n++) {
        x = advance(x, c);
        if (n > 1) cout << ',';
        print(content(x, d));
    }
    cout << "],\"towers\":[";
    bool comma = false;
    for (int p : {2, 3, 5, 7}) {
        Vec roots;
        int q = 1;
        for (int h = 1; h <= 3; h++) {
            q *= p;
            int period = 0, scalar = 0;
            if (c.back() % p != 0) {
                x = id;
                do {
                    x = advance(x, c, q);
                    period++;
                    auto g = content(x, d);
                    if (!scalar && g[2] % q == 0) scalar = period;
                    if (g[0] % q == 0) break;
                    require(period < 1000000);
                } while (true);
            }
            Vec prev = roots, dead;
            roots.clear();
            for (int k = 0; k < q; k++)
                if (polynomial(k, 1, c) % q == 0) roots.push_back(k);
            for (int a : prev) {
                bool ok = false;
                for (int b : roots)
                    if (b % (q / p) == a) ok = true;
                if (!ok) dead.push_back(a);
            }
            if (comma) cout << ',';
            comma = true;
            cout << '[' << q << ',' << period << ',' << scalar << ',';
            print(roots);
            cout << ',';
            print(dead);
            cout << ',';
            Vec hist;
            if (d == 2) {
                hist.assign(q, 0);
                for (int a = 0; a < q; a++)
                    for (int b = 0; b < q; b++)
                        hist[((a * a + c[0] * a * b - c[1] * b * b) % q + q) % q]++;
            }
            print(hist);
            cout << ']';
        }
    }
    cout << "],\"differences\":[";
    for (int k = 1; k <= 128; k++) {
        if (k > 1) cout << ',';
        cout << beatty(k, c) - beatty(k - 1, c);
    }
    cout << "]}";
}

void filtered(Graph g, const Vec &labels) {
    int first = -1, second = -1;
    for (int i = 0; i < int(g.size()); i++)
        for (int j = 0; j < int(g.size()); j++)
            if (g[i][j] && labels[i] + labels[j] != labels[i + j]) {
                g[i][j] = false;
                if (first < 0) {
                    first = i;
                    second = j;
                }
            }
    cout << "{\"first\":";
    print(Vec{first, second});
    cout << ",\"score\":";
    rectangles(g);
    cout << '}';
}

int main() {
    ios::sync_with_stdio(false);
    char mode;
    int n;
    while (cin >> mode >> n) {
        if (mode == 'L') spectrum(n, true);
        else if (mode == 'U') Progressions(Graph(n, ~Row())).report();
        else {
            int k, d;
            cin >> k;
            Vec w(k);
            for (int &v : w) cin >> v;
            cin >> d;
            Vec c(d);
            for (int &v : c) cin >> v;
            if (mode == 'Q') lattice(c);
            else {
                Graph g = relation(n, w);
                if (mode == 'A') Progressions(g).report();
                else if (mode == 'R') {
                    cout << "{\"plain\":";
                    rectangles(g);
                    if (!(n & (n - 1))) {
                        Vec labels = spectrum(n, false);
                        auto v = labels;
                        labels.insert(labels.end(), v.begin(), v.end());
                        cout << ",\"laver\":";
                        filtered(g, labels);
                        for (int i = 0; i < 2 * n; i++) labels[i] = beatty(i, c);
                        cout << ",\"beatty\":";
                        filtered(g, labels);
                    }
                    cout << '}';
                } else require(false);
            }
        }
        cout << '\n';
    }
}
