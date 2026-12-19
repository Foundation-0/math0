// Oracle A. Compile as C++17. No generated headers or imports from the other oracle.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using Points = vector<int>;
constexpr int limit = 40;
array<int, limit + 1> opt{};

void require(bool ok, const string &what) {
    if (!ok) throw runtime_error(what);
}

int number(const string &s) {
    int x = 0;
    auto r = from_chars(s.data(), s.data() + s.size(), x);
    require(r.ec == errc{} && r.ptr == s.data() + s.size(), "invalid integer: " + s);
    return x;
}

Points parse(const string &s) {
    require(!s.empty() && s.back() != ',', "empty coordinate");
    istringstream in(s);
    Points a;
    for (string w; getline(in, w, ','); ) a.push_back(number(w));
    return a;
}

vector<string> split(const string &s, size_t least) {
    istringstream stream(s);
    vector<string> words;
    for (string w; stream >> w;) words.push_back(w);
    require(words.size() >= least, "missing field: " + s);
    return words;
}

bool canonical(const Points &a) {
    return !a.empty() && adjacent_find(a.begin(), a.end(), greater_equal<int>()) == a.end();
}

bool linear(const Points &a) {
    if (!canonical(a)) return false;
    set<int64_t> used;
    for (int x : a)
        for (int y : a)
            if (x > y && !used.insert(int64_t(x) - y).second) return false;
    return true;
}

bool cyclic(const Points &a, int m) {
    if (!canonical(a) || a.front() < 0 || a.back() >= m) return false;
    set<int64_t> used;
    for (int x : a)
        for (int y : a)
            if (x != y && !used.insert((int64_t(x) - y + m) % m).second) return false;
    return true;
}

// Exhaust all translation classes by appending positive spacings to {0}.
// Bit i of rev means a mark lies i below the current maximum span.
// Appending spacing h creates exactly the differences in rev << h.
void visit(int span, int size, uint64_t rev, uint64_t seen) {
    opt[span + 1] = max(opt[span + 1], size);
    for (int h = 1; h + span < limit; ++h) {
        const uint64_t extra = rev << h;
        if ((extra & seen) == 0)
            visit(span + h, size + 1, extra | 1, seen | extra);
    }
}

struct Orbit {
    map<int, Points> widths;
    Points best;
};

Orbit analyze(const string &id, const Points &a, int m) {
    const int t = int(a.size());
    require(3 <= t && t <= 33 && m <= 1100 && cyclic(a, m), "invalid input " + id);
    Orbit out;
    out.best.assign(t, m + 1);
    int64_t score_sum = 0;
    int score_max = 0, min_h = m;
    for (int u = 1; u < m; ++u) {
        if (gcd(m, u) != 1) continue;
        Points x;
        for (int v : a) x.push_back(u * v % m);
        sort(x.begin(), x.end());
        require(cyclic(x, m), "dilation lost modular Sidon property");
        for (int i = 0; i < t; ++i) x.push_back(x[i] + m);
        auto &w = out.widths[u];
        // Exclude the open d-step arc (j=d-1 omitted marks).
        // The complement has m - delta + 1 sites including both ends.
        // d=t leaves just one mark.
        vector<bool> seen(m + 1);
        int score = 0;
        for (int d = 1; d <= t; ++d) {
            int largest = 0, total = 0;
            for (int i = 0; i < t; ++i) {
                int delta = x[i+d] - x[i];
                if (d < t) {
                    require(0 < delta && delta < m && !seen[delta], "reused cyclic distance");
                    seen[delta] = true;
                }
                total += delta;
                largest = max(largest, delta);
                if (t >= 7 && d <= 6) {
                    // Magnitudes give the same circular distances as signed phases.
                    int residue = 6 * max(delta - d*t, d*t - delta) % (4*t);
                    score += (7-d) * min(residue, 4*t - residue);
                }
            }
            require(total == d * m, "incorrect cyclic gap sum");
            if (d == 2) min_h = min(min_h, largest);
            int width = m - largest + 1;
            if (d < t)
                require(2 * t * (m - width + 1) >= 2 * d * m + t * (t - 1),
                        "cyclic width inequality");
            w.push_back(width);
            out.best[d-1] = min(out.best[d-1], width);
        }
        require(score <= 24*t*t, "seven-point score inequality");
        score_sum += score;
        score_max = max(score_max, score);
    }
    auto count = [&](int k, bool all) {
        int n = 0;
        for (const auto &p : out.widths) {
            const Points &w = p.second;
            if (w[0] - (all ? out.best[1] : w[1]) < k) ++n;
        }
        return n;
    };
    const auto &base = out.widths.at(1);
    cout << "SET " << id << ' ' << m << ' ' << t << ' ' << out.widths.size()
         << ' ' << base[0] << ' ' << base[1] << ' ' << out.best[0] << ' ' << out.best[1]
         << ' ' << count(3, false) << ' ' << count(4, false)
         << ' ' << count(3, true) << ' ' << count(4, true)
         << ' ' << score_sum << ' ' << score_max
         << ' ' << min_h << ' ' << 2*t*min_h - 4*m - t*(t-1) << '\n';
    return out;
}

// Descending U adds exactly one new interval on each iteration after U = X.
// Check both bounds in Density.adaptive for every permitted parameter tuple.
void adaptive() {
    int64_t cases = 0, total = 0;
    for (int cap = 0; cap <= 10; ++cap)
        for (int a = 0; a <= 4; ++a)
            for (int b = 1; b <= 3; ++b)
                for (int d = 0; d <= 4; ++d)
                    for (int x = 1; x + cap <= limit; ++x) {
                        int gain = 0, bad = 0;
                        for (int u = x; u >= 0; --u) {
                            if (u < x) {
                                int n = u + 1;
                                int width = min(cap, (a*opt[n]+d) / b);
                                int step = opt[n + width] - opt[n];
                                gain += step;
                                if (step >= 2) ++bad;
                            }
                            int hi = opt[x + cap], lo = opt[u];
                            int bound = (hi-lo) * (a*(hi + lo - 1) + 2*d);
                            require(2*b*gain <= bound, "adaptive sum inequality");
                            require(4*b*bad <= bound, "adaptive count inequality");
                            ++cases;
                            total += bad;
                        }
                    }
    cout << "ADAPTIVE " << cases << ' ' << total << '\n';
}

struct SurgeryCounts {
    int64_t sets = 0, deletions = 0, gap_cases = 0, robust_cases = 0;
    int64_t assignments = 0, failures = 0;
};

// Entries use indices of survivor marks. They enumerate ordered pairs of
// source sums, including repeated summands, at displacements k and 2k.
struct Relation {
    int x, y, u, v, step;
};

void check_deletion(const Points &r, int erased, int n, int k, SurgeryCounts &num,
                    bool enumerate_choices) {
    ++num.deletions;
    Points s;
    for (int x : r) if (x != erased) s.push_back(x);
    const int t = int(s.size());
    vector<Relation> pairs;
    vector<unsigned> arc(t, 0);
    unsigned reach = 0, goal = 0;
    for (int x = 0; x < t; ++x) {
        if (s[x] <= k) reach |= 1u << x;
        if (s[x] > n) goal |= 1u << x;
        for (int y = 0; y < t; ++y)
            for (int u = 0; u < t; ++u)
                for (int v = 0; v < t; ++v) {
                    int delta = s[y] + s[v] - s[x] - s[u];
                    if (delta != k && delta != 2*k) continue;
                    pairs.push_back({x, y, u, v, delta / k});
                    if (x != y && x != v && u != y && u != v)
                        arc[x] |= 1u << y;
                }
    }
    // Multi-source reachability, including zero-length paths.
    unsigned old;
    do {
        old = reach;
        for (int x = 0; x < t; ++x)
            if ((reach >> x) & 1u) reach |= arc[x];
    } while (old != reach);
    require((reach & goal) != 0, "directed path after deletion");

    for (unsigned mask = 0; enumerate_choices && mask < (1u << t); ++mask) {
        ++num.assignments;
        auto moves = [&](int i) { return (mask >> i) & 1u; };
        bool block = false;
        for (const auto &p : pairs) {
            if (!moves(p.x) || moves(p.y)) continue;
            if ((p.step == 1 && moves(p.u) == moves(p.v)) ||
                (p.step == 2 && moves(p.u) && !moves(p.v))) {
                block = true;
                break;
            }
        }
        Points shifted = s;
        for (int i = 0; i < t; ++i) if (moves(i)) shifted[i] += k;
        sort(shifted.begin(), shifted.end());
        bool fail = !linear(shifted);
        if (fail) ++num.failures;
        require(fail == block, "partition block equivalence");
        if (shifted.back() - shifted.front() < n)
            require(block, "unobstructed fitting assignment");
    }

    for (int i = 1; i < int(r.size()); ++i) {
        int c = r[i-1], g = r[i] - c;
        if (g <= k) continue;
        // Compute all one-step translations witnessed by this cut.
        set<int> represented;
        for (int x : s) if (x <= c)
            for (int y : s) if (y >= c + g)
                for (int u : s)
                    for (int v : s)
                        if ((u <= c) == (v <= c)) represented.insert(y + v - x - u);
        for (int offset : {0, n})
            for (int h = k + offset; h < g + offset; ++h) {
                ++num.gap_cases;
                require(represented.count(h) != 0, "gap representation after deletion");
            }
    }
    for (int m = n+k; 2*m+8 <= 2*n+3*int(r.size()); ++m) {
        ++num.robust_cases;
        set<int> diffs;
        for (int x : s)
            for (int u : s)
                if (u < x) diffs.insert(x-u);
        bool covered = false;
        for (int delta : diffs) if (diffs.count(m-delta)) covered = true;
        require(covered, "robust interval after deletion");
    }
}

// Enumerate all positions, including all possible first marks, with a
// positive-difference mask. The largest bit index is at most 24.
void extend(Points &r, unsigned used, int n, int k, SurgeryCounts &num) {
    const int needed = opt[n] + 2 - int(r.size());
    if (needed == 0) {
        ++num.sets;
        for (int erased : r) check_deletion(r, erased, n, k, num, true);
        return;
    }
    for (int x = r.empty() ? 1 : r.back()+1; x + needed - 1 <= n + k; ++x) {
        unsigned fresh = 0;
        for (int y : r) fresh |= 1u << (x-y);
        if (used & fresh) continue;
        r.push_back(x);
        extend(r, used | fresh, n, k, num);
        r.pop_back();
    }
}

void surgery() {
    SurgeryCounts num;
    Points r;
    for (int n = 1; n <= 20; ++n)
        for (int k = 1; k <= 10 && n+k <= 25; ++k)
            if (opt[n+k] >= opt[n] + 2) extend(r, 0, n, k, num);
    cout << "SURGERY " << num.sets << ' ' << num.deletions << ' ' << num.gap_cases
         << ' ' << num.robust_cases << ' ' << num.assignments << ' ' << num.failures << '\n';

    // Direct witness tests, with no claim of independently proving optimality.
    const Points ogr = {1,2,34,84,105,111,125,164,186,201,204,250,252,259,
                        315,319,344,357,387,431,441,457,465,476,488,493};
    require(ogr.size() == 26 && ogr.front() == 1 && ogr.back() == 493 && linear(ogr),
            "invalid 26-mark witness");
    SurgeryCounts large;
    for (int erased : ogr) check_deletion(ogr, erased, 480, 13, large, false);
    require(large.deletions == 26 && large.gap_cases > 0 && large.robust_cases > 0,
            "missing 26-mark witness checks");
    cout << "OGR26 " << large.gap_cases << ' ' << large.robust_cases << '\n';
}

bool judge(const vector<string> &v, const map<string, Orbit> &db) {
    const string &kind = v[2];
    auto arity = [&](size_t n) { require(v.size() == n + 3, "wrong arity: " + v[0]); };
    if (kind == "MOD") {
        arity(2);
        return cyclic(parse(v[4]), number(v[3]));
    }
    if (kind == "INT") {
        arity(1);
        return linear(parse(v[3]));
    }
    if (kind == "WIDTH") {
        arity(4);
        return db.at(v[3]).widths.at(number(v[4])).at(number(v[5])) == number(v[6]);
    }
    if (kind == "BEST") {
        arity(3);
        return db.at(v[3]).best.at(number(v[4])) == number(v[5]);
    }
    if (kind == "INC" || kind == "COUNT") {
        arity(3);
        const int n = number(v[3]), k = number(v[4]), val = number(v[5]);
        require(1 <= n && n <= limit && 0 <= k && k <= limit - n, "out of range");
        if (kind == "INC") return opt[n + k] - opt[n] <= val;
        int bad = 0;
        for (int j = 1; j <= n; ++j) if (opt[j + k] - opt[j] >= 2) ++bad;
        return bad == val;
    }
    throw runtime_error("unknown type: " + kind);
}

void run(const string &setsfile, const string &claimsfile) {
    visit(0, 1, 1, 0);
    cout << "F ";
    for (int n = 1; n <= limit; ++n) {
        opt[n] = max(opt[n-1], opt[n]);
        if (n > 1) cout << ',';
        cout << opt[n];
    }
    cout << '\n';
    map<string, Orbit> db;
    ifstream inputs(setsfile);
    require(inputs.good(), "cannot open sets file");
    for (string row; getline(inputs, row); ) {
        auto v = split(row, 3);
        require(v.size() == 3 && !db.count(v[0]), "bad set row");
        db.emplace(v[0], analyze(v[0], parse(v[2]), number(v[1])));
    }
    require(inputs.eof() && !db.empty(), "bad or empty sets file");
    adaptive();
    surgery();
    ifstream checks(claimsfile);
    require(checks.good(), "cannot open claims file");
    int yes = 0, no = 0;
    set<string> ids;
    for (string row; getline(checks, row); ) {
        auto v = split(row, 4);
        require(ids.insert(v[0]).second, "duplicate claim");
        bool answer = judge(v, db);
        string flag = answer ? "T" : "F";
        cout << "CLAIM " << v[0] << ' ' << flag << '\n';
        require(v[1] == flag, "wrong result on " + row);
        if (answer) ++yes;
        else ++no;
    }
    require(checks.eof() && yes > 0 && no >= 25, "inadequate claims file");
    cout << "PASS " << yes << ' ' << no << '\n';
}
} // namespace

int main(int argc, char **argv) {
    try {
        require(argc == 3, "usage: oracle_a sets.txt claims.txt");
        run(argv[1], argv[2]);
        return 0;
    } catch (const std::exception &e) {
        std::cerr << "oracle A: " << e.what() << '\n';
        return 1;
    }
}
