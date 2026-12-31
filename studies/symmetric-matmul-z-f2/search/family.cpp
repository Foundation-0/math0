// Find six-dimensional spaces in the quotient by the nine output slices.
// This enumerates a specified family, not the unrestricted tensor variety.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Bits = uint64_t;
using Basis = array<Bits,36>;
using Line = array<int,3>;
struct Point { int x,y; Bits image; };
vector<Point> points;
array<Bits,9> slices{};
map<size_t,int> histogram;
set<vector<int>> seen;
int solutions = 0;

int position(int i, int j) {
    if (i > j) swap(i,j);
    return i == 0 ? j : i == 1 ? j+2 : 5;
}
Bits outer(int x, int y) {
    Bits v = 0;
    for (int i = 0; i < 6; i++) if ((x >> i) & 1) v |= Bits(y) << (6*i);
    return v;
}
Bits project(Bits v, const Basis &e) {
    for (int k = 35; k >= 0; k--) if ((v >> k) & 1) v ^= e[k];
    return v;
}
int top(Bits v) { return 63 - __builtin_clzll(v); }

// Open addressing for the small constant dictionary.
array<int,4096> bucket{};
int slot(Bits key) {
    int k = (key * 11995408973635179863ULL) >> 52;
    while (bucket[k] && points[bucket[k]-1].image != key) k = (k+1) % 4096;
    return k;
}
int lookup(Bits key) { return bucket[slot(key)] - 1; }

void initialize() {
    Basis e{};
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
        Bits &v = slices[3*i+j];
        for (int k = 0; k < 3; k++)
            v |= outer(1 << position(i,k), 1 << position(k,j));
        Bits r = project(v,e);
        if (!r) throw runtime_error("slice dependence");
        e[top(r)] = r;
    }
    // Linear forms x on symmetric inputs with x(vv^t) = 1 twice.
    vector<int> forms;
    for (int x = 1; x < 64; x++) {
        int hits = 0;
        for (int v = 1; v < 8; v++) {
            int m = 0;
            for (int i = 0; i < 3; i++) for (int j = i; j < 3; j++)
                if ((v >> i & 1) && (v >> j & 1)) m |= 1 << position(i,j);
            hits += __builtin_parity(x & m);
        }
        if (hits == 2) forms.push_back(x);
    }
    for (int x : forms) for (int y : forms) {
        Bits r = project(outer(x,y),e);
        if (!r || lookup(r) >= 0) throw runtime_error("non-injective dictionary");
        points.push_back({x,y,r});
        bucket[slot(r)] = int(points.size());
    }
}

// Recover all nine rows of W by elimination in the original 36 coordinates.
void solve(const vector<int> &s) {
    Basis basis{}, combination{};
    array<int,15> w{};
    for (int i = 0; i < 15; i++) {
        auto p = points[s[i]];
        Bits v = outer(p.x,p.y), h = 1ULL << i;
        while (v && basis[top(v)]) {
            int j = top(v);
            v ^= basis[j];
            h ^= combination[j];
        }
        if (!v) return;
        basis[top(v)] = v;
        combination[top(v)] = h;
    }
    for (int k = 0; k < 9; k++) {
        Bits v = slices[k], h = 0;
        while (v) {
            int j = top(v);
            if (!basis[j]) return;
            v ^= basis[j];
            h ^= combination[j];
        }
        for (int i = 0; i < 15; i++) if ((h >> i) & 1) w[i] |= 1 << k;
    }
    solutions++;
    for (int i = 0; i < 15; i++) {
        auto p = points[s[i]];
        cout << p.x << ' ' << p.y << ' ' << w[i] << (i == 14 ? '\n' : ' ');
    }
}

void inspect(vector<int> ids) {
    if (ids.size() < 15) return;
    sort(ids.begin(), ids.end());
    if (!seen.insert(ids).second) return;
    histogram[ids.size()]++;
    vector<int> omit(ids.size(),1);
    fill_n(omit.begin(),15,0);
    do {
        vector<int> chosen;
        for (size_t i = 0; i < ids.size(); i++) if (!omit[i]) chosen.push_back(ids[i]);
        solve(chosen);
    } while (next_permutation(omit.begin(), omit.end()));
}
struct Used {
    Bits x = 0, y = 0;
    bool insert(Line line) {
        for (int p : line) {
            Bits a = 1ULL << points[p].x, b = 1ULL << points[p].y;
            if ((x & a) || (y & b)) return false;
            x |= a;
            y |= b;
        }
        return true;
    }
};
int main() {
    ios::sync_with_stdio(false);
    initialize();
    vector<Line> lines;
    for (int i = 0; i < int(points.size()); i++) for (int j = 0; j < i; j++) {
        int k = lookup(points[i].image ^ points[j].image);
        if (k >= 0 && k < j && Used{}.insert({i,j,k})) lines.push_back({i,j,k});
    }
    cerr << "points " << points.size() << " lines " << lines.size() << '\n';
    for (size_t i = 0; i < lines.size(); i++) for (size_t j = 0; j < i; j++) {
        Used first;
        if (!first.insert(lines[i]) || !first.insert(lines[j])) continue;
        // Two disjoint lines span four dimensions.
        array<Bits,16> space{};
        vector<int> base;
        for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) {
            Bits x = a ? points[lines[i][a-1]].image : 0;
            Bits y = b ? points[lines[j][b-1]].image : 0;
            space[4*a+b] = x ^ y;
            int f = lookup(x ^ y);
            if (f >= 0) base.push_back(f);
        }
        for (size_t k = 0; k < j; k++) {
            Used used = first;
            if (!used.insert(lines[k])) continue;
            bool overlap = false;
            for (int p : lines[k])
                if (find(space.begin(),space.end(),points[p].image) != space.end())
                    overlap = true;
            if (overlap) continue;
            auto ids = base;
            for (int p : lines[k]) for (Bits u : space) {
                int f = lookup(u ^ points[p].image);
                if (f >= 0) ids.push_back(f);
            }
            inspect(ids);
        }
    }
    for (auto [s,n] : histogram) cerr << "size " << s << " sets " << n << '\n';
    cerr << "supports " << solutions << '\n';
    return solutions == 22736 && cout ? 0 : 1;
}
