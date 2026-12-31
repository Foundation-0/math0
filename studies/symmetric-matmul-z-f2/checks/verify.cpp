// Exact forward substitution and coordinate contraction. No external dependencies.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

struct Layer {
    vector<pair<int, int>> gates;
    vector<int> picks;
};
struct Case {
    const char *name;
    array<int, 3> sizes;
    int weight;
    bool binary;
};
using Row = array<int, 15>;
struct Circuit {
    int coeff[15][3][9]{};
    Layer layer[3];
};
void require(bool ok) {
    if (!ok) throw runtime_error("verification failed");
}
Circuit readData(const Case &k) {
    ifstream in(string("data/") + k.name + ".txt");
    Circuit t;
    for (auto &term : t.coeff) for (int s = 0; s != 3; ++s) {
        string field;
        in >> field;
        require(field.size() == (s == 2 ? 9 : 6));
        int j = 0;
        for (char c : field) {
            require(c == '0' || c == '+' || (c == '-' && !k.binary));
            term[s][j++] = (c == '+') - (c == '-');
        }
    }
    for (int i = 0; i < 3; ++i) {
        int n;
        require(bool(in >> n) && n == k.sizes[i]);
        auto &l = t.layer[i];
        l.gates.resize(n);
        for (auto &[a,b] : l.gates) require(bool(in >> a >> b));
        l.picks.resize(i < 2 ? 15 : 9);
        for (auto &v : l.picks) require(bool(in >> v));
    }
    in >> ws;
    require(in.eof());
    return t;
}
bool equivalent(const Circuit &t, int s, bool binary) {
    const auto &l = t.layer[s];
    int n = s == 2 ? 15 : 6;
    Row a[40]{};
    for (int i = 0; i < n; ++i) a[i+1][i] = 1;
    int h = n;
    for (auto [x,y] : l.gates) {
        if (x < 1 || x > h || !y || y < -h || y > h ||
            x == abs(y) || (binary && y < 0)) return false;
        ++h;
        for (int j = 0; j < n; ++j) {
            int v = a[x][j] + (y < 0 ? -a[-y][j] : a[y][j]);
            a[h][j] = binary ? v % 2 : v;
        }
    }
    int i = 0;
    for (int r : l.picks) {
        if (r < 1 || r > h) return false;
        for (int j = 0; j < n; ++j)
            if (a[r][j] != (s == 2 ? t.coeff[j][2][i] : t.coeff[i][s][j]))
                return false;
        ++i;
    }
    return true;
}
bool tensor(const Circuit &t, bool binary) {
    const int sym[3][3] = {{0,1,2},{1,3,4},{2,4,5}};
    for (int i = 0; i < 6; ++i) for (int j = 0; j < 6; ++j)
        for (int k = 0; k < 9; ++k) {
            int v = 0;
            for (const auto &p : t.coeff) v += p[0][i]*p[1][j]*p[2][k];
            for (int u = 0; u < 3; ++u)
                v -= (sym[k/3][u] == i && sym[u][k%3] == j);
            if (binary ? v % 2 : v) return false;
        }
    return true;
}
void test(Case k) {
    auto t = readData(k);
    require(tensor(t,k.binary));
    int mutations = 0, changes = 0, taps = 0, weight = 0;
    for (int s = 0; s < 3; ++s) {
        require(equivalent(t,s,k.binary));
        for (auto &p : t.coeff) {
            int active = 0;
            for (int j = 0; j < (s == 2 ? 9 : 6); ++j) {
                int &v = p[s][j], saved = v;
                active += v != 0;
                for (int w = k.binary ? 0 : -1; w <= 1; ++w) if (w != saved) {
                    v = w;
                    require(!tensor(t,k.binary) && !equivalent(t,s,k.binary));
                    ++mutations;
                }
                v = saved;
            }
            require(active > 0);
            weight += active;
        }
        auto &l = t.layer[s];
        int end = s == 2 ? 15 : 6;
        for (auto &[x,y] : l.gates) {
            for (int *v : {&x,&y}) {
                int old = *v;
                for (int q = v == &y && !k.binary ? -end : 0; q <= end+1; ++q)
                    if (q != old) {
                        *v = q;
                        require(!equivalent(t,s,k.binary));
                        ++changes;
                    }
                *v = old;
            }
            ++end;
        }
        for (auto &x : l.picks) {
            int old = x;
            for (int q = 0; q <= end+1; ++q) if (q != old) {
                x = q;
                require(!equivalent(t,s,k.binary));
                ++taps;
            }
            x = old;
        }
    }
    require(weight == k.weight);
    cout << k.name << " coordinates 324 products 15 gates "
         << k.sizes[0]+k.sizes[1]+k.sizes[2] << " nonzeros " << weight
         << " rejected " << mutations << " coefficients " << changes
         << " gate edits " << taps << " taps\n";
}
int main() {
    test({"integer",{13,13,21},115,false});
    test({"binary",{12,12,20},122,true});
    test({"published",{12,15,21},108,false});
}
