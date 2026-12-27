// Rows are neighbourhoods, indexed from zero. The unused high bits stay zero.
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
struct Bits {
    uint64_t w[2]{};
    void set(int j) { w[j/64] |= uint64_t(1) << (j%64); }
    int count() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]);
    }
    int take() {
        int i = w[0] ? 0 : 1;
        int x = 64*i + __builtin_ctzll(w[i]);
        w[i] &= w[i]-1;
        return x;
    }
    Bits operator&(Bits b) const {
        return {{w[0]&b.w[0],w[1]&b.w[1]}};
    }
};
using Graph = vector<Bits>;

// For a missing edge the two tips can have any indices, even below the root.
bool copyExists(const Graph& g, Bits todo, Bits common, int depth, int tips) {
    if (!depth) return common.count() >= tips;
    while (todo.count() >= depth) {
        int x = todo.take();
        if (copyExists(g, todo & g[x], common & g[x], depth-1, tips)) return true;
    }
    return false;
}
struct Case {
    string name;
    int n;
    vector<string> targets;
};
const vector<Case> cases = {
    {"six",58,{"K6","J6"}},
    {"squareJ",25,{"C4","C4","J6"}},
    {"triangleJ",30,{"K3","K3","J5"}},
    {"squareFive",24,{"C4","C4","K5"}},
    {"squareSix",30,{"C4","C4","K6"}}
};
void verify(const Case& t, const string& path) {
    ifstream input(path,ios::binary);
    string raw((istreambuf_iterator<char>(input)),{});
    int n = t.n, k = int(t.targets.size());
    if (raw.size() != size_t(n*(n+1))) throw runtime_error("format");
    vector<Graph> colours(k,Graph(n));
    Bits all;
    auto entry = [&](int i,int j){return raw[i*(n+1)+j];};
    for (int i=0;i<n;i++) {
        all.set(i);
        if (entry(i,n)!='\n' || entry(i,i)!='.') throw runtime_error("format");
        for (int j=0;j<i;j++) {
            int c = entry(i,j)-'0';
            if (c<0 || c>=k || entry(i,j)!=entry(j,i)) throw runtime_error("format");
            colours[c][i].set(j);
            colours[c][j].set(i);
        }
    }
    for (int c=0;c<k;c++) {
        const Graph& g = colours[c];
        string h=t.targets[c];
        if (h=="C4") {
            for (int x=0;x<n;x++) for (int y=0;y<x;y++)
                if ((g[x]&g[y]).count()>1) throw runtime_error("copy");
        } else {
            int tips=h[0]=='J'?2:0;
            if (copyExists(g,all,all,h[1]-'0'-tips,tips)) throw runtime_error("copy");
        }
    }
    cout << t.name << " " << n << " OK\n";
}
int main(int argc,char** argv) {
    try {
        if (argc==1) {
            for (auto& t: cases) verify(t,"witnesses/"+t.name+".txt");
        } else if (argc==3) {
            for (auto& t: cases) if (t.name==argv[1]) {
                verify(t,argv[2]);
                return 0;
            }
            return 2;
        } else return 2;
    } catch (const exception& e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
