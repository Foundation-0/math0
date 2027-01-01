// Reproduce the exchanges from the public length-41 seed.
// Compile with g++ -O3 -march=native -std=c++20. Run from the package root.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Code = vector<Mask>;

struct Subsets {
    int n;
    vector<int> owner;
    int p[7]{}, hits[3]{};
    explicit Subsets(int width) : n(width), owner(1 << 24) {}

    static int key(int a, int b, int c, int d) {
        return ((a * 64 + b) * 64 + c) * 64 + d;
    }
    // Associate every four-subset of a selected row to its row number.
    void insert(Mask x, int id) {
        if (popcount(x) != 7 || (x >> n)) throw runtime_error("row");
        int k = 0;
        for (; x; x &= x-1) p[k++] = countr_zero(x);
        for (int d=3; d<7; ++d) for (int c=2; c<d; ++c)
            for (int b=1; b<c; ++b) for (int a=0; a<b; ++a) {
                int &s = owner[key(p[a], p[b], p[c], p[d])];
                if (s) throw runtime_error("shared four-subset");
                s = id;
            }
    }
    void reset(const Code &seed) {
        fill(owner.begin(), owner.end(), 0);
        for (int i=0; i<int(seed.size()); ++i) insert(seed[i], i+1);
    }
    // Only the first used entries in hits belong to the current prefix.
    bool compatible(int dep, int a, int limit, int &used) {
        for (int b=0; b<dep; ++b) for (int c=0; c<b; ++c)
            for (int e=0; e<c; ++e) {
                int h=owner[key(p[e], p[c], p[b], a)];
                if (h == 0) continue;
                int j = 0;
                while (j<used && hits[j]!=h) ++j;
                if (j == used) {
                    if (used == limit) return false;
                    hits[used++] = h;
                }
            }
        return true;
    }
    void visit(const Code &seed, Code &out, int target, int limit,
               int dep=0, int first=0, Mask x=0, int used=0) {
        if (dep == target) {
            if (used!=1 || seed[hits[0]-1]!=x) out.push_back(x);
            return;
        }
        for (int a=first; a<=n-target+dep; ++a) {
            int k=used;
            if (!compatible(dep, a, limit, k)) continue;
            p[dep]=a;
            visit(seed, out, target, limit, dep+1, a+1, x | (Mask(1)<<a), k);
        }
    }
};

struct Bag {
    vector<int> values, pos;
    void add(int i) {
        pos[i]=values.size();
        values.push_back(i);
    }
    void drop(int i) {
        int k=pos[i];
        pos[values.back()]=k;
        values[k]=values.back();
        values.pop_back();
        pos[i]=-1;
    }
    int draw(mt19937 &rng) const { return values.at(rng()%values.size()); }
    bool empty() const { return values.empty(); }
};

struct Stage { int limit, seed, moves, goal; };

Code exchange(Subsets &index, const Code &initial, Stage stage) {
    index.reset(initial);
    Code words=initial;
    index.visit(initial, words, 7, stage.limit);
    int m=initial.size(), N=words.size();
    vector<vector<int>> edges(N);
    for (int i=0; i<N; ++i) for (int j=0; j<i; ++j)
        if (popcount(words[i] & words[j]) >= 4) {
            edges[i].push_back(j);
            edges[j].push_back(i);
        }
    // Buckets store the outside vertices with zero, one or two neighbours
    // in the packing. XOR retrieves the unique neighbour in bucket one.
    array<Bag,3> buckets;
    for (auto &b : buckets) b.pos.resize(N,-1);
    vector<int> degree(N), chosen(N), tabu(N), parity(N);
    for (int i=0; i<N; ++i) buckets[0].add(i);
    int size=0;
    auto change = [&](int i,int delta) {
        if (delta>0) buckets[0].drop(i);
        else buckets[0].add(i);
        chosen[i]=delta>0;
        size+=delta;
        for (int j : edges[i]) {
            int &k=degree[j];
            if (k<3) buckets[k].drop(j);
            k+=delta;
            parity[j]^=i;
            if (k<3) buckets[k].add(j);
        }
    };
    for (int i=0; i<m; ++i) change(i,1);
    mt19937 rng(stage.seed);
    Code best=initial;
    int last=0;
    for (int r=1; r<=stage.moves; ++r) {
        while (!buckets[0].empty()) change(buckets[0].draw(rng),1);
        if (size>int(best.size())) {
            best.clear();
            for (int i=0; i<N; ++i) if (chosen[i]) best.push_back(words[i]);
            last=r;
        }
        if (size<int(best.size())-1 || r-last>=10000) {
            for (int j=0; j<N; ++j) if (chosen[j]) change(j,-1);
            for (int j=0; j<m; ++j) change(j,1);
            last=r;
        } else if (!buckets[1].empty() &&
                   (size<int(best.size()) || buckets[2].empty() || rng()%100)) {
            int i=-1;
            for (int k=0; k<12; ++k) {
                i=buckets[1].draw(rng);
                if (tabu[i]<r) break;
            }
            int j=parity[i];
            change(j,-1);
            tabu[j]=r+20;
            change(i,1);
        } else if (!buckets[2].empty()) {
            int i=buckets[2].draw(rng);
            for (int j : edges[i]) if (chosen[j]) change(j,-1);
            change(i,1);
        } else break;
    }
    cerr << index.n << " seed=" << stage.seed << " graph=" << N
         << " best=" << best.size() << " goal=" << stage.goal << '\n';
    if (int(best.size())!=stage.goal) throw runtime_error("replay diverged");
    return best;
}

Code shorten(const Code &rows, int p) {
    Code result;
    const Mask low=(Mask(1)<<p)-1;
    for (Mask x : rows) if (!(x & (Mask(1)<<p)))
        result.push_back((x & low) | ((x>>(p+1))<<p));
    return result;
}

Code repair(int n, Code rows, const vector<Stage> &stages) {
    Subsets index(n);
    for (Stage step : stages) rows=exchange(index, rows, step);
    index.reset(rows);
    return rows;
}

// Return true if adding the word preserves the four-subset constraint.
bool fits(Subsets &index, Mask x) {
    int k=0;
    for (int dep=0; x; ++dep, x &= x-1) {
        int a=countr_zero(x);
        if (!index.compatible(dep, a, 0, k)) return false;
        index.p[dep]=a;
    }
    return true;
}

pair<int,int> cyclic(Subsets &index) {
    Code rows;
    index.reset(rows);
    const int n=index.n;
    const Mask end=Mask(1)<<(n-1);
    // One position fixed at zero. Retain a rotation only when it is
    // the smallest mask in its orbit and the orbit has internal distance 8.
    for (Mask z=63; z<end; ) {
        Mask x=2*z+1;
        Mask bit=z&-z, next=z+bit;
        z=next+(((next^z)>>2)/bit);
        auto rotate=[&](Mask a){return (a>>1)|((a&1)<<(n-1));};
        bool ok=true;
        for (Mask y=rotate(x); y!=x; y=rotate(y))
            if (y<x || popcount(x&y)>3) { ok=false; break; }
        // The accepted code is closed under rotation at this point.
        if (!ok || !fits(index,x)) continue;
        Mask y=x;
        do {
            rows.push_back(y);
            index.insert(y,rows.size());
            y=rotate(y);
        } while (y!=x);
    }
    int whole=rows.size();
    Code free;
    index.visit(rows,free,7,0);
    for (Mask x : free) if (fits(index,x)) {
        rows.push_back(x);
        index.insert(x,rows.size());
    }
    return {whole, int(rows.size())};
}

Code neighbours(int n, const Code &rows, bool report=false) {
    Subsets index(n);
    auto [whole, filled]=report ? cyclic(index) : pair{0,0};
    index.reset(rows);
    int zero=0, one=0;
    for (int p=0; p<n; ++p) {
        int kept=shorten(rows,p).size();
        zero=max(zero,kept);
        one=max(one,int(rows.size())-kept);
    }
    Mask changed=0;
    for (size_t i=0; i<rows.size(); ++i) for (size_t j=0; j<i; ++j)
        if (popcount(rows[i]^rows[j])==8) changed|=rows[i]^rows[j];
    // A changed coordinate witnesses a pair at distance 7 after puncture.
    // To lengthen, all extra words use the new coordinate, so the old
    // six-element parts may intersect each other in at most two places.
    Code choices;
    index.visit(rows,choices,6,0);
    mt19937 rng(912+n);
    Code longest=rows;
    for (int rep=0; rep<64; ++rep) {
        Code extra;
        for (Mask x : choices) {
            bool ok=true;
            for (Mask y : extra) if (popcount(x&y)>2) { ok=false; break; }
            if (ok) extra.push_back(x);
        }
        if (rows.size()+extra.size()>longest.size()) {
            longest=rows;
            for (Mask x : extra) longest.push_back(x|(Mask(1)<<n));
        }
        for (size_t i=choices.size(); i>1; --i) swap(choices[i-1],choices[rng()%i]);
    }
    ++index.n;
    index.reset(longest);
    if (report) cout << n << ',' << whole << ',' << filled << ',' << popcount(changed)
         << ',' << zero << ',' << one << ',' << choices.size() << ',' << longest.size() << '\n';
    return longest;
}

int main(int argc, char **argv) {
    ifstream src("data/seeds/a41.8.7.1851H");
    string header;
    getline(src,header);
    if (header!="$BASE=16") throw runtime_error("seed header");
    Code seed;
    Mask x;
    while (src >> hex >> x) seed.push_back(x);
    if (!src.eof() || seed.size()!=1851) throw runtime_error("seed size");
    array<Code,44> result;
    // Each stage specifies conflict limit, random seed, last move and size.
    result[41]=repair(41,seed,{{2,42,49387,1854}, {2,1001,2714,1856},
                              {2,1002,46525,1858}, {2,1003,3906,1861}});
    result[40]=repair(40,shorten(result[41],18),
                      {{2,131,12822,1559},{2,132,26115,1560},{2,133,8006,1561}});
    result[39]=repair(39,shorten(shorten(result[41],32),18),
                      {{2,100,1968,1303},{2,101,29441,1304},{2,104,38204,1305},
                       {2,105,411,1307},{2,106,102,1308}});
    auto base38=repair(38,shorten(result[39],10),
                       {{2,131,11758,1093},{2,132,3158,1096},{2,133,201,1098}});
    result[38]=repair(38,base38,{{3,300,1357,1099}});
    result[37]=repair(37,shorten(base38,2),
                      {{2,131,5038,920},{2,132,4329,922},{2,133,547,923},
                       {3,303,51321,924}});
    result[42]=repair(42,neighbours(41,result[41]),
                      {{2,100,6308,2176},{2,101,291,2177},{2,102,16747,2180},
                       {2,103,1447,2181}});
    result[43]=repair(43,neighbours(42,result[42]),
                      {{2,100,17540,2265},{2,101,4182,2277},{2,102,20883,2284},
                       {2,103,8780,2287},{2,104,31444,2288},{2,105,3723,2289},
                       {2,106,15616,2292},{3,305,11013,2294},{3,306,350,2295},
                       {3,307,28376,2296},{3,308,106155,2297}});
    if (argc>1 && string(argv[1])=="--explore") {
        cout << "n,cyclic,filled,punctures_at_seven,best_zero,best_one,eligible_sixes,lengthened\n";
        for (int n=37; n<=43; ++n) neighbours(n,result[n],true);
    } else {
        for (int n=37; n<=43; ++n) {
            ofstream output("replay"+to_string(n)+".txt");
            for (Mask a : result[n]) output << bitset<64>(a).to_string().substr(64-n) << '\n';
            if (!output) throw runtime_error("output");
        }
    }
}
