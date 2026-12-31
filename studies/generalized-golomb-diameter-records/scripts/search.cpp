// Single-threaded search for restricted difference multiplicity.
// Input: parent rows from parents.cpp. Query arguments: g n diameter seed trials.
// Each trial can be repeated from just its seed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>
using namespace std;

struct Engine {
    static constexpr int W = 320;
    int n, m, g;
    mt19937 gen;
    int a[33], count[W], tabu[W], over;
    uint8_t present[W], full[2*W];
    int pick(int limit) { return int((uint64_t(gen()) * limit) >> 32); }

    void put(int i, int x) {
        for (int j=0; j<n; ++j) if (a[j]>=0) {
            int d = abs(x-a[j]);
            if (++count[d] == g) full[W+d] = full[W-d] = 1;
            if (count[d] > g) ++over;
        }
        present[x] = 1;
        a[i] = x;
    }
    int take(int i) {
        int x = a[i];
        a[i] = -1;
        present[x] = 0;
        for (int j=0; j<n; ++j) if (a[j]>=0) {
            int d = abs(x-a[j]);
            if (count[d]-- > g) --over;
            if (count[d] < g) full[W+d] = full[W-d] = 0;
        }
        return x;
    }
    int conflict(int step) {
        int best = 100, ties = 0, idx = -1;
        for (int i=2; i<n; ++i) if (a[i]>=0) {
            int loss = 0;
            for (int j=0; j<n; ++j)
                if (a[j]>=0 && count[abs(a[i]-a[j])] > g) ++loss;
            if (!loss) continue;
            int score = 3*(tabu[a[i]]>step) - loss + pick(3);
            if (score < best) { best=score; ties=1; idx=i; }
            else if (score == best && !pick(++ties)) idx=i;
        }
        return idx;
    }
    // Translating the two-sided saturation indicator by each old mark
    // computes a lower bound on the insertion penalty for every vacancy.
    int replacement(int old, int step) {
        alignas(64) uint8_t cost[W] = {};
        for (int j=0; j<n; ++j) if (a[j]>=0) {
            const uint8_t *row = full + W - a[j];
            for (int x=0; x<=m; ++x) cost[x] += row[x];
        }
        int best=100, ties=0, out=-1;
        for (int x=1; x<m; ++x) {
            if (x==old || present[x] || cost[x]>best) continue;
            int s=cost[x];
            if (tabu[x]>step && s+over>0) continue;
            // A midpoint adds two copies of one gap at once.
            for (int j=0; j<n; ++j) {
                int y=a[j];
                if (y>=0 && y<x && 2*x-y<=m && present[2*x-y] && count[x-y]==g-1) ++s;
            }
            if (s < best) { best=s; ties=1; out=x; }
            else if (s == best && !pick(++ties)) out=x;
        }
        return out;
    }
    // Exact completion of a fixed partial ruler. The bitmap records all
    // insertions that respect the remaining capacities at this node.
    bool fill(int *holes, int k, int low) {
        if (!k) return true;
        array<uint64_t,W/64> choices{};
        int left=0;
        for (int x=low; x<m; ++x) if (!present[x]) {
            bool ok=true;
            for (int j=0; j<n; ++j) if (a[j]>=0) {
                int d=abs(x-a[j]);
                if (full[W+d] || (a[j]<x && x+d<=m && present[x+d] && count[d]==g-1)) {
                    ok=false; break;
                }
            }
            if (ok) { choices[x/64] |= uint64_t(1)<<(x%64); ++left; }
        }
        for (int t=0; t<W/64; ++t) {
            auto bits=choices[t];
            while (bits) {
                if (left--<k) return false;
                int x=64*t+__builtin_ctzll(bits);
                bits &= bits-1;
                put(*holes,x);
                if (fill(holes+1,k-1,x+1)) return true;
                take(*holes);
            }
        }
        return false;
    }
    bool repair(int step) {
        int holes[5], old[5], k=0, depth=3+pick(3);
        while (k<depth) {
            int i=over ? conflict(step) : 2+pick(n-2);
            if (i<0) break;
            if (a[i]<0) continue;
            holes[k]=i; old[k]=take(i); ++k;
        }
        if (!over && fill(holes,k,1)) return true;
        while (k) { --k; put(holes[k],old[k]); }
        return false;
    }
    bool trial(uint32_t seed, const vector<int> &base) {
        gen.seed(seed);
        fill_n(a,n,-1); fill_n(count,W,0); fill_n(tabu,W,0);
        fill_n(present,W,0); fill_n(full,2*W,0); over=0;
        put(0,0); put(1,m);
        int mode=pick(5);
        for (int i=2; i<n; ++i) {
            int x = -1;
            if (!mode) {
                // Keep either the left or the right gap pattern of each half.
                int t = base[i-1];
                x = 2*t<base.back() ? t : t + m - base.back();
            }
            if (mode==1) x = (base[i-1]*m + base.back()/2) / base.back();
            while (x<0 || x>m || present[x]) {
                x=pick(m+1);
                if (!pick(4)) x=pick(2) ? x/3 : m-x/3;
            }
            put(i,x);
        }
        for (int step=1; step<=720 && over; ++step) {
            if (over<=3 && step%11==0 && repair(step)) return true;
            int i=conflict(step);
            if (i<0) return false;
            int y=take(i);
            int z=replacement(y,step);
            if (z<0) return false;
            tabu[y]=step+5+pick(9);
            put(i,z);
        }
        return over==0;
    }
};

int main(int argc, char **argv) {
    if (argc!=6) { cerr<<"usage: search g n diameter seed trials < parents.txt\n"; return 2; }
    Engine e;
    e.g=stoi(argv[1]); e.n=stoi(argv[2]); e.m=stoi(argv[3]);
    uint32_t seed=stoul(argv[4]);
    int tries=stoi(argv[5]);
    if (e.n<19 || e.n>32 || e.g<2 || e.g>3 || e.m<e.n-1 || e.m>=Engine::W || tries<1) return 2;
    vector<int> base;
    int g,n,d,q,h,u; char family;
    while (cin>>g>>n>>d>>family>>q>>h>>u) {
        if (n<1 || n>124 || d<1 || d>20000) return 2;
        vector<int> row(n);
        for (int &x:row) if (!(cin>>x) || x<0 || x>d) return 2;
        if (row.front()!=0 || row.back()!=d || !is_sorted(row.begin(),row.end())) return 2;
        if (g==e.g && n==e.n) { base=row; break; }
    }
    if (base.empty()) return 2;
    for (int t=0; t<tries; ++t,++seed) if (e.trial(seed,base)) {
        sort(e.a,e.a+e.n);
        cout<<e.g<<" "<<e.n<<" "<<e.m<<" "<<seed;
        for (int i=0; i<e.n; ++i) cout<<" "<<e.a[i];
        cout<<'\n';
        return 0;
    }
    return 1;
}
