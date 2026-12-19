// Exhaustive distance-set search. Output sparse representatives and good sets;
// the other graphs have good open neighbourhoods. Vertex 0 is bit 0.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>

using U = uint64_t;
using V = unsigned __int128;
static V bit(int i) { return V(1) << i; }
static int size(V s) { return std::popcount(U(s)) + std::popcount(U(s >> 64)); }
static int first(V s) { return U(s) ? std::countr_zero(U(s)) : 64 + std::countr_zero(U(s >> 64)); }
static int cap(int n) {
    const int lower[] = {1, 3, 6, 9, 14, 18, 23, 28, 36, 40, 47, 53, 60, 67, 74};
    return int(std::upper_bound(std::begin(lower), std::end(lower), n) - std::begin(lower));
}

struct Search {
    int n, h;
    V all, nb, adj[80]{};
    std::vector<V> link;
    std::vector<int> units;
    std::vector<std::vector<U>> image;
    std::unordered_set<U> seen;
    U representatives = 0, tf = 0, bounded = 0, shortfall = 0;
    V witness = 0;
    explicit Search(int n_) : n(n_), h(cap(n)), all(bit(n)-1) {
        for (int a=1; a<n || (n==1 && a==1); ++a) if (std::gcd(a,n)==1) {
            units.push_back(a);
            std::vector<U> row(n/2);
            for (int d=1; d<=n/2; ++d) {
                int t=(a*d)%n;
                row[d-1]=U(1)<<(std::min(t,n-t)-1);
            }
            image.push_back(row);
        }
    }
    V rotate(V x, int t) const { return ((x << t) & all) | (x >> (n-t)); }
    void links(V q,V p,V x) {
        if (!(p|x)) {
            if (q) link.push_back(q);
            return;
        }
        while (p) {
            int v=first(p); V b=bit(v); p ^= b;
            links(q|b,p & adj[v],x & adj[v]);
            x |= b;
        }
    }
    bool addable(V s, int v) const {
        V local=rotate(s,(n-v)%n);
        for (V q:link) if ((q & local)==q) return false;
        return true;
    }
    bool grow(V s, int step) {
        for (int i=0; i<n && size(s)<h; ++i) {
            int v=i*step%n;
            if (!(s & bit(v)) && addable(s,v)) s|=bit(v);
        }
        if (size(s)<h) return false;
        witness=s; return true;
    }
    bool exact(V s,V p) {
        if (size(s)>=h) { witness=s; return true; }
        while (size(s)+size(p)>=h) {
            int v=first(p); V b=bit(v); p^=b;
            if (addable(s,v) && exact(s|b,p)) return true;
        }
        return false;
    }
    void inspect(U d) {
        if (seen.contains(d)) return;
        ++representatives;
        for (const auto &row:image) {
            U t=0;
            for (U z=d;z;z&=z-1) t|=row[std::countr_zero(z)];
            seen.insert(t);
        }
        nb=0;
        for (int i=1;i<=n/2;++i) if ((d>>(i-1))&1) nb|=bit(i)|bit(n-i);
        for (int i=0;i<n;++i) adj[i]=rotate(nb,i);
        bool triangle=false;
        for (V z=nb;z;z &= z-1) if (nb & adj[first(z)]) { triangle=true; break; }
        char kind='T'; witness=0;
        if (!triangle) ++tf;
        else {
            link.clear(); links(0,nb,0);
            std::sort(link.begin(),link.end(),[](V a,V b){return size(a)<size(b);});
            bool ok=false;
            for (int a:units) if (grow(nb,a) || grow(0,a)) {ok=true;break;}
            // Nonempty witnesses may be translated to contain 0.
            if (!ok) ok=exact(1,all^1);
            if (ok) {++bounded;kind='W';}
            else {++shortfall;kind='?';}
        }
        std::cout<<n<<'\t'<<d<<'\t'<<kind<<'\t'<<U(witness>>64)<<'\t'<<U(witness)<<'\n';
    }
    void enumerate(int next,int deg,U d) {
        inspect(d);
        for (int i=next;i<=n/2;++i) {
            int add=(2*i==n ? 1 : 2);
            if (deg+add<h) enumerate(i+1,deg+add,d|(U(1)<<(i-1)));
        }
    }
    void run() {
        enumerate(1,0,0);
        std::cerr<<n<<'\t'<<h<<'\t'<<(U(1)<<(n/2))<<'\t'<<seen.size()<<'\t'
                 <<representatives<<'\t'<<tf<<'\t'<<bounded<<'\t'<<shortfall<<'\n';
    }
};
int main(int argc,char**argv) {
    if (argc!=3) return 2;
    int lo=std::stoi(argv[1]),hi=std::stoi(argv[2]);
    if (lo<1 || hi>68 || lo>hi) return 2;
    for (int n=lo;n<=hi;++n) Search(n).run();
}
