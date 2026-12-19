// Oracle B, screening only. All primes at most sqrt(limit) have dedicated slots.
// Above that cutoff the only candidate with such a least prime is the prime itself.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using std::int64_t;
constexpr int limit=10000000, cutoff=3162, span=32, depth=96;
constexpr int64_t unit=1000000000000LL;
static_assert(cutoff*cutoff<=limit && (cutoff+1)*(cutoff+1)>limit);
int main() {
    std::vector<int> factor(limit,0), counts(limit,0), slot(cutoff+1,0);
    std::vector<int> small, previous, large;
    for (int p=cutoff;p>=2;--p)
        for (int a=p;a<limit;a+=p) factor[a]=p;
    for (int a=2;a<limit;++a) {
        counts[a]=counts[a-1];
        if (a<=cutoff && factor[a]==a) {
            slot[a]=int(small.size());
            small.push_back(a);
            previous.push_back(0);
        }
        if (!factor[a]) {
            factor[a]=a;
            large.push_back(a);
            ++counts[a];
        }
    }
    auto price=[](int d) { return (unit-1)/d+1; };
    std::vector<int64_t> recent(span+depth);
    for (int i=1;i<span+depth;++i) recent[i]=price(i);
    std::vector<int> encountered(limit,0);
    int64_t benchmark=0;
    int refined=0;
    for (int lo=2;lo<=limit;lo+=span) {
        // Snapshot for a < lo-depth. Monotone prices still bound this old
        // part throughout the block even if a newer representative appears.
        const int edge=lo-depth;
        if (edge>1) {
            for (int a=std::max(2,edge-span);a<edge;++a)
                if (factor[a]<=cutoff) previous[slot[factor[a]]]=a;
        }
        int64_t old=edge>1 ? price(lo-1) : 0;
        for (int t : previous) if (t) old+=price(lo-t);
        for (int l=depth+1;l<lo;) {
            int r=std::min(lo,l+l/18);
            old+=(counts[lo-l]-counts[lo-r])*price(l);
            l=r;
        }
        for (int n=lo;n<lo+span && n<=limit;++n) {
            if (factor[n-1]==n-1) benchmark+=unit/(n-1);
            int64_t excess=old-benchmark;
            for (int a=n-1;a>=std::max(edge,1);--a) {
                int k=factor[a];
                if (encountered[k]==n) continue;
                encountered[k]=n;
                excess+=recent[n-a];
                if (k && k<=cutoff) { int t=previous[slot[k]]; if(t) excess-=price(lo-t); }
            }
            if (excess*2000<1916*unit) continue;
            if (++refined>10000) return 2;
            int64_t tight=price(n-1)-benchmark;
            for (int p : small) {
                if (p>=n) break;
                int a=(n-1)/p*p;
                while (factor[a]!=p) a-=p;
                tight+=price(n-a);
            }
            for (int p : large) {
                if (p>=n) break;
                tight+=price(n-p);
            }
            if (tight>excess) return 3;
            if (tight*2000>=1916*unit) std::cout<<n<<'\n';
        }
    }
    std::cerr<<"N="<<limit<<" refined="<<refined<<'\n';
}
