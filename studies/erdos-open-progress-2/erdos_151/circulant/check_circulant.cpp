// Reads decompressed certificate rows on stdin. Does not use the search code.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using Word=uint64_t;
using Set=std::bitset<70>;
using std::vector;
void require(bool condition,const char* message) {
    if (!condition) throw std::runtime_error(message);
}
int upperH(int n) {
    const int endpoints[]={2,5,8,13,17,22,27,35,39,46,52,59,66,73};
    return 1+int(std::lower_bound(std::begin(endpoints),std::end(endpoints),n)-std::begin(endpoints));
}
Word choose(int n,int r) {
    if (r>n || r<0) return 0;
    Word ans=1;
    for (int j=0;j<r;++j) ans=ans*(n-j)/(j+1);
    return ans;
}
struct Check {
    int n, h;
    vector<int> units;
    std::unordered_set<Word> covered;
    Word tf=0,w=0;
    std::array<Set,68> adj;
    explicit Check(int n_):n(n_),h(upperH(n_)) {
        for (int i=1;i<=n;++i) if (std::gcd(n,i)==1) units.push_back(i);
    }
    // Visit cliques in strictly increasing order within W. Their set of
    // common neighbours is maintained over the WHOLE cyclic group.
    void extend(const vector<int>& nodes,int start,int depth,Set common) {
        for (int i=start;i<int(nodes.size());++i) {
            int v=nodes[i];
            if (!common[v]) continue;
            Set next=common&adj[v];
            require(depth==0 || next.any(),"globally maximal clique in witness");
            extend(nodes,i+1,depth+1,next);
        }
    }
    void row(Word d,char kind,Word high,Word low) {
        require((d>>(n/2))==0 && !covered.contains(d),"invalid/duplicate orbit");
        vector<int> steps;
        for (int i=1;i<=n/2;++i) if ((d>>(i-1))&1) steps.push_back(i);
        for (int a:units) {
            Word code=0;
            for (int i:steps) {
                int j=a*i%n;
                code|=Word(1)<<(std::min(j,n-j)-1);
            }
            covered.insert(code);
        }
        Set nb;
        for (int i:steps) { nb.set(i); nb.set(n-i); }
        require(int(nb.count())<h,"not sparse");
        if (kind=='T') {
            require(!high && !low,"invalid triangle-free row");
            for (int u=1;u<n;++u) if (nb[u]) {
                for (int i:steps) require(!nb[(u+i)%n] && !nb[(u+n-i)%n],"triangle in T row");
            }
            ++tf;
        } else {
            require(kind=='W',"missing certificate");
            vector<int> nodes;
            for (int i=0;i<128;++i) if (((i<64?low:high)>>(i%64))&1) {
                require(i<n,"witness out of range");
                nodes.push_back(i); adj[i].reset();
                for (int j:steps) { adj[i].set((i+j)%n); adj[i].set((i+n-j)%n); }
            }
            require(int(nodes.size())>=h,"short witness");
            Set all;
            for (int i=0;i<n;++i) all.set(i);
            extend(nodes,0,0,all); ++w;
        }
    }
    void finish() const {
        Word sparse=0,total=Word(1)<<(n/2);
        for (int middle=0;middle<=(n%2==0);++middle)
            for (int i=0;2*i+middle<h;++i) sparse+=choose((n-1)/2,i);
        require(covered.size()==sparse,"incomplete orbit coverage");
        std::cout<<n<<'\t'<<h<<'\t'<<total<<'\t'<<sparse<<'\t'<<tf+w<<'\t'<<tf<<'\t'<<w<<"\t0\n";
    }
};
int main() {
    try {
        int n=1,input;
        Check c(n);
        while (std::cin>>input) {
            if (input!=n) {
                require(input==n+1 && input<=68,"order missing");
                c.finish(); c=Check(++n);
            }
            Word d,high,low; char k;
            require(bool(std::cin>>d>>k>>high>>low),"truncated certificate row");
            c.row(d,k,high,low);
        }
        require(n==68 && std::cin.eof(),"incomplete stream"); c.finish();
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n'; return 1;
    }
}
