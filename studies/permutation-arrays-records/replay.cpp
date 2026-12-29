// Generate the affine blocks and certify the extended permutations.
#include <algorithm>
#include <utility>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Row = vector<unsigned short>;
struct Target { int p, r, previous; };
// Consecutive entries of Table 1 beginning with n=p*p+1.
// Enumerate every r with 1 <= 2r <= p in the four prime fields.
static vector<Target> improvements() {
    vector<Target> found;
    for(auto [p, lower]: vector<pair<int,vector<int>>>{
        {7,{392,350,260}},
        {11,{1452,738,744,15500,1375}},
        {13,{2366,1368,1368,29756,2402,1225}},
        {17,{5202,1746,1752,85556,5238,1770,2072,2970}}
    }) {
        for(int r=1;2*r<=p;++r) {
            int size=(p-1)*(p*p-1);
            // Supplement Theorem C prime with a=q=p and prime gap 2.
            // baseline.py also enumerates the other eligible parameters.
            int weighted=(p==11 || p==17)? (p-3)*p*(p-2):0;
            int previous=max(lower.at(r-1),weighted);
            if(size>previous) found.push_back({p,r,previous});
        }
    }
    return found;
}

static void require(bool b) { if (!b) throw runtime_error("invalid construction"); }

// The center is (0,a). Translations are indexed relative to that center.
// Search the whole input line for the unique point on the required output line.
static vector<Row> extend(int p, int r) {
    vector<Row> result;
    const int q=p*p, n=q+r;
    for(int a=1;a<p;++a) for(int b=1;b<q;++b) {
        Row w(n);
        for(int i=0;i<q;++i) {
            int x=(a*(i/p)+b/p)%p;
            int y=(a*(i%p+p-a)+b%p+a)%p;
            w[i]=x*p+y;
        }
        vector<int> picks;
        for(int j=0;j<r;++j) {
            int pick=-1;
            for(int x=0;x<p;++x) {
                int i=x*p+(a+j*x)%p;
                if(w[i]%p==(a+(j+r)*(w[i]/p))%p) {
                    require(pick<0);
                    pick=i;
                }
            }
            require(pick>=0);
            picks.push_back(pick);
        }
        for(int j=0;j<r;++j) {
            int i=picks[j];
            require(w[i]<q);
            w[q+j]=w[i];
            w[i]=q+j;
        }
        result.push_back(move(w));
    }
    return result;
}
static void verify(const vector<Row>& rows,int n) {
    for(const auto& w:rows) {
        vector<bool> occupied(n);
        require(int(w.size())==n);
        for(int x:w) { require(x<n && !occupied[x]); occupied[x]=true; }
    }
    int worst=0;
    #pragma omp parallel for schedule(dynamic,32) reduction(max:worst)
    for(int i=0;i<int(rows.size());++i) for(int j=0;j<i;++j) {
        int agreements=0;
        for(int k=0;k<n;++k) agreements+=rows[i][k]==rows[j][k];
        worst=max(worst,agreements);
    }
    require(worst==1);
}
int main(int argc,char **argv) {
    if(argc!=2) { cerr<<"provide an empty output directory\n"; return 2; }
    filesystem::path root(argv[1]);
    filesystem::create_directories(root);
    require(filesystem::is_empty(root));
    for(auto [p,r,previous]:improvements()) {
        int q=p*p,n=q+r,m=(p-1)*(q-1);
        auto rows=extend(p,r);
        require(int(rows.size())==m && m>previous && m<=5000);
        verify(rows,n);
        ofstream out;
        out.exceptions(ios::failbit|ios::badbit);
        out.open(root/(to_string(n)+".pa"),ios::binary);
        // Header and generator of the trivial group, followed by representatives.
        out<<n<<' '<<n-1<<' '<<m<<" 1 1\n";
        Row id(n);
        iota(id.begin(),id.end(),0);
        auto write=[&](const Row& w){
            for(int i=0;i<n;++i) out<<w[i]<<(i==n-1?'\n':' ');
        };
        write(id);
        for(const auto& w:rows) write(w);
        out.close();
        cout<<n<<' '<<n-1<<' '<<m<<' '<<1LL*m*(m-1)/2<<endl;
    }
}
