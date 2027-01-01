// Affine permutations with simultaneous insertions and cyclic tails.
#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Row = vector<uint16_t>;
using Family = vector<Row>;
void check(bool ok) { if(!ok) throw runtime_error("invalid certificate"); }
struct Field {
    int p;
    int add(int x,int y) const {
        if(p==16) return x^y;
        if(p==9) return (x%3+y%3)%3+3*((x/3+y/3)%3);
        return (x+y)%p;
    }
    int mul(int x,int y) const {
        if(p==9) return (x%3*(y%3)+9-x/3*(y/3))%3+3*((x/3*(y%3)+x%3*(y/3))%3);
        if(p!=16) return (x*y)%p;
        int z=0;
        while(y){
            if(y&1) z^=x;
            y>>=1;
            x<<=1;
            if(x&16) x^=19;
        }
        return z;
    }
    Family extend(int r) const {
        int q=p*p;
        Family rows;
        for(int a=1;a<p;++a) {
            int neg=0;
            while(neg<p && add(a,neg)) ++neg;
            check(neg<p);
            for(int b=1;b<=q;++b) {
                bool tail=b==q;
                if(tail && a>r) continue;
                Row w(q+r);
                for(int i=0;i<q;++i) {
                    int x=add(mul(a,i/p),b%q/p);
                    int y=add(add(mul(a,add(i%p,neg)),b%p),a);
                    w[i]=x*p+y;
                }
                vector<int> picks;
                for(int j=0;j<r;++j) {
                    if(tail) { w[q+j]=q+(a-1+j)%r; continue; }
                    int pick=-1;
                    for(int x=0;x<p;++x) {
                        int i=x*p+add(a,mul(j,x));
                        if(w[i]%p==add(a,mul(j+r,w[i]/p))) {
                            check(pick<0);
                            pick=i;
                        }
                    }
                    check(pick>=0);
                    picks.push_back(pick);
                }
                for(int j=0;j<int(picks.size());++j) {
                    int i=picks[j];
                    check(w[i]<q);
                    w[q+j]=w[i];
                    w[i]=q+j;
                }
                rows.push_back(move(w));
            }
        }
        return rows;
    }
};
static void verify(const Family& w,int n) {
    int m=w.size();
    for(const auto& row:w) {
        vector<bool> used(n);
        check(int(row.size())==n);
        for(auto x:row){ check(x<n && !used[x]); used[x]=true; }
    }
    // A pair must occur in at most one column bucket.
    vector<vector<uint64_t>> seen(m,vector<uint64_t>((m+63)/64));
    vector<vector<int>> group(n);
    long long hits=0;
    for(int k=0;k<n;++k){
        for(auto& bucket:group) bucket.clear();
        for(int i=0;i<m;++i){
            auto& bucket=group[w[i][k]];
            auto& bits=seen[i];
            for(int j:bucket){
                uint64_t bit=uint64_t(1)<<(j%64);
                check(!(bits[j/64]&bit));
                bits[j/64]|=bit;
            }
            hits+=bucket.size();
            bucket.push_back(i);
        }
    }
    check(hits>0);
}
int main(int argc,char **argv) try {
    check(argc==2 || (argc==3 && string(argv[1])=="--check"));
    bool read=argc==3;
    filesystem::path root(argv[argc-1]);
    bool single=read && filesystem::is_regular_file(root);
    int processed=0;
    if(!read){ filesystem::create_directories(root); check(filesystem::is_empty(root)); }
    for(int p:{9,16,19,23}) for(int r=2;r<=p/2;++r){
        if((p==9 && r!=4)||(p==16 && (r<3 || r>6))||(p==19 && (r==6 || r==7))) continue;
        int n=p*p+r, m=(p-1)*(p*p-1)+r;
        string name=to_string(n)+".pa";
        if(single && root.filename()!=name) continue;
        ++processed;
        auto rows=Field{p}.extend(r);
        check(int(rows.size())==m);
        auto file=single?root:root/name;
        string bytes;
        auto put=[&](int x){ bytes+=char(x%256); bytes+=char(x/256); };
        put(n); put(n-1); put(m);
        for(auto& row:rows) for(int x:row) put(x);
        if(read) {
            ifstream in(file,ios::binary);
            string input(bytes.size(),0);
            check(bool(in.read(input.data(),input.size())) && input==bytes && in.peek()==EOF);
        }
        verify(rows,n);
        if(!read){
            ofstream out(file,ios::binary);
            out.exceptions(ios::failbit|ios::badbit);
            out.write(bytes.data(),bytes.size()); out.close();
        }
        cout<<n<<' '<<n-1<<' '<<m<<' '<<1LL*m*(m-1)/2<<endl;
    }
    check(processed==(single?1:21));
    return 0;
} catch(const exception& e) { cerr<<e.what()<<'\n'; return 1; }
