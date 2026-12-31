// Deterministic exact compression, PAF matching and orbit lifting for binary Legendre pairs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using V = vector<int>;
using VV = vector<V>;
using U = uint64_t;
struct Record {
    U key;
    array<int8_t, 24> a;
};
static U mix(U z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static VV orbits(int n, int g, bool reflect=false) {
    VV o;
    V seen(n);
    for (int i=0; i<n; ++i) if (!seen[i]) {
        V v;
        for(int k=i; !seen[k]; k=k*g%n) {
            v.push_back(k); seen[k]=1;
            if(reflect && !seen[(n-k)%n]){
                v.push_back(n-k); seen[n-k]=1;
            }
        }
        o.push_back(v);
    }
    return o;
}
struct Run {
    int n,d,g,m,t,limit;
    VV base,col;
    V shifts, values, target;
    VV groups, weights, allowed;
    vector<Record> rows;
    Record cur{};
    U solutions=0, lifted=0, tested=0, joins=0;
    int translation=0, dumps=0;
    Run(int n,int d,int g,int limit):n(n),d(d),g(g),m(n/d),t(2*n+2-2*m),limit(limit),
        base(orbits(n,g)),col(orbits(d,g)),values(2*d),groups(col.size()),weights(col.size()),allowed(col.size()) {
        if(n%d || gcd(n,g)!=1 || col.size()>cur.a.size() || n>199 || d<3)
            throw invalid_argument("bad configuration");
        for(auto &orbit: orbits(d,g,true)){
            int i=orbit.front();
            shifts.push_back(i); target.push_back(i?-2*m:t);
        }
        for(int i=0;i<(int)col.size();++i){
            V sums={0};
            for(int j=0;j<(int)base.size();++j){
                int a=0;
                for(int x:base[j]) a+=(x%d==col[i][0]);
                if(!a) continue;
                groups[i].push_back(j); weights[i].push_back(a);
                V ns;
                for(int b:sums) { ns.push_back(b-a); ns.push_back(b+a); }
                sort(ns.begin(),ns.end());
                ns.erase(unique(ns.begin(),ns.end()),ns.end());
                sums=ns;
            }
            allowed[i]=sums;
        }
        // Independent cyclic shifts are legal only when their lifts commute with g.
        translation=(g-1)%d==0 && gcd(d,m)==1;
    }
    U key(const V& a) const {
        U h=0;
        for(int i=0;i<(int)a.size();++i) h+=mix(i+1)*a[i];
        return h;
    }
    U pafkey() const {
        U h=0;
        for(int i=0;i<(int)shifts.size();++i) {
            int s=shifts[i];
            int r=inner_product(values.begin(),values.begin()+d,values.begin()+s,0);
            h+=mix(i+1)*r;
        }
        return h;
    }
    bool canonical() const {
        if(!translation) return true;
        for(int j=1;j<d;++j)
            if(lexicographical_compare(values.begin()+j,values.begin()+j+d,
                                       values.begin(),values.begin()+d))return false;
        return true;
    }
    void enumerate(int i,int left,int sum,int norm) {
        if(i==(int)col.size()){
            if(sum!=1 || !canonical())return;
            cur.key=pafkey(); rows.push_back(cur); return;
        }
        int k=col[i].size();
        left-=k;
        for(int v:allowed[i]){
            int rem=1-sum-k*v, e=norm+k*v*v;
            if(translation && i && v<values[0]) continue;
            if(abs(rem)>left*m || e+left>t-d || rem*rem>left*(t-d-e)) continue;
            cur.a[i]=v;
            for(int j:col[i]) values[j]=values[j+d]=v;
            enumerate(i+1,left,sum+k*v,e);
        }
    }
    V expand(const Record& r) const {
        V a(d);
        for(int i=0;i<(int)col.size();++i) for(int j:col[i])a[j]=r.a[i];
        return a;
    }
    static V paf(const V& x) {
        int n=x.size();
        V p(n/2+1), y(2*n);
        copy(x.begin(),x.end(),y.begin());
        copy(x.begin(),x.end(),y.begin()+n);
        for(int i=0;i<=n/2;++i) p[i]=inner_product(x.begin(),x.end(),y.begin()+i,0);
        return p;
    }
    static void emit(const char *name,const V& a,const V& b) {
        cout << name;
        for(auto& v:{a,b}) for(int x:v)cout<<" "<<x;
        cout<<'\n';
    }
    // Enumerate lifts only for small jobs. Larger joins seed the local search separately.
    VV lift(const V& c) const {
        VV xs(1, V(n));
        for(int i=0;i<(int)col.size();++i){
            int count=groups[i].size();
            if(count>20) return {};
            V masks;
            for(int mask=0;mask<(1<<count);++mask){
                int s=0;
                for(int b=0;b<count;++b)s+=weights[i][b]*((mask>>b&1)?1:-1);
                if(s==c[col[i][0]]) masks.push_back(mask);
            }
            if(xs.size()*masks.size()>(size_t)limit)return {};
            VV ys;
            for(auto &x:xs) for(int mask:masks) {
                V z=x;
                for(int b=0;b<count;++b) for(int j:base[groups[i][b]]) z[j]=(mask>>b&1)?1:-1;
                ys.push_back(move(z));
            }
            xs=move(ys);
        }
        return xs;
    }
    void join(const Record& ar,const Record& br) {
        V a=expand(ar), b=expand(br);
        V pa=paf(a),pb=paf(b);
        for(int s=0;s<=d/2;++s) if(pa[s]+pb[s]!=(s?-2*m:t))return;
        ++joins;
        if(dumps<2){ emit("seed",a,b); ++dumps; }
        if(!limit || solutions) return;
        auto x=lift(a),y=lift(b);
        if(x.empty() || y.empty())return;
        ++lifted;
        tested+=x.size()+y.size();
        vector<pair<V,int>> dict;
        for(int i=0;i<(int)x.size();++i) dict.emplace_back(paf(x[i]),i);
        sort(dict.begin(),dict.end());
        for(const auto &z:y){
            V p=paf(z);
            for(int s=1;s<(int)p.size();++s)p[s]=-2-p[s];
            auto it=lower_bound(dict.begin(),dict.end(),make_pair(p,-1));
            if(it!=dict.end() && it->first==p){
                emit("LP",x[it->second],z); ++solutions;
                return;
            }
        }
    }
    void run() {
        cout<<"case "<<n<<" "<<d<<" "<<g<<" "<<limit<<endl;
        enumerate(0,d,0,0);
        sort(rows.begin(),rows.end(),[](const Record&a,const Record&b){return a.key<b.key;});
        U z=key(target);
        // The linear hash is over Z/(2^64), so two monotone intervals suffice.
        size_t split=upper_bound(rows.begin(),rows.end(),z,
            [](U x,const Record&r){return x<r.key;})-rows.begin();
        for(auto part:{make_pair(size_t{0},split),make_pair(split,rows.size())}){
            size_t j=part.second;
            for(size_t i=part.first;i<part.second;++i){
                U wanted=z-rows[i].key;
                if(wanted<rows[i].key)break;
                while(j>part.first && rows[j-1].key>wanted)--j;
                for(size_t k=j;k>i && rows[k-1].key==wanted;--k) join(rows[i],rows[k-1]);
            }
        }
        cout<<"counts "<<rows.size()<<" "<<joins<<" "<<lifted<<" "<<tested<<" "<<solutions<<endl;
    }
};
int main() {
    int n,d,g,k;
    while(cin>>n>>d>>g>>k)Run(n,d,g,k).run();
}
