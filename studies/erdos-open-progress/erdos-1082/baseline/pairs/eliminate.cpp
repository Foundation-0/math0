// Oracle 2. Work with distances only, never construct coordinates.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using namespace std;
using Z = int64_t;
using Palette = bitset<256>;
static Z rad;
struct K {
    Z a, b;
    friend K operator+(K x, K y) { return {x.a+y.a,x.b+y.b}; }
    friend K operator-(K x, K y) { return {x.a-y.a,x.b-y.b}; }
    friend K operator*(K x, K y) { return {x.a*y.a+rad*x.b*y.b,x.a*y.b+x.b*y.a}; }
    friend K operator*(Z c, K x) { return {c*x.a,c*x.b}; }
    bool operator==(const K &) const = default;
    Z norm() const { return a*a-rad*b*b; }
    int sign() const {
        if (a==0) return (b>0)-(b<0);
        if (b==0) return (a>0)-(a<0);
        if (b>0) return a>0 || norm()<0 ? 1 : -1;
        return a<0 || norm()<0 ? -1 : 1;
    }
    bool operator<(K z) const { return (*this-z).sign()<0; }
};
K sq(K x) { return x*x; }

Z sqcheck(Z n) {
    if (n<0) return -1;
    if (n==0) return 0;
    Z y = Z(1) << ((bit_width(uint64_t(n))+1)/2);
    for (;;) {
        Z nxt=(n/y+y)/2;
        if (nxt>=y) return n==y*y ? y : -1;
        y=nxt;
    }
}
bool compatible(K z) {
    // z is positive in the real embedding. If z is nonrational,
    // one of the traces of a hypothetical square root must be nonzero.
    if (!z.b) return sqcheck(z.a)>=0 || (z.a%rad==0 && sqcheck(z.a/rad)>=0);
    Z y=sqcheck(z.norm());
    return y>=0 && (sqcheck(2*(z.a+y))>0 || sqcheck(2*(z.a-y))>0);
}
Z parity_key(Z n) {
    Z mode=n<0 ? -1:1;
    if (n==0) throw logic_error("zero norm");
    n*=mode;
    for (Z f=2;f*f<=n;++f)
        while (n%f==0) {
            n/=f;
            if (mode%f==0) mode/=f;
            else mode*=f;
        }
    return mode*n;
}
struct Site {
    int u,v,r,orientation;
    K area,initial;
    Palette labels() const {
        Palette p; p.set(u).set(v);
        if (r>=0) p.set(r);
        return p;
    }
};
struct Graph {
    vector<vector<Palette>> needed;
    bool solve(vector<pair<int,Palette>> left, int target, Palette used) const {
        if (!target) return true;
        while (int(left.size())>=target) {
            auto [i,c]=left.back(); left.pop_back();
            Palette next=used|c;
            if (next.count()>11) continue;
            vector<pair<int,Palette>> ok;
            for (const auto &[j,other]:left) {
                if (needed[i][j].none()) continue;
                Palette p=other|needed[i][j];
                if ((p|next).count()<=11) ok.emplace_back(j,p);
            }
            if (solve(move(ok),target-1,next)) return true;
        }
        return false;
    }
};
array<int,4> examine(const vector<K> &s, bool paired, bool rational, int count=20) {
    int last=int(s.size())-1;
    K D=s.back();
    int need=(count-2)/(1+paired);
    map<Z,vector<Site>> bins;
    vector<K> products;
    for (K d:s) products.push_back(d*D);
    for (int i=0;i<=last;++i) for (int j=0;j<=last;++j) {
        K u=s[i], v=s[j];
        K area=2*(products[i]+products[j]+u*v)-sq(D)-sq(u)-sq(v);
        if (area.sign()<1) continue;
        int flip=-1;
        if (paired) {
            auto a=lower_bound(products.begin(),products.end(),area);
            if (a==products.end() || !(*a==area)) continue;
            flip=int(a-products.begin());
        }
        auto& b=bins[parity_key(rational ? area.a : area.norm())];
        b.push_back({i,j,flip,1,area,D+u-v});
        if (!paired) b.push_back({i,j,flip,-1,area,D+u-v});
    }
    array<int,4> out{};
    for (auto &[key,data]: bins) {
        if (int(data.size())<need) continue;
        vector<vector<Site>> parts;
        for (const Site &pt: data) {
            auto it=parts.begin();
            while (it!=parts.end() && !compatible(it->front().area*pt.area)) ++it;
            if (it==parts.end()) parts.push_back({pt});
            else it->push_back(pt);
        }
        for (const auto &v:parts) {
            const int n=int(v.size());
            if (n<need) continue;
            ++out[0];
            out[2]=max(out[2],n);
            Graph g{vector(n,vector<Palette>(n))};
            vector<int> deg(n);
            for (int i=0;i<n;++i) for (int j=i+1;j<n;++j) {
                const Site &p=v[i], &q=v[j];
                int orient=paired ? 0 : p.orientation*q.orientation;
                if (paired && p.initial==q.initial) continue;
                if (orient>=0 && (sq(p.initial)*q.area==sq(q.initial)*p.area ||
                    sq(2*D-p.initial)*q.area==sq(2*D-q.initial)*p.area)) continue;
                K sum=sq(p.initial-q.initial)+p.area+q.area;
                K disc=4*(p.area*q.area);
                Palette c;
                for (int r=0;r<=last;++r) {
                    K b=sum-4*products[r];
                    if (sq(b)==disc && (!orient || b.sign()==orient)) c.set(r);
                }
                if (c.count()!=(paired ? 2U : 1U)) continue;
                ++out[1]; ++deg[i]; ++deg[j];
                g.needed[i][j]=g.needed[j][i]=c;
            }
            vector<pair<int,Palette>> stack;
            for (int i=0;i<n;++i)
                if (deg[i]>=need-1) stack.emplace_back(i,v[i].labels());
            sort(stack.begin(),stack.end(),[&deg](const auto &a,const auto &b){
                return deg[a.first]>deg[b.first]; });
            if (g.solve(move(stack),need,Palette().set(last))) ++out[3];
        }
    }
    return out;
}
void check(int field,int H,int R,int paired) {
    rad=field;
    vector<K> all;
    for (int b=-R;b<=R;++b)
        for (int a=H;a>=-H;--a)
            if (K{a,b}.sign()>0) all.push_back({a,b});
    sort(all.begin(),all.end());
    vector<K> sub;
    cout << '[' << field << ',' << H << ',' << R << ',' << paired << ",[";
    for (K L:all) {
        if (!sub.empty()) cout << ',';
        sub.push_back(L);
        auto result=examine(sub,paired,R==0);
        if (result[3]) throw logic_error("possible clique");
        cout << '[' << L.a << ',' << L.b;
        for (int x:result) cout << ',' << x;
        cout << ']';
    }
    cout << "]]" << endl;
}
int main() {
    int neg=0, pos=0;
    for (int n:{4,6,8,10}) {
        rad=n==10 ? 5 : 2;
        vector<K> v;
        if (n==4) v={{1,0},{2,0}};
        if (n==6) v={{1,0},{3,0},{4,0}};
        if (n==8) v={{2,-1},{2,1},{2,0},{4,0}};
        if (n==10) v={{3,1},{3,-1},{5,1},{5,-1},{8,0}};
        sort(v.begin(),v.end());
        for (bool reflect:{true,false}) {
            if (!examine(v,reflect,n<8,n)[3]) throw logic_error("lost positive");
            ++pos;
            if (examine(v,reflect,n<8,n+2)[3]) throw logic_error("overfull");
            ++neg;
            for (int j=0;j+1<int(v.size());++j) {
                auto z=v; z.erase(z.begin()+j);
                if (examine(z,reflect,n<8,n)[3]) throw logic_error("missed deletion");
                ++neg;
            }
        }
    }
    Graph complete{vector(9,vector<Palette>(9,Palette(1)))};
    vector<pair<int,Palette>> test;
    for (int i=8;i>=0;--i) test.emplace_back(i,1);
    if (!complete.solve(test,9,2047)) throw logic_error("cutoff too low");
    ++pos;
    for (int i=0;i<9;++i) for (int j=i+1;j<9;++j) {
        complete.needed[i][j]=complete.needed[j][i]=2048;
        if (complete.solve(test,9,2047)) throw logic_error("cutoff too high");
        ++neg;
        complete.needed[i][j]=complete.needed[j][i]=1;
    }
    if (pos!=9 || neg!=64) throw logic_error("control totals");

    check(2,48,0,0);
    check(2,6,6,0);
    check(3,6,6,0);
    check(5,6,6,0);
    check(2,10,10,1);
    check(3,10,10,1);
    check(5,10,10,1);
}
