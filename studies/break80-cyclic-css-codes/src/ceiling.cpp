// Enumerate every tuple in the specified shift space up to unit scaling.
// Certify small logicals by finding an anticommuting operator on the other side.
#include "linear.hpp"
#include <numeric>

struct Edge {int c; vector<int> v;};
int main() {
  try {
    int C=get(1,32), r=get(1,16), w=get(1,8), m=get(1,4);
    int p=get(1,40), limit=get(0,18);
    check(C*p<=640 && r*p<=320,"size");
    bool hardware = limit==0;
    int capacity[17]{};
    if(hardware) for(int d=8;d<=16;d++)capacity[d]=get(0,C*p);
    vector<vector<Edge>> forms(2*r);
    for(auto &row:forms)for(int j=0;j<w;++j) {
        Edge e{get(0,C-1),{}};
        for(int l=0;l<m;++l) e.v.push_back(get(-100,100));
        row.push_back(e);
    }
    int size=1;
    for(int i=0;i<m;++i)size*=p;
    vector<bool> done(size);
    int reps=0;
    for(int code=0;code<size;++code) if(!done[code]) {
        ++reps;
        int a=code;
        vector<int> u(m);
        for(int i=m-1;i>=0;--i){u[i]=a%p;a/=p;}
        for(int h=1;h<p;++h) if(gcd(h,p)==1) {
            int image=0;
            for(int x:u)image=image*p+x*h%p;
            done[image]=true;
        }
        Proof obj(C*p,p,w);
        for(int t=0;t<2;++t) {
            for(int i=0;i<r;++i) {
                vector<int> shift;
                for(auto &e:forms[t*r+i]) {
                    int x=inner_product(e.v.begin(),e.v.end(),u.begin(),0);
                    shift.push_back((x%p+p)%p+e.c*p);
                }
                for(int j=0;j<p;++j) {
                    Bits mask;
                    auto& row=obj.h[t].emplace_back();
                    row.reserve(w);
                    for(int x:shift) {
                        int q=x/p*p+(x+j)%p;
                        row.push_back(q);
                        mask.set(q);
                        obj.syndrome[1-t][q].set(i*p+j);
                    }
                    check((int)mask.count()==w,"row");
                    obj.b[t].insert(mask);
                }
            }
        }
        int k=obj.n-obj.b[0].rank-obj.b[1].rank;
        if(hardware) {
            limit=7;
            while(limit<16 && capacity[limit+1]>=k)++limit;
        }
        bool ok=false;
        for(int t=0;t<2 && !ok;++t) {
            Search s(obj,t);
            for(int bound=6;bound<limit && !ok;bound+=2) ok=s.through(bound);
            if(!ok)ok=s.through(limit);
            if(!ok)continue;
            Bits v=s.found,rem=v,z;
            check(obj.b[t].reduce(rem),"span");
            z.set(rem._Find_first());
            for(int j=obj.n-1;j>=0;--j)if((obj.b[t].piv[j]&z).count()%2) z.set(j);
            check(obj.logical(v,t) && obj.logical(z,1-t) && (v&z).count()%2,"dual");
            cout<<code<<' '<<t;
            if(hardware)cout<<' '<<k;
            for(auto word:{v,z}) {
                for(int a=0;a<obj.n;a+=64) {
                    auto low=(word>>a)&Bits(~0ULL);
                    cout<<' '<<hex<<low.to_ullong()<<dec;
                }
            }
            cout<<'\n';
        }
        if(!ok) {
            cerr<<"Exception at p="<<p<<" tuple";
            for(int x:u)cerr<<" "<<x;
            cerr<<endl;
            return 2;
        }
    }
    cerr<<p<<" "<<size<<" "<<reps<<" complete"<<endl;
    return 0;
  } catch(const exception& e){cerr<<e.what()<<endl;return 1;}
}
