// Sparse elimination over F2 with exact left dependencies and centered lifting.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
namespace {
void need(bool ok) {
    if (!ok) throw runtime_error("bad input or inconsistent lift");
}
struct Data {
    int m,k,n,sym,r,a,b,c,side;
    vector<int> coeff;
    explicit Data(const string& path) {
        ifstream f(path);
        int field,den;
        f>>m>>k>>n>>sym>>field>>r>>den;
        need(f && m>=2 && m<=5 && k>=2 && k<=5 && n>=2 && n<=5 &&
             (!sym || (sym==1 && m==4 && k==4 && n==4)) && r>0 && r<=64 &&
             (field==0 || field==2) && den==1);
        a=sym?10:m*k; b=sym?10:k*n; c=m*n; side=a+b+c;
        need(a*b*c<=6400 && r*side<=4096);
        coeff.resize(side*r);
        for (int &v:coeff) {
            f>>v;
            need(f && v>=-32 && v<=32);
            v=(v%2+2)%2;
        }
        need((f>>ws).eof());
    }
    int index(int i,int j,int len) const {
        if (!sym) return i*len+j;
        if (i>j) swap(i,j);
        return i*(7-i)/2+j;
    }
    int target(int i,int j,int l) const {
        int ans=0;
        for (int h=0;h<k;h++) ans+=index(l/n,h,k)==i && index(h,l%n,n)==j;
        return ans;
    }
};
template<int words> struct Bits {
    array<uint64_t,words> w{};
    void set(int k){ w[k/64]|=uint64_t(1)<<(k%64); }
    bool test(int k) const { return (w[k/64]>>(k%64))&1; }
    int weight(int stop) const {
        int z=0;
        for(int i=0;i<stop;i++) z+=__builtin_popcountll(w[i]);
        return z;
    }
    void add(const Bits& y,int start,int stop) {
        for(int i=start;i<stop;i++) w[i]^=y.w[i];
    }
};
using Jac=Bits<64>;
using Selection=Bits<100>;
struct Equation {
    Jac lhs;
    int rhs=0;
    bool active=false;
};
struct Answer {
    int rank=0;
    Jac correction;
    vector<int> witness;
};
struct System {
    int n,m,nw,mw;
    vector<Equation> row;
    vector<int> cost;
    System(const Data &d,int q,bool keepSupport) :
        n(d.a*d.b*d.c),m(int(d.coeff.size())),nw((n+63)/64),mw((m+63)/64),
        row(n),cost(n) {
        for(int i=0,s=0;i<d.a;i++) for(int j=0;j<d.b;j++) for(int l=0;l<d.c;l++,s++) {
            auto &e=row[s];
            int err=d.target(i,j,l);
            for(int h=0;h<m;h+=d.side) {
                int x=h+i, y=h+d.a+j, z=h+d.a+d.b+l;
                int a=d.coeff[x],b=d.coeff[y],c=d.coeff[z];
                err-=a*b*c;
                if((b&c&1) && (!keepSupport||(a&1))) e.lhs.set(x);
                if((a&c&1) && (!keepSupport||(b&1))) e.lhs.set(y);
                if((a&b&1) && (!keepSupport||(c&1))) e.lhs.set(z);
            }
            need(err%q==0);
            e.rhs=abs(err/q)%2;
            cost[s]=e.lhs.weight(mw);
        }
    }
    Answer solve(bool track,int rounds=1) const {
        vector<int> order(n);
        iota(order.begin(),order.end(),0);
        mt19937 gen(23);
        vector<Equation> pivot(m);
        vector<Selection> source(track?m:0);
        Answer best;
        Selection dual;
        vector<Selection> left;
        left.reserve(n);
        for(int trial=0;trial<rounds;trial++) {
            if(trial) {
                vector<int> key(n);
                // After sparse starts, prefer rows involving columns of the current witness.
                Jac active;
                for(int i:best.witness)
                    for(int j=0;j<mw;j++)active.w[j]|=row[i].lhs.w[j];
                for (int i=0;i<n;i++) {
                    int outside=0;
                    for(int j=0;j<mw;j++)outside+=__builtin_popcountll(row[i].lhs.w[j]&~active.w[j]);
                    key[i]=(trial<=12?8*cost[i]+int(gen()%(1+trial%16)):
                      ((dual.test(i)?-10000:0)+outside*150+int(gen()%(50+trial%8*100))));
                }
                sort(order.begin(),order.end(),[&](int i,int j){
                    return key[i]<key[j] || (key[i]==key[j] && i<j);
                });
            }
            for(auto &p:pivot)p.active=false;
            left.clear();
            int rank=0;
            for(int s:order) {
                auto e=row[s];
                Selection used;
                if(track)used.set(s);
                int j=0;
                for(;;) {
                    while(j<mw&&!e.lhs.w[j]) j++;
                    if(j==mw) {
                        if(e.rhs) {
                            if(!track) {best.witness={-1}; return best;}
                            if(best.witness.empty()||used.weight(nw)<int(best.witness.size())) {
                                dual=used;
                                best.witness.clear();
                                for(int i=0;i<n;i++) if(used.test(i)) best.witness.push_back(i);
                            }
                        }
                        if(track && !e.rhs)left.push_back(used);
                        break;
                    }
                    int k=j*64+__builtin_ctzll(e.lhs.w[j]);
                    auto &p=pivot[k];
                    if(!p.active) {
                        p=e; p.active=true; rank++;
                        if(track)source[k]=used;
                        break;
                    }
                    e.lhs.add(p.lhs,j,mw);
                    e.rhs^=p.rhs;
                    if(track)used.add(source[k],0,nw);
                }
            }
            if(trial)need(rank==best.rank);
            best.rank=rank;
            if(!best.witness.empty()) {
                // Alternate pivot sets supply short homogeneous dependencies.
                // Add them greedily without changing the odd residual.
                int old;
                int weight=dual.weight(nw);
                do {
                    old=weight;
                    for(const auto& v:left) {
                        Selection t=dual;
                        t.add(v,0,nw);
                        int w=t.weight(nw);
                        if(w<weight || (trial>=13 && w==weight && gen()%5==0)){dual=t; weight=w;}
                    }
                } while(old>weight);
                best.witness.clear();
                for(int i=0;i<n;i++) if(dual.test(i)) best.witness.push_back(i);

                continue;
            }
            for(int k=m-1;k>=0;k--) if(pivot[k].active) {
                int bit=pivot[k].rhs;
                for(int j=k/64;j<mw;j++)
                    bit^=__builtin_parityll(pivot[k].lhs.w[j]&best.correction.w[j]);
                if(bit)best.correction.set(k);
            }
            break;
        }
        return best;
    }
};
// Test centered representatives modulo q and independent odd primes.
// A nonzero residual is impossible if the product exceeds its absolute bound.
int crt(const Data& d,int q) {
    int maxabs=0;
    for(int x:d.coeff)maxabs=max(maxabs,abs(x));
    int bound=d.k+d.r*maxabs*maxabs*maxabs;
    int prod=q;
    for(int p:{3,5,7,11,13,17,19,23}) {
        for(int i=0;i<d.a;i++) for(int j=0;j<d.b;j++) for(int l=0;l<d.c;l++) {
            int err=d.target(i,j,l);
            for(int h=0;h<d.side*d.r;h+=d.side)
                err-=(d.coeff[h+i]%p)*(d.coeff[h+d.a+j]%p)*(d.coeff[h+d.a+d.b+l]%p);
            if(err%p) return 0;
        }
        prod*=p;
        if(prod>bound) return prod;
    }
    throw runtime_error("insufficient CRT bound");
}
void output(const string& path,const vector<int>& v) {
    ofstream f(path);
    for(size_t i=0;i<v.size();i++)f<<(i?" ":"")<<v[i];
    f<<"\n";
    need(bool(f));
}
void search(string path,const string& dest) {
    Data d(path);
    string name=path.substr(path.find_last_of('/')+1);
    need(name.size()>4);
    name.resize(name.size()-4);
    string out=dest+"/lift_"+name;
    System sys(d,2,false);
    Answer a=sys.solve(true,45);
    cout<<name<<'\t'<<sys.n<<'\t'<<sys.m<<'\t'<<a.rank<<'\t'
        <<a.rank+!a.witness.empty()<<'\t'<<a.witness.size();
    if(!a.witness.empty()) {
        output(out+".rows",a.witness);
        cout<<"\t2\t0\tblocked\n";
        return;
    }
    Data orig=d;
    int best=2;
    for(bool preserve:{true,false}) {
        d=orig;
        for(int q=2;q<64;q*=2) {
            Answer step=System(d,q,preserve).solve(false);
            if(!step.witness.empty())break;
            for(int i=0;i<sys.m;i++) {
                int &x=d.coeff[i];
                if(step.correction.test(i)) x+=q;
                if(x>=q)x-=2*q;
            }
            // Check at the new precision before the CRT test.
            System check(d,2*q,preserve);
            best=max(best,2*q);
            if(int product=crt(d,2*q)) {
                output(out+".coeff",d.coeff);
                cout<<'\t'<<2*q<<'\t'<<product<<'\t'<<(preserve?"support":"free")<<"\n";
                return;
            }
        }
    }
    cout<<'\t'<<best<<"\t0\tunresolved\n";
}
}
int main(int argc,char **argv) {
    need(argc>=3);
    cout<<"seed\tequations\tvariables\trank\taugmented\tdual_weight\tmodulus\tcrt_product\tresult\n";
    for(int i=2;i<argc;i++)search(argv[i],argv[1]);
}
