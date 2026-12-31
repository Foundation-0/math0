// Random local search. Coordinates in a vector occupy separate bytes.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Vec = array<int8_t,8>;
using Term = array<Vec,3>;
bool binary;
mt19937 gen(4748);
bool add(Vec &out, const Vec &a, const Vec &b, int s) {
    for(int i=0;i<8;++i) {
        int t=a[i]+s*b[i];
        if(binary) t &= 1;
        if(t>1 || t< -1) return false;
        out[i]=t;
    }
    return true;
}
int match(const Vec &a,const Vec &b) {
    if(a==b) return 1;
    if(binary) return 0;
    for(int i=0;i<8;i++) if(a[i]!=-b[i]) return 0;
    return -1;
}
int main(int argc,char** argv) {
    if(argc!=5) return 2;
    gen.seed(stoi(argv[4]));
    binary=stoi(argv[1])==2;
    vector<Term> best(32);
    for(auto &t:best) for(auto &v:t) for(auto &x:v) {
        int y;
        if(!(cin>>y)) return 3;
        x=binary ? y&1 : y;
    }
    auto pool=best;
    int rounds=stoi(argv[2]);
    for(int step=0;step<rounds;++step) {
        if(step%20000==0) pool=best;
        int n=pool.size(), i=gen()%n, j=gen()%n;
        if(i==j) continue;
        int h=gen()%3;
        int u=(h+1+gen()%2)%3, v=3-u-h;
        Term a=pool[i],b=pool[j];
        int s=(gen()%2)?1:-1;
        int f=match(a[h],b[h]);
        if(!f) {
            if(n>=int(best.size())+2 || gen()%800) continue;
            Term c=a;
            if(!add(c[h],a[h],b[h],-1)) continue;
            a[h]=b[h];
            pool.push_back(c);
            f=1;
        }
        // a_u += s b_u, b_v -= s f a_v
        Term orig=a;
        if(!add(a[u],a[u],b[u],s)||!add(b[v],b[v],a[v],-s*f)) {
            pool[i]=orig;
            continue;
        }
        pool[i]=a; pool[j]=b;
        if(a[u]==Vec{} || b[v]==Vec{}) {
            if(b[v]==Vec{}) pool.erase(pool.begin()+j);
            if(a[u]==Vec{}) pool.erase(pool.begin()+i-(b[v]==Vec{}&&j<i));
            if(pool.size()<best.size()) {
                best=pool;
                cout<<step<<" "<<best.size()<<endl;
                ofstream file(argv[3]);
                for(auto &t:best) {
                    for(auto &w:t) for(auto x:w) file<<int(x)<<' ';
                    file<<'\n';
                }
            }
        }
    }
}
