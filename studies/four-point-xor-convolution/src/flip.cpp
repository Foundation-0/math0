// Reproducible walk on triples of bit masks. This is a heuristic, separate
// from the complete rank and addition bound in exact.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using T=array<unsigned,3>;
using S=vector<T>;
mt19937 gen(27126);
unsigned pick(unsigned n) { return gen()%n; }
int flips=0,plus_moves=0,reductions=0;
S seed() {
    S pair={{1,1,3},{2,2,3},{3,3,2}},s;
    for (auto x:pair) for (auto y:pair) {
        T z{};
        for (int k=0;k<3;k++) for (int i=0;i<2;i++)
            if (x[k]>>i&1) z[k]|=y[k]<<(2*i);
        s.push_back(z);
    }
    return s;
}
uint64_t tensor(const S& s) {
    uint64_t w=0;
    for (auto x:s) for (int i=0;i<4;i++) if (x[0]>>i&1)
        for (int j=0;j<4;j++) if (x[1]>>j&1) w^=uint64_t(x[2])<<(16*i+4*j);
    return w;
}
void flip(T& x,T& y,int a) {
    // x[a] == y[a]. The two new cross terms cancel.
    int b=(a+1)%3,c=(a+2)%3;
    x[b]^=y[b]; y[c]^=x[c]; ++flips;
}
void step(S& s,bool up) {
    struct Move {int i,j,k;};
    Move options[256];
    unsigned n=0;
    int m=s.size();
    for (int i=0;i<m;i++) for (int j=0;j<i;j++) {
        int shared=-1;
        for (int k=0;k<3;k++) if (s[i][k]==s[j][k]) {
            if (shared>=0) {
                int last=3-k-shared;
                s[j][last]^=s[i][last];
                s.erase(s.begin()+i);
                if (!s[j][last]) s.erase(s.begin()+j);
                ++reductions;
                return;
            }
            shared=k;
        }
        if (shared>=0) options[n++]={i,j,shared};
    }
    if (n && !up) {
        auto [i,j,k]=options[pick(n)];
        if (pick(2)) swap(i,j);
        flip(s[i],s[j],k);
    } else {
        // Plus transition: split a factor, then flip the matching terms.
        int i=pick(m),j=pick(m);
        if (i==j) return;
        for (int k=0;k<3;k++) if (s[i][k]==s[j][k]) return;
        int a=pick(3);
        T extra=s[i]; extra[a]^=s[j][a];
        s[i][a]=s[j][a];
        flip(s[i],s[j],a);
        s.push_back(extra); ++plus_moves;
    }
}
int main() {
    uint64_t target=0;
    for (int i=0;i<4;i++) for (int j=0;j<4;j++)
        target|=uint64_t(1)<<(16*i+4*j+(i^j));
    int best=9,hits=0;
    S witness;
    for (int restart=0;restart<500;restart++) {
        S s=seed();
        assert(tensor(s)==target);
        for (int j=1;j<=5000;j++) {
            step(s,s.size()<11 && j%53==0);
            if (j%256==0 || s.size()<9) assert(tensor(s)==target);
            if (s.size()>=12) break;
            if (s.size()<9) {
                assert(s.size()==8);
                ++hits; best=8; witness=s; break;
            }
        }
    }
    cout<<"seed=27126 restarts=500 flips_including_plus="<<flips<<" plus="<<plus_moves
        <<" reductions="<<reductions<<" best="<<best<<" hits="<<hits<<"\n";
    for (auto [u,v,w]:witness) cout<<u<<" "<<v<<" "<<w<<"\n";
}
