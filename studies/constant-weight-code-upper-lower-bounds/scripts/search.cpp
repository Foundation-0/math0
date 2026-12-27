// Run from the package root. Recreate each sorted witness from its public seed.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Code = vector<Mask>;

struct Candidates {
    int n, limit, pos[7]{}, seen[2]{};
    vector<int> owner;
    const Code &seed;
    Code all;
    static int key(int a,int b,int c,int d) {
        return ((a*64+b)*64+c)*64+d;
    }
    Candidates(int n, int limit, const Code &rows):
        n(n),limit(limit),owner(1<<24),seed(rows),all(rows) {
        for (int i=0;i<int(seed.size());++i) {
            Mask x=seed[i];
            if (popcount(x)!=7 || x>>n) throw runtime_error("seed word");
            for (int j=0;x;x&=x-1) pos[j++]=countr_zero(x);
            for (int d=3;d<7;++d) for (int c=2;c<d;++c)
                for (int b=1;b<c;++b) for (int a=0;a<b;++a) {
                    int &v=owner[key(pos[a],pos[b],pos[c],pos[d])];
                    if (v) throw runtime_error("seed intersection");
                    v=i+1;
                }
        }
        visit(0,0,0,0);
    }
    bool accept(int dep,int a,int &hits) {
        for (int b=0;b<dep;++b) for (int c=0;c<b;++c) for (int e=0;e<c;++e) {
            int v=owner[key(pos[e],pos[c],pos[b],a)];
            if (!v) continue;
            int j=0;
            while (j<hits && seen[j]!=v) ++j;
            if (j==hits) {
                if (hits==limit) return false;
                seen[hits++]=v;
            }
        }
        return true;
    }
    // Extend an increasing list of positions. Prune on the first excess conflict.
    void visit(int dep,int start,Mask x,int hits) {
        if (dep==7) {
            if (hits!=1 || x!=seed[seen[0]-1]) all.push_back(x);
            return;
        }
        for (int a=start;a<=n-7+dep;++a) {
            int next=hits;
            if (accept(dep,a,next)) {
                pos[dep]=a;
                visit(dep+1,a+1,x|(Mask(1)<<a),next);
            }
        }
    }
};

struct Bag {
    vector<int> v,pos;
    void add(int i) {pos[i]=int(v.size()); v.push_back(i);}
    void drop(int i) {
        int j=pos[i];
        pos[v.back()]=j;
        v[j]=v.back();
        v.pop_back();
        pos[i]=-1;
    }
    int draw(mt19937 &gen) const {return v.at(gen()%v.size());}
    bool empty() const {return v.empty();}
};

enum Phase { initial, improve, drift };

Code swapRows(const Code &seed,int width,int limit,int steps,int randomSeed,
              Phase phase,int stall=10000,int kick=100) {
    Candidates candidates(width,limit,seed);
    auto &x=candidates.all;
    const int m=int(seed.size()), n=int(x.size());
    if (n>50000) throw runtime_error("too many candidates");
    vector<vector<int>> edges(n);
    for (int i=0;i<n;++i) for (int j=0;j<i;++j) if (popcount(x[i]&x[j])>=4) {
        edges[i].push_back(j);
        edges[j].push_back(i);
    }
    mt19937 gen(randomSeed);
    vector<int> count(n),in(n),ban(n),parity(n),best(n);
    array<Bag,3> pool;
    Bag changes;
    for (auto &bag:pool) bag.pos.resize(n,-1);
    changes.pos.resize(n,-1);
    for (int i=0;i<n;++i) pool[0].add(i);
    int size=0;
    // Pool k contains unused words with exactly k neighbours in the code.
    // For k=1, the XOR of neighbour indices identifies the word to remove.
    auto mark=[&](int i,int delta) {
        if (delta>0) pool[0].drop(i); else pool[0].add(i);
        in[i]=(delta>0);
        size+=delta;
        if (phase!=initial) {
            if (in[i]!=best[i]) changes.add(i); else changes.drop(i);
        }
        for (int j:edges[i]) {
            int &d=count[j];
            if (d<3) pool[d].drop(j);
            d+=delta;
            parity[j]^=i;
            if (d<3) pool[d].add(j);
        }
    };
    for (int i=0;i<m;++i) mark(i,1);
    if (phase==initial) best=in;
    int high=phase==initial?m:m-1, last=0;
    for (int r=1;r<=steps;++r) {
        while (!pool[0].empty()) mark(pool[0].draw(gen),1);
        if (size>high || (phase==drift && size==high && r%500==0)) {
            high=size;
            best=in;
            changes.v.clear();
            last=r;
        }
        if (phase==initial) {
            if (size<high-1 || r-last>=stall) {
                for (int j=0;j<n;++j) if (in[j]) mark(j,-1);
                for (int j=0;j<m;++j) mark(j,1);
                last=r;
                continue;
            }
        } else if (r-last+1>stall || size<high-(phase==drift?1:2)) {
            auto restore=changes.v;
            for (int j:restore) if (!best[j]) mark(j,-1);
            for (int j:restore) if (best[j]) mark(j,1);
            last=r+1;
        }
        bool one=false;
        if (!pool[1].empty()) {
            if (phase==initial) one=size<high || pool[2].empty() || gen()%100;
            else one=pool[2].empty() || (size<high && gen()%400) || gen()%kick;
        }
        if (one) {
            int i=-1;
            for (int k=0;k<(phase==initial?12:15);++k) {
                i=pool[1].draw(gen);
                if (ban[i]<r) break;
            }
            int j=parity[i];
            mark(j,-1);
            ban[j]=r+(phase==initial?20:30);
            mark(i,1);
        } else if (!pool[2].empty()) {
            int i=pool[2].draw(gen);
            for (int j:edges[i]) if (in[j]) {
                mark(j,-1);
                if (phase!=initial) ban[j]=r+12;
            }
            mark(i,1);
        } else break;
    }
    Code result;
    for (int j=0;j<n;++j) if (best[j]) result.push_back(x[j]);
    return result;
}

Code load(int n) {
    ifstream f("data/seed"+to_string(n)+".txt");
    string header;
    if (!(f>>header) || header!="$BASE=16") throw runtime_error("header");
    Mask x;
    Code rows;
    while (f>>hex>>x) rows.push_back(x);
    if (!f.eof() || rows.empty()) throw runtime_error("seed");
    return rows;
}

Code grow(int n,const Code &rows) {
    auto x=swapRows(rows,n,0,30000,n,initial);
    for (int r=0;r<3;++r) {
        auto next=swapRows(x,n,1,100000,n,initial);
        if (next.size()==x.size()) break;
        x.swap(next);
    }
    return x;
}

void reproduce(int n,Code x) {
    for (int r=1;r<=24;++r)
        x=swapRows(x,n,2,250000,n+68*r,improve,500+2000*(r%6),30*(1+r%7));
    cout<<n<<" after first exchanges "<<x.size()<<endl;
    for (int r=1;r<=115;++r)
        x=swapRows(x,n,2,r<=90?12000:17000,n+58*r,drift,3000,100+90*(r%5));
    sort(x.begin(),x.end());
    string bytes;
    for (Mask a:x) bytes+=bitset<64>(a).to_string().substr(64-n)+"\n";
    ifstream f("data/code"+to_string(n)+".txt",ios::binary);
    string reference((istreambuf_iterator<char>(f)),{});
    if (reference!=bytes) throw runtime_error("replay mismatch at length "+to_string(n));
    cout<<n<<" reproduced "<<x.size()<<" words"<<endl;
}

int main() {
    auto c45=swapRows(load(45),45,2,300000,17,initial);
    auto c46=grow(46,c45);
    auto c47=grow(47,c46);
    reproduce(44,load(44));
    reproduce(45,c45);
    reproduce(46,c46);
    reproduce(47,c47);
    reproduce(53,swapRows(load(53),53,2,300000,17,initial));
}
