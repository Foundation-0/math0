// Build and search a family of girth-five graphs. No external graph data.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>
using namespace std;

namespace {
using Nine = array<unsigned,9>;
using Cut = array<int,18>;
using Graph = vector<bitset<171>>;
using Pattern = array<Nine,12>;
Pattern grid[2];
array<array<int,9>,162> across;
int inside[2][512], variant[2][512];

// x = x%3 + (x/3) u, where u^2 = -1.
int product(int x, int y) {
    int a=x%3, b=x/3, c=y%3, d=y/3;
    return (a*c+9-b*d)%3 + 3*((a*d+b*c)%3);
}
int intercept(int x, int y, int slope) {
    int p=product(x,slope);
    return (y%3+3-p%3)%3 + 3*((y/3+3-p/3)%3);
}

void prepare() {
    for (int x=0; x<9; ++x) for (int y=0; y<9; ++y)
        for (int j=0; j<9; ++j) {
            int p=x*9+y, l=81+j*9+intercept(x,y,j);
            across[p][j]=l;
            across[l][x]=p;
        }
    for (int side=0; side<2; ++side) for (int s=0; s<12; ++s) {
        Nine& g=grid[side][s];
        auto pos=[=](int i,int j) {
            int c=((1+s%2)*j+s/4)%3;
            return product(side ? 4 : 1, 3*(i%3)+c);
        };
        auto link=[&](int i,int j) {g[i]|=1u<<j; g[j]|=1u<<i;};
        for (int i=0; i<3; ++i) for (int h=1; h<=2; ++h) {
            int r=i+1+(s/2)%2;
            link(pos(i,i),pos(i,i+h));
            link(pos(r,i),pos(r+h,i));
        }
        for (int cut=0; cut<512; ++cut) {
            int degree=0;
            for (int i=0;i<9;++i) if (!(cut>>i&1))
                degree+=__builtin_popcount(g[i] & ~unsigned(cut));
            if (degree/2>inside[side][cut]) {
                inside[side][cut]=degree/2;
                variant[side][cut]=s;
            }
        }
    }
}

struct State {
    Cut cut{};
    int lost[162]{}; // number of deleted incidence neighbours
    int score=945;

    bool gone(int x) const {return (cut[x/9]>>(x%9))&1;}
    void toggle(int x) {
        int k=x/9, sign=gone(x) ? -1 : 1;
        int after=cut[k]^(1<<(x%9));
        score+=inside[k/9][after]-inside[k/9][cut[k]]-sign*(9-lost[x]);
        cut[k]=after;
        for (int v:across[x]) lost[v]+=sign;
    }
};
Cut best[163];
int record[163]{};

// An integer acceptance schedule. The comparison uses only random bits.
void search() {
    mt19937 random(723);
    array<int,162> ord;
    iota(ord.begin(),ord.end(),0);
    for (int rep=0;rep<600;++rep) {
        for (int i=161;i>0;--i) swap(ord[i],ord[random()%(i+1)]);
        State state;
        for (int t=1;t<=26;++t) {
            state.toggle(ord[t-1]);
            int n=162-t;
            auto save=[&] {
                if (state.score>record[n]) {
                    record[n]=state.score;
                    best[n]=state.cut;
                }
            };
            save();
            for (int step=0; step<16000; ++step) {
                int i=random()%t, j=t+random()%n, before=state.score;
                state.toggle(ord[i]);
                state.toggle(ord[j]);
                int cost=before-state.score;
                int bits=min(32,cost*(2+step/3200));
                if (cost<=0 || random()<(uint64_t(1)<<(32-bits))) {
                    swap(ord[i],ord[j]);
                    save();
                } else {
                    state.toggle(ord[j]);
                    state.toggle(ord[i]);
                }
            }
        }
    }
}

// Try every single insertion or deletion from each incumbent.
void refine() {
    bool changed;
    do {
        changed=false;
        for (int n=136;n<=160;++n) {
            State state;
            for (int i=0;i<162;++i) if (best[n][i/9]>>(i%9)&1) state.toggle(i);
            for (int i=0;i<162;++i) {
                int next=n+(state.gone(i)?1:-1);
                if (next<136 || next>160) continue;
                state.toggle(i);
                if (state.score>record[next]) {
                    best[next]=state.cut;
                    record[next]=state.score;
                    changed=true;
                }
                state.toggle(i);
            }
        }
    } while(changed);
}

Graph realise(int n) {
    const bool larger=n>162;
    Cut removed=larger ? Cut{} : best[n];
    Graph a(n);
    int id[162], count=0;
    for (int x=0;x<162;++x)
        id[x]=(removed[x/9]>>(x%9)&1) ? -1 : count++;
    if (count!=min(162,n)) throw logic_error("cut size");
    auto edge=[&](int x,int y) {
        if (x<0 || y<0) return;
        if (x>=n || y>=n || x==y || a[x][y]) throw logic_error("bad edge");
        a[x].set(y); a[y].set(x);
    };
    for (int i=0;i<81;++i) for (int j:across[i]) edge(id[i],id[j]);
    // One exceptional nine-vertex graph permits a fourth attachment.
    const Nine special={176,192,88,388,5,321,38,11,40};
    for (int k=0;k<18;++k) {
        int s=variant[k/9][removed[k]];
        if (larger) s=(k==0 ? 3 : k<9 ? 5 : 0);
        const Nine& pat=larger && k==9 ? special : grid[k/9][s];
        for (int i=0;i<9;++i) for (int j=0;j<i;++j)
            if (pat[i]>>j&1) edge(id[9*k+i],id[9*k+j]);
    }
    if (larger) {
        for (int u:{3,8,82,85}) edge(162,u);
        for (int i=1;i<n-162;++i) for (int j=9*i;j<9*i+9;++j)
            if (a[j].count()==11) edge(162+i,j);
        const int extra[][2]={{0,1},{1,2},{2,3},{3,4},{0,4},{0,5},
                               {5,6},{2,6},{3,7},{5,7},{4,8},{6,8}};
        for (auto& e:extra) if (162+e[1]<n) edge(162+e[0],162+e[1]);
    }
    return a;
}

void emit(int n) {
    Graph g=realise(n);
    int m=0;
    for (int i=0;i<n;++i) {
        if (g[i][i]) throw logic_error("loop");
        for (int j=i+1;j<n;++j) {
            if (g[i][j]!=g[j][i] || (g[i]&g[j]).count()+g[i][j]>1)
                throw logic_error("symmetry or short cycle");
            m+=g[i][j];
        }
    }
    if (n<162 && m!=record[n]) throw logic_error("search score");
    cout<<n<<' '<<m<<'\n';
    for (int i=0;i<n;++i) for (int j=i+1;j<n;++j)
        if (g[i][j]) cout<<i<<' '<<j<<'\n';
    if (n<162) {
        cerr<<n;
        for (int k:best[n]) cerr<<' '<<k;
        cerr<<'\n';
    }
}
}
int main() {
    prepare();
    search();
    refine();
    for (int n=137;n<=160;++n) if (n!=145) emit(n);
    for (int n=164;n<=171;++n) emit(n);
}
