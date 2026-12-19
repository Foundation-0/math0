// Deterministic, integer-only Algorithm X. No external solver.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
using Count = std::uint64_t;
constexpr int P = 17;
constexpr Mask ring = (Mask{1} << P) - 1;

struct ExactCover {
    struct Node { int l, r, u, d, col, row; };
    std::vector<Node> v;
    std::vector<int> size, path, best;
    Count nodes = 0, limit;
    bool cut = false;
    ExactCover(int n, Count budget) : size(n+1), limit(budget) {
        for (int i = 0; i <= n; ++i)
            v.push_back({i ? i-1 : n, i == n ? 0 : i+1, i, i, i, -1});
    }
    void add(int row, const std::vector<int>& cols) {
        int start = static_cast<int>(v.size());
        for (int c : cols) {
            int x = static_cast<int>(v.size()), u = v[c].u;
            v.push_back({x-1,x+1,u,c,c,row});
            v[u].d = x; v[c].u = x; ++size[c];
        }
        v[start].l = static_cast<int>(v.size())-1; v.back().r = start;
    }
    void cover(int c) {
        v[v[c].r].l = v[c].l; v[v[c].l].r = v[c].r;
        for (int i=v[c].d; i!=c; i=v[i].d)
            for (int j=v[i].r; j!=i; j=v[j].r) {
                v[v[j].u].d=v[j].d; v[v[j].d].u=v[j].u; --size[v[j].col];
            }
    }
    void uncover(int c) {
        for (int i=v[c].u; i!=c; i=v[i].u)
            for (int j=v[i].l; j!=i; j=v[j].l) {
                ++size[v[j].col]; v[v[j].u].d=j; v[v[j].d].u=j;
            }
        v[v[c].r].l=c; v[v[c].l].r=c;
    }
    bool solve() {
        if (path.size() > best.size()) best = path;
        if (v[0].r == 0) return true;
        if (nodes == limit) { cut = true; return false; }
        ++nodes;
        int c = v[0].r;
        for (int x=v[c].r; x; x=v[x].r) if (size[x]<size[c]) c=x;
        cover(c);
        for (int i=v[c].d; i!=c && !cut; i=v[i].d) {
            path.push_back(v[i].row);
            for (int j=v[i].r; j!=i; j=v[j].r) cover(v[j].col);
            if (solve()) return true;
            for (int j=v[i].l; j!=i; j=v[j].l) uncover(v[j].col);
            path.pop_back();
        }
        uncover(c);
        return false;
    }
    void report(bool hit) const {
        std::cout << "status=" << (hit ? "FOUND" : cut ? "BUDGET" : "EXHAUSTED")
                  << " nodes=" << nodes << " max_depth=" << best.size() << '\n';
    }
};

Mask shift(Mask x) {
    return (x & ~ring) | ((x << 1) & ring) | ((x >> (P-1)) & 1);
}

void derived(int b, Count budget) {
    int n = P+b-1, nc=0;
    if (b < 2 || b > 5) throw std::runtime_error("derived level must be 2..5");
    std::map<Mask,int> face, orbit;
    std::vector<Mask> block;
    for (Mask x=0; x<(Mask{1}<<n); ++x) {
        if (std::popcount(x)==b-1) face.emplace(x,++nc);
        if (std::popcount(x)==b) block.push_back(x);
    }
    for (Mask x:block) if (!orbit.contains(x)) {
        ++nc;
        Mask y=x;
        for (int i=0; i<P; ++i) {
            if (!orbit.emplace(y,nc).second) throw std::runtime_error("non-free block orbit");
            y=shift(y);
        }
        if (y!=x) throw std::runtime_error("rotation error");
    }
    ExactCover ec(nc,budget);
    for (Mask x:block) {
        std::vector<int> cols{orbit.at(x)};
        for (Mask m=x; m; m&=m-1) cols.push_back(face.at(x^(m&-m)));
        ec.add(static_cast<int>(x),cols);
    }
    std::cout << "mode=derived b=" << b << " rows=" << block.size()
              << " faces=" << face.size() << " orbits=" << nc-face.size()
              << " budget=" << budget << '\n';
    bool hit=ec.solve(); ec.report(hit);
    if (hit) { for (int x:ec.path) std::cout << x << ' '; std::cout << '\n'; }
}

std::vector<Mask> read_seed(const char* path) {
    std::ifstream f(path); std::string line;
    if(!std::getline(f,line)||!std::getline(f,line)||line.rfind("status=FOUND ",0)!=0||!std::getline(f,line)) throw std::runtime_error("missing seed");
    std::istringstream in(line); std::vector<Mask> v; Mask x;
    while(in>>x) v.push_back(x);
    if(v.size()!=57) throw std::runtime_error("expected 57 triples");
    return v;
}

void affine(int b, int order, const std::string& cycles, Count budget, const char* seed_path=nullptr) {
    if (b<2 || b>5 || (order!=1 && order!=2 && order!=4 && order!=8 && order!=16)) throw std::runtime_error("bad affine input");
    int n=16+b, mult=1;
    for(int j=0;j<16/order;++j) mult=3*mult%17;
    std::vector<int> perm(n);
    for(int j=0;j<17;++j) perm[j]=j*mult%17;
    int pos=17;
    for(char ch:cycles) {
        int d=ch-'0'; if(d<1 || pos+d>n || order%d) throw std::runtime_error("bad cycle");
        for(int j=0;j<d;++j) perm[pos+j]=pos+(j+1)%d;
        pos+=d;
    }
    if(pos!=n) throw std::runtime_error("wrong support");
    auto h=[&](Mask m){ Mask z=0; for(;m;m&=m-1) z|=Mask{1}<<perm[std::countr_zero(m)]; return z; };
    auto transrep=[](Mask x){Mask y=x; for(int j=1;j<17;++j){x=shift(x); y=std::min(y,x);}return y;};
    auto canonical=[&](Mask x,bool tr){Mask r=x; for(int j=0;j<order;++j){r=std::min(r,tr?transrep(x):x);x=h(x);}return r;};
    int nc=0;
    std::map<Mask,int> col;
    std::vector<std::vector<Mask>> bundles;
    std::vector<std::vector<int>> incidence;
    std::map<Mask,Mask> rawrep;
    for(Mask z=0;z<(Mask{1}<<n);++z){int w=std::popcount(z);if(w!=b && w!=b-1)continue;
        if(w==b && transrep(z)!=z)continue;
        Mask c=canonical(z,w==b); if(!col.contains(c))col[c]=++nc;
        rawrep[z]=c;
    }
    std::set<Mask> seed;
    if(seed_path){ auto vv=read_seed(seed_path);seed.insert(vv.begin(),vv.end());if(b!=4)throw std::runtime_error("extension level"); }
    for(Mask z=0;z<(Mask{1}<<n);++z){if(std::popcount(z)!=b || canonical(z,false)!=z)continue;
        std::vector<Mask> bundle,raw;
        Mask x=z; do{bundle.push_back(x);raw.push_back(transrep(x));for(Mask m=x;m;m&=m-1)raw.push_back(x^(m&-m));x=h(x);}while(x!=z);
        std::sort(raw.begin(),raw.end());if(std::adjacent_find(raw.begin(),raw.end())!=raw.end())continue;
        if(seed_path && std::any_of(bundle.begin(),bundle.end(),[&](Mask v){return (v&(Mask{1}<<19)) && !seed.contains(v^(Mask{1}<<19));}))continue;
        std::vector<int> cols; for(Mask v:raw)cols.push_back(col.at(rawrep.at(v)));
        std::sort(cols.begin(),cols.end());cols.erase(std::unique(cols.begin(),cols.end()),cols.end());
        bundles.push_back(std::move(bundle));incidence.push_back(std::move(cols));
    }
    ExactCover ec(nc,budget);std::vector<int> indices;
    for(int i=0;i<static_cast<int>(bundles.size());++i)indices.push_back(i);
    auto preferred=[&](int i){Mask x=bundles[i][0];int s=0;for(Mask m=x&ring;m;m&=m-1)s+=std::countr_zero(m);return s%17==0;};
    std::stable_sort(indices.begin(),indices.end(),[&](int i,int j){return preferred(i)>preferred(j);});
    for(int i:indices)ec.add(i,incidence[i]);
    std::cout<<"mode=affine b="<<b<<" order="<<order<<" fixed_site_cycles="<<cycles<<" bundle_rows="<<bundles.size()<<" columns="<<nc<<" budget="<<budget<<'\n';
    bool hit=ec.solve();ec.report(hit);if(hit){for(int r:ec.path)for(Mask z:bundles[r])std::cout<<z<<' ';std::cout<<'\n';}
}

using Edge = std::pair<int,int>;
using Starter = std::array<Edge,8>;
void starters(Mask left, Mask used, Starter& row, int i, std::vector<Starter>& rows) {
    if (!left) { rows.push_back(row); return; }
    int x=std::countr_zero(left); left^=Mask{1}<<x;
    for (Mask m=left; m; m&=m-1) {
        int y=std::countr_zero(m), d=std::min(y-x,P+x-y);
        if (used & (Mask{1}<<d)) continue;
        row[i]={x,y};
        starters(left^(Mask{1}<<y),used|(Mask{1}<<d),row,i+1,rows);
    }
}

void outer(Count budget, const char* seed_path=nullptr) {
    std::map<Edge,int> edges;
    int nc=0;
    for (int x=1; x<P; ++x) for (int y=x+1; y<P; ++y) edges[{x,y}]=++nc;
    Starter row;
    std::vector<Starter> rows;
    starters(ring^1U,0,row,0,rows);
    ExactCover ec(nc,budget);
    std::array<std::set<Edge>,2> must;
    if(seed_path){
        auto vv=read_seed(seed_path);int offset=-1;
        for(Mask v:vv)if((v>>17)==3)offset=std::countr_zero(v&ring);
        if(offset<0)throw std::runtime_error("missing two-site block");
        for(Mask v:vv)if((v>>17)==1 || (v>>17)==2){
            int d=(v>>17)==1 ? 1 : 0; Mask m=v&ring;int x=(17+std::countr_zero(m)-offset)%17;
            m&=m-1;int y=(17+std::countr_zero(m)-offset)%17;must[d].emplace(std::min(x,y),std::max(x,y));
        }
        if(must[0].size()!=8 || must[1].size()!=8)throw std::runtime_error("seed matching count");
    }

    for (int i=0; i<static_cast<int>(rows.size()); ++i) {
        if(seed_path){std::set<Edge> current(rows[i].begin(),rows[i].end());bool clash=false;
            for(const auto& fixed:must)if(current!=fixed)for(auto e:current)if(fixed.contains(e))clash=true;
            if(clash)continue;
        }
        std::vector<int> cols;
        for (auto e:rows[i]) cols.push_back(edges.at(e));
        ec.add(i,cols);
    }
    std::cout << "mode=outer rows=" << rows.size() << " edge_columns=" << nc
              << " budget=" << budget << '\n';
    bool hit=ec.solve(); ec.report(hit);
    if (hit) for (int r:ec.path) {
        for (auto [x,y]:rows[r]) std::cout << x << ',' << y << ' ';
        std::cout << '\n';
    }
}

int main(int argc,char** argv) {
    if(argc==5 && std::string(argv[1])=="extend3"){int o=std::stoi(argv[2]);if(o!=1&&o!=2)return 2;affine(4,o,o==2?"21":"111",std::stoull(argv[4]),argv[3]);return 0;}
    if(argc==4 && std::string(argv[1])=="join"){outer(std::stoull(argv[3]),argv[2]);return 0;}
    if(argc==6 && std::string(argv[1])=="affine") { affine(std::stoi(argv[2]),std::stoi(argv[3]),argv[4],std::stoull(argv[5]));return 0; }
    if (argc!=3) { std::cerr << "usage: orbit_search {outer|2|3|4|5} node_limit\n"; return 2; }
    Count budget=std::stoull(argv[2]);
    if (std::string(argv[1])=="outer") outer(budget);
    else derived(std::stoi(argv[1]),budget);
}
