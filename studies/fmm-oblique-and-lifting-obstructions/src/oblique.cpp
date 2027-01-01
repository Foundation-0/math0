// Dyadic balancing and exact restrictions of a 9 by 11 by 11 decomposition.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>

using Row = std::vector<long long>;
using Term = std::array<Row,3>;
using Scheme = std::vector<Term>;

static void ensure(bool ok) {
    if (!ok) throw std::runtime_error("invalid dimensions, factor or bound");
}
static long long content(const Row& x) {
    long long g = 0;
    for (auto a : x) g = std::gcd(g, a);
    return g;
}
static Scheme load(const char *path) {
    std::ifstream in(path);
    Scheme data(702, Term{Row(99),Row(121),Row(99)});
    for (auto& t : data) {
        for (auto& x : t) {
            for (auto& a : x) ensure((in >> a) && a >= -512 && a <= 512);
            ensure(content(x) != 0);
        }
        ensure(content(t[0]) == 1 && content(t[1]) == 1);
    }
    in >> std::ws;
    ensure(in.eof());
    return data;
}
static void save(std::ostream& f, const Scheme& data) {
    for (auto& t : data) {
        bool first = true;
        for (auto& x : t) for (auto a : x) {
            if (!first) f << ' ';
            f << a;
            first = false;
        }
        f << '\n';
    }
    ensure(bool(f));
}
static std::pair<Scheme, int> balance(const Scheme& src) {
    // V is divided columnwise by s[j] and W multiplied by s[j].
    // Normalizing each V to primitive form transfers its content to W.
    Row denom(11,1);
    for (auto& t : src) for (size_t j = 0; j < 99; ++j)
        denom[j%11] = std::max(denom[j%11], 256/std::gcd(256,t[2][j]));
    long long base = *std::min_element(denom.begin(),denom.end());
    long long score = 1LL<<50;
    Scheme best;
    int chosen = 0;
    std::cout << "cap denominator numerator nonintegral_terms column_scales\n";
    for (long long cap=1; cap<=*std::max_element(denom.begin(),denom.end())/base; cap*=2) {
        Row s;
        for (auto z : denom) s.push_back(std::min(z/base,cap));
        auto work = src;
        auto unit = cap*256;
        long long common = unit, high = 0;
        unsigned bad = 0;
        for (auto& t : work) {
            auto& v = t[1]; auto& w = t[2];
            for (size_t j=0; j<v.size(); ++j) v[j] *= cap / s[j%11];
            auto c = content(v);
            for (auto& x : v) x /= c;
            for (size_t j=0; j<w.size(); ++j) w[j] *= c * s[j%11];
            common = std::gcd(common,content(w));
            bad += content(w)%unit != 0;
            for (int z=0; z<3; ++z) for (auto x : t[z])
                high = std::max(high,std::abs(x)/(z==2 ? std::gcd(unit,x) : 1));
        }
        long long d = unit/common;
        std::cout << cap << ' ' << d << ' ' << high << ' ' << bad;
        for (auto x : s) std::cout << ' ' << x;
        std::cout << '\n';
        if (std::max(d, high)<score) {
            score = std::max(d, high);
            for (auto& t : work) for (auto& x : t[2]) x /= common;
            best = std::move(work);
            chosen = int(d);
        }
    }
    return {best,chosen};
}
// Normalize all triples so that two factors are primitive. Merge terms
// A tensor B tensor C + A tensor B tensor C' along each complementary mode.
using Shape = std::array<int,3>;

static long long small(__int128 z) {
    ensure(-(1LL<<35) < z && z < (1LL<<35));
    return (long long)z;
}
static long long normalize(Row& x) {
    auto g = content(x);
    if (!g) return 0;
    if (*std::find_if(x.begin(),x.end(),[](auto a){return a!=0;})<0) g=-g;
    for (auto& a:x) a/=g;
    return g;
}
static void stable(Scheme& s) {
    size_t last;
    do {
        last=s.size();
        for (int free=0; free<3; ++free) {
            int a=(free+1)%3,b=(free+2)%3;
            std::map<std::pair<Row,Row>,size_t> seen;
            Scheme out;
            for (auto& t:s) {
                auto ga=normalize(t[a]), gb=normalize(t[b]);
                if (!ga || !gb || !content(t[free])) continue;
                auto [it,isNew]=seen.emplace(std::make_pair(t[a],t[b]),out.size());
                if (isNew) {
                    for(auto& x:t[free]) x=small(__int128(x)*ga*gb);
                    out.push_back(std::move(t));
                } else {
                    auto& dst=out[it->second][free];
                    for (size_t k=0;k<dst.size();++k)
                        dst[k]=small(dst[k]+__int128(t[free][k])*ga*gb);
                }
            }
            s=std::move(out);
            s.erase(std::remove_if(s.begin(),s.end(),
                    [free](auto& t){return !content(t[free]);}),s.end());
        }
    } while(last!=s.size());
}

struct Face {
    int mode;
    int extent;
    bool byColumn;
    long long get(const Term& t,int i,int j) const {
        int len=int(t[mode].size())/extent;
        return t[mode][byColumn ? j*extent+i : i*len+j];
    }
    Row line(const Term& t) const {
        int len=int(t[mode].size())/extent;
        Row v(extent),z(extent);
        bool empty=true;
        for(int j=0;j<len;++j) {
            for(int i=0;i<extent;++i) z[i]=get(t,i,j);
            if(!normalize(z)) continue;
            if(empty) v=z;
            else if(z!=v) return {};
            empty=false;
        }
        return v;
    }
    Row change(const Term& t,int k,const Row& a,const Row& b,long long dot) const {
        // E^T chops out pivot k following row subtraction, and Pi subtracts
        // b_i times the a-weighted row sum divided by a^T b before chopping.
        int len=int(t[mode].size())/extent;
        Row v((extent-1)*len);
        for(int j=0;j<len;++j) {
            __int128 r=0;
            for(int i=0;i<extent;++i) r+=__int128(a[i])*get(t,i,j);
            for(int i=0;i<extent;++i) if(i!=k) {
                int h=i-(i>k);
                v[byColumn?j*(extent-1)+h:h*len+j]=small(get(t,i,j)-r*b[i]/dot);
            }
        }
        return v;
    }
};
struct Move {
    int axis=-1, pivot=-1;
    Row a,b;
    long long dot=0,score=-1;
};
static std::pair<Face,Face> faces(int axis,int d) {
    return {Face{axis==0?0:1,d,axis==2},Face{axis==1?0:2,d,axis!=0}};
}
using Hits=std::map<Row,std::vector<int>>;
static Hits lines(const Scheme& s,const Face& face,bool coord) {
    Hits table;
    for(int i=0;i<face.extent;++i) {
        Row e(face.extent);
        e[i]=1;
        table[e]={};
    }
    for(size_t r=0;r<s.size();++r) {
        auto p=face.line(s[r]);
        if(p.empty()) continue;
        if(coord && std::count(p.begin(),p.end(),0)!=face.extent-1) continue;
        if(std::all_of(p.begin(),p.end(),[](auto x){return -2<=x && x<=2;}))
            table[p].push_back(int(r));
    }
    return table;
}
static Move choose(const Scheme& s,const Shape& h,const Shape& goal,bool coord,std::mt19937& rng) {
    Move best;
    for(int i=0;i<3;++i) if(h[i]>goal[i]) {
        auto [e,p]=faces(i,h[i]);
        auto left=lines(s,e,coord),right=lines(s,p,coord);
        for(auto& [a,A]:left) for(auto& [b,B]:right) {
            long long dot=std::inner_product(a.begin(),a.end(),b.begin(),0LL);
            if(std::abs(dot)!=1 || (coord && a!=b)) continue;
            auto k=std::find(a.begin(),a.end(),1);
            if(k==a.end()) continue;
            int saved=int(A.size()+B.size());
            for(int x:A) if(std::binary_search(B.begin(),B.end(),x)) --saved;
            auto score=10000LL*saved*h[i]+int(rng()%10000);
            if(score>best.score) best={i,int(k-a.begin()),a,b,dot,score};
        }
    }
    return best;
}
static int restrictTo(Scheme& s,Shape h,const Shape& goal,bool coord,std::mt19937& rng) {
    int oblique=0;
    while(h!=goal){
        auto step=choose(s,h,goal,coord,rng);
        int ax=step.axis,k=step.pivot;
        ensure(ax>=0);
        auto [e,p]=faces(ax,h[ax]);
        Row unit(h[ax]);
        unit[k]=1;
        oblique+=step.a!=unit || step.b!=unit;
        for(auto& t:s){
            t[e.mode]=e.change(t,k,unit,step.a,1);
            t[p.mode]=p.change(t,k,step.a,step.b,step.dot);
        }
        --h[ax];
        stable(s);
    }
    return oblique;
}
static void project(const Scheme& src,const char *path,int den) {
    std::mt19937 rng(314159);
    Shape goal{2,3,3};
    Scheme winner;
    long long dwin=0;
    for(int pass=0;pass<10;++pass) {
        auto t=src;
        int oblique=restrictTo(t,{9,11,11},goal,pass==0,rng);
        long long g=den,high=0;
        for(auto& r:t) g=std::gcd(g,content(r[2]));
        for(auto& r:t){
            for(auto& x:r[2]) x/=g;
            for(auto& a:r) for(auto x:a) high=std::max(high,std::abs(x));
        }
        std::cout << "projection " << pass << " oblique " << oblique << " terms " << t.size()
                  << " denominator " << den/g << " peak " << high << '\n';
        if(oblique>0 && (winner.empty() || t.size()<winner.size())) {
            winner=std::move(t); dwin=den/g;
        }
    }
    ensure(!winner.empty());
    std::ofstream out(path);
    out << goal[0] << ' ' <<goal[1] << ' ' << goal[2] << " 0 0 " << winner.size() << ' ' << dwin << '\n';
    save(out,winner);
}
int main(int argc, char** argv) {
    ensure(argc == 4);
    auto [best,den] = balance(load(argv[1]));
    ensure(den == 16);
    std::ofstream out(argv[2]);
    save(out,best);
    project(best,argv[3],den);
}
