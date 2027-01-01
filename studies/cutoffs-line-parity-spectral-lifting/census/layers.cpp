// Exhaustive normalized cap pairs. Coordinates of caps doubled for height 2.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
using Wide=__uint128_t;
using P=pair<int,int>;
using V=vector<P>;
int W,H,ht,margin,cut;
constexpr int pitch=193, offset=96*pitch+96, side=pitch*pitch;
int key(int x,int y){
    if(abs(x)>96 || abs(y)>96)throw runtime_error("key range");
    return x+pitch*y+offset;
}
int first(Wide x){return L(x)?countr_zero(L(x)):64+countr_zero(L(x>>64));}
V points(U a,int factor){
    V v;
    for(;a;a&=a-1){
        int i=countr_zero(a);
        v.emplace_back(i%W*factor,i/W*factor);
    }
    return v;
}
struct Cap{
    U mask;
    int x,y;
    unsigned projx=0,projy=0;
    array<U,8> images{};
    Wide autocorr=0;
    vector<pair<int,int>> ext;
    Cap(U a,const V& normals):mask(a),x(0),y(0){
        V v=points(a,1);
        for(auto [i,j]:v){x=max(x,i);y=max(y,j);projx|=1u<<i;projy|=1u<<j;}
        for(auto [i,j]:v){
            for(int f=0;f<(W==H?8:4);f++){
                int s=(f&1)?x-i:i,t=(f&2)?y-j:j;
                if(f&4)swap(s,t);
                images[f]|=1u<<(s+W*t);
            }
            for(auto [s,t]:v)
                autocorr^=Wide(1)<<(W-1+i-s+(H-1+j-t)*(2*W-1));
        }
        for(auto [dx,dy]:normals){
            int l=999,r=-999;
            for(auto [i,j]:v){int z=i*dx+j*dy;l=min(l,z);r=max(r,z);}
            ext.emplace_back(l,r);
        }
    }
    bool line()const{
        V v=points(mask,1);
        if(v.size()<3)return true;
        auto [x0,y0]=v[0];
        auto [x1,y1]=v[1];
        for(auto [i,j]:v)if((i-x0)*(y1-y0)!=(j-y0)*(x1-x0))return false;
        return true;
    }
};
struct Stats {
    L pairs=0,zero=0,one=0,both=0,consistent=0,solutions=0,small=0,horizontal=0,span=0;
    map<int,L> dims, hits;
    void report()const{
        cout<<"systems="<<pairs<<" single_site="<<one<<" flat_box="<<both<<" empty_box="<<zero
            <<" consistent="<<consistent<<" solutions="<<solutions<<" cost_ok="<<small
            <<" horizontal="<<horizontal<<" spanning="<<span<<"\nfree:";
        for(auto [k,n]:dims)cout<<" "<<k<<"x"<<n;
        cout<<"\nhits:";
        for(auto [k,n]:hits)cout<<" "<<k<<"x"<<n;
        cout<<"\n";
    }
};
Stats diffstats,samestats;
L reflect,flat,cost,passed,raw,singleton,lineparity;
bool planar(const V &a,const V &b,const V &c){
    // Parity of total losses per primitive direction across three horizontal planes.
    map<P,bool> parity;
    for(const V *layer:{&a,&b,&c}){
        const V &v=*layer;
        for(int i=1;i<int(v.size());i++){
            P buf[64];int n=0;
            for(int j=0;j<i;j++){
                int x=v[i].first-v[j].first,y=v[i].second-v[j].second;
                int g=gcd(x,y);
                if(x<0 || (x==0 && y<0))g=-g;
                P p{x/g,y/g};
                if(find(buf,buf+n,p)==buf+n){
                    buf[n++]=p;parity[p]=!parity[p];
                }
            }
        }
    }
    for(auto [p,t]:parity)if(t)return false;
    return true;
}
void accept(const V &a,const V &b,const V &c,Stats &stats){
    if(!planar(a,b,c))return;
    ++stats.horizontal;
    int u=0,v=0;
    bool rank=false;
    for(const V *layer:{&a,&b,&c})for(auto [i,j]:*layer){
        int x=i-layer->front().first,y=j-layer->front().second;
        if(u*y!=v*x)rank=true;
        if(!u && !v){u=x;v=y;}
    }
    // Include the displacement of a middle point from the A-C interpolation.
    if(!b.empty()){
        int x=ht*b[0].first-(ht-1)*a[0].first-c[0].first;
        int y=ht*b[0].second-(ht-1)*a[0].second-c[0].second;
        if(u*y!=v*x)rank=true;
    }
    if(!rank)return;
    stats.span++;
    int n=a.size()+b.size()+c.size();
    stats.hits[n]++;
    cout<<"WITNESS "<<n<<"\n";
    for(auto [z,layer]:vector<pair<int,const V*>>{{0,&a},{1,&b},{ht,&c}})
        for(auto [i,j]:*layer)cout<<i<<" "<<j<<" "<<z<<"\n";
    cout<<"END\n"<<flush;
    if(n<=32)exit(10);
}
template<int N>struct Elim{
    using Row=bitset<N>;
    Row rows[side],pivot[N];
    int used[side],index[side],count=0;
    Row& touch(int k){
        if(rows[k].none()){
            if(count>=side)throw runtime_error("too many rows");
            used[count++]=k;
        }
        return rows[k];
    }
    void solve(const V &a,const V &c,const V &sites,Stats &stats){
        int m=int(sites.size()),q=ht-1;
        if(m>=N)throw runtime_error("row capacity");
        int lhs=int(a.size()+c.size());
        if(!m){stats.zero++;return;}
        // Slopes scaled by h-1. A-C intersections are subtracted only
        // when the corresponding middle point is missing.
        for(int i=0;i<m;i++){
            auto [x,y]=sites[i];
            index[key(x,y)]=i+1;
            for(auto [u,v]:a)touch(key(q*(x-u),q*(y-v))).flip(i);
            for(auto [u,v]:c)touch(key(u-x,v-y)).flip(i);
        }
        bool fail=false;
        for(auto [x,y]:a)for(auto [u,v]:c){
            int k=key(q*((u-x)/ht),q*((v-y)/ht));
            Row &r=touch(k);
            r.flip(m);
            int i=q*x+u,j=q*y+v;
            if(i%ht==0 && j%ht==0){
                int id=index[key(i/ht,j/ht)];
                if(id)r.flip(id-1);
            }
        }
        // A row can vanish and be touched again, so repeated indices are legal.
        for(auto [x,y]:sites)index[key(x,y)]=0;
        auto insert=[&](Row r){
            while(r.any()){
                int i=int(r._Find_first());
                if(i==m){fail=true;return;}
                if(pivot[i].none()){pivot[i]=r;return;}
                r^=pivot[i];
            }
        };
        Row total;
        for(int i=0;i<m;i++)total.set(i);
        total[m]=lhs%2;
        insert(total);
        while(count){
            Row &r=rows[used[--count]];
            if(!fail)insert(r);
            r.reset();
        }
        int free=0;
        for(int i=0;i<m;i++)free+=pivot[i].none();
        if(!fail){
            ++stats.consistent;
            stats.dims[free]++;
            if(free>60)throw runtime_error("dimension");
            Row basis[N],b;
            for(int i=m;i>=0;i--)if(pivot[i].none()){
                Row v;v.set(i);
                for(int k=i-1;k>=0;k--)if(pivot[k].any())v[k]=(pivot[k]&v).count()%2;
                if(i==m){v.reset(m);b=v;}
                else basis[--free]=v;
            }
            for(int i=0;i<m;i++)free+=pivot[i].none();
            stats.solutions+=1ULL<<free;
            Row locked[N];
            Row mask;
            for(int k=free-1;k>=0;k--){
                // Place a vector adding few new columns in the suffix.
                int best=0;
                for(int j=1;j<=k;j++)
                    if((basis[j]|mask).count()<(basis[best]|mask).count())best=j;
                swap(basis[k],basis[best]);
                locked[k]=~mask;
                mask|=basis[k];
            }
            auto rec=[&](auto &self,int i,const Row &v)->void{
                if(i==free){
                    ++stats.small;
                    V mid;
                    for(size_t k=v._Find_first();k<v.size();k=v._Find_next(k))mid.push_back(sites[k]);
                    accept(a,mid,c,stats);
                    return;
                }
                if(lhs+int((v&locked[i]).count())<=cut)self(self,i+1,v);
                Row alt=v^basis[i];
                if(lhs+int((alt&locked[i]).count())<=cut)self(self,i+1,alt);
            };
            if(lhs+int((b&~mask).count())<=cut)rec(rec,0,b);
        }
        for(int i=0;i<m;i++)pivot[i].reset();
    }
};
Elim<64> e1;
Elim<384> e2;
void solve(const Cap &a,const Cap &c,int x1,int x2,int y1,int y2,Stats &stats){
    stats.pairs++;
    if(x1==x2 || y1==y2)stats.both++;
    if(x1==x2 && y1==y2)stats.one++;
    V sites;
    for(int y=y1;y<=y2;y++)for(int x=x1;x<=x2;x++)sites.emplace_back(x,y);
    int t=ht;
    V left=points(a.mask,t),right=points(c.mask,t);
    if(sites.size()<64)e1.solve(left,right,sites,stats);
    else e2.solve(left,right,sites,stats);
}
void equal(const Cap &a,const Cap &c){
    if(c.mask==a.images[3]){reflect++;return;}
    if((a.x==0 || a.y==0 || popcount(a.mask)<=min(a.x,a.y)+1) && a.line()){flat++;return;}
    Wide d=a.autocorr^c.autocorr;
    if(!d){
        solve(a,c,-margin,2*a.x+margin,-margin,2*a.y+margin,samestats);
        return;
    }
    int dx=0,dy=0;
    for(;d;d&=d-1){
        int pos=first(d);
        dx=max(dx,abs(pos%(2*W-1)-W+1));
        dy=max(dy,abs(pos/(2*W-1)-H+1));
    }
    if(dx==a.x && dy==a.y){singleton++;return;}
    if((dx==a.x && popcount(a.projx^c.projx)%2==0) ||
       (dy==a.y && popcount(a.projy^c.projy)%2==0)){lineparity++;return;}
    solve(a,c,2*dx-a.x,3*a.x-2*dx,2*dy-a.y,3*a.y-2*dy,diffstats);
}
// For unequal spacing the full real middle is forced into a finite box.
void unequal(const map<vector<int>,vector<Cap>>& groups){
    int q=ht-1;
    L width_ok=0;
    vector<const Cap*> smallcaps;
    for(const auto &[w,g]:groups)if(w[0]*q<W && w[1]*q<H)
        for(const Cap &a:g)smallcaps.push_back(&a);
    int size=W==H?8:4;
    for(const auto &[w,g]:groups){
        if(!w[0]||!w[1])continue; // would be planar
        vector<const Cap*> feasible;
        for(auto a:smallcaps){
            bool ok=true;
            for(size_t i=0;i<w.size();i++){
                auto [l,r]=a->ext[i];
                if(w[i]<q*(r-l) || (w[i]-(r-l))%(q-1)){ok=false;break;}
            }
            if(ok)feasible.push_back(a);
        }
        width_ok+=feasible.size()*g.size();
        for(const Cap &c:g){
            if(c.mask!=*min_element(c.images.begin(),c.images.begin()+size))continue;
            for(const Cap *ptr:feasible){
                const Cap &a=*ptr;
                bool canonical=true;
                // Reflect about C's bounding box. Independent renormalization
                // of the two caps induces a shear of the unknown real middle.
                for(int i=0;i<size;i++)
                    if(c.images[i]==c.mask && a.images[i]<a.mask)canonical=false;
                if(!canonical)continue;
                passed++;
                if(popcount(a.mask)+popcount(c.mask)>=cut){cost++;continue;}
                int x1=(q*q*a.x-c.x)/(q-1),x2=q*(c.x-a.x)/(q-1);
                int y1=(q*q*a.y-c.y)/(q-1),y2=q*(c.y-a.y)/(q-1);
                if(x1==x2 && y1==y2 && (popcount(a.mask)+popcount(c.mask))%2==0){
                    singleton++;continue;
                }
                if((x1==x2 && popcount(a.projx^c.projx)%2==0) ||
                   (y1==y2 && popcount(a.projy^c.projy)%2==0)){lineparity++;continue;}
                solve(a,c,x1,x2,y1,y2,diffstats);
            }
        }
    }
    cout<<"width_ok="<<width_ok<<" canonical="<<passed<<" over_budget="<<cost
        <<" singleton_parity="<<singleton<<" lineparity="<<lineparity<<"\n";
    diffstats.report();
}
#ifndef FIXED_BOX
int main(int argc,char**argv){
    if(argc!=6)return 2;
    W=atoi(argv[1]);H=atoi(argv[2]);ht=atoi(argv[3]);margin=atoi(argv[4]);cut=atoi(argv[5]);
    if(W<2||H<2||W*H>22||ht<2||ht>5||margin<0||margin>6||cut<2||cut>34)return 2;
    cout<<"caps "<<W<<"x"<<H<<" h="<<ht<<" margin="<<margin<<" cutoff="<<cut<<"\n";
    V normals{{1,0},{0,1}};
    for(int x=1;x<H;x++)for(int y=1-W;y<W;y++)
        if(y && gcd(x,y)==1)normals.emplace_back(x,y);
    map<vector<int>,vector<Cap>> groups;
    U row=(1u<<W)-1,col=0;
    for(int i=0;i<H;i++)col|=1u<<(W*i);
    L total=0;
    for(U m=1;m<(1u<<(W*H));m++)if((m&row)&&(m&col)){
        Cap a(m,normals);
        vector<int> widths;
        for(auto [l,r]:a.ext)widths.push_back(r-l);
        groups[widths].push_back(move(a));total++;
    }
    cout<<"normalized="<<total<<" groups="<<groups.size()<<"\n"<<flush;
    if(ht!=2){unequal(groups);return 0;}
    for(auto &[widths,g]:groups)for(auto &a:g){
        int size=W==H?8:4;
        if(a.mask!=*min_element(a.images.begin(),a.images.begin()+size))continue;
        for(auto &c:g){
            raw++;
            if(c.mask<a.mask)continue;
            bool canonical=true;
            for(int i=0;i<size;i++){
                if(c.images[i]<a.mask ||
                  (c.images[i]==a.mask && a.images[i]<c.mask) ||
                  (a.images[i]==a.mask && c.images[i]<c.mask)){canonical=false;break;}
            }
            if(!canonical)continue;
            passed++;
            if(popcount(a.mask)+popcount(c.mask)>=cut){cost++;continue;}
            equal(a,c);
        }
    }
    cout<<"visited="<<raw<<" canonical="<<passed<<" over_budget="<<cost
        <<" reflection="<<reflect<<" collinear="<<flat<<" singleton="<<singleton<<" lineparity="<<lineparity<<"\ndifferent ";
    diffstats.report();cout<<"same ";samestats.report();
}
#else
// Direct control: every ordered pair of nonempty cap masks, no pruning.
int main(){
    W=4;H=3;ht=2;cut=88;
    V sites;
    for(int y=-1;y<=5;y++)for(int x=-1;x<=7;x++)sites.emplace_back(x,y);
    vector<V> caps(4096);
    for(int i=1;i<=4095;i++)caps[i]=points(i,2);
    for(int i=1;i<=4095;i++)for(int j=1;j<=4095;j++){
        Stats &stats=(i==j)?samestats:diffstats;
        stats.pairs++;
        auto before=stats.solutions;
        e1.solve(caps[i],caps[j],sites,stats);
        if(stats.solutions>before) cerr<<i<<" "<<j<<" "<<stats.solutions-before<<"\n";
    }
    cout<<"unequal masks ";diffstats.report();
    cout<<"equal masks ";samestats.report();
}
#endif
