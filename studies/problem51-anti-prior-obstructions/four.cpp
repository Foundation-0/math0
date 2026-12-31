// Full rectangular boxes of four heights; includes arbitrary interior vacancies.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using U=uint64_t;
int W,H,M,G,J; // heights 0,1,J,G=J+1
U full;
struct Linear{
    U rows[64]{};
    void add(U r){
        while(r){
            int i=countr_zero(r);
            if(!rows[i]){rows[i]=r;return;}
            r^=rows[i];
        }
    }
    template<class F>void run(int n,F use){
        if(rows[n])return;
        U base=0,basis[64];
        int d=0;
        for(int i=n;i>=0;i--)if(!rows[i]){
            U v=U(1)<<i;
            for(int k=i-1;k>=0;k--)v|=U(popcount(v&rows[k])&1)<<k;
            if(i<n)basis[d++]=v;
            else base=v^(U(1)<<n);
        }
        for(U j=0;j<(U(1)<<d);j++){
            if(j)base^=basis[countr_zero(j)];
            use(base,d);
        }
    }
};
U pairs,systems,candidates,horiz,all,spans;
map<int,U> dimensions;
int X[64],Y[64];
U tr[8][64];
int num;
U transform(U a,int f){
    U m=0;
    for(;a;a&=a-1)m|=tr[f][countr_zero(a)];
    return m;
}
struct Edge{int a,b;};
struct Direction{
    vector<Edge> edges;
    bool pass(U mask)const{
        U lost=0;
        for(auto [i,j]:edges)if(mask&(U(1)<<i))lost|=U(1)<<j;
        return (popcount(mask&lost)&1)==0;
    }
};
vector<Direction> dirs;
vector<U> horizontal;
using Point=array<int,3>;
vector<Point> loc;
void init(){
    num=(W==H?8:4);
    for(int i=0;i<M;i++){
        X[i]=i%W;Y[i]=i/W;
        for(int f=0;f<num;f++){
            int x=(f&1)?W-1-X[i]:X[i],y=(f&2)?H-1-Y[i]:Y[i];
            if(f&4)swap(x,y);
            tr[f][i]=U(1)<<(y*W+x);
        }
    }
    for(int z:{0,1,J,G})for(int i=0;i<M;i++)loc.push_back({X[i],Y[i],z});
    map<Point,Direction> d;
    for(int i=0;i<4*M;i++)for(int j=0;j<i;j++){
        Point p{loc[i][0]-loc[j][0],loc[i][1]-loc[j][1],loc[i][2]-loc[j][2]};
        int g=gcd(gcd(p[0],p[1]),p[2]);
        for(int &x:p)x/=g;
        d[p].edges.push_back({j,i});
    }
    for(auto &[v,t]:d)dirs.push_back(t);
    sort(dirs.begin(),dirs.end(),[](const auto &a,const auto &b){return a.edges.size()<b.edges.size();});
    horizontal.resize(full+1);
    int k=0;
    for(auto &[v,t]:d)if(v[2]==0){
        if(k>=64)throw runtime_error("horizontal directions");
        for(U a=1;a<=full;a++)if(!t.pass(a))horizontal[a]|=U(1)<<k;
        k++;
    }
}
bool spanning(U m){
    Point p=loc[countr_zero(m)],a{},b{};
    auto cross=[](Point u,Point v)->Point{
        return {u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]};
    };
    for(m&=m-1;m;m&=m-1){
        Point v=loc[countr_zero(m)];
        for(int j=0;j<3;j++)v[j]-=p[j];
        if(a==Point{})a=v;
        else if(b==Point{})b=cross(a,v);
        else if(inner_product(b.begin(),b.end(),v.begin(),0)!=0)return true;
    }
    return false;
}
void test(U a,U b,U c,U d){
    candidates++;
    U m=a|(b<<M)|(c<<(2*M))|(d<<(3*M));
    if(horizontal[a]^horizontal[b]^horizontal[c]^horizontal[d])return;
    horiz++;
    for(auto &t:dirs)if(!t.pass(m))return;
    all++;
    if(!spanning(m))return;
    spans++;
    cout<<"WITNESS "<<popcount(m)<<"\n";
    for(;m;m&=m-1){auto [x,y,z]=loc[countr_zero(m)];cout<<x<<" "<<y<<" "<<z<<"\n";}
    cout<<"END\n"<<flush;
    exit(10);
}
void middle(U a,U d){
    if(!d)return;
    ++pairs;
    if(d<a)return;
    for(int f=0;f<num;f++){
        U u=transform(a,f),v=transform(d,f);
        if(v<a || (u==a && v<d) || (v==a && u<d))return;
    }
    systems++;
    U eq[128]{};
    for(int i=0;i<M;i++)for(int j=0;j<M;j++){
        int x=X[j]-X[i],y=Y[j]-Y[i];
        if(x%J==0 && y%J==0)continue;
        int k=64+x+(2*W-1)*y;
        if((a>>i)&1)eq[k]^=U(1)<<(j+M);
        if((d>>j)&1)eq[k]^=U(1)<<i;
    }
    Linear l;
    for(U r:eq)l.add(r);
    l.add(((U(1)<<(2*M))-1) | (U(popcount(a^d)%2)<<(2*M)));
    bool first=true;
    l.run(2*M,[&](U v,int dim){
        if(first){dimensions[dim]++;first=false;}
        test(a,v&full,v>>M,d);
    });
}
int main(int argc,char **argv){
    if(argc!=4)return 2;
    W=atoi(argv[1]);H=atoi(argv[2]);G=atoi(argv[3]);J=G-1;
    M=W*H;
    if(W<2||H<2||M>16||(G!=3&&G!=4))return 2;
    full=(U(1)<<M)-1;
    init();
    U count=0;
    int den=G==3?3:2;
    for(U a=1;a<=full;a++){
        bool keep=true;
        for(int f=1;f<num;f++)if(transform(a,f)<a){keep=false;break;}
        if(!keep)continue;
        count++;
        U eq[128]{};
        for(int i=0;i<M;i++)if((a>>i)&1)for(int j=0;j<M;j++){
            int x=X[j]-X[i],y=Y[j]-Y[i];
            if(x%den || y%den)eq[64+x+(2*W-1)*y]^=U(1)<<j;
        }
        Linear l;
        for(U r:eq)l.add(r);
        l.run(M,[&](U d,int){middle(a,d);});
    }
    cout<<W<<"x"<<H<<" heights 0 1 "<<J<<" "<<G<<" outer="<<count<<" pairs="<<pairs
        <<" canonical="<<systems<<"\nfree:";
    for(auto [k,n]:dimensions)cout<<" "<<k<<"x"<<n;
    cout<<"\ncandidates="<<candidates<<" horizontal="<<horiz
        <<" all="<<all<<" spanning="<<spans<<"\n";
}
