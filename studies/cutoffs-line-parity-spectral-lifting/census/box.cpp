// Complete search in consecutive boxes of height span 2,3,4. No assumption
// of a nonempty interior layer. Normalize only the outermost heights.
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
using P=array<int,3>;
using Layers=array<U,5>;
int W,H,M,G;
U full;
struct Linear{
    U rows[64]{};
    bool add(U r,int n){
        while(r){
            int i=countr_zero(r);
            if(i==n)return false;
            if(!rows[i]){rows[i]=r;break;}
            r^=rows[i];
        }
        return true;
    }
    template<class F>void run(int n,F use)const{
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
            use(base);
        }
    }
};
U countA,pairs,systems,shells,centered,candidates,horiz,all,spans;
int X[32],Y[32];
U tr[8][32];
int num;
U transform(U a,int f){
    U m=0;
    for(;a;a&=a-1)m|=tr[f][countr_zero(a)];
    return m;
}
struct Shift{
    int n=0;
    U keep=0;
    Shift()=default;
    Shift(int dx,int dy){
        if(abs(dx)>=W || abs(dy)>=H)return;
        n=dx+dy*W;
        for(int i=0;i<M;i++)if(X[i]+dx>=0 && X[i]+dx<W && Y[i]+dy>=0 && Y[i]+dy<H)
            keep|=U(1)<<i;
    }
    U operator()(U x)const{
        return n>=0?(x&keep)<<n:(x&keep)>>-n;
    }
};
struct Slope{
    Shift s[9];
    Slope(int x,int y,int den){
        for(int j=-G;j<=G;j++)if(j%den==0)s[4+j]=Shift(j/den*x,j/den*y);
    }
    // For a later layer, count a loss at each point hit at least once.
    int loss(const Layers& p)const{
        int v=0;
        for(int i=1;i<=G;i++)if(p[i]){
            U earlier=0;
            for(int j=0;j<i;j++)earlier|=s[4+i-j](p[j]);
            v^=popcount(earlier&p[i]);
        }
        return v&1;
    }
    U extra(const Layers &p)const{
        U v=0;
        for(int j=0;j<=G;j++)if(j!=G/2)v|=s[4+G/2-j](p[j]);
        return v;
    }
};
vector<Slope> slopes;
vector<Shift> farShifts;
vector<U> horizontal;
void init(){
    num=W==H?8:4;
    for(int i=0;i<M;i++){
        X[i]=i%W;Y[i]=i/W;
        for(int f=0;f<num;f++){
            int x=(f&1)?W-1-X[i]:X[i],y=(f&2)?H-1-Y[i]:Y[i];
            if(f&4)swap(x,y);
            tr[f][i]=U(1)<<(y*W+x);
        }
    }
    for(int den=G/2;den>=1;den--)
        for(int x=1-W;x<W;x++)for(int y=1-H;y<H;y++)
            if(gcd(gcd(x,y),den)==1)slopes.emplace_back(x,y,den);
    if(G==3 && M==25){
        for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)
            if(abs(x)==3 || abs(y)==3)farShifts.emplace_back(x,y);
    }
    horizontal.resize(full+1);
    map<pair<int,int>,int> d;
    U bit[32][32]{};
    for(int i=0;i<M;i++)for(int j=i+1;j<M;j++){
        int x=X[j]-X[i],y=Y[j]-Y[i],g=gcd(x,y);
        int k=d.emplace(make_pair(x/g,y/g),int(d.size())).first->second;
        if(k>=64)throw runtime_error("horizontal directions");
        bit[i][j]=U(1)<<k;
    }
    for(U a=1;a<=full;a++){
        int i=countr_zero(a);
        U b=a&(a-1),seen=0;
        for(U s=b;s;s&=s-1)seen|=bit[i][countr_zero(s)];
        horizontal[a]=horizontal[b]^seen;
    }
}
bool spanning(const Layers &p){
    P base{X[countr_zero(p[0])],Y[countr_zero(p[0])],0},a{},b{};
    for(int z=0;z<=G;z++)for(U s=p[z];s;s&=s-1){
        int i=countr_zero(s);
        P v{X[i]-base[0],Y[i]-base[1],z};
        if(v==P{})continue;
        if(a==P{})a=v;
        else if(b==P{})b={a[1]*v[2]-a[2]*v[1],a[2]*v[0]-a[0]*v[2],a[0]*v[1]-a[1]*v[0]};
        else if(inner_product(b.begin(),b.end(),v.begin(),0)!=0)return true;
    }
    return false;
}
void test(const Layers& p){
    candidates++;
    if(G==4)cerr<<p[0]<<" "<<p[1]<<" "<<p[2]<<" "<<p[3]<<" "<<p[4]<<"\n";
    U h=0;
    for(U s:p)h^=horizontal[s];

    if(h)return;
    horiz++;
    if(G==3)cerr<<p[0]<<" "<<p[1]<<" "<<p[2]<<" "<<p[3]<<"\n";
    for(const auto &s:slopes)if(s.loss(p))return;
    all++;
    if(!spanning(p))return;
    spans++;
    int n=0;
    for(U s:p)n+=popcount(s);
    cout<<"WITNESS "<<n<<"\n";
    for(int z=0;z<=G;z++)for(U s=p[z];s;s&=s-1)
        cout<<X[countr_zero(s)]<<" "<<Y[countr_zero(s)]<<" "<<z<<"\n";
    cout<<"END\n"<<flush;
    exit(10);
}
// A constant number of quick necessary tests for the half-integral slopes.
// Eliminate center bits for fixed outer layers. Each dependent equation
// records an XOR of at most 56 slope tests on the inner pair.
struct Rule{U select=0; int rhs=0;};
vector<Rule> rules;
U symmetric_pairs,symmetric_inners,filtered;
bool cube,opposite;
U partial[25],discarded;
void check_reflection(U a,U d){
    // Find the only possible center, using first and last in lexicographic order.
    int i=countr_zero(a),j=63-countl_zero(d);
    int u=X[i]+X[j],v=Y[i]+Y[j];
    for(int k=0;k<M;k++){
        int x=u-X[k],y=v-Y[k];
        partial[k]=(x<0||x>=W||y<0||y>=H)?(U(1)<<M):(U(1)<<(W*y+x));
    }
    U r=0;
    for(;a;a&=a-1)r|=partial[countr_zero(a)];
    opposite=r==d;
}
bool reflected(U b,U c){
    U r=0;
    for(;b;b&=b-1)r|=partial[countr_zero(b)];
    return r==c;
}
void prepare(U a,U d){
    rules.clear();
    U rows[32]{},masks[32]{};
    int rhs[32]{};
    Layers base{a,0,0,0,d};
    // [-4,4]^2 minus the even-even shifts comprises 56 slopes.
    for(int i=0;i<56;i++){
        const auto &s=slopes[i];
        U v=s.extra(base),mask=U(1)<<i;
        int val=s.loss(base);
        while(v){
            int k=countr_zero(v);
            if(!rows[k]){rows[k]=v;masks[k]=mask;rhs[k]=val;break;}
            v^=rows[k];mask^=masks[k];val^=rhs[k];
        }
        if(!v)rules.push_back({mask,val});
    }
    sort(rules.begin(),rules.end(),[](Rule x,Rule y){
        return popcount(x.select)<popcount(y.select);
    });
}
bool quick(U b,U c){
    for(auto [mask,val]:rules){
        for(;mask;mask&=mask-1)val^=popcount(slopes[countr_zero(mask)].s[6](b)&c);
        if(val&1)return false;
    }
    return true;
}
void center(Layers p){
    shells++;
    if(G==3 && M==25){
        if(opposite && reflected(p[1],p[2])){discarded++;return;}
        for(auto &t:farShifts){
            U k=(t(p[0])&p[1])^(t(p[1])&p[2])^(t(p[2])&p[3]);
            if(popcount(k)%2)return;
        }
    }
    if(G==3){test(p);return;}
    int n=0;
    for(U s:p)n+=popcount(s);
    if(cube&&opposite&&reflected(p[1],p[3])){discarded++;return;}
    if(cube&&!quick(p[1],p[3]))return;
    filtered++;
    Linear l;
    l.add(full | (U(n&1)<<M),M);
    for(auto &s:slopes)
        if(!l.add(s.extra(p)|(U(s.loss(p))<<M),M))return;
    centered++;
    l.run(M,[&](U v){p[G/2]=v;test(p);});
}
// When all three opposite face pairs are central reflections, write
// the third layer as reverse(B) XOR E. E is interior and nonempty.
// Gap-three equations are linear on E. For odd half-integral shifts
// B against reverse(B) contributes zero, so the quick tests are linear too.
void symmetric(U a,U d){
    symmetric_pairs++;
    Linear l;
    U eq[128]{};
    for(int j=0;j<M;j++){
        if(X[j]==0||Y[j]==0||X[j]==4||Y[j]==4)l.add(U(1)<<j,M);
        for(U s=a;s;s&=s-1){
            int i=countr_zero(s),x=X[j]-X[i],y=Y[j]-Y[i];
            if(x%3 || y%3)eq[64+x+9*y]^=U(1)<<j;
        }
    }
    for(U r:eq)l.add(r,M);
    l.run(M,[&](U e){
        if(!e)return;
        symmetric_inners++;
        prepare(a,d);
        Linear innerbits;
        for(auto [mask,val]:rules){
            U r=U(val)<<M;
            for(;mask;mask&=mask-1)r^=slopes[countr_zero(mask)].s[2](e);
            if(!innerbits.add(r,M))return;
        }
        innerbits.run(M,[&](U b){
            center({a,b,0,transform(b,3)^e,d});
        });
    });
}
void inner(U a,U d){
    if(!d)return;
    ++pairs;
    if(d<a)return;
    for(int f=0;f<num;f++){
        U u=transform(a,f),v=transform(d,f);
        if(v<a || (u==a && v<d) || (v==a && u<d))return;
    }
    if(cube || (G==3 && M==25))check_reflection(a,d);
    if(cube && transform(a,3)==d){symmetric(a,d);return;}
    if(cube)prepare(a,d);
    systems++;
    Layers p{};p[0]=a;p[G]=d;
    if(G==2){center(p);return;}
    U eq[128]{};
    for(int i=0;i<M;i++)for(int j=0;j<M;j++){
        int x=X[j]-X[i],y=Y[j]-Y[i];
        if(x%(G-1)==0 && y%(G-1)==0)continue;
        int k=64+x+(2*W-1)*y;
        if((a>>i)&1)eq[k]^=U(1)<<(j+M);
        if((d>>j)&1)eq[k]^=U(1)<<i;
    }
    Linear l;
    for(U r:eq)l.add(r,2*M);
    if(G==3 && !l.add(((U(1)<<(2*M))-1) | (U(popcount(a^d)%2)<<(2*M)),2*M))return;
    l.run(2*M,[&](U v){p[1]=v&full;p[G-1]=v>>M;center(p);});
}
int main(int argc,char **argv){
    if(argc!=4)return 2;
    W=atoi(argv[1]);H=atoi(argv[2]);G=atoi(argv[3]);
    M=W*H;
    if(W<2||H<2||M>25||G<2||G>4)return 2;
    full=(U(1)<<M)-1;
    cube=W==5 && H==5 && G==4;
    init();
    for(U a=1;a<=full;a++){
        bool keep=true;
        for(int f=1;f<num;f++)if(transform(a,f)<a){keep=false;break;}
        if(!keep)continue;
        countA++;
        U eq[128]{};
        for(int i=0;i<M;i++)if((a>>i)&1)for(int j=0;j<M;j++){
            int x=X[j]-X[i],y=Y[j]-Y[i];
            if(gcd(gcd(x,y),G)==1)eq[64+x+(2*W-1)*y]^=U(1)<<j;
        }
        Linear l;
        for(U r:eq)l.add(r,M);
        l.run(M,[&](U d){inner(a,d);});
    }
    if(G==3 && M==25)cout<<"symmetric_shells="<<discarded<<"\n";
    if(cube)cout<<"opposite="<<symmetric_pairs<<" interior_patterns="<<symmetric_inners
                <<" symmetric_shells="<<discarded<<" quick_pass="<<filtered<<"\n";
    cout<<W<<"x"<<H<<" span="<<G<<" outer="<<countA<<" pairs="<<pairs
        <<" canonical="<<systems<<" shells="<<shells<<" centers="<<centered
        <<" candidates="<<candidates<<" horizontal="<<horiz
        <<" all="<<all<<" spanning="<<spans<<"\n";
}
