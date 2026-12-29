// Reflection in the C5 coordinate. Rows have fibers (c,u,v,v,u).
// First project to F=c+2u+2v, then lift by matching both coefficients
// of (A+B sqrt(5))/2, A=2c-u-v, B=u-v, over C3 x C3.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <iostream>
#include <random>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using V=array<int,9>;
// One representative of each pair of opposite displacements.
constexpr int D[]={0,1,3,4,5};
using Word=array<int,45>;
int add9(int x,int y){return (x+y)%3+((x/3+y/3)%3)*3;}
int plusTab[9][9];
int dot(const V& a,const V& b,int h){
    int s=0;
    for(int i=0;i<9;i++)s+=a[i]*b[plusTab[h][i]];
    return s;
}
struct Row {
    V f,a,b;
    int norm,s,kind;   // projected energy, number of free signs, fiber profile
    U hash;
    vector<U> lift;
    // b[j]=2 marks a free choice. The values 0 and ±1 are fixed.
    V signs(int m)const{
        V c=b;
        for(int j=0;j<9;j++)if(c[j]==2){
            int prev=(j%3==0?0:3-j%3)+3*(j/3==0?0:3-j/3);
            if(kind==6&&prev<j)c[j]=c[prev];
            else {c[j]=(m&1)?-2:2;m>>=1;}
        }
        return c;
    }
    Word expand(int m)const{
        auto y=signs(m);
        Word result{};
        int z=0;
        for(int k:{0,1,-1,-1,1})for(int j=0;j<9;j++,z++){
            int t=(2*f[j]-a[j])/5;
            int x=k?(t+k*y[j])/2:(a[j]+t)/2;
            if(kind==6&&j==0)x=z==0?0:(z<27?1:-1);
            if(abs(x)>1)throw "bad lift";
            result[z]=x;
        }
        return result;
    }
};
struct Class {
    vector<Row> rows;
    unordered_multimap<U,int> index;
};
Class dataRows[10][14];
U cf[5],ca[5],cb[5];
int w;
// The trial pool is restricted to projected energy at most 90.
// The hash only selects candidates. The acceptance tests use every lag.
void build(int kind,int r){
    auto& b=dataRows[kind][r];
    if(!b.rows.empty())return;
    Row x{};x.kind=kind;
    auto rec=[&](auto&& self,int i,int norm,int sum,int s)->void{
        if(norm>90)return;
        if(i==9){
            if(sum!=r)return;
            x.norm=norm;x.s=s;
            x.hash=0;
            for(int j=0;j<5;j++)x.hash+=cf[j]*dot(x.f,x.f,D[j]);
            b.index.emplace(x.hash,b.rows.size());
            b.rows.push_back(x);
            return;
        }
        // Ordinary coordinates have no holes. See NOTES.md for profiles.
        int z=i==0?kind:0;
        if(kind==7)z=(i==1||i==2||i==3||i==6)?1:0;
        int prev=(i%3==0?0:3-i%3)+3*(i/3==0?0:3-i/3);
        if(kind==6&&prev<i){
            x.f[i]=x.f[prev];x.a[i]=x.a[prev];x.b[i]=x.b[prev];
            self(self,i+1,norm+x.f[i]*x.f[i],sum+x.f[i],s);return;
        }
        int hi[]={5,4,3,2,1,0,0,0,2};
        int step[]={2,4,2,4,2,1,1,1,4};
        for(int v=-hi[z];v<=hi[z];v+=step[z]){
            x.f[i]=v;
            int t=(v>0)-(v<0);
            if(z==0||z==1){
                int h=(abs(v)>1)?t:0;x.a[i]=2*(v-5*h);x.b[i]=h?0:2;
            }else if(z==2||z==3||z==8){
                x.a[i]=2*v-5*t;x.b[i]=(z==8)?t:-t;
            }else {x.a[i]=2*v;x.b[i]=0;}
            self(self,i+1,norm+v*v,sum+v,s+(x.b[i]==2));
        }
    };
    rec(rec,0,0,0,0);
    cerr<<"profile "<<kind<<" sum "<<r<<" compressed "<<b.rows.size()<<endl;
}
void lifts(Row& x){
    if(!x.lift.empty())return;
    // The exceptional odd fiber in profile 6 contributes 20+8 sqrt(5)
    // to the doubled transform's squared modulus at displacement zero.
    U init=x.kind==6?(ca[0]*20+cb[0]*8):0;
    for(int j=0;j<5;j++)init+=ca[j]*dot(x.a,x.a,D[j]);
    for(int m=0;m<(1<<x.s);m++){
        auto v=x.signs(m);
        U h=init;
        for(int j=0;j<5;j++){
            int d=D[j];
            h+=ca[j]*(5*dot(v,v,d))+cb[j]*(dot(v,x.a,d)+dot(x.a,v,d));
        }
        x.lift.push_back(h);
    }
}
int head[1<<16],prev_index[1<<18];
U pairs_h[1<<18];
int stamp[1<<16],epoch;
long long joins=0,probes=0;
bool verify(array<Row*,4> v,array<int,4> m){
    for(int d:D){
        int q=0,p=0,r=0;
        for(int i=0;i<4;i++){
            V b=v[i]->signs(m[i]);
            q+=dot(v[i]->f,v[i]->f,d);
            p+=dot(v[i]->a,v[i]->a,d)+5*dot(b,b,d);
            r+=dot(v[i]->a,b,d)+dot(b,v[i]->a,d);
            if(!d&&v[i]->kind==6){p+=20;r+=8;}
        }
        if(q!=(d?0:w)||p!=4*q||r)return false;
    }
    array<Word,4> rows;
    for(int i=0;i<4;i++)rows[i]=v[i]->expand(m[i]);
    for(int d=0;d<45;d++){
        int sum=0;
        for(const auto& x:rows)for(int k=0;k<45;k++){
            int shifted=add9(d%9,k%9)+9*((d/9+k/9)%5);
            sum+=x[k]*x[shifted];
        }
        if(sum!=(d?0:w))throw "incorrect lifted correlation";
    }
    cout<<w;
    for(const auto& x:rows){
        cout<<" ";
        for(int a:x)cout<<"-0+"[a+1];
    }
    cout<<endl;
    return true;
}
bool match(array<Row*,4> v){
    joins++;
    // Balance the two sides of the meet in the middle.
    sort(v.begin(),v.end(),[](auto x,auto y){return x->s<y->s;});
    swap(v[1],v[3]);
    if(v[0]->s+v[1]->s>v[2]->s+v[3]->s)swap(v[0],v[2]),swap(v[1],v[3]);
    for(auto& x:v)lifts(*x);
    epoch++;
    int pos=0;
    for(auto x:v[0]->lift)for(auto y:v[1]->lift){
        U h=x+y;
        int b=h>>48;
        pairs_h[pos]=h;
        prev_index[pos]=stamp[b]==epoch?head[b]:-1;
        stamp[b]=epoch;
        head[b]=pos++;
    }
    probes+=pos;
    int kmax=1<<v[2]->s;
    probes+=kmax*v[3]->lift.size();
    for(int k=0;k<kmax;k++){
        U want=ca[0]*(4*w)-v[2]->lift[k];
        int l=0;
        for(U y:v[3]->lift){
            U h=want-y;
            int b=h>>48;
            if(stamp[b]==epoch)for(int j=head[b];j>=0;j=prev_index[j])if(pairs_h[j]==h){
                if(verify(v,{j>>v[1]->s,j&((1<<v[1]->s)-1),k,l}))return true;
            }
            l++;
        }
    }
    return false;
}
int main(int argc,char** argv){
    mt19937_64 rng(argc>3?stoull(argv[3]):757861);
    for(int i=0;i<9;i++)for(int j=0;j<9;j++)plusTab[i][j]=add9(i,j);
    for(int i=0;i<5;i++)cf[i]=rng(),ca[i]=rng(),cb[i]=rng();
    w=argc>1?stoi(argv[1]):176;
    long long runs=argc>2?stoll(argv[2]):1000000;
    array<int,4> shape;
    switch(w){
        case 176: shape={1,1,1,1};break;
        case 177: shape={1,1,0,6};break;
        case 175: shape={0,0,2,3};break;
        case 173: shape={1,1,2,3};break;
        case 168: shape={1,3,8,5};break;
        case 167: shape={7,7,2,3};break;
        default:return 2;
    }
    using Type=pair<int,int>;
    vector<array<Type,4>> options;
    int holes[]={0,1,2,3,4,5,1,4,3};
    // At the trivial character, the squared sums add to w.
    for(int a=0;a<14;a++)for(int b=0;b<14;b++)for(int c=0;c<14;c++)for(int d=0;d<14;d++){
        if(a*a+b*b+c*c+d*d!=w)continue;
        array<int,4> vals={a,b,c,d};
        array<Type,4> candidate;
        bool ok=true;
        for(int i=0;i<4;i++){
            if((holes[shape[i]]+vals[i])%2!=1)ok=false;
            if(shape[i]==6&&vals[i]%4)ok=false;
            candidate[i]={shape[i],vals[i]};
        }
        if(ok)options.push_back(candidate);
    }
    for(auto& t:options)for(auto [s,r]:t)build(s,r);
    cerr<<"options "<<options.size()<<endl;
    if(options.empty())return 2;
    // Sample three compressed rows and look up a complementary fourth.
    for(long long j=1;j<=runs;j++){
        auto t=options[rng()%options.size()];
        shuffle(t.begin(),t.end(),rng);
        array<Row*,4> v;
        int norm=0;
        U h=cf[0]*w;
        for(int i=0;i<3;i++){
            auto& r=dataRows[t[i].first][t[i].second].rows;
            auto& x=r[rng()%r.size()];
            v[i]=&x;norm+=x.norm;h-=x.hash;
        }
        if(norm<w){
            auto& cls=dataRows[t[3].first][t[3].second];
            auto range=cls.index.equal_range(h);
            for(auto it=range.first;it!=range.second;it++){
                v[3]=&cls.rows[it->second];
                if(match(v)){cerr<<"success "<<j<<" joins "<<joins<<" probes "<<probes<<endl;return 0;}
            }
        }
        if(!(j%5000000)||j==runs)
            cerr<<"trials "<<j<<" joins "<<joins<<" probes "<<probes<<endl;
    }
    return 1;
}
