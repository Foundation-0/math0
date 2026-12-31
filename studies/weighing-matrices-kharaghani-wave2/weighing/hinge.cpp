// Kharaghani pairs (U,S),(V,S),(C,D),(E,F).
// S,C,D,E,F,U+V are even. U and V have opposite holes at 1 and -1.
// Modulo 4 the sign variables in U and V satisfy one linear system.
#include <bits/stdc++.h>
using namespace std;
using u64=uint64_t;
u64 seed;
unsigned pick(unsigned b){
    seed^=seed<<13; seed^=seed>>7; seed^=seed<<17;
    return uint32_t(seed>>16)*u64(b)>>32;
}
int signbit1(){return pick(2)*2-1;}
int m,l,a[7][96],h[16],mult[7]={1,1,2,1,1,1,1};
struct Move{int row,x;};
int mod(int i){return (i+m)%m;}
int exact(int k){
    int t=0;
    for(int r=0;r<7;r++)for(int i=0;i<m;i++)
        t+=mult[r]*a[r][i]*a[r][mod(i+k)];
    return t;
}
void put(int r,int i,int v){
    a[r][i]=a[r][i+m]=a[r][i+2*m]=v;
}
void flip(Move t){
    auto [r,i]=t;
    int *p=a[r]+m, v=-2*p[i], c=v*mult[r];
    for(int k=1;k<=l;k++)h[k]+=c*(p[i-k]+p[i+k]);
    put(r,i,v/2);
    if(i){
        int j=m-i;
        for(int k=1;k<=l;k++)h[k]+=c*(p[j-k]+p[j+k]);
        put(r,j,v/2);
    }
}
int cost(){
    int c=0;
    for(int k=1;k<=l;k++)c+=h[k]*h[k];
    return c;
}
vector<vector<Move>> moves;
bool init(int w){
    // Center multiplicity and each noncentral parity are forced by the weight.
    memset(a,0,sizeof a);
    int d=8*m-w-2;
    vector<int> centers;
    for(int c=0;c<128;c++){
        if((c&1)!=((c>>1)&1))continue;
        int t=__builtin_popcount(c)+((c>>2)&1);
        if(t<=d&&(d-t)%4==0)centers.push_back(c);
    }
    if(centers.empty())return false;
    int mask=centers[pick(centers.size())];
    for(int r=0;r<7;r++){
        if((mask>>r)&1)d-=mult[r];
        else put(r,0,signbit1());
        for(int x=1;x<=l;x++){
            int v=signbit1();
            put(r,x,v);put(r,m-x,v);
        }
    }
    put(0,1,0);put(1,m-1,0);put(1,1,a[0][m-1]);
    for(int j=0;j<d/4;){
        int x=1+pick(l),u=pick(7),v=pick(7);
        if(u<2)v=1-u;else if(u==2)v=2;
        else if(v<=2||u==v)continue;
        if((x==1&&(u<=1||v<=1))||!a[u][x]||!a[v][x])continue;
        put(u,x,0);put(u,m-x,0);put(v,x,0);put(v,m-x,0); j++;
    }
    if(exact(0)!=w)throw logic_error("weight");
    unsigned goal=0;
    for(int k=1;k<=l;k++){
        h[k]=exact(k);
        if(h[k]&1)throw logic_error("parity");
        goal|=((h[k]&2)>>1)<<(k-1);
    }
    moves.clear();
    vector<Move> vars;
    unsigned basis[16]={},repr[16]={};
    auto reduce=[&](unsigned &z,unsigned &v){
        while(z){
            int i=__builtin_ctz(z);
            if(!basis[i])break;
            z^=basis[i];v^=repr[i];
        }
    };
    auto apply=[&](unsigned v,bool now){
        vector<Move> b;
        while(v){
            Move e=vars[__builtin_ctz(v)]; v&=v-1;
            if(now)flip(e);else b.push_back(e);
        }
        if(!now)moves.push_back(b);
    };
    for(int r=0;r<7;r++)for(int x=0;x<=l;x++){
        if(!a[r][x]||(!x&&r>=2)||(x==1&&r<2))continue;
        Move e{r,x};
        if(r>=2){moves.push_back({e});continue;}
        unsigned v=1u<<vars.size(),z=goal;
        vars.push_back(e);flip(e);
        for(int k=1;k<=l;k++)z^=((h[k]&2)>>1)<<(k-1);
        flip(e);
        reduce(z,v);
        if(z){
            int i=__builtin_ctz(z);basis[i]=z;repr[i]=v;
        }else apply(v,false);
    }
    unsigned v=0;
    reduce(goal,v);
    if(goal)return false;
    apply(v,true);
    for(int k=1;k<=l;k++)if(h[k]%4)throw logic_error("residue");
    return true;
}
#ifndef JOIN_SEARCH
void solve(int w,int runs,int steps){
    int low=INT_MAX,good=0; long long trials=0;
    for(int j=0;j<runs;j++){
        if(!init(w))continue;
        good++;
        int old=cost();
        for(int step=0;step<steps;step++){
            if(old<low)low=old;
            if(!old){
                if(exact(0)!=w)throw logic_error("weight");
                for(int k=1;k<m;k++)if(exact(k))throw logic_error("correlation");
                cout<<8*m<<" "<<w;
                for(int r:{0,2,1,2,3,4,5,6}){
                    cout<<" ";
                    for(int k=0;k<m;k++)cout<<"-0+"[a[r][k]+1];
                }
                cout<<endl;
                cerr<<8*m<<" "<<w<<" "<<good<<" "<<trials<<" 0\n";return;
            }
            trials++;
            auto& b=moves[pick(moves.size())];
            for(auto e:b)flip(e);
            int next=cost(),delta=next-old;
            int t=step%4000, heat=(16+((4000-t)*110)/4000)*w/160;
            if(delta<=0||(delta<heat*7&&pick(1u<<min(22,delta*2/heat))==0))
                old=next;
            else for(auto e:b)flip(e);
        }
    }
    cerr<<8*m<<" "<<w<<" "<<good<<" "<<trials<<" "<<low<<"\n";
}
int main(int argc,char**argv){
    if(argc<6)return 1;
    m=atoi(argv[1]);l=m/2;
    if(m<17||m>31||m%2==0)return 1;
    for(int i=5;i<argc;i++){
        int w=atoi(argv[i]); if(w<4*m||w>8*m-3||!(w&1))return 2;
        seed=123456789ULL*w+atoi(argv[4]);solve(w,atoi(argv[2]),atoi(argv[3]));
    }
    return 0;
}
#endif
