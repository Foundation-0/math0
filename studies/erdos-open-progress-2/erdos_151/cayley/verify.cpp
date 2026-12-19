#include <cstdint>
#include <bit>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint64_t;
using B=__uint128_t;
static int m,h,cap;
static M R, U, domain;
static M axis[64][64], shift[64], forbidden[64];
static B links[128];
static void check(bool yes) {
    if (!yes) {cerr<<"Rejected at layer "<<m<<" with R "<<R<<" and U "<<U<<"\n";exit(1);}
}
static char tag(){char x=0;cin>>x;check(!cin.fail());return x;}
static M value(){M t=0;cin>>t;check(!cin.fail());return t;}
static M readbits(){M t=value();check(t<=domain);return t;}
static M one(int x){return M(1)<<x;}
static int first(B y){return M(y)?__builtin_ctzll(M(y)):64+__builtin_ctzll(M(y>>64));}
static bool symmetric(M a){
    if(a&1)return false;
    for(int x=1;x<m;x++)if((a>>x&1)!=(a>>(m-x)&1))return false;
    return true;
}
// Identify internal differences in triangles from ordered adjacent pairs at 0.
static M support(M g){
    M t=0;
    for(int x=1;x<m;x++)if(g&one(x))
        for(int y=x+1;y<m;y++)if((g&one(y))&&(g&one(y-x)))t|=one(x)|one(y);
    return t;
}
// Bron-Kerbosch: every non-singleton maximal clique in the proposed subset
// must have an extender outside, except for a known touched pair in a layer.
static void maximal(B exposed,B used,B outside,int depth,int x,int y,M ignore){
    if(!(exposed|used)){
        if(depth>1&&!outside)check(depth==2&&ignore&&(axis[x][y]&ignore));
        return;
    }
    B tasks=exposed&~links[first(exposed|used)];
    while(tasks){
        int v=first(tasks);
        B b=B(1)<<v;
        tasks^=b;
        maximal(exposed&links[v],used&links[v],outside&links[v],depth+1,y,v,ignore);
        exposed^=b;
        used|=b;
    }
}
static void certify(M a,M b,M S,bool both){
    check(popcount(a)+popcount(b)==h);
    B chosen=a|(B(b)<<m), all=domain;
    if(both)all|=B(domain)<<m;
    for(B ps=chosen;ps;ps&=ps-1){
        int v=first(ps);
        int j=v%m;
        if(!both)links[v]=shift[j];
        else if(v<m){
            M across=((S)>>(m-j))|((S<<j)&domain);
            links[v]=shift[j]|(B(across)<<m);
        }else{
            M across=0;
            for(M p=S;p;p&=p-1)across|=one((m+j-countr_zero(p))%m);
            links[v]=(B(shift[j])<<m)|across;
        }
    }
    maximal(chosen,0,all^chosen,0,0,0,both?0:U);
}
static M choose(int n,int r){
    if(r<0 || r>n)return 0;
    M t=1;
    for(int i=1;i<=r;i++)t=t*(n+1-i)/i;
    return t;
}
static M expected(int singles,int pairs,int limit){
    M total=0;
    for(int a=0;a<=singles;a++)
        for(int b=0;b<=pairs&&2*b+a<=limit;b++)total+=choose(pairs,b);
    return total;
}
// Count all S containing 0, without quotienting by shifts. Add the empty set separately.
static M number(M present,M pool,M hit,int room){
    M z=(hit==U);
    if(room>0)while(pool){
        int x=countr_zero(pool);
        pool&=pool-1;
        M now=hit;
        for(M q=present;q;q&=q-1)now|=axis[x][countr_zero(q)]&R;
        z+=number(present|one(x),pool&~forbidden[x],now,room-1);
    }
    return z;
}
static M wc;
static void verify_cross(){
    M cover=0;
    unordered_set<M> visited;
    char t;
    while((t=tag())!='Z'){
        check(t=='W');
        M S=readbits(),a=readbits(),b=readbits(),hit=0;
        check(popcount(S)<=cap && (!S || (S&1)));
        vector<M> copies;
        if(!S)copies.push_back(0);
        for(M p=S;p;p&=p-1){
            int x=countr_zero(p);
            M rel=0;
            for(M q=S;q;q&=q-1)rel|=one((m+countr_zero(q)-x)%m);
            copies.push_back(rel);
            hit|=rel&R;
        }
        check(hit==U);
        sort(copies.begin(),copies.end());
        check(visited.insert(copies.front()).second);
        cover+=unique(copies.begin(),copies.end())-copies.begin();
        certify(a,b,S,true);
        ++wc;
    }
    for(int x=0;x<m;x++){
        forbidden[x]=0;
        for(int y=0;y<m;y++)if(axis[x][y]&R&~U)forbidden[x]|=one(y);
    }
    M demand=(!U);
    if(cap>0)demand+=number(1,(domain^1)&~forbidden[0],0,cap-1);
    check(cover==demand);
}
static void verify_patterns(M T){
    set<M> seen;
    char t;
    while((t=tag())!='E'){
        check(t=='P');
        U=readbits();
        check(symmetric(U)&&!(U&~R)&&popcount(U)<=cap*(cap-1)&&seen.insert(U).second);
        switch(tag()){
            case 'C':{
                M red=readbits();
                check(symmetric(red)&&!(red&~R)&&!(U&~red)&&!support(red)&&!support(R^red));
                break;
            }
            case 'Q':{
                check(!(U&~T));
                for(int x=0;x<m;x++)if(one(x)&(T|1))
                    for(int y=0;y<m;y++)if(one(y)&(T|1))check(axis[x][y]&(T|1));
                break;
            }
            case 'I':certify(readbits(),0,0,false);break;
            case 'F':verify_cross();break;
            default:check(false);
        }
    }
    check(seen.size()==expected(popcount(R)%2,popcount(R)/2,cap*(cap-1)));
}
int main(int argc,char**argv){
    ios_base::sync_with_stdio(false);cin.tie(nullptr);
    check(argc==3);
    int lo=atoi(argv[1]),hi=atoi(argv[2]);
    check(2<=lo && lo<=hi && hi<=49);
    for(m=lo;m<=hi;m++){
        check(tag()=='M'&&value()==M(m));
        h=2+(m>=3)+(m>=5)+(m>=7)+(m>=9)+(m>=12)+(m>=14)+(m>=18)+(m>=20)
          +(m>=24)+(m>=27)+(m>=30)+(m>=34)+(m>=37)+(m>=41)+(m>=46);
        domain=one(m)-1;
        for(int x=0;x<m;x++)for(int y=0;y<m;y++)
            axis[x][y]=one((x-y+m)%m)|one((y-x+m)%m);
        unordered_set<M> representatives;
        M volume=0;
        wc=0;
        char t;
        while((t=tag())!='N'){
            check(t=='R');
            R=readbits();
            cap=h-1-popcount(R);
            check(symmetric(R)&&cap>=0);
            set<M> images;
            for(int i=1;i<m;i++)if(gcd(i,m)==1){
                M image=0;
                for(int j=1;j<m;j++)if(R&one(j))image|=one(i*j%m);
                images.insert(image);
            }
            check(representatives.insert(*images.begin()).second);
            volume+=images.size();
            U=0;
            M T=support(R);
            for(int x=0;x<m;x++){
                shift[x]=0;
                for(int y=0;y<m;y++)if(R&axis[x][y])shift[x]|=one(y);
            }
            switch(tag()){
                case 'T':check(!T);break;
                case 'I':certify(readbits(),0,0,false);break;
                case 'B':verify_patterns(T);break;
                default:check(false);
            }
        }
        check(volume==expected(m%2==0,(m-1)/2,h-1));
        cout<<m<<" "<<h<<" "<<representatives.size()<<" "<<volume<<" "<<wc<<endl;
    }
    cin>>ws;
    check(cin.eof());
}
