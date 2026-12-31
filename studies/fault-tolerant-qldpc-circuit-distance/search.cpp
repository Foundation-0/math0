// Exact weight-bounded search in the final-syndrome projection.
// stdin is an ordered list of columns with their orbits and quotient labels.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <array>
#include <cstdlib>
#include <ctime>
using namespace std;
using S=__uint128_t;
using U=uint64_t;
int pop(S x){return __builtin_popcountll((U)x)+__builtin_popcountll(x>>64);}
int bit(S x){return (U)x?__builtin_ctzll((U)x):64+__builtin_ctzll(x>>64);}
constexpr int M=1024,K=32;
S c[M],adj[128];
U lab[M];
int orb[M],F[K],st[M],ns;
bool banned[M];
vector<int> rows[128];
int n,r,cap,dmax;
long long nodes,hits,limit;
int stop;
// Negative filters only. The table includes shorter tails as well.
U two[1<<16],three[1<<22];
unsigned indexOf(S v){
    U h=((U)v^((U)(v>>64)*0xc6a4a7935bd1e995ULL))*0x9e3779b97f4a7c15ULL;
    return h>>36;
}
void mark(U*table, unsigned h){table[h>>6]|=U(1)<<(h%64);}
bool test(U*table,unsigned h){return (table[h>>6]>>(h%64))&1;}
void prepare(){
    for(int i=0;i<=n;++i)for(int j=i+1;j<=n;++j){
        S a=c[i]^c[j];
        mark(two,indexOf(a)% (1<<22));
        if(cap>=8){
            mark(three,indexOf(a));
            for(int k=j+1;k<n;++k)mark(three,indexOf(a^c[k]));
        }
    }
}
void walk(S s,U l,int b){
    ++nodes;
    if(!s){
        if(l){
            ++hits;
            cout<<cap-b;
            for(int i=0;i<cap-b;++i) cout<<" "<<F[i];
            cout<<"\n";
            if(stop){cout.flush();exit(0);}
        }
        return;
    }
    if(b==0 || pop(s)>dmax*b)return;
    if(b==2 && !test(two,indexOf(s)%(1<<22)))return;
    if(b==3 && cap>=8 && !test(three,indexOf(s)))return;
    S left=s;
    int pick=-1,sz=M+1,pack=0;
    while(left){
        int a=bit(left);
        if(++pack>b)return;
        left &= ~adj[a];
        if((int)rows[a].size()<sz){sz=rows[a].size();pick=a;}
    }
    if(b==1){
        for(int j:rows[pick])if(c[j]==s && !banned[j] && (l^lab[j])){
            F[cap-1]=j;
            walk(0,l^lab[j],0);
        }
        return;
    }
    int save=ns;
    for(int j:rows[pick])if(!banned[j]){
        st[ns++]=j;banned[j]=true;
        F[cap-b]=j;
        walk(s^c[j],l^lab[j],b-1);
    }
    while(ns>save)banned[st[--ns]]=false;
}
int main(int argc,char**argv){
    cin>>n>>r>>cap>>stop;
    if(n>=M||r>128||cap>=K)return 2;
    for(int i=0;i<n;++i){
        U x,y;
        cin>>orb[i]>>x>>y>>lab[i];c[i]=((S)y<<64)|x;
        dmax=max(dmax,pop(c[i]));
        for(S t=c[i];t;t&=t-1){
            int j=bit(t);
            rows[j].push_back(i);adj[j]|=c[i];
        }
    }
    if(!cin)return 2;
    prepare();
    for(int i=0;i<n;){
        banned[i]=true;F[0]=i;
        walk(c[i],lab[i],cap-1);
        int o=orb[i];
        while(i<n&&orb[i]==o)banned[i++]=true;
    }
    cerr<<cap<<" "<<nodes<<" "<<hits<<" "<<(double)clock()/CLOCKS_PER_SEC<<"\n";
}
