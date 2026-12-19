#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Mask = uint64_t;
inline Mask bit(int i){return Mask(1)<<i;}
inline int ix(Mask a){return countr_zero(a);}
inline Mask low(Mask a){return a & -a;}
inline int wt(Mask a){return popcount(a);}
int target(int n) {
    int h=0;
    for (int x:{1,3,6,9,14,18,23,28,36,40,47,53,60,67,74,82,92,100}) h+= (x<=n);
    return h;
}
using Wide=__uint128_t;
inline Wide big(int i){return Wide(1)<<i;}
inline int idx(Wide a){return Mask(a)?ix(a):64+ix(a>>64);}
struct Layer {
    int m,h;
    Mask full,U;
    array<Mask,64> nbh;
    Mask rot(Mask a,int i)const{return ((a<<i)&full)|(a>>(m-i));}
    Mask mul(Mask a,int u)const{
        Mask b=0; for(;a;a-=low(a)) b|=bit(ix(a)*u%m);
        return b;
    }
    // Only a required pair touched by a mixed triangle may be ignored.
    bool good(Mask K,Mask candidates,Mask link) const{
        if(wt(K)>=2 && !link){
            if(wt(K)!=2)return false;
            return U&bit((m+ix(K)-ix(K-low(K)))%m);
        }
        while(candidates){
            int x=ix(candidates); candidates^=bit(x);
            if(!good(K|bit(x),candidates&nbh[x],link&nbh[x]))return false;
        }
        return true;
    }
    Mask extend(Mask X,Mask P,int k)const{
        if(k<=0)return X;
        while(wt(P)>=k){
            int x=ix(P); P^=bit(x);
            if(!good(bit(x),nbh[x]&X,nbh[x]))continue;
            if(auto W=extend(X|bit(x),P,k-1))return W;
        }
        return 0;
    }
    Mask active(Mask R)const{
        Mask A=0;for(Mask p=R;p;p-=low(p))
            if(rot(R,ix(p))&R)A|=low(p);
        return A;
    }

    // For each R, U consists of internal differences touched by a mixed triangle.
    // Try a triangle-free subgraph covering all internal triangles and all U edges.
    bool coloring(Mask R,Mask T)const{
        Mask floating=T&~U;
        for(Mask p=floating;;p=(p-1)&floating){
            if(mul(p,m-1)==p&&!active(U|p)&&!active(R&~(U|p))){
                cout<<"C "<<(U|p)<<"\n";
                return true;
            }
            if(!p)return false;
        }
    }

    array<Wide,128> adj;
    bool test(Wide candidates,Wide link) const{
        while(candidates){
            int x=idx(candidates); candidates^=big(x);
            if(!(link&adj[x])||!test(candidates&adj[x],link&adj[x]))return false;
        }
        return true;
    }
    Wide witness=0;
    bool grow(Wide X,Wide P,int k){
        if(!k){witness=X;return true;}
        while(wt(Mask(P))+wt(Mask(P>>64))>=k){
            int x=idx(P);P^=big(x);
            if(test(X&adj[x],adj[x])&&grow(X|big(x),P,k-1))return true;
        }
        return false;
    }
    bool fullcheck(Mask S){
        Mask neg=mul(S,m-1);
        for(int i=0;i<m;i++){
            adj[i]=nbh[i]|(Wide(rot(S,i))<<m);
            adj[i+m]=(Wide(nbh[i])<<m)|rot(neg,i);
        }
        Wide P=big(2*m)-1;
        for(int z=0;z<3;z++){
            Wide X=0;
            int k=h;
            for(int i=0;i<m*2;i++){
                int x=z? (i/2)+(i%2)*m:i;
                if(z==2&&x>=m)x=3*m-1-x;
                if(test(X&adj[x],adj[x])){
                    X|=big(x); if(!--k){witness=X;return true;}
                }
            }
        }
        return grow(1,P^1,h-1);
    }
    uint64_t checked,bad,rpatterns,split,lift,partition,need;
    void emit(Mask S){
        checked++;
        if(!fullcheck(S)){
            cerr<<"Unresolved "<<m<<" "<<nbh[0]<<" "<<S<<endl;
            exit(2);
        }
        cout<<"W "<<S<<" "<<(Mask(witness)&full)<<" "<<Mask(witness>>m)<<"\n";
    }
    void subsets(Mask S,Mask P,int k,Mask touched,Mask R){
        if(touched==U){
            bool canon=true;
            for(Mask x=S;x;x-=low(x))
                if(rot(S,m-ix(x))<S){canon=false;break;}
            if(canon)emit(S);
        }
        if(!k)return;
        while(P){
            Mask b=low(P); P^=b;
            Mask diff=rot(S,m-ix(b))&R;
            subsets(S|b,P&~rot(R&~U,ix(b)),k-1,touched|diff|mul(diff,m-1),R);
        }
    }
    void patterns(Mask R,Mask T,Mask rem,Mask Y,int s){
        if(rem){
            Mask t=low(rem)|bit(m-ix(rem));
            patterns(R,T,rem^t,Y,s);patterns(R,T,rem^t,Y|t,s);
            return;
        }
        U=Y;
        if(wt(U)>s*(s-1))return;
        rpatterns++;cout<<"P "<<U<<" ";
        if(coloring(R,T)){split++;return;}
        if(!(U&~T)){
            bool ok=true;
            for(Mask q=T;q;q-=low(q))if(rot(T|1,ix(q))!=(T|1))ok=false;
            if(ok){partition++;cout<<"Q\n";return;}
        }
        if((U&~T))if(auto witness=extend(1,full^1,h-1)){
            cout<<"I "<<witness<<"\n";
            lift++;return;
        }
        need++;
        cout<<"F\n";
        if(!U)emit(0);
        if(s)subsets(1,full&~(1|(R&~U)),s-1,0,R);
        cout<<"Z\n";
    }
    void scan(int N){
        *this=Layer{};
        m=N;h=target(2*m);full=bit(m)-1;
        uint64_t nn=0, tr=0, hi=0;
        for (Mask p=0;p<bit(m/2);++p){
            if(wt(p)*2>h)continue;
            Mask R=0;
            for(Mask q=p;q;q-=low(q))R|=bit(ix(q)+1)|bit(m-ix(q)-1);
            int d=wt(R);
            if(d>=h) continue;
            bool canon=true;
            for(int u=2;u*2<m;++u)if(gcd(u,m)==1&&mul(R,u)<R){canon=false;break;}
            if(!canon)continue;
            nn++;
            cout<<"R "<<R<<" ";
            Mask T=active(R);
            if(!T){tr++;cout<<"T\n";continue;}
            U=0;
            for(int i=0;i<m;i++)nbh[i]=rot(R,i);
            if(auto w=extend(1,full^1,h-1)){hi++;cout<<"I "<<w<<"\n";continue;}
            cout<<"B\n";
            patterns(R,T,R,0,h-1-d);
            cout<<"E\n";
        }
        cout<<"N\n";
        cerr <<m<<" "<<h<<" "<<nn<<" "<<tr<<" "<<hi<<" "<<rpatterns<<" "<<split<<" "<<partition<<" "<<lift<<" "<<need<<" "<<checked<<" "<<bad<<endl;
    }
};
int main(int argc,char**argv){
    ios_base::sync_with_stdio(false);
    if(argc!=3 || atoi(argv[1])<2 || atoi(argv[2])>49 || atoi(argv[2])<atoi(argv[1]))return 1;
    Layer s;
    for(int m=atoi(argv[1]);m<=atoi(argv[2]);m++){cout<<"M "<<m<<"\n";s.scan(m);}
}
