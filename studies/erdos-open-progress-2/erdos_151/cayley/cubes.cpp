#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
using namespace std;
using M=uint64_t;
static M links[64];
static M e(int j){return M(1)<<j;}
static bool valid(M possible,M extend){
    while(possible){
        int i=countr_zero(possible);
        possible&=possible-1;
        if(!(extend&links[i])||!valid(possible&links[i],extend&links[i]))return false;
    }
    return true;
}
static M get(M X,M pool,int k){
    if(!k)return X;
    while(popcount(pool)>=k){
        int i=countr_zero(pool);
        pool&=pool-1;
        if(valid(X&links[i],links[i]))
            if(M y=get(X|e(i),pool,k-1))return y;
    }
    return 0;
}
static int r,n,q;
static uint64_t total,tr,nontr,miss,discard;
static void test(M A){
    total++;
    bool triangle=false;
    for(int x=0;x<n;x++){
        links[x]=0;
        for(M s=A;s;s&=s-1)links[x]|=e(x^countr_zero(s));
        if((A&e(x))&&(A&links[x]))triangle=true;
    }
    if(!triangle){tr++;return;}
    if(popcount(A)>=8){
        for(int u=1;u<n;++u){
            int eigenvalue=0;
            for(M p=A;p;p&=p-1)eigenvalue+=(popcount(unsigned(u&countr_zero(p)))%2 ? -1 : 1);
            if(eigenvalue < 2*popcount(A)-20){discard++;return;}
        }
    }
    if(r==6&&popcount(A)==8){
        M T=0;for(M p=A;p;p&=p-1)if(A&links[countr_zero(p)])T|=p&-p;
        int sum=0;for(M p=A^T;p;p&=p-1)sum^=countr_zero(p);
        if(popcount(T)==3&&sum==0){return;}
    }
    M w=get(1,(n==64?~M(0):e(n)-1)^1,q-1);
    if(!w){miss++;if(miss<=10)cerr<<"fail "<<r<<" "<<A<<"\n";return;}
    nontr++;
    cout<<r<<" "<<A<<" "<<w<<"\n";
}
static void enumerate(M A,M rest,int count){
    test(A);
    if(!count)return;
    while(rest){
        M v=rest&-rest;
        rest^=v;enumerate(A|v,rest,count-1);
    }
}
int main(){
    ios_base::sync_with_stdio(false);
    for(r=1;r<=6;r++){
        n=1<<r;
        q=(21*n+63)/64;
        M base=0;
        for(int j=0;j<r;j++)base|=e(1<<j);
        enumerate(base,((n==64?~M(0):e(n)-1)^1)^base,9-r);
        cerr<<r<<" "<<total<<" "<<tr<<" "<<nontr<<" "<<miss<<" "<<discard<<"\n";
    }
}
