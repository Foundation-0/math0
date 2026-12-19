// Exact streaming evaluation. Odd moduli use Montgomery reduction at radix 2^128.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t;
using W=uint64_t;
using I=int64_t;
string decimal(U x){
    string t;
    do {t+=char('0'+x%10);x/=10;}while(x);
    reverse(t.begin(),t.end());return t;
}
struct Ring {
    int p,c;
    U q=1,inv=1,one=1,rr,pp[64];
    static U hi(U a,U b){
        U x=W(a),y=W(b),z=a>>64,t=b>>64;
        U h=x*t+((x*y)>>64),l=z*y+W(h);
        return z*t+(h>>64)+(l>>64);
    }
    U mul(U a,U b)const{
        if(p==2)return (a*b)&(q-1);
        U l=a*b,k=l*inv;
        U x=hi(a,b)+hi(k,q)+(l!=0);
        return x>=q?x-q:x;
    }
    U power(U a,U n)const{
        U t=one;for(;n;n/=2,a=mul(a,a))if(n&1)t=mul(a,t);return t;
    }
    Ring(int prime,int cap):p(prime),c(cap){
        for(int i=0;i<c;i++){
            q*=p;if(q>=(U(1)<<120))throw logic_error("precision");
        }
        if(p!=2){
            for(int i=0;i<7;i++)inv*=2-q*inv;
            inv=-inv;
            for(int i=0;i<128;i++)one=one*2%q;
        }
        rr=one;
        if(p!=2)for(int i=0;i<128;i++)rr=rr*2%q;
        pp[0]=one; for(int i=1;i<c;i++)pp[i]=mul(pp[i-1],mul(rr,p));
    }
    U strip(I x,int& e,int sign) const{
        if(!x)throw logic_error("zero");
        while(x%p==0)x/=p,e+=sign;
        if(U(abs(x))>=q)throw logic_error("range");
        return x<0?q-abs(x):U(x);
    }
    U sum(I n,I m,I s)const{
        int e=0;
        U a0=strip(-4,e,1),num=power(mul(a0,rr),n),den=one;
        e*=n;
        U h=e<c?mul(num,pp[e]):0;
        for(I k=1;k<=n;k++){
            if(m<0 && s*k>=-m*n)break;
            U a=strip(n-k+1,e,1),d=strip(2*k-1,e,1);
            a=mul(a,d);
            U b=strip(k,e,-2);b=mul(b,b);
            b=mul(b,mul(rr,strip(-2,e,-1)));
            for(I j=s*k-s+1;j<=s*k;j++){
                a=mul(a,strip(m*n+j,e,1));
                b=mul(b,strip(j,e,-1));
            }
            // The same extra inverse radix occurs in both products.
            num=mul(num,a);den=mul(den,b);
            if(e<0)throw logic_error("order");
            h=mul(h,b)+(e<c?mul(num,pp[e]):0);
            if(h>=q)h-=q;
        }
        U invden=power(den,q-q/p-1);
        if(mul(invden,den)!=one)throw logic_error("inverse");
        return mul(mul(h,invden),1);
    }
};
int main(){
    vector<array<int,6>> jobs;
    int p,s,m,n,r,c;
    while(cin>>p>>s>>m>>n>>r>>c)jobs.push_back({p,s,m,n,r,c});
    vector<string> out(jobs.size());
    #pragma omp parallel for schedule(dynamic,1) num_threads(7)
    for(int i=0;i<int(jobs.size());i++){
        auto [P,S,M,N,R,C]=jobs[i];Ring ring(P,C);
        string row;
        for(int x:jobs[i])row+=to_string(x)+",";
        for(int j=0;j<=R;j++){
            row+=decimal(ring.sum(N,M,S))+(j==R?"\n":",");
            if(j<R)N*=P;
        }
        out[i]=row;
    }
    for(auto &row:out)cout<<row;
}
