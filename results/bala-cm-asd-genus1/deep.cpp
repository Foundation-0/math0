// Deep exact grid, common-denominator Horner accumulation, one inversion at end.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <tuple>
#include <algorithm>
using namespace std;
using U=uint64_t;
using I=int64_t;
struct Ring {
    int p; U q=1, pp[15];
    explicit Ring(int prime):p(prime){for(int i=0;i<=14;i++){pp[i]=q;if(i<14)q*=p;}}
    U mul(U x,U y)const{return (__uint128_t)x*y%q;}
    U power(U a,U b)const{U t=1;for(;b;b/=2,a=mul(a,a))if(b&1)t=mul(a,t);return t;}
    int val(U x)const{int v=0;while(v<14&&x%p==0)x/=p,++v;return v;}
    U strip(I x,int& e,int sign)const{
        while(x%p==0)x/=p,e+=sign;
        return x<0?q+x:x;
    }
    U sum(int n,int m,int s)const{
        U num=power(q-4,n),den=1,h=num; int e=0;
        for(int k=1;k<=n;k++){
            if(m<0 && s*k>=-m*n)break;
            U a=mul(strip(n-k+1,e,1),strip(2*k-1,e,1));
            U b=strip(k,e,-2);
            b=mul(q-2,mul(b,b));
            for(int j=s*k-s+1;j<=s*k;j++){
                a=mul(a,strip(I(m)*n+j,e,1));
                b=mul(b,strip(j,e,-1));
            }
            num=mul(num,a);den=mul(den,b);
            if(e<0)throw logic_error("negative valuation");
            h=(mul(h,b)+(e<14?mul(num,pp[e]):0))%q;
        }
        return mul(h,power(den,q-q/p-1));
    }
    int trace(int s)const{
        int t=p;
        for(int x=0;x<p;x++)for(int y=0;y<p;y++)
            t-=((y*y-x*x*x-(s==4?-x:s==6?-1:1))%p==0);
        return t;
    }
    U factor(U x,U y,U z,int a)const{
        return (x+q-mul((q+I(p)*a)%q,y)+mul(pp[3],z))%q;
    }
};
int main(){
    vector<tuple<int,int,int,int>> jobs;
    for(int p:{5,7,11,13,17,19})for(int s:{3,4,6})for(int m:{-p,-3,-2,-1,0,1,2,3,p})for(int n:{1,2,3})
        jobs.emplace_back(p,s,m,n);
    for(int s:{3,4,6}){jobs.emplace_back(13,s,13,5);jobs.emplace_back(5,s,-1,5);jobs.emplace_back(7,s,2,7);}
    // Static output order, dynamic work distribution.
    vector<vector<U>> ans(jobs.size(),vector<U>(6));
    #pragma omp parallel for schedule(dynamic,1) num_threads(6)
    for(int i=int(jobs.size())-1;i>=0;i--){
        auto [p,s,m,n]=jobs[i]; Ring R(p);
        for(int r=0;r<=5;r++,n*=p)ans[i][r]=R.sum(n,m,s);
    }
    cout<<"p,s,m,n,V0,V1,V2,V3,V4,V5,a,b,Q2,Q3,Q4,Q5,P4,P5\n";
    for(unsigned i=0;i<jobs.size();i++){
        auto [p,s,m,n]=jobs[i]; Ring R(p); auto &v=ans[i];U d[6]={},f[6]={};
        int a=R.trace(s==6?3:s),b=R.trace(s);
        cout<<p<<","<<s<<","<<m<<","<<n;
        for(U x:v)cout<<","<<x;
        cout<<","<<a<<","<<b;
        for(int r=1;r<=5;r++){
            d[r]=(v[r]+R.q-v[r-1])%R.q;
            if(r>=2)f[r]=R.factor(d[r],d[r-1],d[r-2],a),cout<<","<<R.val(f[r]);
        }
        for(int r=4;r<=5;r++)cout<<","<<R.val(R.factor(f[r],f[r-1],f[r-2],b));
        cout<<"\n";
    }
}
