// Direct search over runs of divisors of M(n,k), with no separate m bound.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <algorithm>
#include <stdexcept>
using namespace std;
constexpr unsigned N=32768,B=128,D=4*(N+B)+B;
using Z=mpz_class;
Z block(unsigned s,unsigned k) {
    Z r=1;
    for(unsigned i=1;i<=k;i++)mpz_lcm_ui(r.get_mpz_t(),r.get_mpz_t(),s+i);
    return r;
}
int main(){
    vector<unsigned> prime(D+1),power(D+1),rest(D+1);
    for(unsigned p=2;p<=D;++p)if(!prime[p])
        for(unsigned i=p;i<=D;i+=p)prime[i]=p;
    for(unsigned i=2;i<=D;++i){
        unsigned a=i;
        do {a/=prime[i];} while(a%prime[i]==0);
        rest[i]=a;power[i]=i/a;
    }
    vector<unsigned long> ct(B+1),eq(B+1);
    vector<unsigned> need(D+1);
    unsigned long long anchors=0;
    for(unsigned n=0;n<=N;++n){
        unsigned last=4*(n+B);
        for(unsigned i=2;i<=last+B;++i)
            need[i]=max(need[rest[i]],power[i]-n%power[i]);
        for(unsigned m=n+1;m<=last;++m){
            unsigned cap=min(B,m-n);
            if(need[m+1]>cap)continue;
            ++anchors;
            unsigned required=0;
            for(unsigned i=1;i<=cap;++i){
                required=max(required,need[m+i]);
                if(required>cap)break;
                if(required>i)continue;
                Z left=block(n,i),right=block(m,i);
                if(left%right!=0)throw runtime_error("divisor mismatch");
                ++ct[i];
                if(left==right){
                    ++eq[i];
                    cout<<"HIT "<<n<<" "<<m<<" "<<i<<" "<<left<<endl;
                }
            }
        }
    }
    cout<<"n=0.."<<N<<" k=1.."<<B<<" anchors="<<anchors<<'\n';
    unsigned long found=0;
    for(unsigned i=1;i<=B;++i){
        if(ct[i])cout<<"k="<<i<<" divides="<<ct[i]<<" equal="<<eq[i]<<'\n';
        found+=eq[i];
    }
    cout<<"equal_total="<<found<<endl;
    return found!=0;
}
