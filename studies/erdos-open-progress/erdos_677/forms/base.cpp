// Direct coverage of x=2n+k+1 < 2^64 by determinant rows.
#include <gmpxx.h>
#include <iostream>
#include <algorithm>
#include <set>
#include <numeric>
#include <string>
#include <vector>
#include <stdexcept>
using namespace std;
using Z=mpz_class;
using U=unsigned long;
using D=__uint128_t;
#include "ratios.hpp"
constexpr U P=65537;
bool divisibility;
U table[P],reps,tests,eqs,hits;
Z poly(int k,Z x){
    Z r=1;
    for(int i=1;i<=k;++i)r*=x+(2*i-k-1);
    return r;
}
Z lcm_block(int k,Z x){
    Z r=1;
    for(int i=1;i<=k;++i){
        Z a=(x+(2*i-k-1))/2;
        mpz_lcm(r.get_mpz_t(),r.get_mpz_t(),a.get_mpz_t());
    }
    return r;
}
U reciprocal(U x){
    U r=1;
    for(int i=0;i<16;++i){ r=r*x%P;x=x*x%P; }
    if(r==0)throw runtime_error("inverse");
    return r;
}
void scan_slope(int k,U u,U v){
    const Z R=Z(1)<<160;
    Z B=(Z(u)<<(160*k))/v,A;
    mpz_root(A.get_mpz_t(),B.get_mpz_t(),k);
    if(A<R || A>=3*R)throw runtime_error("slope");
    vector<pair<Z,Z>> conv;
    Z c=A,d=R,p0=0,p1=1,q0=1,q1=0;
    while(d>0){
        Z w=c/d,p2=w*p1+p0,q2=w*q1+q0,rem=c%d;
        conv.emplace_back(p2,q2);
        c=d;d=rem;p0=p1;q0=q1;p1=p2;q1=q2;
    }
    size_t j=0;
    for(int s=0;s<64;++s){
        U X=U(1)<<s;
        if(2*D(X)<=U(k))continue;
        while(j+1<conv.size() && conv[j+1].second<=X)++j;
        const auto &[p,Q]=conv[j];
        if(Q<1 || Q>X || (abs(A*Q-p*R)+Q)*X>2*R)throw runtime_error("coverage");
        U q=Q.get_ui();
        Z inv;
        if(q>1 && !mpz_invert(inv.get_mpz_t(),p.get_mpz_t(),Q.get_mpz_t()))
            throw runtime_error("row");
        U end=4+U((D(3*k*k)*q)/X);
        U offset=(q-X%q)%q;
        U z=(offset+q-U(D(4)*inv.get_ui()%q))%q;
        U pm=mpz_fdiv_ui(p.get_mpz_t(),P),qm=q%P;
        U iq=qm?reciprocal(qm):0;
        U slope=pm*iq%P;
        for(long h=-4;h<=long(end);++h){
            U step=(P-h)*iq%P;
            for(D index=X+z;index<2*D(X);index+=q){
                U x=U(index);
                if(x<=U(k) || (x%2==U(k%2)))continue;
                ++reps;
                U xm=x%P,ym=(slope*xm+step)%P;
                if(qm && v*table[ym]%P!=u*table[xm]%P)continue;
                Z r=p*x-h;
                if(r%q!=0)throw runtime_error("residue");
                Z y=r/q;
                if(y<Z(x)+2*k || mpz_odd_p(y.get_mpz_t())!=int(x%2))continue;
                ++tests;
                if(v*poly(k,y)!=u*poly(k,Z(x)))continue;
                ++eqs;
                Z L=lcm_block(k,Z(x)),J=lcm_block(k,y);
                if(divisibility ? L%J==0 : L==J){
                    ++hits;
                    cout<<"HIT "<<k<<" "<<(x-k-1)/2<<" "<<(y-k-1)/2<<endl;
                }
            }
            z+=inv.get_ui();
            if(z>=q)z-=q;
        }
    }
}
vector<pair<int,int>> all_fractions(int k){
    int K=1;
    for(int i=2;i<=k;i++)K=lcm(K,i);
    vector<pair<int,int>> fr;
    for(int u=2;u<=K/k;u++)if((K/k)%u==0)
        for(int v=1;v<u;v++)if(gcd(u,v)==1)fr.emplace_back(u,v);
    if(int(fr.size())!=K/k-1)throw runtime_error("totient count");
    return fr;
}
int main(int argc,char **argv){
    if(argc>2 || (argc==2 && string(argv[1])!="divides"))return 2;
    divisibility=(argc==2);
    if(sizeof(U)!=8)return 2;
    for(int k=divisibility?3:8;k<=(divisibility?12:22);++k){
        for(U i=0;i<P;++i){
            U val=1;
            for(int j=1;j<=k;++j)val=val*(i+P+2*j-k-1)%P;
            table[i]=val;
        }
        reps=tests=eqs=0;
        const auto r=divisibility?all_fractions(k):ratios(k);
        for(auto [u,v]:r)scan_slope(k,u,v);
        cout<<"k="<<k<<" ratios="<<r.size()<<" rows_points="<<reps<<" products="<<tests
            <<" product_equal="<<eqs<<" cumulative_hits="<<hits<<endl;
    }
    return hits!=0;
}
