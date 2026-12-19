// Exact exceptional rows and all columns in 2^0 <= n < 2^512.
// Build with g++ -O3 -std=c++20 below.cpp -lgmpxx -lgmp -o below
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Z=mpz_class;
using U=unsigned long;
using std::cout;
constexpr std::array<int,4> primes{2,3,5,7};
struct Parameter { int i,m,A,d; };
constexpr std::array<Parameter,4> configs{{{4,6,5,17},{5,5,6,18},{6,7,10,30},{8,8,15,45}}};
struct Statistics {
    long long processed=0,survived=0,partials=0,columns=0,bad=0;
    U largest=0;
};
std::array<Statistics,4> stats;
Z power(const Z &x,int a) {
    Z r;
    mpz_pow_ui(r.get_mpz_t(),x.get_mpz_t(),a);
    return r;
}
Z invert(const Z &x,const Z &m) {
    Z inv;
    if (!mpz_invert(inv.get_mpz_t(),x.get_mpz_t(),m.get_mpz_t()))
        throw std::logic_error("inverse does not exist");
    return inv;
}
struct Component { U p,w,t; };
std::vector<Component> factors(U n,U i,const Z &V) {
    std::vector<Component> f;
    Z check=1;
    for(U t=0;t<i;++t) {
        U x=n-t;
        auto record=[&](U p) {
            U w=1;
            while (x%p==0) x/=p,w*=p;
            if (p>i || (p==i && w>p)) {
                f.push_back({p,w,t});
                check*=(p==i ? w/p : w);
            }
        };
        if (x%2==0) record(2);
        for(U p=3;p*p<=x;p+=2)
            if (x%p==0) record(p);
        if (x>1) record(x);
    }
    if (check!=V) throw std::logic_error("factorization mismatch");
    std::sort(f.begin(),f.end(),[](auto a,auto b){return a.w>b.w;});
    return f;
}
bool divides(U n,U j,U p) {
    while (j) {
        if (j%p>n%p) return true;
        j/=p;
        n/=p;
    }
    return false;
}
void search_columns(U n,U i,const Z &V,Statistics &st) {
    const auto f=factors(n,i,V);
    Z m=1;
    std::vector<Z> residues{0};
    for (auto [p,w,t]:f) {
        if(m>n/2 || residues.empty()) break;
        std::vector<Z> next;
        Z inv=invert(m,w);
        for(const Z &a:residues) for(U s=0;s<=t;++s) {
            Z b=(s-a)*inv % w;
            if(b<0) b+=w;
            Z r=a+m*b;
            if(r<=n/2) next.push_back(r);
            ++st.partials;
        }
        m*=w;
        residues.swap(next);
    }
    for(const Z &a:residues) for(Z j=a;j<=n/2;j+=m) {
        if (j<=i) continue;
        ++st.columns;
        bool found=false;
        for(auto [p,w,t]:f) if (divides(n,j.get_ui(),p)) {
            found=true;
            break;
        }
        if (!found) {
            ++st.bad;
            cout<<"counterexample "<<n<<" "<<i<<" "<<j<<'\n';
        }
    }
}
void process(const Z &n) {
    for(int a=0;a<4;++a) {
        auto [i,m,A,d]=configs[a];
        if (n<2*(i+1)) continue;
        Statistics &st=stats[a];
        ++st.processed;
        Z v;
        mpz_bin_ui(v.get_mpz_t(),n.get_mpz_t(),i);
        for(int p:primes) if(p<i)
            while(mpz_divisible_ui_p(v.get_mpz_t(),p)) v/=p;
        if ((power(v,m)<<(2*A))>=power(n,d)) continue;
        if (!n.fits_ulong_p() || n>=power(2,62))
            throw std::overflow_error("extend trial division");
        U row=n.get_ui();
        st.largest=std::max(st.largest,row);
        ++st.survived;
        search_columns(row,i,v,st);
    }
}
int main() {
    if (sizeof(U)<8) throw std::logic_error("need 64-bit unsigned long");
    for(U n=1;n<65536;++n) process(n);
    long long boxes=0,hits=0,unique=0;
    for(int L=16;L<512;++L) {
        Z lo=power(2,L),hi=lo*2,D=power(2,8*L/7-5);
        std::set<Z> rows;
        for(auto p:primes) for(auto q:primes) if(p<q) {
            Z Q=q;
            while(p*Q<D) Q*=q;
            for(Z P=p;P<hi;P*=p) {
                while(Q>q && P*Q>=D*q) Q/=q;
                if (Q>=hi) continue;
                ++boxes;
                Z M=P*Q,y=P*invert(P,Q);
                if(M<D || (Q>q && M>=D*q)) throw std::logic_error("bound mismatch");
                for(int d=-7;d<=7;++d) {
                    // n = r + yd (mod M), s=r+d in [0,7]
                    Z base=y*d;
                    mpz_mod(base.get_mpz_t(),base.get_mpz_t(),M.get_mpz_t());
                    Z jump=lo-7-base;
                    mpz_cdiv_q(jump.get_mpz_t(),jump.get_mpz_t(),M.get_mpz_t());
                    for(Z b=base+jump*M;b<hi;b+=M)
                        for(int r=std::max(0,-d);r<=std::min(7,7-d);++r) {
                            Z n=b+r;
                            if(lo<=n && n<hi) {
                                rows.insert(n);
                                ++hits;
                            }
                        }
                }
            }
        }
        unique+=rows.size();
        for(const Z &n:rows) process(n);
    }
    cout<<"range=[1,2^512) raw_rows=65535 boxes="<<boxes<<" crt_hits="<<hits<<" crt_rows="<<unique<<'\n';
    long long bad=0;
    for(int a=0;a<4;++a) {
        const auto &s=stats[a];
        cout<<"i="<<configs[a].i<<" tested="<<s.processed<<" passed_poly="<<s.survived
            <<" largest="<<s.largest<<" crt_attempts="<<s.partials
            <<" lucas_checks="<<s.columns<<" bad="<<s.bad<<'\n';
        bad+=s.bad;
    }
    return bad!=0;
}
