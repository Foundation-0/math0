// Oracle A. New implementation of the prime-major search in ../../full_solve_1073.
// Compile with -fopenmp and optionally -march=native for AVX512IFMA.
#include <algorithm>
#include <charconv>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#ifdef __AVX512IFMA__
#include <immintrin.h>
#endif
using U=uint64_t;
using W=unsigned __int128;
struct Hit { U n,q,v; };
static U X;

// For a known match modulo q, count the exponents through q^k < X.
static void lift(std::vector<Hit>& out,U q,U n) {
    U m=q, k=1;
    while (m <= (X-1)/q) m*=q, ++k;
    U v=1;
    if (k>1) {
        U s=1;
        for(U j=2;j<=n;++j) s=W(s)*j % m;
        ++s; v=0;
        while(s%q==0 && v<k) ++v,s/=q;
        if(!v) { std::fprintf(stderr,"spurious prime hit\n"); std::abort(); }
    }
    out.push_back({n,q,v});
}
static void block(std::vector<Hit>& out, const U* Q, unsigned size) {
    U L[8]={}, last=0;
    for(unsigned i=0;i<size;++i) {
        L[i]=std::min(Q[i]-1,(X-1)/Q[i]-1);
        last=std::max(last,L[i]);
    }
#ifdef __AVX512IFMA__
    // 52-bit Barrett quotient. Residue may be in [q,2q).
    if(size==8 && (W)2*Q[7]*last < (U(1)<<52)) {
        U rec[8];
        for(unsigned i=0;i<8;++i) rec[i]=(U(1)<<52)/Q[i];
        const auto z=_mm512_setzero_si512(), one=_mm512_set1_epi64(1);
        const auto c=_mm512_loadu_si512(rec), q=_mm512_loadu_si512(Q);
        const auto q1=_mm512_sub_epi64(q,one), q2=_mm512_add_epi64(q1,q);
        auto r=one;
        for(U n=1;n<=last;++n) {
            auto t=_mm512_madd52lo_epu64(z,r,_mm512_set1_epi64(n));
            auto d=_mm512_madd52hi_epu64(z,t,c);
            r=_mm512_sub_epi64(t,_mm512_madd52lo_epu64(z,d,q));
            unsigned match=_mm512_cmpeq_epi64_mask(r,q1)|_mm512_cmpeq_epi64_mask(r,q2);
            while(match) {
                unsigned i=__builtin_ctz(match);
                match&=match-1;
                if(n<=L[i]) lift(out,Q[i],n);
            }
        }
        return;
    }
#endif
    for(unsigned i=0;i<size;++i) {
        U r=1;
        for(U n=1;n<=L[i];++n) {
            r=(r*n)%Q[i];
            if(r==Q[i]-1) lift(out,Q[i],n);
        }
    }
}
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    const char* end=argv[1]+std::strlen(argv[1]);
    auto check=std::from_chars(argv[1],end,X);
    if(check.ec!=std::errc() || check.ptr!=end || X<4 || X>(U(1)<<46)) return 2;
    U top=0,f=1;
    for(U j=1;;++j) {
        f*=j;
        top=std::max(top,std::min(X-1,f+1)/(j+1));
        if(f>=X-2) break;
    }
    std::vector<U> ps;
    U root=1;
    while((root+1)*(root+1)<=top) ++root;
    std::vector<bool> flags(root+1,false);
    for(U i=3;i<=root;i+=2) if(!flags[i]) {
        ps.push_back(i);
        for(U k=i*i;k<=root;k+=2*i) flags[k]=true;
    }
    // Dynamic smaller jobs at the costly low end.
    std::vector<U> bounds;
    for(U a=3;a<=top;a+=std::clamp<U>((a/32)&~U(1),8192,1<<21)) bounds.push_back(a);
    bounds.push_back(top+1);
    std::vector<Hit> hits;
    if(top>=2) hits.push_back({1,2,1});
    const int jobs=int(bounds.size())-1;
    #pragma omp parallel
    {
        std::vector<Hit> local;
        #pragma omp for schedule(dynamic)
        for(int t=0;t<jobs;++t) {
            U a=bounds[t], b=bounds[t+1];
            std::vector<char> marked((b-a+1)/2,0);
            for(auto p:ps) {
                if(p*p>=b) break;
                U first=std::max(p*p,(a+p-1)/p*p);
                if(first%2==0) first+=p;
                for(U j=(first-a)/2;j<marked.size();j+=p) marked[j]=1;
            }
            U Q[8]; unsigned ct=0;
            for(U j=0;j<marked.size();++j) if(!marked[j]) {
                Q[ct++]=a+2*j;
                if(ct==8) block(local,Q,8),ct=0;
            }
            if(ct) block(local,Q,ct);
        }
        #pragma omp critical
        hits.insert(hits.end(),local.begin(),local.end());
    }
    std::sort(hits.begin(),hits.end(),[](const Hit& a,const Hit& b){return a.n!=b.n?a.n<b.n:a.q<b.q;});
    for(const auto& h:hits)
        if(std::printf("%lu %lu %lu\n",h.n,h.q,h.v)<0) return 3;
    return std::fflush(stdout)!=0;
}
