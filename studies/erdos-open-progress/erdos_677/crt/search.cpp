// Exhaustive common-prime-power congruence sieve. See README.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <omp.h>

using u64 = std::uint64_t;
using i64 = std::int64_t;
using u32 = std::uint32_t;
constexpr int WIDTH = 1<<17, PAD = 512, LOWER = 8;
constexpr u64 LIMIT = 100000000000ull;
struct Stats {
    u64 starts = 0, all_pairs = 0, filtered = 0, trials = 0, centers = 0;
    u64 full = 0, hits = 0, maxk = 0;
    void add(Stats b) {
        starts+=b.starts; all_pairs+=b.all_pairs; filtered+=b.filtered; trials+=b.trials;
        centers+=b.centers; full+=b.full; hits+=b.hits; maxk=std::max(maxk,b.maxk);
    }
};

struct Pow { u64 power,inv; };
u64 inverse_odd(u64 p) {
    u64 v=1;
    for(int j=0;j<6;j++) v *= (2-p*v);
    return v;
}
std::vector<Pow> powers(u64 end) {
    std::vector<Pow> out;
    std::vector<bool> composite(500000);
    for(u64 p=2;p*p<=end;++p) if(!composite[p]) {
        for(u64 z=p*p;z<composite.size();z+=p) composite[z]=true;
        for(u64 z=p;z<=end;z*=p) out.push_back({z,p==2?0:inverse_odd(p)});
    }
    std::sort(out.begin(),out.end(),[](auto a,auto b){return a.power<b.power;});
    return out;
}
// Given n and a maximal k bound, reject n by necessary congruences,
// then test each surviving k by an exact GMP LCM.
void exact(u64 m, u64 n, int K, const u64* A, Stats& st) {
    K=std::min<u64>(K,m-n);
    if(K<LOWER) return;
    int need=LOWER;
    for(int h=1;h<=K;h++) {
        u64 q=A[h];
        u64 dist=q-n%q;
        if(dist>u64(K)) {K=h-1;break;}
        if(h<=LOWER) need=std::max(need,int(dist));
    }
    if(need>K) return;
    mpz_class x=1,y=1;
    for(int h=1;h<=K;h++) {
        u64 q=A[h];
        need=std::max(need,int(q-n%q));
        mpz_lcm_ui(x.get_mpz_t(),x.get_mpz_t(),m+h);
        mpz_lcm_ui(y.get_mpz_t(),y.get_mpz_t(),n+h);
        if(h>=need) {
            st.full++;
            if(x==y) {
                st.hits++;
                #pragma omp critical
                std::cout << "HIT n="<<n<<" m="<<m<<" k="<<h<<" M="<<x<<std::endl;
            }
        }
    }
}
// q and r are powers of distinct primes. Return q^{-1} mod r.
u64 inverse(u64 q,u64 r) {
    i64 a=q,b=r,x=1,y=0;
    while(b) {
        i64 d=a/b;
        i64 c=a-d*b, z=x-d*y;
        a=b;b=c;x=y;y=z;
    }
    if(a!=1) std::abort();
    return x<0?x+r:x;
}
void search(u64 m, int K, const u64* A, Stats& st) {
    st.starts++; st.all_pairs+=K-LOWER+1; st.maxk=std::max(st.maxk,u64(K));
    int i=1;
    for(int h=2;h<=LOWER;h++) if(A[h]>A[i]) i=h;
    u64 q=A[i], s=(m+i)/q;
    if(s==1) return;
    u64 lim=(2*s-1)*(K-1);
    // Two consecutive forced positions give an immediate contradiction.
    for(int h=1;h<LOWER;h++) if(std::min(A[h],A[h+1])>lim) return;
    u64 g=s, r=1;
    for(int h=1;h<=LOWER;h++) {
        if(A[h]>lim) {
            g=std::gcd(g,u64(std::abs(h-i)));
            if(g==1) return;
        }
        if(h!=i) r=std::max(r,A[h]);
    }
    st.filtered++;
    auto check=[&](u64 t) {
        st.trials++;
        u64 w=t*q;
        for(int h=1;h<=LOWER;h++) {
            u64 v=A[h];
            if(h==i || v<u64(2*K)) continue;
            u64 rem=w%v;
            if(rem>=u64(K) && rem<=v-K) return;
        }
        st.centers++;
        for(u64 j=1;j<=std::min(w,u64(K));j++) exact(m,w-j,K,A,st);
    };
    if(s<=u64(2*K) || r<=u64(2*K)) {
        for(u64 t=1;t<s;t++) check(t);
    } else {
        // q,r>=2K cannot be powers of one prime within the first 8 positions.
        u64 inv=inverse(q,r), z=0;
        for(u64 t=r;t<s;t+=r) check(t);
        for(int d=1;d<K;d++) {
            z+=inv; if(z>=r) z-=r;
            for(u64 t=z;t<s;t+=r) check(t);
            for(u64 t=r-z;t<s;t+=r) check(t);
        }
    }
}
Stats chunk(u64 base, int count, const std::vector<Pow>& ps, u64* A, u64* rem) {
    const int length=count+PAD;
    for(int z=0;z<length;z++) {A[z]=1;rem[z]=base+z;}
    for(auto [q,inv]:ps) {
        u64 first=(q-base%q)%q;
        if(inv==0) {
            for(u64 z=first;z<u64(length);z+=q) {A[z]=q; rem[z]>>=1;}
        } else {
            for(u64 z=first;z<u64(length);z+=q) {A[z]=q; rem[z]*=inv;}
        }
    }
    for(int z=0;z<length;z++) A[z]=std::max(A[z],rem[z]);
    Stats st;
    int end=0;
    for(int z=0;z<count;z++) {
        end=std::max(end,z+1);
        while(end<length && A[end]!=base+end) end++;
        if(end==length) {
            std::cerr<<"PAD exhausted at m="<<base+z<<std::endl;
            std::abort();
        }
        int K=std::min<u64>(base+z,end-z-1);
        if(K>=LOWER) search(base+z,K,A+z,st);
    }
    return st;
}
int main(int argc,char** argv) {
    if(argc!=3) return 2;
    const u64 start=std::stoull(argv[1]), last=std::stoull(argv[2]);
    if(start<LOWER||start>last||last>LIMIT) return 2;
    auto ps=powers(last+PAD);
    Stats total;
    #pragma omp parallel num_threads(3)
    {
        Stats local;
        std::vector<u64> A(WIDTH+PAD),rem(WIDTH+PAD);
        #pragma omp for schedule(dynamic)
        for(u64 base=start;base<=last;base+=WIDTH) {
            int count=std::min<u64>(WIDTH,last-base+1);
            local.add(chunk(base,count,ps,A.data(),rem.data()));
        }
        #pragma omp critical
        total.add(local);
    }
    std::cout<<"m=["<<start<<","<<last<<"] k>="<<LOWER<<" max_possible_k="<<total.maxk
      <<" starts="<<total.starts<<" mk_pairs="<<total.all_pairs<<" after_gcd="<<total.filtered
      <<" t_trials="<<total.trials<<" surviving_t="<<total.centers
      <<" lcm_tests="<<total.full<<" hits="<<total.hits<<std::endl;
    return total.hits?1:0;
}
