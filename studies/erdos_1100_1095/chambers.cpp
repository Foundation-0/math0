// Exhaustive upper bounds. Compile with -march=native for the optional
// 64-lane implementation of the same integer recurrence.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__AVX512VBMI__) && defined(__AVX512BW__) && !defined(SCALAR)
#include <immintrin.h>
#define USE_LANES
#endif

using Order = std::array<int,128>;
using Count = std::uint64_t;
constexpr int target = 63;

struct Potential {
    // Remaining score including the central edge, conditional on the
    // type of the last entry. Only 0 <= j <= cap[s] is queried.
    alignas(64) unsigned char X[129][64], Y[129][64];
    int cap[129];

    void limits(const Order& a, const Order& rank) {
        int j = 0;
        for (int s=0; s<=128; ++s) {
            // To have emitted a[j]+t, we must have emitted a[j]+h
            // whenever the latter is a mask (h is the old largest atom).
            if (j<63 && 2*j+2<=s && ((a[j]&64) || rank[a[j]|64]<s-j-1))
                ++j;
            cap[s] = j;
        }
    }

    void scalar(const Order& a) {
        for (int j=0; j<=cap[128]; ++j) X[128][j] = Y[128][j] = 1;
        for (int s=127; s>=1; --s) {
            for (int j=0; j<=cap[s]; ++j) {
                int i = s-j;
                int x = X[s+1][j];
                int y = j<cap[s+1] ? Y[s+1][j+1] : 0;
                X[s][j] = std::max(x + !(a[i-1]&a[i]), y + !(a[i-1]&a[j]));
                Y[s][j] = std::max(x + !(a[i] & (j ? a[j-1] : 0)), y);
            }
        }
    }

#ifdef USE_LANES
    void lanes(const Order& a) {
        alignas(64) unsigned char reverse[192]={}, front[64], prev[64], next[64];
        for (int i=0; i<128; ++i) reverse[127-i]=a[i];
        for (int j=0; j<64; ++j) {
            front[j]=a[j];
            prev[j]=j ? a[j-1] : 0;
            next[j]=(j+1)%64;
        }
        const auto one=_mm512_set1_epi8(1);
        auto x=one, y=one;
        const auto v=_mm512_load_si512(front);
        const auto b=_mm512_load_si512(prev);
        const auto shift=_mm512_load_si512(next);
        _mm512_store_si512(X[128],x);
        _mm512_store_si512(Y[128],y);
        for (int s=127; s>=1; --s) {
            auto u=_mm512_loadu_si512(reverse+127-s);
            auto p=_mm512_loadu_si512(reverse+128-s);
            auto mask=(Count(1)<<cap[s+1])-1;
            auto g=_mm512_maskz_permutexvar_epi8(mask,shift,y);
            // testn sets one bit per disjoint pair. Each byte stays <=128.
            y=_mm512_max_epu8(g,_mm512_mask_add_epi8(x,_mm512_testn_epi8_mask(u,b),x,one));
            x=_mm512_max_epu8(_mm512_mask_add_epi8(x,_mm512_testn_epi8_mask(p,u),x,one),
                              _mm512_mask_add_epi8(g,_mm512_testn_epi8_mask(p,v),g,one));
            _mm512_store_si512(X[s],x);
            _mm512_store_si512(Y[s],y);
        }
    }
#endif

    // With the vector path, the vector tables are compared with the scalar tables only when audit
    // is set, which happens for the first seven-atom order each thread completes. That is a spot
    // check. The replay that certifies the census is the scalar build (-DSCALAR, verify.py --scalar).
    void compute(const Order& a, const Order& rank, bool audit) {
        limits(a,rank);
#ifdef USE_LANES
        lanes(a);
        if (audit) {
            Potential ref;
            ref.limits(a,rank);
            ref.scalar(a);
            for (int s=1; s<=128; ++s)
                for (int j=0; j<=cap[s]; ++j)
                    if (X[s][j]!=ref.X[s][j] || Y[s][j]!=ref.Y[s][j])
                        throw std::logic_error("potential mismatch");
        }
#else
        (void)audit;
        scalar(a);
#endif
    }
};

struct Totals {
    Count orders=0, passed=0, visits=0, leaves=0;
    int high=0;
    void add(const Totals& t) {
        orders+=t.orders;
        passed+=t.passed;
        visits+=t.visits;
        leaves+=t.leaves;
        high=std::max(high,t.high);
    }
};

// N old masks. Thresholds on the number of shifted entries preceding
// each old mask encode translated strict comparisons.
template<int N>
struct Merge {
    Order a, rank, lo, hi;
    std::array<int,2*N> word{}, position{};
    Totals tally;
    Potential potential;
    std::vector<Order>* output=nullptr;
    Merge<128>* extension=nullptr;
    int cutoff=target;

    void run(const Order& input, bool audit=false) {
        a=input;
        for (int i=0; i<N; ++i) rank[a[i]]=i;
        if constexpr (N==128) {
            potential.compute(a,rank,audit);
            if (potential.X[1][0]<cutoff) return;
            ++tally.passed;
        }
        for (int i=0; i<N; ++i) {
            lo[i]=0;
            hi[i]=i<=rank[N/2] ? 0 : i;
        }
        word[0]=position[0]=0;
        search(1,0,0);
    }

    void finish(int score) {
        if constexpr (N==128) {
            ++tally.leaves;
            Order reduced;
            std::copy_n(word.begin(),N,reduced.begin());
            output->push_back(reduced);
        } else {
            ++tally.orders;
            tally.high=std::max(tally.high,score+1);
            Order full{};
            for (int i=0; i<N; ++i) {
                full[i]=word[i];
                full[2*N-1-i]=2*N-1-word[i];
            }
            if constexpr (N<64) output->push_back(full);
            else if (extension) extension->run(full,tally.orders==1);
        }
    }

    void search(int s,int j,int score) {
        if constexpr (N==128) ++tally.visits;
        if (s==N) {
            finish(score);
            return;
        }
        int i=s-j;
        if (j>hi[i]) return;
        int u=a[i], v=a[j];
        bool old=j>=lo[i], shifted=j<hi[i];
        if (u&v) {
            // Both reduced masks have already appeared.
            if (position[u&~v]<position[N+(v&~u)]) shifted=false;
            else old=false;
        }
        if constexpr (N==128) shifted &= j<potential.cap[s+1];
        if (old) branch<false>(s,j,score,u,v);
        if (shifted) branch<true>(s,j,score,u,v);
    }

    template<bool shifted>
    void branch(int s,int j,int score,int u,int v) {
        int entry=shifted ? N+v : u;
        score+=!(word[s-1]&entry);
        if constexpr (N==128) {
            int bound=shifted ? potential.Y[s+1][j+1] : potential.X[s+1][j];
            if (score+bound<cutoff) return;
        }
        int indices[N], saved[N], count=0;
        auto& bounds=shifted ? lo : hi;
        int unused=(u&v) ? 0 : (N-1)^(u|v);
        int z=unused;
        for (; z; z=(z-1)&unused) {
            int p=rank[u|z], q=rank[v|z];
            if (p+q>=N) continue;
            if (shifted ? hi[p]<=q : lo[p]>q) break;
            if (shifted ? lo[p]<=q : hi[p]>q) {
                indices[count]=p;
                saved[count++]=bounds[p];
                bounds[p]=q+int(shifted);
            }
        }
        if (!z) {
            word[s]=entry;
            position[entry]=s;
            search(s+1,j+int(shifted),score);
        }
        while (count) {
            --count;
            bounds[indices[count]]=saved[count];
        }
    }
};

template<int N>
std::vector<Order> grow(const std::vector<Order>& input) {
    std::vector<Order> out;
    Merge<N> m;
    m.output=&out;
    for (const auto& order : input) m.run(order);
    std::cout << m.tally.orders << ' ' << m.tally.high << '\n';
    return out;
}

int main(int argc,char** argv) {
    const bool full=argc==1;
    if (!full && std::string(argv[1])!="--seven") return 2;
    std::cout << "1 1\n";
    auto bases=grow<32>(grow<16>(grow<8>(grow<4>(grow<2>({Order{0,1}})))));
    Totals all;
    std::vector<Order> survivors;
    #pragma omp parallel
    {
        Merge<64> seven;
        Merge<128> eight;
        std::vector<Order> local;
        eight.output=&local;
        if (full) seven.extension=&eight;
        #pragma omp for schedule(dynamic,8)
        for (int i=0; i<int(bases.size()); ++i) seven.run(bases[i]);
        #pragma omp critical
        {
            all.add(seven.tally);
            all.add(eight.tally);
            survivors.insert(survivors.end(),local.begin(),local.end());
        }
    }
    std::cout << all.orders << ' ' << all.high << '\n';
    if (full) std::cout << all.passed << ' ' << all.visits << ' ' << all.leaves << '\n';
    std::sort(survivors.begin(),survivors.end());
    for (const auto& row : survivors) {
        for (int j=0; j<128; ++j) std::cout << row[j] << (j==127 ? '\n' : ' ');
    }
}
