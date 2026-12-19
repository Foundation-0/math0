// A. Sorted additive CRT lists, 512 right entries per mask.
// ./a first_h last_h (inclusive). Also checks the prefix.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>
#include <immintrin.h>
using namespace std;
using U=uint64_t;
using I=__int128_t;
using Wide=__uint128_t;
using List=vector<U>;
constexpr int D=20, W=512;
struct alignas(64) Bits { U b[8]{}; };
using Row=array<uint8_t,D>;
struct Filter { int p; vector<uint8_t> ok; List residues; };
static U exact(mpz_class z) {
    if (sizeof(unsigned long)<8 || !z.fits_ulong_p()) throw range_error("not a word");
    return z.get_ui();
}
static bool prime(int n) {
    if(n<2) return false;
    for(int j=2;j*j<=n;++j) if(n%j==0) return false;
    return true;
}
static void small() {
    vector<int> got;
    for(int n=3;n<=65536+4096;n++) {
        int t=2;
        while(t<n && prime(n-t)) t*=2;
        if(n>105) {
            bool witness=false;
            for(int v=2;v<n&&!witness;v*=2)
                for(int j=2;j<=251 && j<n-v;j++) if((n-v)%j==0) { witness=true; break; }
            if(!witness) throw logic_error("small factor bound");
        }
        if(t>=n) got.push_back(n);
    }
    if(got!=vector<int>{4,7,15,21,45,75,105}) throw logic_error("prefix");
}
static vector<uint8_t> good(int q,int h) {
    vector<uint8_t> g(q,1);
    int a=1;
    for(int j=1;j<=h;j++) {a=(a+a)%q; g[a]=0;}
    return g;
}
static List half(const vector<Filter>& fs,int depth,int subset,U b) {
    List out{0};
    for(int j=0;j<depth;j++) if(subset>>j&1) {
        const auto& f=fs[j];
        U e=b/f.p;
        while(e%f.p!=1) e+=b/f.p;
        List next;
        for(U a:f.residues) {
            U v=Wide(e)*a%b;
            for(U t:out) next.push_back(t+v>=b?t+v-b:t+v);
        }
        out.swap(next);
    }
    sort(out.begin(),out.end());
    if(adjacent_find(out.begin(),out.end())!=out.end()) throw logic_error("CRT");
    return out;
}
static void masks(Bits *tab,const Filter& f,const U* right,int len,I delta) {
    int p=f.p;
    int off=(delta%p+p)%p;
    alignas(64) uint8_t seq[512], idx[W]{};
    for(int i=0;i<512;i++) seq[i]=f.ok[(i+off)%p];
    for(int i=0;i<len;i++) idx[i]=right[i]%p;
#if defined(__AVX512VBMI__) && !defined(SCALAR_MASKS)
    __m512i key[8];
    for(int j=0;j<8;j++) key[j]=_mm512_load_si512(idx+j*64);
    for(int r=0;r<p;r++) {
        __m512i a=_mm512_loadu_si512(seq+r),b=_mm512_loadu_si512(seq+r+64);
        __m512i c=_mm512_loadu_si512(seq+r+128),d=_mm512_loadu_si512(seq+r+192);
        for(int j=0;j<8;j++) {
            auto low=_mm512_permutex2var_epi8(a,key[j],b);
            auto high=_mm512_permutex2var_epi8(c,key[j],d);
            auto v=_mm512_mask_blend_epi8(_mm512_movepi8_mask(key[j]),low,high);
            tab[r].b[j]=_mm512_test_epi8_mask(v,v);
        }
    }
#else
    for(int r=0;r<p;r++) for(int j=0;j<8;j++) {
        U t=0;
        for(int i=0;i<64;i++) t|=U(seq[r+idx[64*j+i]])<<i;
        tab[r].b[j]=t;
    }
#endif
}
static void run(int h) {
    mpz_class span=mpz_class(1)<<h;
    mpz_class lower=span+4096, upper=lower+span;
    mpz_class M=1;
    vector<int> primes;
    for(int p=3;p<=4096;p+=2) if(prime(p)) {
        auto ok=good(p,h);
        if(count(ok.begin(),ok.end(),1)==1) M*=p;
        else primes.push_back(p);
    }
    mpz_class step=2*M, base=M+step*((lower+M)/step);
    if(base<=lower||base>lower+step) throw logic_error("base");
    U N=base>upper?0:exact((upper-base)/step+1);
    vector<Filter> fs;
    for(int p:primes) {
        auto ok=good(p,h);
        Filter f{p,{},{}};
        int a=exact(base%p),s=exact(step%p);
        if(!s) throw logic_error("stride");
        for(int r=0;r<p;r++) {
            f.ok.push_back(ok[(a+r*s)%p]);
            if(f.ok.back()) f.residues.push_back(r);
        }
        fs.push_back(move(f));
    }
    sort(fs.begin(),fs.end(),[](const auto& f,const auto& g){
        if((f.p<=251)!=(g.p<=251)) return f.p<=251;
        if(f.p>251) return f.p<g.p;
        U l=f.residues.size()*g.p,r=g.residues.size()*f.p;
        return l==r?f.p<g.p:l<r;
    });
    U post28=0, post251=0, arg=0;
    int maxp=0;
    auto check=[&](U x,int i,U &n28,U &n251) {
        for(;i<28;i++) if(!fs[i].ok[x%fs[i].p]) return;
        n28++;
        for(;fs[i].p<=251;i++) if(!fs[i].ok[x%fs[i].p]) return;
        n251++;
        for(;i<(int)fs.size();i++) if(!fs[i].ok[x%fs[i].p]) {
            int p=fs[i].p;
            #pragma omp critical(record)
            {
                if(p>maxp || (p==maxp && x<arg)) {maxp=p; arg=x;}
            }
            return;
        }
        cerr<<"uncovered "<<base+step*x<<endl;
        throw logic_error("survivor");
    };
    auto print=[&]() {
        cout<<h<<" "<<M<<" "<<base<<" "<<N<<" "<<post28<<" "<<post251
            <<" "<<maxp<<" "<<arg<<endl;
    };
    if(N<1000000) {
        for(U x=0;x<N;x++) check(x,0,post28,post251);
        print();
        return;
    }
    U B=0, score=UINT64_MAX;
    int d=0,take=0;
    U b=1,ways=1;
    for(int k=1;k<=8;k++) {
        const auto& f=fs[k-1];
        if(b>(U(1)<<61)/f.p || ways>13000000000000ULL/f.residues.size()) break;
        b*=f.p; ways*=f.residues.size();
        if(b<N/20) continue;
        for(int mask=1;mask<1<<k;mask++) {
            U l=1;
            for(int i=0;i<k;i++) if(mask>>i&1) l*=fs[i].residues.size();
            U r=ways/l;
            if(l>8000000||r>3000000) continue;
            U cost=Wide(ways)*N/b/W+10*l+70*r*(1+N/b);
            if(cost<score) { score=cost; B=b; d=k; take=mask; }
        }
    }
    if(!B||B>(U(1)<<61)||Wide(N)+B>UINT64_MAX||fs[d+D-1].p>251)
        throw range_error("choose a smaller interval");
    auto L=half(fs,d,take,B), R=half(fs,d,((1<<d)-1)^take,B);
    vector<Row> rem(L.size());
    for(int k=0;k<D;k++) for(size_t i=0;i<L.size();i++)
        rem[i][k]=L[i]%fs[d+k].p;
    const I stepB=B, n=N;
    const I end=(n-1)/stepB;
    #pragma omp parallel reduction(+:post28,post251)
    {
        vector<Bits> tables(D*256);
        #pragma omp for schedule(dynamic, 2)
        for(int64_t start=0;start<int64_t(R.size());start+=W) {
            int len=min<I>(W,R.size()-start);
            for(I j=-1;j<=end;j++) {
                I delta=j*stepB;
                U bottom=max<I>(0,-delta-I(R[start+len-1]));
                U top=max<I>(0,n-delta-I(R[start]));
                size_t imin=lower_bound(L.begin(),L.end(),bottom)-L.begin();
                size_t imax=lower_bound(L.begin(),L.end(),top)-L.begin();
                if(imin>=imax) continue;
                for(int k=0;k<D;k++)
                    masks(tables.data()+k*256,fs[d+k],R.data()+start,len,delta);
                for(size_t i=imin;i<imax;i++) {
                    const auto& a=rem[i];
                    Bits bits=tables[a[0]];
                    #define APPLY(k) do { const auto& row=tables[256*(k)+a[k]]; \
                        for(int w=0;w<8;w++) bits.b[w]&=row.b[w]; } while(0)
                    #define EMPTY() (!(bits.b[0]|bits.b[1]|bits.b[2]|bits.b[3]| \
                                       bits.b[4]|bits.b[5]|bits.b[6]|bits.b[7]))
                    APPLY(1); APPLY(2); APPLY(3); APPLY(4); APPLY(5); APPLY(6);
                    APPLY(7); APPLY(8); APPLY(9); APPLY(10); APPLY(11);
                    if(EMPTY()) continue;
                    for(int k=12;k<D;k++) APPLY(k);
                    if(EMPTY()) continue;
                    #undef EMPTY
                    #undef APPLY
                    for(int w=0;w<8;w++) for(U v=bits.b[w];v;v&=v-1) {
                        int idx=64*w+countr_zero(v);
                        if(idx>=len) continue;
                        I x=I(L[i]+R[start+idx])+delta;
                        if(x<0||x>=n) continue;
                        check(x,d+D,post28,post251);
                    }
                }
            }
        }
    }
    print();
}
int main(int argc,char **argv) {
    if(argc!=3) return 2;
    int lo=stoi(argv[1]),hi=stoi(argv[2]);
    if(lo<16||hi>149||lo>hi) return 2;
    small();
    for(int h=lo;h<=hi;h++) run(h);
}
