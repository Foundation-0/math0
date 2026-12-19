// Exact cover of all candidate rows in [2^512,2^limit).
// Build with g++ -O3 -std=c++20 tower.cpp -lgmpxx -lgmp -o tower
#include <gmpxx.h>
#include <iostream>
#include <array>
#include <algorithm>
#include <stdexcept>
#include <string>

using Z = mpz_class;
using std::cout;
constexpr std::array<int,4> primes{2,3,5,7};
Z power(int p,int a) {
    Z z;
    mpz_ui_pow_ui(z.get_mpz_t(),p,a);
    return z;
}
Z above(int p,int a) {
    if (a<=0) throw std::logic_error("nonpositive power threshold");
    Z bound=power(2,a);
    if (p==2) return bound;
    int l=0,h=a;
    while (h-l>1) {
        int m=(l+h)/2;
        if (power(p,m)<bound) l=m;
        else h=m;
    }
    Z r=power(p,h);
    if (r<bound || r/p>=bound) throw std::logic_error("prime power rounding");
    return r;
}
int main(int argc,char **argv) {
    if(argc!=2) throw std::invalid_argument("usage: tower limit_in_bits");
    int limit=std::stoi(argv[1]);
    if (limit<=512 || limit>10000000) throw std::invalid_argument("bad limit");
    long long bands=0,boxes=0,classes=0,hits=0;
    for (int L=512; L<limit; ) {
        int K=8*L/7-5,T=(K-L)/3,U=std::min(limit,L+T);
        Z lo=power(2,L),hi=power(2,U);
        if(T<1 || U<=L) throw std::logic_error("bad band");
        ++bands;
        // The first power lies in [2^z,2^(z+T)).
        for (int z=K-U;z<U;z+=T) {
            int w=K-z-T;
            if (z<4 || w<4 || z+w<U) throw std::logic_error("bad box");
            std::array<Z,4> pp,qq;
            for(int i=0;i<4;++i) {
                if(i<3) pp[i]=above(primes[i],z);
                if(i>0) qq[i]=above(primes[i],w);
            }
            for(int i=0;i<3;++i) for(int j=i+1;j<4;++j) {
                const Z &P=pp[i],&Q=qq[j];
                Z inv,M=P*Q;
                if (M<hi || !mpz_invert(inv.get_mpz_t(), P.get_mpz_t(), Q.get_mpz_t()))
                    throw std::logic_error("CRT failed");
                ++boxes;
                // For d=s-r, n=r + (d*(P*inv) mod M), unless this exceeds M-1.
                // P>7 ensures the latter cannot occur.
                Z y=P*inv,delta=y;
                for(int d=1;d<=7;++d) {
                    if (y<=0 || y>=M) throw std::logic_error("bad residue");
                    for (int sign : {-1,1}) {
                        Z b=(sign>0 ? y : Z(M-y));
                        if (b+7>=lo && b<hi) {
                            for(int r=0;r<=7;++r) {
                                int s=r+d*sign;
                                if (0<=s && s<=7 && lo<=b+r && b+r<hi) {
                                    cout << "candidate " << b+r << " primes " << primes[i] << ' ' << primes[j] << '\n';
                                    ++hits;
                                }
                            }
                        }
                    }
                    y+=delta;
                    if(y>=M) y-=M;
                }
                classes+=64; // includes eight equal-position classes excluded by M>=hi
            }
        }
        L=U;
    }
    cout<<"range=[2^512,2^"<<limit<<") bands="<<bands<<" boxes="<<boxes
        <<" classes="<<classes<<" row_hits="<<hits<<'\n';
    return hits!=0;
}
