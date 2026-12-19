// Exclude <=7 prime factors of the LCM, except for exactly 2,3,5,7,11,13,17.
// The latter case is handled separately.  See README.md for the argument.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

namespace {
using std::vector;
using I = int64_t;
using Wide = __int128_t;
constexpr I C = 1000000000000;
constexpr int N = 15000000, Y = 300000000, LIMIT = 59;
vector<bool> prime(Y+2, true);
vector<I> zeta(N+1);
vector<int> previous;
int q;
I ranks[8]{}, row[8]{};
Wide discount;
int t(int p) { return p <= 3 ? 0 : p/2; }
I up(I x, I y) { return (x+y-1)/y; }

// zeta[n] is a lower bound, in units of 1/C, for the sum of q^(1-j)
// over composite m*q^j+1 with m even dividing n. Queried only on
// n supported on primes below q.
void corrections() {
    std::fill(zeta.begin(), zeta.end(), 0);
    for (int m=2; m<=std::min(N,Y/q); m+=2) {
        for (I r=q; r<=Y/m; r*=q)
            if (!prime[m*r+1]) zeta[m] += C/(r/q);
    }
    for (int p=2; p<q; ++p) if (prime[p])
        for (int n=2*p; n<=N; n+=2*p)
            zeta[n] += zeta[n/p];
}

// Enumerate the even previous-prime products through N.
// d counts their even divisors and w is a rounded-down probability times C.
void enumerate_powers(unsigned j, int n, int d, I w, bool tail) {
    if (j==previous.size()) {
        I x=(tail ? 0 : zeta[n]) + t(q)*C;
        discount += Wide(w)*std::min(x, C*q*d/(q-1));
        return;
    }
    int p=previous[j];
    if (p>2)
        enumerate_powers(j+1,n,d,w*(p-t(p)-1)/(p-t(p)),tail);
    I wp=w*(p-1)/(p-t(p));
    for (int k=1; n<=N/p; ++k) {
        n*=p;
        wp/=p;
        enumerate_powers(j+1,n,d*(p==2 ? k : k+1),wp,tail);
    }
}

I bound(bool tail=false) {
    I u=C;
    for (int p : previous) if (p!=2)
        u+=up(u*p,(p-1)*(p-t(p)));
    discount=0;
    enumerate_powers(0,1,1,C,tail);
    return up(up(u*q,q-1)-I(discount/C),q-t(q));
}

void enumerate_supports(int start) {
    unsigned j=previous.size()+1;
    // The seventh distinct prime is 17 only for the separate case.
    if (j==7 && q==17) return;
    row[j]=std::max(row[j],bound());
    if (j==7) return;
    for (int p=start; p<q; ++p) if (prime[p]) {
        previous.push_back(p);
        enumerate_supports(p+1);
        previous.pop_back();
    }
}

void report() {
    for (int j=2; j<=7; ++j) {
        std::cout << " " << row[j];
        ranks[j]=std::max(ranks[j],row[j]);
    }
    std::cout << "\n";
}
} // namespace

int main() {
    prime[0]=prime[1]=false;
    for (int p=2; p<=(Y+1)/p; ++p) if (prime[p])
        for (int j=p*p; j<=Y+1; j+=p) prime[j]=false;
    ranks[1]=C;
    for (int r=2; r<=Y; r*=2)
        if (r==2 || !prime[r+1]) ranks[1]-=C/r;
    std::cout << "scale " << C << "\nfirst " << ranks[1]
              << "\nq rank2 rank3 rank4 rank5 rank6 rank7_except_17\n";
    for (q=3; q<LIMIT; ++q) if (prime[q]) {
        previous={2};
        corrections();
        std::fill_n(row,8,0);
        enumerate_supports(3);
        std::cout << q;
        report();
    }
    q=LIMIT;
    previous.clear();
    for (int j=2,p=2; j<=7; ++j) {
        while (!prime[p]) ++p;
        previous.push_back(p++);
        row[j]=bound(true);
    }
    std::cout << ">=59";
    report();
    I total=std::accumulate(ranks+1,ranks+8,I(0));
    std::cout << "total " << total << "\n";
    return total>=C;
}
