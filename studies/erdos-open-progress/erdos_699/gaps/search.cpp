// Exhaustive searches for Erdos #699. Build with g++ -std=c++20 -O3.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using W = __uint128_t;
using S = __int128_t;
static void check(bool t, const char *s) {
    if (!t) throw runtime_error(s);
}
static string decimal(W v) {
    if (!v) return "0";
    string s;
    while (v) {
        s.push_back(char('0' + v % 10));
        v /= 10;
    }
    reverse(s.begin(), s.end());
    return s;
}
static U inverse(U a, U m) {
    S x = 1, y = 0;
    U b = m;
    while (b) {
        U k = a/b;
        U r = a % b;
        a = b;
        b = r;
        S t = x - k*y;
        x = y;
        y = t;
    }
    check(a == 1, "non-coprime CRT");
    return U((x + m) % m);
}
struct Power { U p, q; };
struct Row {
    array<Power,16> f;
    int size = 0;
    void add(U p, U q) {
        check(size < int(f.size()), "factor list overflow");
        f[size++] = {p,q};
    }
    bool prime() const { return size == 1 && f[0].p == f[0].q; }
};
static vector<unsigned int> small_primes(U bound) {
    check(bound <= 100000000, "sieve limit");
    vector<bool> composite(bound+1);
    vector<unsigned int> primes;
    for (U d = 2; d<=bound; ++d) if (!composite[d]) {
        primes.push_back(d);
        for (U k = d*d; k <= bound; k += d) composite[k]=true;
    }
    return primes;
}
static bool carries(U n, U j, U p) {
    while (j) {
        if (j%p > n%p) return true;
        j /= p;
        n /= p;
    }
    return false;
}
struct Test { U p, q, r; };
struct Count {
    U rows=0, max_gap_offset=0, gap_n=0, intervals=0, splits=0, direct_j=0;
    W triples=0, hard_pairs=0;
    void print() const {
        cout << " rows=" << rows << " triples=" << decimal(triples)
             << " gap_max_offset=" << max_gap_offset << " at=" << gap_n
             << " pairs_after_gap_and_i_le_2=" << decimal(hard_pairs)
             << " intervals=" << intervals << " splits=" << splits
             << " direct_j=" << direct_j << " failures=0\n";
    }
};
struct Search {
    Count stats;
    vector<Row> gap;
    vector<Test> tests;
    U n=0, witness=0;
    // All integers in [lo+1,n/2] congruent to a modulo m.
    // Iterate explicitly if at most 16 remain, otherwise impose the next
    // necessary constraint j mod q <= r, using pairwise coprime q.
    bool cover(U lo, U a, W m, size_t k, bool allow_split) {
        if (a > n/2 || (a <= lo && m+a > n/2)) return true;
        if (m > n/32 || k == tests.size()) {
            if (m <= n/32 && allow_split) return false;
            U step = U(min<W>(n,m));
            for (U j=a; j<=n/2; j+=step) {
                if (j<=lo) continue;
                ++stats.direct_j;
                bool found=false;
                for (auto t : tests) if (carries(n,j,t.p)) {
                    found=true;
                    break;
                }
                if (!found) {
                    witness=j;
                    return false;
                }
            }
            return true;
        }
        auto t=tests[k];
        U q=t.q, inv=inverse(U(m),q);
        U z=U(W((q-a%q)%q)*inv%q);
        for (U d=0; d<=t.r; ++d) {
            W b=a+z*m;
            if (b<=n/2 && !cover(lo,U(b),m*q,k+1,allow_split)) return false;
            z+=inv;
            if (z>=q) z-=q;
        }
        return true;
    }
    // Use only witnesses valid simultaneously for EVERY i in [lo,hi].
    void interval(U lo, U hi) {
        ++stats.intervals;
        tests.clear();
        U m0=1;
        for (U r=0; r<lo; ++r) {
            const auto &row = gap[gap.size()-1-r];
            for (int h=row.size; h-->0;) {
                auto [p,q]=row.f[h];
                if (p>hi || (p==hi && p!=q)) {
                    if (!r) m0*=q;
                    tests.push_back({p,q,r});
                }
            }
        }
        size_t k=0;
        while (k<tests.size() && tests[k].r==0) ++k;
        if (cover(lo,0,m0,k,lo<hi)) return;
        if (lo==hi)
            throw runtime_error("counterexample candidate "+to_string(n)+" "+
                                to_string(lo)+" "+to_string(witness));
        ++stats.splits;
        U mid=(lo+hi)/2;
        interval(lo,mid);
        interval(mid+1,hi);
    }
    void visit(U value, const Row &row, bool active) {
        if (row.prime()) {
            gap.clear();
            previous_prime=value;
        } else {
            gap.push_back(row);
        }
        if (!active) return;
        n=value;
        check(n>=4 && previous_prime && previous_prime+gap.size()==n, "gap start unknown");
        ++stats.rows;
        stats.triples+=W(n/2)*(n/2-1)/2;
        if (gap.size()>stats.max_gap_offset) {
            stats.max_gap_offset=gap.size();
            stats.gap_n=n;
        }
        U hi=min<U>(gap.size(),n/2-1);
        if (hi>=3) {
            stats.hard_pairs+=hi-2;
            interval(3,hi);
        }
    }
    U previous_prime=0;
};
// Fully factor each n in consecutive blocks. Prime divisor table includes
// every p <= sqrt(end). The remainder is one or a single prime.
static void scan(U begin, U end, U active_from, U active_to, const vector<unsigned int>& primes, Search &s) {
    constexpr U B=16384;
    vector<Row> rows(B);
    vector<U> residual(B);
    s.previous_prime=0;
    s.gap.clear();
    for (U a=begin; a<=end; a+=B) {
        U b=min(a+B-1,end);
        for (U h=a; h<=b; ++h) {
            rows[h-a].size=0;
            residual[h-a]=h;
        }
        for (U p : primes) {
            if (p*p>b) break;
            for (U h=(a+p-1)/p*p; h<=b; h+=p) {
                U &x=residual[h-a], q=1;
                do {
                    x/=p;
                    q*=p;
                } while(x%p==0);
                rows[h-a].add(p,q);
            }
        }
        for (U h=a; h<=b; ++h) {
            U x=residual[h-a];
            if (x>1) rows[h-a].add(x,x);
            s.visit(h,rows[h-a],h>=active_from && h<=active_to);
        }
    }
}
static void consecutive(U start, U end, U root, bool verify_gap=false) {
    check(start>=4 && start<=end && end<=root*root && root<=100000000, "bad limits");
    auto primes=small_primes(root);
    Search s;
    scan(start<=4098?2:start-4096,end,start,end,primes,s);
    check(s.stats.rows==end-start+1,"row accounting");
    if (verify_gap) {
        check(s.stats.max_gap_offset==end-start-1 && s.stats.gap_n==end-1
              && s.previous_prime==end,"not consecutive prime endpoints");
    }
    cout << "range=" << start << ".." << end;
    s.stats.print();
    cout.flush();
}
static void engineered() {
    constexpr U root=42000000;
    auto primes=small_primes(root);
    constexpr U P=2ULL*3*5*7*11*13*17*19*23*29;
    using System=vector<pair<U,U>>;
    vector<System> families = {
        {{P,0},{31,1}}, {{P,P-1},{31,0}},
        {{1ULL<<25,1ULL<<24},{2187,1},{25,2},{7,3}}
    };
    int family=0;
    for (auto &system : families) {
        U a=0, m=1;
        for (auto [q,r] : system) {
            U delta=(q+r-a%q)%q;
            a+=m*U(W(delta)*inverse(m,q)%q);
            m*=q;
        }
        Search s;
        for (U k=1; k<=128; ++k) {
            U n=a+k*m;
            check(n<=root*root,"CRT sieve limit");
            for (auto [q,r] : system) check(n%q==r,"CRT residue");
            scan(n-4096,n,n,n,primes,s);
            if (family<2) check(s.gap.size()>=30,"short CRT gap");
        }
        check(s.stats.rows==128,"CRT count");
        cout << "CRT=" << ++family << " n=" << a << "+k*" << m << " k=1..128";
        s.stats.print();
    }
}
int main(int argc, char**argv) try {
    if (argc!=2) throw runtime_error("usage: search MODE");
    string mode=argv[1];
    if (mode=="quick") consecutive(4,1000000,1000);
    else if (mode=="initial") consecutive(4,100000000,10000);
    else if (mode=="block1") consecutive(100000001,400000000,20000);
    else if (mode=="block2") consecutive(400000001,700000000,27000);
    else if (mode=="block3") consecutive(700000001,1000000000,32000);
    else if (mode=="crt") engineered();
    else if (mode=="wide") {
        for (auto [a, width] : vector<pair<U,U>>{
            {1346294310749ULL,582}, {2614941710599ULL,652},
            {7177162611713ULL,674}, {19581334192423ULL,766},
            {42842283925351ULL,778}, {90874329411493ULL,804},
            {171231342420521ULL,806}, {218209405436543ULL,906},
            {1189459969825483ULL,916}, {1686994940955803ULL,924},
            {1693182318746371ULL,1132}}) {
            U root=1;
            while (root*root<a+width) root+=1000000;
            consecutive(a,a+width,root,true);
        }
    }
    else if (mode=="far") {
        consecutive(1000000000000ULL,1000000999999ULL,1000001);
        consecutive(1000000000000000ULL,1000000000099999ULL,32000000);
    }
    else throw runtime_error("unknown mode");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
