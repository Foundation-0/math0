// Binary CSS short logicals, n <= 400, <= 200 checks per sector.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
struct Syn {
    U v[4];
    Syn(U a=0):v{a,0,0,0} {}
    Syn operator<<(int i) const { Syn s; s.v[i/64]=v[0]<<(i%64);return s; }
    explicit operator bool() const {return v[0]|v[1]|v[2]|v[3];}
    void operator|=(Syn a){for(int j=0;j<4;j++) v[j]|=a.v[j];}
    void operator^=(Syn a){for(int j=0;j<4;j++) v[j]^=a.v[j];}
    void operator&=(Syn a){for(int j=0;j<4;j++) v[j]&=a.v[j];}
    Syn operator~() const {Syn q;for(int j=0;j<4;j++)q.v[j]=~v[j];return q;}
    Syn operator^(Syn a) const {a^=*this;return a;}
    Syn operator&(Syn a) const {a&=*this;return a;}
};
inline int first(const Syn& s) {
    for(int j=0;j<4;j++) if(s.v[j])return 64*j+__builtin_ctzll(s.v[j]);
    throw runtime_error("empty syndrome");
}
inline int wt(const Syn& s) {
    int count=0;
    for(U word:s.v)count+=__builtin_popcountll(word);
    return count;
}
struct Word {
    U a[7]{};
    void put(int j) { a[j/64] |= U(1) << (j%64); }
    bool has(int j) const { return a[j/64] >> (j%64) & 1; }
    int size() const {
        return __builtin_popcountll(a[0]) + __builtin_popcountll(a[1]) + __builtin_popcountll(a[2]) + __builtin_popcountll(a[3]) + __builtin_popcountll(a[4]) + __builtin_popcountll(a[5]) + __builtin_popcountll(a[6]);
    }
    int low() const {
        for (int i=0;i<7;i++) if (a[i]) return 64*i + __builtin_ctzll(a[i]);
        return -1;
    }
    void operator^=(const Word& r) { for (int i=0;i<7;i++) a[i] ^= r.a[i]; }
};
using Matrix = vector<vector<int>>;
struct Code {
    int n;
    Matrix h[2];
    Code(int n, int rows):n(n),h{Matrix(rows),Matrix(rows)} {
        if (n>400 || rows>200 || n<=0 || rows<=0) throw runtime_error("matrix size");
    }
    void check(int w,bool uniform=true) const {
        int largest=0;
        vector<Syn> col(n);
        for (int t:{0,1}) {
            for (int i=0;i<int(h[t].size());i++) {
                Word used;
                Syn s=0;
                for (int j:h[t][i]) {
                    if (j<0 || j>=n || used.has(j)) throw runtime_error("bad support");
                    used.put(j);
                    if (t) s ^= col[j]; else col[j] |= Syn(1)<<i;
                }
                largest=max(largest,used.size());
                if (s || !used.size() || (uniform && used.size()!=w))
                    throw runtime_error("commutation/weight");
            }
        }
        if (largest!=w) throw runtime_error("wrong max weight");
    }
};
inline Code readCode(istream& in,int& w) {
    int n,m,r;
    if (!(in>>n>>m>>r>>w) || r<1 || r>200 || w<1 || w>8 || m<1 || m>200)
        throw runtime_error("header");
    Code c(n,m);
    c.h[1].resize(r);
    for (auto& mat:c.h) for (auto& row:mat) {
        int len;
        if (!(in>>len) || len<=0 || len>w) throw runtime_error("length");
        row.resize(len);
        for (int& j:row) if (!(in>>j)) throw runtime_error("index");
    }
    c.check(w,false);
    return c;
}
struct Span {
    Word rows[400];
    int rank=0;
    int reduce(Word& v) const {
        int p;
        while ((p=v.low())>=0 && rows[p].has(p)) v ^= rows[p];
        return p;
    }
    explicit Span(const Matrix& a) {
        for (const auto& r:a) {
            Word v;
            for (int j:r) v.put(j);
            int p=reduce(v);
            if (p>=0) {rows[p]=v; rank++;}
        }
    }
    bool outside(Word v) const { return reduce(v)>=0; }
};
struct Sector {
    int n, degree=0;
    bool odd=true;
    const Matrix& checks;
    Span stab;
    Syn col[400]{}, near[200]{};
    Word answer{};
    U nodes=0, zero=0;
    vector<Word>* collect=nullptr;
    int ban[400]{};
    Sector(const Code& c,int t):n(c.n),checks(c.h[1-t]),stab(c.h[t]) {
        for (int i=0;i<int(checks.size());i++)
            for (int q:checks[i]) col[q] |= Syn(1)<<i;
        for (int i=0;i<int(checks.size());i++)
            for (int q:checks[i]) near[i] |= col[q];
        for (int q=0;q<n;q++) {
            degree=max(degree,wt(col[q]));
            odd &= bool(wt(col[q])%2);
        }
    }
    // A shuffled column basis yields explicit kernel words on dependent columns.
    int screen(mt19937& rng,int rounds,int target) {
        int order[400],best=n+1;
        iota(order,order+n,0);
        while (rounds--) {
            shuffle(order,order+n,rng);
            Syn piv[200]{};
            Word comb[200];
            for (int j=0;j<n;j++) {
                int q=order[j];
                Syn s=col[q];
                Word v; v.put(q);
                while (s) {
                    int i=first(s);
                    if (!piv[i]) {piv[i]=s; comb[i]=v; break;}
                    s ^= piv[i];
                    v ^= comb[i];
                }
                if (!s && v.size()<best && stab.outside(v)) {
                    best=v.size(); answer=v;
                    if (best<target) return best;
                }
            }
        }
        return best;
    }
    // All completions of an odd check use a first unblocked incident qubit.
    bool visit(Syn s,Word v,int left) {
        nodes++;
        if (!s) {
            zero++;
            if (!stab.outside(v)) return false;
            if (collect) { collect->push_back(v); return false; }
            answer=v;
            return true;
        }
        if (!left || wt(s)>left*degree) return false;
        int i=first(s);
        Syn a=s & ~near[i];
        for (int b=left-1;a;b--) {
            if (!b) return false;
            a &= ~near[first(a)];
        }
        for (int q:checks[i]) if (!ban[q]) {
            ban[q]=left;
            Word child=v; child.put(q);
            if (visit(s^col[q],child,left-1)) return true;
        }
        for (int q:checks[i]) if (ban[q]==left) ban[q]=0;
        return false;
    }
    // stride > 1 is only used for verified cyclic lifts in the search.
    bool through(int limit,int stride=1) {
        if (odd && limit%2) --limit;
        if (limit<=0) return false;
        fill(ban,ban+n,0);
        for (int q=0;q<n;q+=stride) {
            Word v; v.put(q);
            ban[q]=limit;
            if (visit(col[q],v,limit-1)) return true;
            fill(ban+q,ban+q+stride,limit);
        }
        return false;
    }
};
inline int dimension(const Code& c) {
    return c.n-Span(c.h[0]).rank-Span(c.h[1]).rank;
}
inline bool passes(const Code& c,int d,int stride,mt19937& rng,int rounds) {
    Sector x(c,0),z(c,1);
    int a=x.screen(rng,rounds,d), b=z.screen(rng,rounds,d);
    if (min(a,b)<d) return false;
    for (int bound=d-3;bound<d;bound+=2)
        if (x.through(bound,stride) || z.through(bound,stride)) return false;
    return true;
}
