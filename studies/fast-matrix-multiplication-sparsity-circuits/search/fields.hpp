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
#include <utility>
#include <vector>

using namespace std;
using Word = uint64_t;
using Shape = array<int,3>;

inline int bits(Word w) { return __builtin_popcountll(w); }
inline int low(Word w) { return __builtin_ctzll(w); }
inline Word unit(int i) { return Word(1)<<i; }
inline Word sh(Word a, int k) { return k<0 ? a>>(-k) : a<<k; }

// A word for binary factors, two disjoint bit planes for signed residues.
struct B {
    Word p=0;
    static constexpr int field=2;
    Word mask() const {return p;}
    Word key() const {return p;}
    B scale(int) const {return *this;}
    B operator+(B b) const {return {p^b.p};}
    int at(int i) const {return (p>>i)&1;}
    B extract(Word m,int k) const {return {sh(p&m,k)};}
    int relative(B b) const {return p==b.p;}
};
struct T {
    Word p=0,n=0;
    static constexpr int field=3;
    Word mask() const {return p|n;}
    Word key() const {return mask() ^ (min(p,n)*0xA24BAED4963EE407ULL);}
    T scale(int s) const {return s<0 ? T{n,p} : *this;}
    T operator+(T b) const {
        Word za=~mask(),zb=~b.mask();
        return {(za&b.p)|(zb&p)|(n&b.n), (za&b.n)|(zb&n)|(p&b.p)};
    }
    int at(int i) const {return int((p>>i)&1)-int((n>>i)&1);}
    T extract(Word m,int k) const {return {sh(p&m,k),sh(n&m,k)};}
    int relative(T b) const {return p==b.p && n==b.n ? 1 : (p==b.n && n==b.p ? -1 : 0);}
};
template<class F> using Term = array<F,3>;
template<class F> using Scheme = vector<Term<F>>;
template<class F> int weight(const Scheme<F>& s) {
    int z=0;
    for (auto& t:s) for(auto a:t) z+=bits(a.mask());
    return z;
}
struct Rng {
    Word state;
    inline Word draw(){
        state^=state<<13; state^=state>>7; state^=state<<17;
        return state;
    }
    int pick(int n) {return int(((draw()>>32)*n)>>32);}
    int sign() {return pick(2)*2-1;}
};
template<class F> void writeScheme(const string& path, const Scheme<F>& s, Shape d) {
    ofstream out(path);
    out.exceptions(ios::failbit|ios::badbit);
    out<<d[0]<<" "<<d[1]<<" "<<d[2]<<"\n";
    for(auto& t:s) {
        for(int j=0;j<3;++j){
            if constexpr (F::field==2) out<<t[j].p;
            else for(int k=0;k<d[j];++k) out<<(k?",":"")<<t[j].at(k);
            out<<(j==2?"\n":" ");
        }
    }
    out.close();
}
inline Scheme<B> readSeed(const string& path,Shape& d) {
    ifstream in(path);
    if(!(in>>d[0]>>d[1]>>d[2])) throw runtime_error("seed header");
    for(auto n:d) if(n<1 || n>64) throw runtime_error("mode length outside 1..64");
    Scheme<B> out;
    Term<B> x;
    while(in>>x[0].p){
        if(!(in>>x[1].p>>x[2].p)) throw runtime_error("partial term");
        for(int j=0;j<3;++j) if(!x[j].p || (d[j]<64 && x[j].p>>d[j]))
            throw runtime_error("invalid support");
        out.push_back(x);
    }
    if(out.empty() || !in.eof()) throw runtime_error("invalid seed");
    return out;
}
inline int flat(Shape d, int i, int j, int k) {return (i*d[1]+j)*d[2]+k;}
template<class F, class Fn> void expand(const Scheme<F>& s,Shape d,Fn fn) {
    for(size_t r=0;r<s.size();++r){
        auto& t=s[r];
        for(Word a=t[0].mask();a;a&=a-1)
            for(Word b=t[1].mask();b;b&=b-1)
                for(Word c=t[2].mask();c;c&=c-1) {
                    int i=low(a),j=low(b),k=low(c);
                    fn(flat(d,i,j,k),r,i,j,k,t[0].at(i)*t[1].at(j)*t[2].at(k));
                }
    }
}
template<class F> vector<int> tensor(const Scheme<F>& s,Shape d,int mod) {
    vector<int> v(d[0]*d[1]*d[2]);
    expand(s,d,[&](int x,int,int,int,int,int c){v[x]+=c;});
    if(mod) for(int& x:v) x=(x%mod+mod)%mod;
    return v;
}
