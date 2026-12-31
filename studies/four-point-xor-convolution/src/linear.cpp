// Complete depth-bounded search in Z^4, with free fanout, zero and signs.
// Greedily saturate every attainable target, then branch on a non-target.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using V=array<int,4>;
using Family=set<V>;
V norm(V v) {
    for (int a:v) if (a) {
        if (a<0) for (int& x:v) x=-x;
        break;
    }
    return v;
}
V op(V a,V b,int s) {
    for (int i=0;i<4;i++) a[i]+=s*b[i];
    return norm(a);
}
Family next_forms(const Family& have) {
    Family next;
    for (auto x:have) for (auto y:have) {
        if (y>x) break;
        for (int s:{1,-1}) {
            auto z=op(x,y,s);
            if (z!=V{} && !have.count(z)) next.insert(z);
        }
    }
    return next;
}
long long visited;
bool possible(Family have,const Family& want,int budget) {
    ++visited;
    Family next;
    for (;;) {
        if (includes(have.begin(),have.end(),want.begin(),want.end())) return true;
        next=next_forms(have);
        bool changed=false;
        for (auto x:next) if (want.count(x)) { have.insert(x); changed=true; }
        if (!changed) break;
    }
    if (budget) for (auto x:next) {
        auto more=have;
        more.insert(x);
        if (possible(more,want,budget-1)) return true;
    }
    return false;
}
int main() {
    Family unit,h4,sign,lut,fused;
    array<V,4> rows{};
    for (int i=0;i<4;i++) {
        V x{}; x[i]=1; unit.insert(x);
        for (int j=0;j<4;j++) rows[i][j]=__builtin_parity(i&j)?-1:1;
        h4.insert(rows[i]);
    }
    for (int code=0;code<81;code++) {
        V y{},t{};
        int u=code;
        bool dense=true;
        for (int i=0;i<4;i++) {
            t[i]=u%3-1; u/=3;
            dense &= t[i]!=0;
            for (int j=0;j<4;j++) y[j]+=t[i]*rows[i][j];
        }
        if (t!=V{}) { lut.insert(norm(t)); fused.insert(norm(y)); }
        if (dense) sign.insert(norm(t));
    }
    Family pairs={{1,1,0,0},{1,-1,0,0},{0,0,1,1},{0,0,1,-1}};
    auto check=[&](const char *name,const Family& want,int extra) {
        int targets=0;
        for (auto x:want) targets+=!unit.count(x);
        visited=0;
        if (extra) assert(!possible(unit,want,extra-1));
        auto nodes=visited;
        Family initial=unit;
        if (extra==4) initial.insert(pairs.begin(),pairs.end());
        if (extra==2) { initial.insert({1,1,0,0}); initial.insert({0,0,1,1}); }
        assert(possible(initial,want,0));
        cout<<name<<" targets_beyond_inputs="<<targets<<" min_extras="<<extra
            <<" min_adds="<<targets+extra<<" exclusion_nodes="<<nodes<<"\n";
    };
    check("three_of_four",Family{{1,1,1,0},{1,1,0,1},{1,0,1,1},{0,1,1,1}},2);
    check("H4",h4,4);
    check("all_signs4",sign,4);
    check("trits4",lut,0);
    check("trits4_after_H4",fused,4);
}
