#pragma once
// Exact binary CSS distance, using the lowest occupied block as orbit root.
// Input: n k w p d, then X and Z row counts followed by length-prefixed rows.
// In verification mode append the two length-prefixed witness supports.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
using namespace std;

void check(bool ok, const char *why) { if(!ok) throw runtime_error(why); }
int get(int lo, int hi) {
    int i;
    check(bool(cin>>i) && lo<=i && i<=hi, "input range");
    return i;
}

using Bits=bitset<1024>;
using Syndrome=bitset<512>;
using Matrix=vector<vector<int>>;
struct Basis {
    Bits piv[1024];
    int rank=0;
    bool reduce(Bits& v) const {
        while(v.any()) {
            int i=v._Find_first();
            if(!piv[i].any()) return true;
            v^=piv[i];
        }
        return false;
    }
    void insert(Bits v) {
        if(reduce(v)) {
            piv[v._Find_first()]=v;
            ++rank;
        }
    }
};
struct Proof {
    int n,k,w,p,d;
    Matrix h[2];
    Basis b[2];
    Syndrome syndrome[2][1024];
    Bits read(int limit) {
        Bits mask;
        int count=get(1,limit);
        for(int j=0;j<count;++j) {
            int q=get(0,n-1);
            check(!mask[q],"duplicate");
            mask.set(q);
        }
        return mask;
    }
    Proof(int size,int period, int weight):n(size),k(0),w(weight),p(period),d(0) {}
    Proof():n(get(1,1024)), k(get(1,n)), w(get(1,8)), p(get(1,n)), d(get(2,24)) {
        check(n%p==0, "period");
        int weight=0;
        for(int t=0;t<2;++t) {
            int nr=get(1,512);
            check(nr%p==0, "row count");
            vector<Bits> rows(nr);
            for(int i=0;i<nr;++i) {
                Bits v=read(w);
                rows[i]=v;
                weight=max(weight,(int)v.count());
                b[t].insert(v);
                Syndrome s;
                vector<int> row;
                for(int q=0;q<n;++q) if(v[q]) {
                    row.push_back(q);
                    syndrome[1-t][q].set(i);
                    if(t) s^=syndrome[t][q];
                }
                check(s.none(),"commutation");
                h[t].push_back(row);
            }
            for(int i=0;i<nr;++i) {
                Bits r;
                for(int q:h[t][i]) r.set((q/p)*p+(q+1)%p);
                check(r==rows[i/p*p+(i+1)%p],"translation");
            }
        }
        check(weight==w,"weight");
        check(n-b[0].rank-b[1].rank==k,"dimension");
    }
    bool logical(Bits v,int t) const {
        Syndrome s;
        for(int q=0;q<n;++q) if(v[q]) s^=syndrome[t][q];
        return s.none() && b[t].reduce(v);
    }
};
struct Search {
    const Proof &a;
    int t;
    const Syndrome *col;
    Syndrome disjoint[512];
    int blocked[1024]{};
    bool even=true;
    Bits path,found;
    long long nodes=0,leaves=0;
    Search(const Proof& input,int side):a(input),t(side),col(a.syndrome[t]) {
        int i=0;
        for(const auto &r:a.h[1-t]) {
            Syndrome neighbours;
            for(int q:r) neighbours|=col[q];
            disjoint[i++]=~neighbours;
        }
        for(int j=0;j<a.n;++j) if(col[j].count()%2==0) even=false;
    }
    bool dfs(Syndrome s,int left) {
        ++nodes;
        if(s.none()) {
            ++leaves;
            Bits v=path;
            if(!a.b[t].reduce(v)) return false;
            found=path;
            return true;
        }
        if(!left) return false;
        // Greedily pack checks with pairwise disjoint supports.
        int i=s._Find_first(),slots=left-1;
        Syndrome more=s&disjoint[i];
        while(more.any()) {
            if(!slots--) return false;
            more&=disjoint[more._Find_first()];
        }
        // Forbid each alternative in all later sibling branches.
        const auto& r=a.h[1-t][i];
        for(int q:r) if(!blocked[q]) {
            blocked[q]=left;
            path.set(q);
            if(dfs(s^col[q],left-1)) return true;
            path.reset(q);
        }
        for(int q:r) if(blocked[q]==left) blocked[q]=0;
        return false;
    }
    bool through(int maxWeight) {
        if(even) maxWeight-=maxWeight%2;
        if(!maxWeight) return false;
        fill(blocked,blocked+a.n,0);
        path.reset();
        for(int q=0;q<a.n;q+=a.p) {
            blocked[q]=maxWeight;
            path.set(q);
            if(dfs(col[q],maxWeight-1)) return true;
            path.reset(q);
            fill(blocked+q,blocked+q+a.p,maxWeight);
        }
        return false;
    }
};
