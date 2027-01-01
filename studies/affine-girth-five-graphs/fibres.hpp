#pragma once
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
namespace affine {
using namespace std;
using Edge = pair<int,int>;
using Edges = vector<Edge>;
using Masks = array<int,22>;

class Fibres {
    int neighbours[11]{};
    Edges choices, path;
    vector<Edges> full;
    array<Edges,2048> table;
    bool legal(int a,int b) const {
        if (neighbours[a] & neighbours[b]) return false;
        for (int s=neighbours[a];s;s&=s-1)
            if (neighbours[__builtin_ctz(s)] & neighbours[b]) return false;
        return true;
    }
    // Each path is a simple graph. The endpoint mask records its support.
    void visit(size_t first,int mask) {
        if (table[mask].size()<path.size()) table[mask]=path;
        if (full.empty() || full.front().size()<path.size()) full.clear();
        if (full.empty() || full.front().size()==path.size()) full.push_back(path);
        for (size_t t=first;t<choices.size();++t) {
            auto [a,b]=choices[t];
            if (!legal(a,b)) continue;
            neighbours[a] |= 1<<b;
            neighbours[b] |= 1<<a;
            path.push_back({a,b});
            visit(t+1,mask | (1<<a) | (1<<b));
            path.pop_back();
            neighbours[a] ^= 1<<b;
            neighbours[b] ^= 1<<a;
        }
    }
public:
    explicit Fibres(int allowed) {
        for (int a=0;a<11;++a) for (int b=a+1;b<11;++b)
            if (allowed & (1<<(min(b-a,11-b+a)-1))) choices.emplace_back(a,b);
        visit(0,0);
        // Allow isolated vertices. Break ties by first visit, then low bit.
        for (int s=1;s<2048;++s) for (int z=s;z;z&=z-1) {
            int t=s^(z&-z);
            if (table[s].size()<table[t].size()) table[s]=table[t];
        }
    }
    // Best restriction of any largest member of this full fibre family.
    int restriction(int s) const {
        int best=0;
        for(const auto& candidate:full) {
            int count=0;
            for(auto [a,b]:candidate)
                if((s & (1<<a)) && (s & (1<<b))) ++count;
            best=max(best,count);
        }
        return best;
    }
    const Edges& operator[](int s) const {return table.at(s);}
};
static const Fibres family[2]={Fibres(5),Fibres(26)};

}
