// Exact sparse contraction after denominator clearing by portal.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <utility>
#include <vector>

using Integer = std::int64_t;
using Row = std::vector<std::pair<int,Integer>>;
using Term = std::array<Row,3>;
constexpr Integer bound = std::numeric_limits<Integer>::max();

int main() {
    int a,b,c,r;
    Integer d;
    if (!(std::cin>>a>>b>>c>>r>>d) || a<1 || b<1 || c<1 ||
        a>32 || b>32 || c>32 || r<1 || r>10000 || d<1) return 1;
    std::array<int,3> width{a*b,b*c,a*c};
    std::vector<Term> terms(r);
    Integer norm = d;
    for (auto &term: terms) {
        Integer h = 1;
        for (int j=0; j<3; ++j) {
            int count;
            if (!(std::cin>>count) || count<1 || count>width[j]) return 1;
            std::vector<bool> used(width[j]);
            Integer mx=0;
            for (int t=0; t<count; ++t) {
                int i;
                Integer v;
                if (!(std::cin>>i>>v) || i<0 || i>=width[j] || used[i] ||
                    v==0 || v < -bound) return 1;
                used[i] = true;
                mx = std::max(mx, v>0 ? v : -v);
                term[j].emplace_back(i,v);
            }
            if (h>bound/mx) return 1;
            h*=mx;
        }
        if (norm>bound-h) return 1;
        norm+=h;
    }
    std::cin >> std::ws;
    if (!std::cin.eof()) return 1;
    std::vector<Integer> out(width[1]*width[2]);
    for (int x=0; x<width[0]; ++x) {
        std::fill(out.begin(), out.end(), 0);
        for (const auto &term: terms) {
            for (auto [i,u]: term[0]) if (i==x) {
                for (auto [j,v]: term[1]) {
                    const Integer t=u*v;
                    Integer *row=out.data()+j*width[2];
                    for (auto [k,w]: term[2]) row[k]+=t*w;
                }
            }
        }
        for (int l=0; l<c; ++l) out[((x%b)*c+l)*width[2]+(x/b)*c+l]-=d;
        for (Integer xval: out) if (xval!=0) return 2;
    }
    std::cout << norm << '\n';
}
