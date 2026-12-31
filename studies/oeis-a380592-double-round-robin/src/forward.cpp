// Independent count of prefixes. Each hexadecimal digit records the number
// of still active teams on a given score, starting with score zero.
#include <array>
#include <algorithm>
#include <string_view>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>

using Histogram = unsigned __int128;
using U = std::uint64_t;
constexpr unsigned primes[]={2147483647,2147483629,2147483587,2147483579,2147483563};
struct Residues {
    unsigned r[5]{};
    void add(const Residues& parent, U factor) {
        for (int i=0;i<5;i++)
            r[i]=(r[i]+factor*parent.r[i])%primes[i];
    }
};

struct Hash {
    std::size_t operator()(Histogram h) const {
        U y=U(h)+U(h>>64)*0x9e3779b97f4a7c15ULL;
        y=(y^(y>>30))*0xbf58476d1ce4e5b9ULL;
        return y^(y>>27);
    }
};
using Layer=std::unordered_map<Histogram,Residues,Hash>;

Histogram unit(int score) { return Histogram(1)<<(4*score); }
struct Choice { Histogram awards; unsigned ways; };
using Menu=std::array<std::vector<Choice>,55>;

// A row block consists of opponents currently tied with each other.
// Expand both fixtures individually, then collect equal terms.
Menu menu(int size) {
    std::map<std::pair<int,Histogram>,unsigned> poly{{{0,0},1}};
    constexpr int result[3][2]={{3,0},{0,3},{1,1}};
    for (int t=0;t<size;t++) {
        decltype(poly) next;
        for (auto [key,value]:poly)
            for (auto& first:result) for (auto& second:result)
                next[{key.first+first[0]+second[0],
                      key.second+unit(first[1]+second[1])}]+=value;
        poly.swap(next);
    }
    Menu ans;
    for (auto [key,value]:poly) ans[key.first].push_back({key.second,value});
    return ans;
}

struct Transfer {
    struct Group { int score, size, after; };
    Menu blocks[10];
    Group g[10]{};
    Layer dest;
    int goal=0, left=0;
    Transfer() {
        for (int t=1;t<=9;t++) blocks[t]=menu(t);
    }
    void extend(const Residues& weight, int pos, int want, Histogram out, U ways) {
        auto [s,t,a]=g[pos];
        for (int q=std::max(0,want-6*a);q<=std::min(want,6*t);q++) {
            for (const auto& option:blocks[t][q]) {
                // Reject out-of-range digits before shifting the histogram.
                if (goal-s<6 && option.awards>=unit(goal-s+1)) continue;
                int lo=goal-s-6*(left-1);
                if (lo>0 && (option.awards & (unit(lo)-1))) continue;
                Histogram key=out+(option.awards<<(4*s));
                U count=ways*option.ways;
                if (a) extend(weight,pos+1,want-q,key,count);
                else dest[key].add(weight,count);
            }
        }
    }

    Residues run(int n,int target) {
        goal=target;
        Layer current;
        current[n]=Residues{{1,1,1,1,1}};
        for (left=n-1;left>0;--left) {
            dest.clear();
            for (const auto& [state,weight]:current) {
                int highest=goal, lowest=0, sum=0;
                while (!(state & (15*unit(highest)))) --highest;
                while (!(state & (15*unit(lowest)))) ++lowest;
                int pivot=goal-highest<=6*left-goal+lowest ? highest:lowest;
                Histogram h=state-unit(pivot);
                int at=0, remain=left;
                for (int j=highest;j>=lowest;j--) {
                    int count=int((h>>(4*j))&15);
                    if (!count) continue;
                    sum+=count*j;
                    remain-=count;
                    g[at++]={j,count,remain};
                }
                int required=(left+1)*goal-sum-pivot;
                if (required<2*left*(left+1) || required>3*left*(left+1)) continue;
                extend(weight,0,goal-pivot,0,1);
            }
            current.swap(dest);
        }
        return current[unit(goal)];
    }
};
int main(int argc,char** argv) {
    if (argc>2 || (argc==2 && std::string_view(argv[1])!="--quick")) return 2;
    int limit=argc==2?8:10;
    Transfer solver;
    for (int n=1;n<=limit;n++) for (int s=2*n-2;s<=3*n-3;s++) {
        auto counts=solver.run(n,s);
        std::cout<<n<<' '<<s;
        for (auto value:counts.r) std::cout<<' '<<value;
        std::cout<<std::endl;
    }
}
