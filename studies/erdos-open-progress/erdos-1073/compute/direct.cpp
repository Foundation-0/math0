// Separate check of compositeness and all witness indices at each claimed u.
// This tests row soundness only. The exhaustive searches test completeness.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <string>
#include <vector>

using N = std::uint64_t;
static constexpr N X = 1000000000000ULL;
struct Entry {
    N number;
    std::vector<N> claimed;
};

static bool correct(const Entry& e, const std::vector<N>& primes) {
    N u=e.number;
    for (N p: primes) {
        if (p*p>u) break;
        if (u%p!=0) continue;
        N f=1;
        size_t index=0;
        for(N n=1; n<p; ++n) {
            f = f*n%u;
            if (f == u-1) {
                if(index>=e.claimed.size() || e.claimed[index]!=n) return false;
                ++index;
            }
        }
        return index==e.claimed.size();
    }
    return false;
}
static bool parse(const std::string& line,N& u,N& n) {
    const char* start=line.data();
    const char* finish=start+line.size();
    auto i=std::from_chars(start,finish,u);
    if(i.ec!=std::errc() || i.ptr==finish || *i.ptr!=' ' || *start=='0') return false;
    auto j=std::from_chars(i.ptr+1,finish,n);
    return j.ec==std::errc() && j.ptr==finish && i.ptr[1]!='0'
        && u>=4 && u<X && n>0 && n<1000000 && n*n<u;
}
int main() {
    std::string line;
    std::vector<Entry> entries;
    while(std::getline(std::cin,line)) {
        N u=0,n=0;
        if(std::cin.eof() || !parse(line,u,n)) return 1;
        if(!entries.empty() && entries.back().number>u) return 1;
        if(entries.empty() || entries.back().number!=u) entries.push_back(Entry{u,{}});
        if(!entries.back().claimed.empty() && entries.back().claimed.back()>=n) return 1;
        entries.back().claimed.push_back(n);
    }
    if(std::cin.bad() || !std::cin.eof() || entries.empty()) return 1;
    std::vector<unsigned char> marked(1000000);
    std::vector<N> primes;
    for(N d=2; d<marked.size(); ++d) if(!marked[d]) {
        primes.push_back(d);
        for(N j=d*d;j<marked.size();j+=d) marked[j]=1;
    }
    unsigned bad=0;
    #pragma omp parallel for schedule(guided,4) reduction(+:bad)
    for(size_t t=0;t<entries.size();t++)
        if(!correct(entries[entries.size()-1-t],primes)) ++bad;
    if(bad) return 1;
    for(const auto& e: entries)
        for(N n:e.claimed) std::cout << e.number << ' ' << n << '\n';
    return std::cout.flush().good() ? 0:2;
}
