// Scan all four-direction sets in the affine plane over the field with seven elements.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <map>
#include <utility>
using Word = std::uint64_t;

int main() {
    int inverse[] = {0,1,4,5,2,3,6};
    std::map<std::pair<int,int>,int> tally;
    for (int mask=0; mask<256; ++mask) {
        if (__builtin_popcount(mask) != 4) continue;
        Word graph[2][49]{};
        for (int i=0; i<49; ++i) for (int j=0; j<49; ++j) {
            if (i == j) continue;
            int dx = (i%7-j%7+7)%7, dy = (i/7-j/7+7)%7;
            int slope = dx == 0 ? 7 : dy*inverse[dx]%7;
            graph[(mask>>slope)&1][i] |= Word{1} << j;
        }
        int triples = 0, fours = 0;
        for (const auto& g : graph) {
            for (int a=0; a<49; ++a) for (int b=0; b<a; ++b)
                for (int c=0; c<b; ++c) {
                    Word common = g[a] & g[b] & g[c];
                    triples = std::max(triples, __builtin_popcountll(common));
                    for (int d=0; d<c; ++d)
                        fours = std::max(fours, __builtin_popcountll(common & g[d]));
                }
        }
        ++tally[{triples,fours}];
    }
    for (auto [peaks,number] : tally)
        std::printf("maxima %d %d, choices %d\n",peaks.first,peaks.second,number);
}
