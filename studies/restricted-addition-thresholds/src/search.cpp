// g++ -std=c++20 -O3 -Wall -Wextra -Werror search.cpp -o search
// The square of the pair sumset is the four-stamp sumset, with 0 for padding.
#include <array>
#include <bitset>
#include <iostream>
#include <vector>

using Seed = std::array<int, 9>;
constexpr int cap = 52;
constexpr int side = 4 * cap + 2;

int width(const Seed &coins) {
    std::bitset<side> two, four;
    two[0] = true;
    for (int u : coins) {
        two[u] = true;
        for (int v : coins) two[u + v] = true;
    }
    for (int i = 0; i <= 2 * coins.back(); ++i)
        if (two[i]) four |= two << i;
    int i = 0;
    while (four[i]) ++i; // position 4*cap+1 is always clear
    return i;
}

int main() {
    int best = -1000, tried = 0;
    std::vector<Seed> winners;
    for (int a = 6; a <= cap - 3; ++a)
    for (int b = a + 1; b <= cap - 2; ++b)
    for (int c = b + 1; c <= cap - 1; ++c)
    for (int d = c + 1; d <= cap; ++d) {
        const Seed s{1,2,3,4,5,a,b,c,d};
        ++tried;
        int v = width(s) - (15 + a + b + c + d);
        if (v > best) {
            best = v;
            winners.clear();
        }
        if (v == best) winners.push_back(s);
    }
    std::cout << tried << ' ' << best << ' ' << winners.size() << '\n';
    for (const auto &s : winners) {
        std::cout << width(s);
        for (int v : s) std::cout << ' ' << v;
        std::cout << '\n';
    }
}
