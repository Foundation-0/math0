// Independent checker. Read a matrix from standard input and visit each four-set.
#include <array>
#include <iostream>
#include <string>

int main() {
    constexpr int n = 35;
    std::array<std::string, n> a;
    std::array<int, 4> edges{};
    for (int i = 0; i < n; ++i) {
        if (!std::getline(std::cin, a[i]) || std::cin.eof() || a[i].size() != n) {
            std::cerr << "invalid line " << i << '\n';
            return 1;
        }
        for (int j = 0; j < n; ++j) {
            const char c = a[i][j];
            if (i == j ? c != '-' : c < '0' || c > '3') {
                std::cerr << "invalid symbol\n";
                return 1;
            }
            if (j < i) {
                if (c != a[j][i]) {
                    std::cerr << "asymmetric entry\n";
                    return 1;
                }
                ++edges[c - '0'];
            }
        }
    }
    if (std::cin.get() != std::char_traits<char>::eof() || std::cin.bad()) {
        std::cerr << "unexpected input after matrix\n";
        return 1;
    }

    int quads = 0, cycles = 0, cliques = 0;
    auto square = [&](int i, int j, int k, int l) {
        char c = a[i][j];
        return c != '3' && c == a[j][k] && c == a[k][l] && c == a[l][i];
    };
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            for (int k = j + 1; k < n; ++k)
                for (int l = k + 1; l < n; ++l) {
                    ++quads;
                    cycles += square(i, j, k, l);
                    cycles += square(i, j, l, k);
                    cycles += square(i, k, j, l);
                    cliques += a[i][j] == '3' && a[i][k] == '3' && a[i][l] == '3'
                            && a[j][k] == '3' && a[j][l] == '3' && a[k][l] == '3';
                }
    std::cout << "edges";
    for (int count : edges) std::cout << " " << count;
    std::cout << "\nfour-sets " << quads << " cycle tests " << 3 * quads
              << " forbidden cycles " << cycles << " black cliques " << cliques << '\n';
    return quads != 52360 || cycles != 0 || cliques != 0;
}
