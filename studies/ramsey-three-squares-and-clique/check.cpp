// Independent exhaustive verifier. Input is a 36 by 36 matrix on stdin.
#include <array>
#include <iostream>
#include <iterator>
#include <string>
#include <string_view>

namespace {
constexpr int n = 36;
char a[n][n];

bool read_matrix() {
    const std::string s{std::istreambuf_iterator<char>(std::cin), {}};
    if (s.size() != n * (n + 1)) return false;
    for (int i = 0; i < n; ++i) {
        if (s[i * (n + 1) + n] != '\n') return false;
        for (int j = 0; j < n; ++j) {
            char c = s[i * (n + 1) + j];
            if (i == j ? c != '-' : (c < '0' || c > '3')) return false;
            if (j < i && c != a[j][i]) return false;
            a[i][j] = c;
        }
    }
    return true;
}

// An additional identity check after counting. Reconstruct every nonblack
// triple from its first colour in lower-triangular order.
bool identity() {
    constexpr std::string_view label = "AAAAAABBBCCCCCCDDDEEEFFFGGGHHHIIIACD";
    constexpr std::string_view pairs = " AB AE BD BG CG CH DF DH DI EF EI FG FI HI ";
    constexpr std::string_view bases =
        "222110022102022000210022011101121022210221101020210220221102010201112201012001101221";
    bool seen[n][n]{};
    auto next = [](int u) { return u > 32 ? u : (u % 3 == 2 ? u - 2 : u + 1); };
    std::size_t p = 0;
    for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j) {
        char x = label[i], y = label[j];
        if (x > y) std::swap(x, y);
        const bool black = x != y && pairs.find(std::string{' ', x, y, ' '}) == pairs.npos;
        if (black != (a[i][j] == '3')) return false;
        if (black || seen[i][j]) continue;
        if (p == bases.size()) return false;
        int u = i, v = j;
        for (int k = 0; k < 3; ++k) {
            if (seen[u][v] || a[u][v] - '0' != (bases[p] - '0' + k) % 3) return false;
            seen[u][v] = seen[v][u] = true;
            u = next(u);
            v = next(v);
        }
        ++p;
    }
    return p == bases.size();
}
} // namespace

int main() {
    if (!read_matrix()) {
        std::cerr << "malformed matrix\n";
        return 2;
    }
    std::array<int, 3> squares{};
    int sets = 0, tests = 0, cliques = 0;
    auto test = [&](int i, int j, int k, int l) {
        for (int h = 0; h < 3; ++h) {
            ++tests;
            const char c = char('0' + h);
            squares[h] += a[i][j] == c && a[j][k] == c && a[k][l] == c && a[l][i] == c;
        }
    };
    for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j)
    for (int k = j+1; k < n; ++k) for (int l = k+1; l < n; ++l) {
        ++sets;
        test(i,j,k,l);
        test(i,j,l,k);
        test(i,k,j,l);
        cliques += a[i][j]=='3' && a[i][k]=='3' && a[i][l]=='3' &&
                   a[j][k]=='3' && a[j][l]=='3' && a[k][l]=='3';
    }
    std::cout << "four-sets " << sets << " square-colour tests " << tests
              << " violations " << squares[0] << ' ' << squares[1] << ' '
              << squares[2] << ' ' << cliques << '\n';
    if (sets != 58905 || tests != 530145) return 3;
    if (squares[0] || squares[1] || squares[2] || cliques) {
        std::cerr << "forbidden subgraph\n";
        return 1;
    }
    if (!identity()) {
        std::cerr << "different witness\n";
        return 4;
    }
}
