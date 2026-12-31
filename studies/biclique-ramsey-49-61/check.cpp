// C++17. Enumerate each possible left shore in ascending order.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
using Word = std::uint64_t;
using Rows = std::array<Word, 61>;

std::array<Rows, 2> read_graph(const char* name, int n) {
    std::ifstream f(name, std::ios::binary);
    if (!f) throw std::runtime_error("missing matrix");
    std::array<Rows, 2> rows{};
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            int ch = f.get();
            if (i == j) {
                if (ch != 'x') throw std::runtime_error("diagonal");
                continue;
            }
            if (ch != '0' && ch != '1') throw std::runtime_error("bad edge");
            auto& layer = rows[ch - '0'];
            if (j < i && (layer[j] & (Word{1} << i)) == 0)
                throw std::runtime_error("asymmetric");
            layer[i] |= Word{1} << j;
        }
        if (f.get() != '\n') throw std::runtime_error("bad terminator");
    }
    if (f.bad() || f.peek() != std::char_traits<char>::eof())
        throw std::runtime_error("trailing data");
    return rows;
}

struct Scan {
    const Rows& rows;
    int n;
    unsigned long long histogram[62]{};

    void visit(int first, int remaining, Word shared) {
        if (remaining == 0) {
            ++histogram[__builtin_popcountll(shared)];
            return;
        }
        for (int i = first; i <= n - remaining; ++i)
            visit(i + 1, remaining - 1, shared & rows[i]);
    }
    void report(int c, int s, int bound) {
        visit(0, s, (Word{1} << n) - 1);
        unsigned long long total = 0;
        int peak = 0;
        for (int i = 0; i <= n; ++i) {
            if (histogram[i]) peak = i;
            total += histogram[i];
        }
        if (peak >= bound) throw std::runtime_error("forbidden biclique");
        std::cout << n << ' ' << c << ' ' << s << ' ' << total << ' ' << peak;
        for (int i = 0; i <= peak; ++i) std::cout << ' ' << histogram[i];
        std::cout << '\n';
    }
};
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    try {
        auto a = read_graph(argv[1], 49);
        auto b = read_graph(argv[2], 61);
        for (int c : {0, 1}) {
            Scan{a[c],49}.report(c,3,8);
            // At most four neighbours also excludes a sixth.
            Scan{a[c],49}.report(c,4,5);
        }
        for (int c : {0, 1}) Scan{b[c],61}.report(c,4,7);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
