// Independent checker. Distances come from comparing characters in every column.
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

void verify(const std::string &path, int n, int expected) {
    std::ifstream input(path, std::ios::binary);
    std::vector<std::string> code;
    std::string row;
    while (std::getline(input, row)) {
        if (input.eof() || static_cast<int>(row.size()) != n)
            throw std::runtime_error("row length or terminator");
        int weight = 0;
        for (char c : row) {
            if (c != '0' && c != '1') throw std::runtime_error("alphabet");
            weight += c == '1';
        }
        if (weight != 8) throw std::runtime_error("weight");
        code.push_back(row);
    }
    if (!input.eof() || static_cast<int>(code.size()) != expected)
        throw std::runtime_error("file or count");
    std::array<long long, 61> histogram{};
    int minimum = n, a = -1, b = -1;
    long long pairs = 0;
    for (int i = 0; i < expected; ++i) {
        for (int j = i+1; j < expected; ++j) {
            int distance = 0;
            for (int k = 0; k < n; ++k)
                distance += code[i][k] != code[j][k];
            if (distance < minimum) {
                minimum = distance;
                a = i;
                b = j;
            }
            ++pairs;
            ++histogram[distance];
        }
    }
    if (pairs != 1LL * expected * (expected-1)/2 || minimum != 10)
        throw std::runtime_error("pair count or distance");
    std::cout << n << " size " << expected << " pairs " << pairs << " min " << minimum
              << " first " << a << ' ' << b << " counts";
    for (int d = 10; d <= 16; d += 2) std::cout << ' ' << histogram[d];
    std::cout << '\n';
}

int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("expected two codeword files");
    verify(argv[1], 57, 2916);
    verify(argv[2], 60, 3149);
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
