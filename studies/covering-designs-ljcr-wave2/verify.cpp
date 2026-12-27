// Standalone verifier. Rank each increasing t-tuple in colexicographic order.
#include <algorithm>
#include <charconv>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;

int number(const string& s) {
    int x = 0;
    auto result = from_chars(s.data(), s.data() + s.size(), x);
    if (result.ec != errc() || to_string(x) != s) throw runtime_error("invalid integer");
    return x;
}

int main(int argc, char** argv) try {
    if (argc != 6) throw runtime_error("expected v k t b file");
    int v = number(argv[1]), k = number(argv[2]), t = number(argv[3]), b = number(argv[4]);
    if (v > 63 || k >= v || k <= t || t < 1 || t > 6 || b < 1)
        throw runtime_error("parameters");
    int choose[64][7] = {};
    for (int i = 0; i <= v; ++i) {
        choose[i][0] = 1;
        for (int j = 1; j <= min(i, t); ++j)
            choose[i][j] = choose[i-1][j-1] + choose[i-1][j];
    }
    vector<bool> seen(choose[v][t]);
    set<vector<int>> distinct;
    ifstream input(argv[5], ios::binary);
    if (!input) throw runtime_error("open failed");
    string line;
    while (getline(input, line)) {
        if (input.eof()) throw runtime_error("missing newline");
        vector<int> block;
        size_t start = 0;
        while (true) {
            size_t end = line.find(' ', start);
            int x = number(line.substr(start, end-start));
            if (x < 0 || x >= v || (!block.empty() && x <= block.back()))
                throw runtime_error("order or range");
            block.push_back(x);
            if (end == string::npos) break;
            start = end + 1;
        }
        if (int(block.size()) != k || !distinct.insert(block).second)
            throw runtime_error("shape or repeated block");
        vector<int> index(t);
        iota(index.begin(), index.end(), 0);
        while (true) {
            int rank = 0;
            for (int i = 0; i < t; ++i) rank += choose[block[index[i]]][i+1];
            seen.at(rank) = true;
            int j = t-1;
            while (j >= 0 && index[j] == k-t+j) --j;
            if (j < 0) break;
            ++index[j];
            for (int i = j+1; i < t; ++i) index[i] = index[i-1]+1;
        }
    }
    if (input.bad() || int(distinct.size()) != b) throw runtime_error("block count");
    if (find(seen.begin(), seen.end(), false) != seen.end()) throw runtime_error("hole");
    cout << v << ' ' << k << ' ' << t << ' ' << b << ' ' << seen.size() << " OK\n";
    return 0;
} catch (const exception& e) {
    cerr << e.what() << '\n';
    return 1;
}
