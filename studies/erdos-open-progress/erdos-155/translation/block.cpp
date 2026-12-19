// C++17. One record per line: id N comma-separated one-based marks.
// Usage: ./block [test.txt]
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using Count = uint64_t;

void require(bool ok, const char *message) {
    if (!ok) throw runtime_error(message);
}

int integer(const string &s) {
    int v = 0;
    auto p = from_chars(s.data(), s.data()+s.size(), v);
    require(p.ec == errc() && p.ptr == s.data()+s.size(), "invalid integer");
    return v;
}

vector<int> ruler(const string &csv, int n) {
    require(!csv.empty() && csv.back() != ',', "invalid list");
    vector<int> r;
    istringstream in(csv);
    for (string field; getline(in, field, ',');) {
        int x = integer(field);
        require(1 <= x && x <= n+3, "mark outside [1,N+3]");
        r.push_back(x);
    }
    require(r.size() >= 2, "need at least two marks");
    sort(r.begin(), r.end());
    vector<unsigned char> used(n+3);
    for (size_t j = 1; j < r.size(); ++j)
        for (size_t i = 0; i < j; ++i) {
            int d = r[j] - r[i];
            require(d > 0 && !used[d], "repeated mark or difference");
            used[d] = 1;
        }
    return r;
}

class Search {
    int n;
    vector<int> src, dest;
    vector<unsigned char> used;
    Count successes = 0;

    // Used distances are precisely those in the placed prefix. A forbidden
    // equality, repeated distance or span >= n persists under every extension.
    void descend(size_t j, int h) {
        if (j == src.size()) {
            require(successes != numeric_limits<Count>::max(), "count overflow");
            ++successes;
            return;
        }
        for (int add : {0, h}) {
            const int x = src[j]+add;
            size_t i = 0;
            for (; i < j; ++i) {
                const int d = abs(x-dest[i]);
                if (d == 0 || d >= n || used[d]) break;
                used[d] = 1;
            }
            if (i == j) {
                dest[j] = x;
                descend(j+1, h);
            }
            while (i) used[abs(x-dest[--i])] = 0;
        }
    }

public:
    explicit Search(int width) : n(width), used(width) {}

    void run(const string &id, const vector<int> &r) {
        Count at_three = 0;
        for (int erased : r) {
            vector<int> survivors;
            for (int x : r) if (x != erased) survivors.push_back(x);
            // Alternating extrema only changes the order of the binary tree.
            src.clear();
            size_t lo = 0, hi = survivors.size();
            while (lo < hi) {
                src.push_back(survivors[lo++]);
                if (lo < hi) src.push_back(survivors[--hi]);
            }
            dest.resize(src.size());
            for (int h = 1; h <= 2*n+2; ++h) {
                Count before = successes;
                descend(0, h);
                if (h == 3) at_three += successes-before;
            }
        }
        cout << id << ' ' << n << ' ' << r.size() << ' '
             << successes << ' ' << at_three << '\n';
    }
};
} // namespace

int main(int argc, char **argv) {
    try {
        require(argc <= 2, "usage: ./block [test.txt]");
        ifstream in(argc == 2 ? argv[1] : "test.txt");
        require(in.good(), "cannot open input");
        bool any = false;
        for (string row; getline(in, row);) {
            string id, width, csv, extra;
            istringstream fields(row);
            require((fields >> id >> width >> csv) && !(fields >> extra), "bad row");
            int n = integer(width);
            require(1 <= n && n <= (numeric_limits<int>::max()-5)/3, "invalid N");
            Search(n).run(id, ruler(csv, n));
            any = true;
        }
        require(any && in.eof(), "empty or unreadable input");
        return 0;
    } catch (const exception &err) {
        cerr << "block: " << err.what() << '\n';
        return 1;
    }
}
