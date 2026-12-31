// Exact decision at a fixed budget for binary linear maps.
// Each form is represented by a bit mask on at most nine sources.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
using namespace std;
using Rows = array<int,15>;

struct Linear {
    int values[64]{}, size = 0;
    int targets[15]{}, count = 0;
    bool known[512]{};
    int remaining = 0;
    void put(int v) {
        values[size++] = v;
        known[v] = true;
    }
    void close() {
        int old;
        do {
            old = size;
            for (int i = 0; i < count; i++) {
                int v = targets[i];
                if (known[v]) continue;
                for (int j = 0; j < size; j++) if (known[v ^ values[j]]) {
                    put(v);
                    --remaining;
                    break;
                }
            }
        } while (old != size);
    }
    Linear(int n, const Rows &rows) {
        for (int i = 0; i < n; ++i) put(1 << i);
        for (int v : rows) {
            if (v < 1 || v >= (1 << n)) throw runtime_error("bad factor");
            if (!known[v] && find(targets,targets+count,v) == targets+count)
                targets[count++] = v;
        }
        remaining = count;
        close();
    }
    bool possible(int extra) {
        if (extra < 0) return false;
        if (!remaining) return true;
        if (!extra) return false;
        int n = size, todo = remaining;
        bool tried[512]{};
        for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j) {
            int v = values[i] ^ values[j];
            if (known[v] || tried[v]) continue;
            tried[v] = true;
            if (extra == 1) {
                // The last auxiliary must immediately enable a target.
                bool helps = false;
                for (int r = 0; r < count; r++)
                    if (!known[targets[r]] && known[targets[r] ^ v]) { helps = true; break; }
                if (!helps) continue;
            }
            put(v);
            close();
            bool success = possible(extra-1);
            while (size > n) known[values[--size]] = false;
            remaining = todo;
            if (success) return true;
        }
        return false;
    }
    int lower() const { return count + (remaining != 0); }
    int minimum(int limit) {
        for (int cost = lower(); cost <= limit; cost++) if (possible(cost-count)) return cost;
        return limit+1;
    }
};
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    ifstream binary(argv[1]), lifted(argv[2]);
    Rows a{},b{},c{};
    int total = 0, best = 0, signedCount = 0;
    while (binary >> a[0]) {
        for (int j = 0; j < 15; ++j) {
            if (j != 0) binary >> a[j];
            if (!(binary >> b[j] >> c[j])) throw runtime_error("missing term");
        }
        ++total;
        Linear u(6,a), v(6,b), w(9,c);
        // Reverse the final map. Its forward cost is six gates larger.
        constexpr int limit = 44-6;
        if (u.lower() + v.lower() + w.lower() > limit) continue;
        int x = u.minimum(limit-v.lower()-w.lower());
        int y = v.minimum(limit-x-w.lower());
        int z = w.minimum(limit-x-y);
        if (x+y+z < limit) throw runtime_error("binary improvement");
        if (x+y+z == limit) ++best;
    }
    int ab;
    while (lifted >> ab) {
        for (int &v : c) if (!(lifted >> v)) throw runtime_error("missing output");
        ++signedCount;
        Linear w(9,c);
        // Reduce any possible integer output circuit modulo two.
        if (w.possible(46-ab-6-w.count)) throw runtime_error("integer bound inconclusive");
    }
    cout << "binary " << total << " below 44: 0, at 44: " << best
         << "\nternary supports " << signedCount << " below 47: 0\n";
    return binary.eof() && lifted.eof() && total == 22736 && best == 12 && signedCount == 218 ? 0 : 1;
}
