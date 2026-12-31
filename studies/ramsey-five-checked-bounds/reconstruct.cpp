// Expand one graph6 record or one representative row per cyclic block.
#include <iostream>
#include <string>
#include <vector>
using namespace std;

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    string name;
    int n, block;
    while (cin >> name >> n >> block) {
        if (n <= 0 || n > 128 || block < 0 || (block && n % block)) return 2;
        vector<string> g(n, string(n,'.'));
        if (block == 0) {
            string code;
            if (!(cin >> code) || n > 62 || code.front()-63 != n ||
                code.size() != size_t(1 + (n*(n-1)/2+5)/6)) return 2;
            int pos = 0;
            for (int j=1;j<n;j++) for (int i=0;i<j;i++,pos++) {
                int word = code[1 + pos/6] - 63;
                if (word < 0 || word > 63) return 2;
                g[i][j] = g[j][i] = '0' + ((word >> (5-pos%6)) & 1);
            }
        } else {
            for (int base=0;base<n;base+=block) {
                string row;
                if (!(cin >> row) || int(row.size()) != n) return 2;
                for (int r=0;r<block;r++) for (int j=0;j<n;j++)
                    g[base+r][j] = row[j/block*block + (j%block+block-r)%block];
            }
        }
        if (name == argv[1]) {
            for (const auto& row : g) cout << row << '\n';
            return 0;
        }
    }
    return 2;
}
