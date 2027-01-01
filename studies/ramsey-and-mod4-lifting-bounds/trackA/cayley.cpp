// Exhaustive (s,t)-Ramsey test of ALL Cayley graphs Cay(G,S), S inverse-closed, e not in S.
// Backtracking over inverse classes {g,g^-1}; prune when the decided-in set contains an
// (s-1)-clique of Cay(G,I) through e (i.e. K_s in G) or the decided-out set contains a
// (t-1)-clique (K_t in the complement).  Vertex-transitivity makes "clique through e" exact.
// usage: cayley groups.txt <groupkey> s t
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n, s_, t_; vector<vector<int>> T; vector<u64> classes; u64 nodes = 0, leaves = 0, feasible = 0;
vector<u64> firstFeasible;
u64 lmul(int x, u64 X) { u64 r = 0; while (X) { int y = __builtin_ctzll(X); X &= X - 1; r |= 1ULL << (size_t)T[x][y]; } return r; }
bool clique(int k, u64 cand, const vector<u64>& N) {
    if (k == 0) return true;
    if (__builtin_popcountll(cand) < k) return false;
    while (cand) { int v = __builtin_ctzll(cand); cand &= cand - 1; if (clique(k - 1, cand & N[v], N)) return true; if (__builtin_popcountll(cand) < k) return false; }
    return false;
}
bool hasK(u64 X, int k) { // K_k through e in Cay(G,X) <=> (k-1)-clique inside X with y~z iff y^-1 z in X
    vector<u64> N(n, 0); u64 Y = X; while (Y) { int y = __builtin_ctzll(Y); Y &= Y - 1; N[y] = lmul(y, X) & X; }
    return clique(k - 1, X, N);
}
void rec(size_t i, u64 I, u64 O) {
    nodes++;
    if (i == classes.size()) { leaves++; feasible++; if (firstFeasible.size() < 5) firstFeasible.push_back(I); return; }
    u64 c = classes[i];
    u64 I2 = I | c; if (!hasK(I2, s_)) rec(i + 1, I2, O);
    u64 O2 = O | c; if (!hasK(O2, t_)) rec(i + 1, I, O2);
}
int main(int argc, char** argv) {
    (void)argc;
    ifstream f(argv[1]); string key = argv[2]; s_ = atoi(argv[3]); t_ = atoi(argv[4]); string k;
    while (f >> k) { int m; f >> m; vector<vector<int>> tb(m, vector<int>(m)); for (auto& r : tb) for (auto& x : r) f >> x; if (k == key) { n = m; T = tb; } }
    if (!n) { printf("no group %s\n", key.c_str()); return 2; }
    vector<int> inv(n); for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) if (T[x][y] == 0) inv[x] = y;
    vector<char> seen(n, 0); for (int x = 1; x < n; x++) if (!seen[x]) { seen[x] = seen[inv[x]] = 1; classes.push_back((1ULL << (size_t)x) | (1ULL << (size_t)inv[x])); }
    rec(0, 0, 0);
    printf("group %s order %d inverse_classes %zu total_connection_sets 2^%zu (s,t)=(%d,%d) search_nodes %llu feasible %llu\n",
           key.c_str(), n, classes.size(), classes.size(), s_, t_, nodes, feasible);
    for (u64 I : firstFeasible) { printf("  feasible S ="); for (int x = 0; x < n; x++) if (I >> x & 1) printf(" %d", x); printf("\n"); }
    return 0;
}
