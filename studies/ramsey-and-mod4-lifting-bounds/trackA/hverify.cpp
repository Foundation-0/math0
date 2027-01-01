// Independent verifier for group-invariant hypergraph Ramsey colourings.
// Method (deliberately different from upstream DSU and from the BFS-by-generator audit):
//  1. validate generators are permutations;
//  2. enumerate the WHOLE permutation group G by closure (store every element);
//  3. colour t-subsets: scan in colex order, the orbit of the first uncoloured
//     subset is {g(e) : g in G} (full group image), and receives the next colour;
//  4. visit every k-subset (k = t+1) with plain nested enumeration and count
//     k-subsets whose k faces all share one colour;
//  5. report structural data: |G|, vertex orbits, point stabiliser orders,
//     t-subset orbit length histogram, colour class sizes.
// Usage: hverify <witness.txt>
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;

int n, t, k, nc, ng, norb;
vector<vector<int>> gens;
vector<int> ocol;
u64 C[128][8];

u64 rnk(const int* e) { // e sorted ascending, size t
    u64 r = 0;
    for (int i = 0; i < t; i++) r += C[e[i]][i + 1];
    return r;
}

int main(int argc, char** argv) {
    if (argc < 2) { fprintf(stderr, "usage\n"); return 2; }
    FILE* f = fopen(argv[1], "r");
    if (fscanf(f, "%d %d %d %d %d %d", &n, &t, &k, &nc, &ng, &norb) != 6) return 3;
    gens.assign(ng, vector<int>(n));
    for (auto& g : gens) for (auto& x : g) if (fscanf(f, "%d", &x) != 1) return 3;
    ocol.resize(norb);
    for (auto& x : ocol) if (fscanf(f, "%d", &x) != 1) return 3;
    fclose(f);
    if (k != t + 1) { printf("only k=t+1 supported\n"); return 4; }
    for (int i = 0; i < 128; i++) { C[i][0] = 1; for (int j = 1; j < 8; j++) C[i][j] = i ? C[i - 1][j - 1] + C[i - 1][j] : 0; }
    // 1. permutations
    for (auto& g : gens) { vector<int> s(g); sort(s.begin(), s.end()); for (int i = 0; i < n; i++) if (s[i] != i) { printf("FAIL not a permutation\n"); return 5; } }
    for (int x : ocol) if (x < 0 || x >= nc) { printf("FAIL colour range\n"); return 5; }
    // 2. group closure
    set<vector<int>> G; vector<vector<int>> elems; vector<int> id(n); iota(id.begin(), id.end(), 0);
    G.insert(id); elems.push_back(id);
    for (size_t i = 0; i < elems.size(); i++) for (auto& g : gens) {
        vector<int> h(n); for (int x = 0; x < n; x++) h[x] = g[elems[i][x]];
        if (G.insert(h).second) elems.push_back(h);
        if (elems.size() > 2000000) { printf("group too large\n"); return 6; }
    }
    printf("group_order %zu\n", elems.size());
    // vertex orbits and stabilisers
    vector<int> vo(n, -1); int nvo = 0;
    for (int v = 0; v < n; v++) if (vo[v] < 0) { for (auto& g : elems) vo[g[v]] = nvo; nvo++; }
    map<int, int> osz; for (int v = 0; v < n; v++) osz[vo[v]]++;
    printf("vertex_orbits %d :", nvo);
    for (auto& [o, s] : osz) { int rep = find(vo.begin(), vo.end(), o) - vo.begin(); printf(" [size %d rep %d stab %zu]", s, rep, elems.size() / s); }
    printf("\n");
    // 3. colour t-subsets by full-group orbits, colex scan
    u64 M = C[n][t];
    vector<signed char> col(M, -1);
    int cnt = 0; map<u64, int> olen;
    vector<int> e(t), ge(t);
    // colex enumeration: rank r corresponds to unrank in colex
    for (u64 r = 0; r < M; r++) {
        if (col[r] >= 0) continue;
        // unrank r
        u64 rr = r; int v = n - 1;
        for (int j = t; j > 0; j--) { while (C[v][j] > rr) v--; e[j - 1] = v; rr -= C[v][j]; v--; }
        if (cnt >= norb) { printf("FAIL more orbits than colours supplied\n"); return 7; }
        int c = ocol[cnt++]; u64 len = 0;
        for (auto& g : elems) {
            for (int j = 0; j < t; j++) ge[j] = g[e[j]];
            sort(ge.begin(), ge.end());
            u64 q = rnk(ge.data());
            if (col[q] < 0) { col[q] = c; len++; } else if (col[q] != c) { printf("FAIL inconsistent\n"); return 7; }
        }
        olen[len]++;
    }
    printf("t_orbits %d (supplied %d) %s\n", cnt, norb, cnt == norb ? "MATCH" : "MISMATCH");
    if (cnt != norb) return 8;
    printf("t_orbit_length_histogram:"); for (auto& [l, m] : olen) printf(" %llu^%d", l, m); printf("\n");
    vector<u64> cc(nc, 0); for (u64 r = 0; r < M; r++) cc[col[r]]++;
    printf("colour_class_sizes:"); for (auto x : cc) printf(" %llu", x); printf("\n");
    // 4. every k-subset, k = t+1, plain enumeration
    u64 checked = 0, mono = 0;
    vector<int> s(k);
    // iterative lexicographic enumeration of k-subsets
    for (int i = 0; i < k; i++) s[i] = i;
    int face[8];
    while (true) {
        checked++;
        int c0 = -1; bool same = true;
        for (int om = 0; om < k && same; om++) {
            int p = 0; for (int j = 0; j < k; j++) if (j != om) face[p++] = s[j];
            int c = col[rnk(face)];
            if (om == 0) c0 = c; else if (c != c0) same = false;
        }
        if (same) mono++;
        int i = k - 1; while (i >= 0 && s[i] == n - k + i) i--;
        if (i < 0) break;
        s[i]++; for (int j = i + 1; j < k; j++) s[j] = s[j - 1] + 1;
    }
    printf("k_subsets_checked %llu expected %llu %s\n", checked, C[n][k], checked == C[n][k] ? "MATCH" : "MISMATCH");
    printf("monochromatic %llu\n", mono);
    printf("VERDICT %s\n", (mono == 0 && checked == C[n][k]) ? "VALID" : "INVALID");
    return mono == 0 ? 0 : 1;
}
