// Cyclic pair-partition search. Independently reconstructed and certified
// with Python's exact quotient in distance.py for each retained candidate.
#define SEARCH_LIBRARY
#include "exact.cpp"
#include <bitset>
#include <numeric>
#include <random>
#include <string>
using Row = bitset<320>;
using Matrix = vector<vector<int>>;

vector<Word> labels(const Matrix &h, const Matrix &g, int n) {
  // Reduce mod G. In the remaining coordinates, ker H is specified
  // uniquely by the variables that are free after elimination.
  vector<bool> used(n);
  vector<Row> basis(n);
  vector<int> pivots;
  for (auto a : {&g, &h}) {
    vector<Row> r;
    for (auto &line : *a) {
      Row v;
      for (int j : line)
        v.set(j);
      r.push_back(v);
    }
    int i = 0;
    for (int j = 0; j < n && i < int(r.size()); j++)
      if (!used[j]) {
        int k = i;
        while (k < int(r.size()) && !r[k][j])
          k++;
        if (k == int(r.size()))
          continue;
        swap(r[k], r[i]);
        for (k = i + 1; k < int(r.size()); k++)
          if (r[k][j])
            r[k] ^= r[i];
        used[j] = true;
        if (a == &g) {
          basis[j] = r[i];
          pivots.push_back(j);
        }
        i++;
      }
  }
  vector<Word> lab(n);
  int k = 0;
  for (int j = 0; j < n; j++)
    if (!used[j]) {
      if (k >= 64)
        exit(7);
      lab[j] = Word(1) << k++;
    }
  for (auto it = pivots.rbegin(); it != pivots.rend(); it++)
    for (int j = *it + 1; j < n; j++)
      if (basis[*it][j])
        lab[*it] ^= lab[j];
  return lab;
}
bool passes(const Matrix &h, const Matrix &g, int n, int p, int d) {
  Search s;
  s.n = n;
  s.m = h.size();
  s.row = h;
  s.col.resize(n);
  s.neighbors.resize(s.m);
  s.cost.assign(n, 1);
  s.blocked.resize(n);
  s.label = labels(h, g, n);
  for (int i = 0; i < s.m; i++)
    for (int j : h[i])
      s.col[j][i / 64] |= Word(1) << (i % 64);
  for (auto v : s.col)
    s.max_degree = max(s.max_degree, size_of(v));
  for (int i = 0; i < s.m; i++)
    for (int j : h[i])
      for (int k = 0; k < 3; k++)
        s.neighbors[i][k] |= s.col[j][k];
  for (int j = 0; j < n; j += p) {
    s.path = {j};
    s.blocked[j] = d;
    if (s.visit(s.col[j], s.label[j], d - 2))
      return false;
    fill(s.blocked.begin() + j, s.blocked.begin() + j + p, d);
  }
  return true;
}
int main() {
  int l, w, p, d, dim, count;
  string method;
  while (cin >> l >> w >> p >> d >> dim >> count >> method) {
    int t = (l - 2) * w, m = (l - 2) / 2;
    if (l * p > 320 || m * p > 192 || p > 30 || l > 12)
      exit(8);
    vector<int> col(t), x(dim), v(t);
    vector<vector<int>> space(dim, vector<int>(t));
    for (int &j : col)
      cin >> j;
    for (auto &r : space)
      for (int &j : r)
        cin >> j;
    mt19937 rng(1);
    int trials = 0, passed = 0, kept = 0;
    for (int trial = 0; trial < count; trial++) {
      int i = trial, first = 0;
      for (int &a : x) {
        a = method == "random" ? int(rng() % p) : i % p;
        i /= p;
        if (!first && gcd(a, p) == 1)
          first = a;
      }
      if (method == "grid" && first > 1)
        continue;
      trials++;
      for (int j = 0; j < t; j++) {
        int y = 0;
        for (int k = 0; k < dim; k++)
          y += space[k][j] * x[k];
        v[j] = (y % p + p) % p;
      }
      // Equal shift differences for the same pair give a 4-cycle.
      unsigned seen[2][12][12] = {};
      bool ok = true;
      for (int j = 0; j < t && ok; j += w)
        for (int a = j; a < j + w; a++)
          for (int b = a + 1; b < j + w; b++) {
            unsigned &f = seen[j / (t / 2)][col[a]][col[b]];
            unsigned bit = 1u << ((v[a] + p - v[b]) % p);
            if (f & bit)
              ok = false;
            f |= bit;
          }
      if (!ok)
        continue;
      passed++;
      Matrix h[2];
      for (auto &r : h)
        r.resize(m * p);
      for (int j = 0; j < t; j++)
        for (int a = 0; a < p; a++)
          h[j / (t / 2)][(j / w % m) * p + a].push_back(p * col[j] +
                                                        (a + v[j]) % p);
      if (!passes(h[0], h[1], l * p, p, d - 1) ||
          !passes(h[1], h[0], l * p, p, d - 1))
        continue;
      if (!passes(h[0], h[1], l * p, p, d) || !passes(h[1], h[0], l * p, p, d))
        continue;
      cout << "hit " << trial;
      for (int a : x)
        cout << " " << a;
      cout << endl;
      kept++;
    }
    cout << "summary " << trials << " " << passed << " " << kept << endl;
  }
}
