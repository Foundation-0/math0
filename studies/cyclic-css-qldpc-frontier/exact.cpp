// Exact search for a minimum-cardinality binary column dependence with
// nonzero logical label. No randomness, tolerance, time or node cutoff.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Word = uint64_t;
using Bits = array<Word, 3>;
Bits add(Bits a, const Bits &b) {
  for (int i = 0; i < 3; i++)
    a[i] ^= b[i];
  return a;
}
int first(Bits a) {
  for (int i = 0; i < 3; i++)
    if (a[i])
      return 64 * i + __builtin_ctzll(a[i]);
  return -1;
}
int size_of(Bits a) {
  return __builtin_popcountll(a[0]) + __builtin_popcountll(a[1]) +
         __builtin_popcountll(a[2]);
}
struct Search {
  int n, m, limit, max_degree = 0;
  vector<Bits> col, neighbors;
  vector<Word> label;
  vector<vector<int>> row;
  vector<int> blocked, path, cost;
  Word calls = 0, zero = 0;
  bool visit(Bits syndrome, Word logical, int left) {
    ++calls;
    int pivot = first(syndrome);
    if (pivot < 0) {
      ++zero;
      return logical != 0;
    }
    if (left == 0 || size_of(syndrome) > max_degree * left)
      return false;
    // Disjoint neighborhoods of odd checks require distinct future columns.
    int budget = left;
    Bits rem = syndrome;
    for (int i = pivot; i >= 0; i = first(rem)) {
      if (--budget < 0)
        return false;
      for (int j = 0; j < 3; j++)
        rem[j] &= ~neighbors[i][j];
    }
    // Branch by the first available chosen neighbor. Block earlier
    // siblings but allow additional neighbors later in the recursion.
    for (int q : row[pivot])
      if (!blocked[q] && cost[q] <= left) {
        blocked[q] = left;
        path.push_back(q);
        if (visit(add(syndrome, col[q]), logical ^ label[q], left - cost[q]))
          return true;
        path.pop_back();
      }
    for (int q : row[pivot])
      if (blocked[q] == left)
        blocked[q] = 0;
    return false;
  }
  void run() {
    int roots;
    cin >> n >> m >> limit >> roots;
    if (!cin || m > 192 || n < 1 || m < 1 || limit < 1 || roots < 1)
      exit(2);
    row.resize(m);
    col.resize(n);
    label.resize(n);
    blocked.resize(n);
    neighbors.resize(m);
    for (int i = 0; i < m; i++) {
      int w;
      cin >> w;
      while (w--) {
        int q;
        cin >> q;
        if (q < 0 || q >= n)
          exit(3);
        col[q][i / 64] |= Word(1) << (i % 64);
        row[i].push_back(q);
      }
    }
    for (auto &v : label)
      cin >> v;
    cost.resize(n);
    for (int j = 0; j < n; j++) {
      cin >> cost[j];
      if (cost[j] < 1)
        exit(6);
      max_degree = max(max_degree, (size_of(col[j]) + cost[j] - 1) / cost[j]);
    }
    for (int i = 0; i < m; i++)
      for (int q : row[i])
        for (int j = 0; j < 3; j++)
          neighbors[i][j] |= col[q][j];
    vector<pair<int, int>> intervals(roots);
    for (auto &[a, b] : intervals)
      cin >> a >> b;
    if (!cin)
      exit(4);
    for (auto [a, b] : intervals) {
      path = {a};
      blocked[a] = limit + 1;
      if (cost[a] <= limit && visit(col[a], label[a], limit - cost[a]))
        break;
      path.clear();
      for (int j = a; j < b; j++)
        blocked[j] = limit + 1;
    }
    cout << calls << " " << zero;
    for (auto v : path)
      cout << " " << v;
    cout << "\n";
  }
};
#ifndef SEARCH_LIBRARY
int main() {
  Search s;
  s.run();
}
#endif
