// A wheel W_m has m vertices including the centre. B_m has m pages.
#include <algorithm>
#include <array>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Bits = unsigned long long;
int pc(Bits x) { return __builtin_popcountll(x); }
int first(Bits x) { return __builtin_ctzll(x); }
Bits one(int x) { return 1ULL << x; }
int n;
Bits adj[2][64];
bool path(Bits *g, Bits avail, int at, int dest, int left) {
  if (!left)
    return g[at] & one(dest);
  if (pc(avail) < left)
    return false;
  for (Bits x = avail & g[at]; x; x &= x - 1)
    if (path(g, avail ^ one(first(x)), first(x), dest, left - 1))
      return true;
  return false;
}
bool clique(Bits *g, Bits cand, int size) {
  if (!size)
    return true;
  while (pc(cand) >= size) {
    int i = first(cand);
    cand &= cand - 1;
    if (clique(g, cand & g[i], size - 1))
      return true;
  }
  return false;
}
bool contains(Bits *g, char kind, int k) {
  if (kind == 'W') {
    Bits a = g[0];
    while (pc(a) >= k - 1) {
      int i = first(a);
      a &= a - 1;
      if (path(g, a, i, i, k - 2))
        return true;
    }
    return false;
  }
  if (kind == 'K')
    return clique(g, g[0], k - 1);
  if (kind == 'C')
    return path(g, one(n) - 2, 0, 0, k - 1);
  if (kind == 'S')
    return pc(g[0]) >= k;
  for (Bits x = g[0]; x; x &= x - 1)
    if (pc(g[0] & g[first(x)]) >= k)
      return true;
  return false;
}
void run(char f, int i, char t, int j, int order) {
  n = order;
  int found = 0;
  for (int s = 0; s < (1 << (n / 2)); s++) {
    Bits b = 0;
    for (int d = 1; d <= n / 2; d++)
      if ((s >> (d - 1)) & 1)
        b |= one(d) | one(n - d);
    // Two distinct step sizes in an undirected circulant give a square.
    if (f == 'C' && i == 4 && pc(s) >= 2)
      continue;
    for (int u = 0; u < n; u++) {
      adj[0][u] = b;
      adj[1][u] = (one(n) - 1) ^ b ^ one(u);
      b = ((b << 1) & (one(n) - 1)) | (b >> (n - 1));
    }
    if (!contains(adj[0], f, i) && !contains(adj[1], t, j)) {
      found++;
      break;
    }
  }
  cout << f << i << " " << t << j << " " << n << " " << found << "\n";
}
void mixed(int squares, int order) {
  n = order;
  int success = 0;
  for (int code = 0; code < (1 << (2 * (n / 2))); code++) {
    Bits g[4][64] = {};
    for (int d = 1; d <= n / 2; d++)
      g[(code >> (2 * (d - 1))) & 3][0] |= one(d) | one(n - d);
    bool ok = true;
    for (int c = 0; c < 4 && ok; c++) {
      for (int i = 1; i < n; i++)
        g[c][i] =
            ((g[c][i - 1] << 1) & (one(n) - 1)) | (g[c][i - 1] >> (n - 1));
      ok = !contains(g[c], 'C', c < squares ? 4 : 6);
    }
    if (ok) {
      success = 1;
      break;
    }
  }
  cout << "C4x" << squares << " C6x" << 4 - squares << " " << n << " "
       << success << endl;
}
int main() {
  for (auto a : vector<array<int, 3>>{{4, 8, 22},
                                      {4, 9, 25},
                                      {5, 10, 21},
                                      {6, 8, 22},
                                      {6, 9, 25},
                                      {7, 8, 19},
                                      {7, 9, 19},
                                      {7, 10, 21},
                                      {8, 8, 22},
                                      {8, 9, 25},
                                      {9, 9, 21},
                                      {10, 10, 28}})
    run('W', a[0], 'W', a[1], a[2]);
  for (auto a : vector<array<int, 3>>{{4, 7, 22},
                                      {4, 9, 27},
                                      {5, 7, 25},
                                      {5, 9, 28},
                                      {7, 9, 33},
                                      {7, 11, 37},
                                      {8, 10, 37}})
    run('B', a[0], 'B', a[1], a[2]);
  run('C', 4, 'K', 11, 40);
  run('C', 4, 'K', 12, 43);
  run('C', 5, 'K', 9, 33);
  run('C', 4, 'S', 39, 46);
  mixed(1, 18);
  mixed(2, 18);
  mixed(1, 19);
  mixed(2, 19);
}
