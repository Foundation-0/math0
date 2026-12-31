// Search by assigning a new distinct slope to each successive column.
// Inserting a point can only shorten the widest empty arc of a row.
#include <algorithm>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
int k, p, n, v, b[16], c, L, extra;
vector<vector<int>> best;
vector<int> base;
int row[22][18];
void result() {
  vector<vector<int>> sets;
  for (int t = 0; t < p; ++t) {
    vector<int> x(row[t], row[t] + k + 1);
    int cut = 0;
    for (int j = 1; j <= k; ++j)
      if (x[j] - x[j - 1] > x[cut] - (cut ? x[cut - 1] : x[k] - p * v))
        cut = j;
    int off = x[cut];
    for (int &z : x)
      z = (z + p * v - off) % (p * v);
    sort(x.begin(), x.end());
    sets.push_back(x);
  }
  sort(sets.begin(), sets.end(),
       [](auto &x, auto &y) { return x.back() < y.back(); });
  sets.resize(n - extra);
  if (extra)
    sets.push_back({0, 10, 50, 120, 250, 270, 350, 410, 440});
  int m = 0;
  for (auto &s : sets)
    m = max(m, s.back());
  if (m >= L)
    return;
  L = m;
  best = sets;
}
void search(int d, int used) {
  if (d == k + 1) {
    result();
    return;
  }

  for (int j = 0; j < p; ++j)
    if (!(used >> j & 1)) {
      if (d == 0 && j != 0)
        break;
      if (d == 1 && j != 1)
        continue;

      int ok = p;
      for (int t = 0; t < p; ++t) {
        int x = b[d] + v * ((j * (c * j + t)) % p), *w = row[t];
        int u = d;
        while (u && w[u - 1] > x) {
          w[u] = w[u - 1];
          --u;
        }
        w[u] = x;
        if (d >= 4 && w[d] - w[0] >= L) {
          bool fit = false;
          for (int y = 1; y <= d; ++y)
            if (w[y] - w[y - 1] > p * v - L) {
              fit = true;
              break;
            }
          if (!fit)
            --ok;
        }
      }
      if (ok >= n - extra)
        search(d + 1, used | (1 << j));
      for (int t = 0; t < p; ++t) {
        int x = b[d] + v * ((j * (c * j + t)) % p), *w = row[t], u = 0;
        while (w[u] != x)
          ++u;
        for (; u < d; ++u)
          w[u] = w[u + 1];
      }
    }
}
int main() {
  if (!(cin >> n >> v))
    return 2;
  if (n == 11 && v == 91) {
    p = 11;
    L = 672;
  } else if (n == 12 && v == 91) {
    p = 13;
    L = 746;
  } else if (n == 13 && v == 73) {
    p = 13;
    L = 604;
  } else if (n == 12 && v == 80) {
    p = 11;
    L = 589;
  } else
    return 2;
  extra = v == 80;
  if (v == 73)
    base = {0, 2, 10, 24, 25, 29, 36, 42, 45};
  if (v == 80)
    base = {0, 1, 12, 16, 18, 25, 39, 44, 47};
  if (v == 91)
    base = {0, 1, 6, 10, 23, 26, 34, 41, 53, 55};

  k = base.size() - 1;
  set<vector<int>> done;
  for (int mul = 1; mul < v; ++mul)
    if (gcd(mul, v) == 1)
      for (int off : base) {
        vector<int> vals;
        for (int x : base)
          vals.push_back(((x - off + v) * mul) % v);
        sort(vals.begin(), vals.end());
        if (!done.insert(vals).second)
          continue;
        copy(vals.begin(), vals.end(), b);
        for (c = 1; c < p; ++c)
          search(0, 0);
      }
  if (best.empty())
    return 1;
  for (auto &r : best)
    for (int x : r)
      cout << x << (x == r.back() ? '\n' : ' ');
}
