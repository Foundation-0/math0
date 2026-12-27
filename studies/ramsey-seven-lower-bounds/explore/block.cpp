// Anneal edge orbits under simultaneous shifts of all equal-sized blocks.
// A score of zero is necessary and sufficient. Nonzero scores need not
// count distinct obstructions (a set can have several rooted presentations).
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using U = unsigned long long;
U adj[2][64];
int n, anchor;
int penalty(int color, int start, int need, int threshold, U common) {
  int extra = __builtin_popcountll(common) - threshold + 1;
  if (extra <= 0)
    return 0;
  if (need == 0)
    return extra * extra;
  int sum = 0;
  for (int x = start; x <= n - need; x++)
    if (x != anchor)
      sum += penalty(color, x + 1, need - 1, threshold, common & adj[color][x]);
  return sum;
}
int main() {
  mt19937 gen(1969);
  int s, t, u, v, b;
  while (cin >> s >> t >> u >> v >> n >> b) {
    vector<vector<pair<int, int>>> steps;
    bool seen[64][64] = {};
    fill_n(adj[0], n, U(0));
    for (int x = 0; x < n; x++) {
      adj[1][x] = ((U(1) << n) - 1) ^ (U(1) << x);
      for (int y = x + 1; y < n; y++)
        if (!seen[x][y]) {
          steps.emplace_back();
          for (int k = 0; k < b; k++) {
            int a = x / b * b + (x + k) % b, c = y / b * b + (y + k) % b;
            if (!seen[a][c])
              steps.back().push_back({a, c});
            seen[a][c] = seen[c][a] = true;
          }
        }
    }
    auto flip = [&](int id) {
      for (auto [x, y] : steps[id])
        for (int i = 0; i < 2; i++) {
          adj[i][x] ^= U(1) << y;
          adj[i][y] ^= U(1) << x;
        }
    };
    auto score = [&]() {
      int r = 0;
      for (int a = 0; a < n; a += b) {
        anchor = a;
        r += penalty(0, 0, s - 1, t, adj[0][a]) +
             penalty(1, 0, u - 1, v, adj[1][a]);
      }
      return r;
    };
    int d = max(s, u), best = 1000000000;
    int rounds = d == 2 ? 120 : d == 3 ? 20 : d == 4 ? 4 : 2;
    int length = d == 2 ? 3000 : d == 3 ? 1600 : d == 4 ? 300 : 70;
    for (int r = 0; r < rounds && best; r++) {
      for (int j = 0; j < int(steps.size()); j++)
        if (gen() % 2)
          flip(j);
      int cost = score();
      double temp = max(2., double(cost) / steps.size());
      for (int a = 0; a < length && best; a++) {
        int i = gen() % steps.size(), j = gen() % steps.size();
        bool two = gen() % 4 == 0;
        flip(i);
        if (two)
          flip(j);
        int next = score();
        if (next <= cost ||
            gen() / 4294967296. <
                exp((cost - next) /
                    (0.14 + temp * pow(1. - double(a) / length, 4)))) {
          cost = next;
          best = min(best, next);
        } else {
          if (two)
            flip(j);
          flip(i);
        }
      }
    }
    cout << s << " " << t << " " << u << " " << v << " " << n << " " << b << " "
         << best << endl;
    if (!best)
      for (int x = 0; x < n; x++)
        cout << adj[0][x] << " ";
    if (!best)
      cout << endl;
  }
}
