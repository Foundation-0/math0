// Adapted from the exhaustive verifier supplied with the thirteen cyclic constructions.
// Arrays hold odd checks separated into a packing and its deferred neighbours.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <bits/stdc++.h>
#include <cassert>
using namespace std;
#ifdef LARGE_SOLVER
constexpr int N = 7200, M = 3400;
#else
constexpr int N = 1600, M = 800;
#endif
using B = bitset<N>;
struct Basis {
  B piv[N];
  int rank = 0;
  bool nonzero(B x, bool add = false) {
    for (int i = x._Find_first(); i < N; i = x._Find_first()) {
      if (!piv[i][i]) {
        if (add) {
          piv[i] = x;
          rank++;
        }
        return true;
      }
      x ^= piv[i];
    }
    return false;
  }
};
using H = vector<vector<int>>;
using Pattern = vector<vector<pair<int, int>>>;
int n, p, w, m;
H X, Z;
int mod(int j) { return (j % p + p) % p; }
int sh[8], pi8[] = {7, 2, 1, 4, 3, 6, 5, 0};
int dual(int q) {
  int j = q / p;
  return w == 6 ? ((j + 9) % 18) * p + mod(-q) : pi8[j] * p + mod(sh[j] - q);
}
void build(int b, int c, int d, int e, int f = 0, int g = 0) {
  Pattern pat;
  int l = w == 6 ? 18 : 8;
  n = l * p;
  if (w == 6)
    pat = {{{0, 0}, {6, 0}, {7, 0}, {8, 0}, {10, 0}, {17, -2 * d}},
           {{4, 0}, {8, 0}, {9, -2 * d}, {13, -b - d}, {16, -d}, {17, -d}},
           {{2, 0}, {5, 0}, {6, 0}, {10, e}, {11, c - 2 * d}, {14, -b + c - 3 * d}},
           {{2, 0}, {4, b}, {5, b + d}, {7, 0}, {9, b + e}, {16, b + e}},
           {{3, 0}, {6, 0}, {8, 2 * d}, {13, d}, {14, 0}, {15, 0}},
           {{0, 0}, {1, b}, {2, b - c + 2 * d}, {4, b - d}, {11, b + e}, {15, b}},
           {{3, 0}, {10, 2 * d}, {11, c}, {12, c}, {15, c}, {16, c}},
           {{1, 0}, {3, d}, {7, d}, {12, 2 * d}, {14, e}, {17, 0}}};
  else {
    int F = b, G = c, H = d, J = e, K = f, L = g;
    int u[] = {0, G - K, -F + G - K, G - H + J - L, J - L, G - H + J - K - L, -F + G + J - K - L,
               G};
    int v[] = {
        0, -F + G + J - K, -F + G, -H + J, -H + J - L, -F + G - H + J - K, -F + G - H + J - L, J};
    int x = F - G + K, y = H - J + L;
    int h[] = {0, x, x, y, y, x + y, x + y, 0};
    copy(h, h + 8, sh);
    pat.resize(3);
    for (int j = 0; j < 8; j++) {
      pat[0].push_back({j, 0});
      pat[1].push_back({j, -u[j]});
      pat[2].push_back({j, -v[j]});
    }
  }
  X.clear();
  Z.clear();
  for (auto &r : pat)
    for (int i = 0; i < p; i++) {
      vector<int> x, z;
      for (auto [j, s] : r) {
        x.push_back(j * p + mod(i + s));
        z.push_back(dual(j * p + mod(i + s)));
      }
      X.push_back(x);
      Z.push_back(z);
    }
  m = X.size();
  for (int j = 0; j < n; j++)
    assert(dual(dual(j)) == j);
  for (auto mat : {&X, &Z})
    for (int i = 0; i < m; i++) {
      auto rotated = (*mat)[i];
      for (int &q : rotated)
        q = q / p * p + (q + 1) % p;
      auto target = (*mat)[i / p * p + mod(i + (mat == &X ? 1 : -1))];
      sort(rotated.begin(), rotated.end());
      sort(target.begin(), target.end());
      assert(rotated == target);
    }
}
Basis basis;
int check() {
  basis = Basis();
  vector<B> Y;
  for (auto &r : Z) {
    B x;
    for (int j : r)
      x.flip(j);
    assert(x.count() == size_t(w));
    basis.nonzero(x, true);
    Y.push_back(x);
  }
  for (auto &r : X) {
    B x;
    for (int j : r)
      x.flip(j);
    assert(x.count() == size_t(w));
    for (auto &y : Y)
      assert((x & y).count() % 2 == 0);
  }
  return n - 2 * basis.rank;
}

struct Edge {
  int q, a, b;
};
struct Solver {
  vector<int> col[N];
  Edge row[M][8];
  int deg[M] = {};
  unsigned short link[M][M] = {}, single[M] = {}, avail[M] = {};
  unsigned short direct[M][M] = {};
  unsigned char adj[M][M] = {};
  int path[64], best;
  B answer;
  unsigned long long nodes = 0, leaves = 0;
  int hit[M] = {}, stab[N][3], len[N] = {}, least[M];
  int vj[N][3], vb[N][3];
  Solver() {
    for (int i = 0; i < m; i++) {
      least[i] = *min_element(Z[i].begin(), Z[i].end());
      for (int q : Z[i]) {
        assert(len[q] < 3);
        stab[q][len[q]++] = i;
      }
    }
    for (int i = 0; i < m; i++)
      for (int q : X[i])
        col[q].push_back(i);
    for (int q = 0; q < n; q++) {
      auto &v = col[q];
      assert(v.size() == 3 || v.size() == 2);
      int l = 0;
      for (int i : v) {
        int a = -1, b = -1;
        for (int j : v)
          if (j != i) {
            assert(!adj[i][j]);
            adj[i][j] = 1;
            if (a < 0)
              a = j;
            else
              b = j;
          }
        int z = deg[i]++;
        row[i][z] = {q, a, b};
        vj[q][l] = i;
        vb[q][l++] = 1 << z;
        if (b < 0) {
          single[i] |= 1 << (8 + z);
          vj[q][2] = 0;
          vb[q][2] = 0;
        }
        avail[i] |= 1 << z;
      }
    }
    for (int i = 0; i < m; i++)
      for (int k = 0; k < w; k++) {
        auto [q, a, b] = row[i][k];
        direct[i][a] = 1 << k;
        if (b >= 0)
          direct[i][b] = 1 << (k + 8);
        for (int j : col[q])
          if (j != i)
            for (int h : X[j])
              if (h != q)
                for (int l : col[h])
                  if (l != j)
                    link[i][l] |= 1 << (k + 8 * (j == b));
      }
  }
  void flip(int q) {
    for (int l = 0; l < 3; l++)
      avail[vj[q][l]] ^= vb[q][l];
  }
  // Odd checks = disjoint packing a plus deferred checks b.
  struct State {
    int count, ex;
    short a[64], b[64];
  };
  bool dfs(State &s, int left, int depth) {
    nodes++;
    int size = s.count, slack = left - size;
    if (!size) {
      assert(!s.ex);
      leaves++;
      B x;
      for (int i = 0; i < depth; i++)
        x[path[i]] = 1;
      if (!basis.nonzero(x))
        return false;
      answer = x;
      best = depth;
      return true;
    }
    int ix = 0, options = 0, bestcost = 99, mask = 0;
    for (int h = 0; h < size; h++) {
      int i = s.a[h], r = single[i];
      for (int j = 0; j < size; j++)
        r |= link[i][s.a[j]];
      int o = avail[i];
      // With little slack, at least one or both other endpoints must be cheap.
      if (slack <= 1) {
        for (int l = 0; l < s.ex; l++)
          r |= direct[i][s.b[l]];
        if (slack == 0)
          o &= r & (r >> 8);
        if (slack == 1)
          o &= r | (r >> 8);
      }
      if (!o)
        return false;
      int score = 4 * __builtin_popcount(o) + __builtin_popcount(single[i]);
      if (score < bestcost) {
        bestcost = score;
        ix = h;
        options = o;
        mask = r;
      }
      if ((slack >= 2) && (__builtin_popcount(single[i]) <= 1 || h >= 2))
        break;
    }
    int i = s.a[ix];
    swap(s.a[ix], s.a[size - 1]);
    int banned = 0;
    while (options) {
      int k = __builtin_ctz(options);
      options &= options - 1;
      auto [q, a, b] = row[i][k];
      banned |= 1 << k;
      flip(q);
      path[depth] = q;
      // Keep the lexicographically first minimum support.
      bool prune = false;
      for (int l = 0; l < len[q]; l++) {
        int j = stab[q][l];
        if (hit[j] + 2 - (least[j] == q) >= w) {
          prune = true;
          break;
        }
      }
      if (prune)
        continue;
      State t;
      t.count = size - 1;
      t.ex = s.ex;
      memcpy(t.a, s.a, (size - 1) * sizeof(short));
      memcpy(t.b, s.b, s.ex * sizeof(short));
      auto inject = [&](int v, int z) {
        for (int h = 0; h < t.ex; h++)
          if (t.b[h] == v) {
            t.b[h] = t.b[--t.ex];
            return;
          }
        if (mask & (1 << z))
          t.b[t.ex++] = v;
        else
          t.a[t.count++] = v;
      };
      inject(a, k);
      if (b >= 0)
        inject(b, k + 8);
      if (t.count >= left)
        continue;
      if (s.ex)
        for (int h = 0; h < t.ex;) {
          int j = t.b[h], r = 0;
          for (int l = 0; l < t.count; l++)
            r |= adj[j][t.a[l]];
          if (!r) {
            t.a[t.count++] = j;
            t.b[h] = t.b[--t.ex];
            if (t.count >= left)
              break;
          } else
            h++;
        }
      if (t.count < left) {
        for (int l = 0; l < len[q]; l++) {
          int j = stab[q][l];
          hit[j] += 2 - (least[j] == q);
        }
        if (dfs(t, left - 1, depth + 1))
          return true;
        for (int l = 0; l < len[q]; l++) {
          int j = stab[q][l];
          hit[j] -= 2 - (least[j] == q);
        }
      }
    }
    while (banned) {
      int k = __builtin_ctz(banned);
      banned &= banned - 1;
      flip(row[i][k].q);
    }
    return false;
  }
  bool run(int d, int start = 0, int end = N) {
    best = d + 1;
    for (int j = 0; j < n / p && j < end; j++) {
      int q = j * p;
      flip(q);
      if (j >= start) {
        path[0] = q;
        State s;
        s.count = s.ex = 0;
        for (int i : col[q])
          s.a[s.count++] = i;
        fill(hit, hit + m, 0);
        for (int l = 0; l < len[q]; l++) {
          int i = stab[q][l];
          hit[i] = 2 - (least[i] == q);
        }
        if (dfs(s, d - 1, 1))
          return true;
      }
      for (int k = q + 1; k < q + p; k++)
        flip(k);
    }
    return false;
  }
};

#ifndef CUSTOM_SOLVER
int main(int argc, char **argv) {
  if (argc < 4)
    return 2;
  int d = atoi(argv[1]);
  w = atoi(argv[2]);
  p = atoi(argv[3]);
  if ((w != 6 && w != 8) || argc != w + 2 || p <= 0 || p > (w == 6 ? 88 : 200) || d < 3 || d > 30)
    return 2;
  int u[6] = {};
  for (int i = 0; i < w - 2; i++)
    u[i] = atoi(argv[i + 4]);
  for (int &x : u)
    x = mod(x);
  build(u[0], u[1], u[2], u[3], u[4], u[5]);
  int k = check();
  cout << n << " " << k << " " << d << " " << flush;
  // Input d is the claimed distance. Read a Z witness on stdin.
  B v;
  for (int i = 0; i < d; i++) {
    int j;
    assert(cin >> j);
    assert(j >= 0 && j < n && !v[j]);
    v[j] = 1;
  }
  for (auto &row : X) {
    int a = 0;
    for (int q : row)
      a ^= v[q];
    assert(!a);
  }
  string extra;
  assert(!(cin >> extra));
  assert(basis.nonzero(v));
  int limit = d - 1;
  if (w == 8)
    limit -= limit % 2;
  auto ptr = make_unique<Solver>();
  auto &t = *ptr;
  bool ok = t.run(limit);
  cout << p << " " << t.nodes << " " << t.leaves << " " << limit << " " << (ok ? t.best : -1)
       << " ";
  if (ok)
    for (int i = 0; i < n; i++)
      if (t.answer[i])
        cout << i << ",";
  cout << (ok ? " refuted" : " exact") << endl;
  return ok ? 1 : 0;
}

#endif
