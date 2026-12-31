// Search three layers by eliminating every non-horizontal constraint over F_2.
#include <bits/stdc++.h>
using namespace std;
using P = pair<int, int>;
using Plane = vector<P>;
const int N = 512;
using B = bitset<N>;
using U = unsigned long long;
using T = array<U, 8>;
struct Block {
  B support;
  vector<B> basis;
  vector<pair<B, T>> opts;
  int lo;
};
struct Search {
  Plane A, C, G;
  int n, limit, dim = 0;
  long long cnt = 0;
  string label;
  vector<B> piv;
  vector<Block> blocks;
  vector<T> proj;
  vector<vector<int>> direction;
  vector<int> want;
  int hits = 0;
  int parity(Plane &L, int s, int t) {
    set<int> H;
    for (auto [x, y] : L)
      H.insert(x * s + y * t);
    return H.size() & 1;
  }
  bool init() {
    n = G.size();
    if (n >= N)
      return false;
    map<P, B> rows;
    // slope times 2 is the key
    for (int i = 0; i < n; i++) {
      auto [x, y] = G[i];
      for (auto [a, b] : A)
        rows[{2 * x - 2 * a, 2 * y - 2 * b}].flip(i);
      for (auto [a, b] : C)
        rows[{2 * a - 2 * x, 2 * b - 2 * y}].flip(i);
    }
    for (auto [x, y] : A)
      for (auto [a, b] : C) {
        B &r = rows[{a - x, b - y}];
        r.flip(n);
        for (int i = 0; i < n; i++)
          if (2 * G[i].first == x + a && 2 * G[i].second == y + b)
            r.flip(i);
      }
    B &r = rows[{100000, 0}];
    r[n] = (A.size() + C.size()) & 1;
    for (int i = 0; i < n; i++)
      r[i] = 1;
    piv.resize(n);
    for (auto [_, e] : rows) {
      while (e.any()) {
        int i = e._Find_first();
        if (i == n)
          return false;
        if (piv[i].none()) {
          piv[i] = e;
          break;
        }
        e ^= piv[i];
      }
    }
    B base;
    for (int k = n; k >= 0; k--) {
      if (k < n && piv[k].any())
        continue;
      B v;
      v[k] = 1;
      for (int j = n - 1; j >= 0; j--)
        if (piv[j].any() && ((piv[j] & v).count() & 1))
          v[j] = 1;
      if (k == n) {
        base = v;
        base[n] = 0;
        continue;
      }
      dim++;
      Block b;
      b.support = v;
      b.basis.push_back(v);
      for (int j = (int)blocks.size() - 1; j >= 0; j--)
        if ((v & blocks[j].support).any()) {
          b.support |= blocks[j].support;
          for (auto h : blocks[j].basis)
            b.basis.push_back(h);
          blocks.erase(blocks.begin() + j);
        }
      blocks.push_back(move(b));
    }
    vector<P> dirs;
    for (int l = 1; l <= 50; l++) {
      for (int a = 0; a <= l; a++)
        for (int b = -l; b <= l; b++) {
          if (abs(b) + a != l || (a == 0 && b < 0) || gcd(a, b) != 1)
            continue;
          dirs.push_back({a, b});
        }
    }
    proj.resize(n);
    for (auto [a, b] : dirs) {
      auto targets = parity(A, a, b) ^ parity(C, a, b);
      vector<int> v;
      for (auto [x, y] : G)
        v.push_back(a * x + b * y);
      int m = *min_element(v.begin(), v.end());
      for (auto &h : v)
        h -= m;
      if (direction.size() < 8 && *max_element(v.begin(), v.end()) < 64) {
        for (int i = 0; i < n; i++)
          proj[i][direction.size()] = 1ULL << v[i];
      } else if (direction.size() < 8)
        continue;
      direction.push_back(v);
      want.push_back(targets);
      if (direction.size() >= 26)
        break;
    }
    B core = base;
    for (auto &b : blocks)
      core &= ~b.support;
    Block f;
    f.support = core;
    blocks.push_back(f);
    sort(blocks.begin(), blocks.end(),
         [](auto &x, auto &y) { return x.basis.size() < y.basis.size(); });
    int room = limit;
    for (auto &b : blocks) {
      int d = b.basis.size();
      if (d > 25)
        return false;
      b.lo = limit + 1;
      B mask = base & b.support;
      for (int j = 0; j < (1 << d); j++) {
        if (j)
          mask ^= b.basis[__builtin_ctz(j)];
        int w = mask.count();
        if (w > room)
          continue;
        b.lo = min(b.lo, w);
        T h = {};
        for (int k = mask._Find_first(); k < n; k = mask._Find_next(k))
          for (int u = 0; u < 8; u++)
            h[u] |= proj[k][u];
        b.opts.push_back({mask, h});
      }
      room -= b.lo;
      if (room < 0)
        return false;
      sort(b.opts.begin(), b.opts.end(),
           [](auto &x, auto &y) { return x.first.count() < y.first.count(); });
    }
    dfs(0, room, B{}, T{});
    return true;
  }
  bool complete(B w) {
    vector<int> ids;
    Plane out;
    for (int i = w._Find_first(); i < n; i = w._Find_next(i)) {
      ids.push_back(i);
      out.push_back(G[i]);
    }
    for (int j = 8; j < (int)direction.size(); j++) {
      bitset<2048> r;
      for (int i : ids)
        r[direction[j][i]] = 1;
      if ((r.count() & 1) != want[j])
        return false;
    }
    set<P> normals;
    for (auto L : {out, A, C})
      for (auto [x, y] : L)
        for (auto [a, b] : L)
          if (P(x, y) > P(a, b)) {
            int d = gcd(x - a, y - b);
            normals.insert({(y - b) / d, (a - x) / d});
          }
    for (auto [a, b] : normals)
      if (parity(out, a, b) ^ parity(A, a, b) ^ parity(C, a, b))
        return false;
    bool span = false;
    auto [x, y] = A.front();
    auto [a, b] = C.front();
    set<P> offsets;
    for (auto [u, v] : A)
      offsets.insert({u - x, v - y});
    for (auto [u, v] : C)
      offsets.insert({u - a, v - b});
    for (auto [u, v] : out)
      offsets.insert({2 * u - x - a, 2 * v - y - b});
    for (auto [u, v] : offsets)
      for (auto [g, h] : offsets)
        if (u * h != g * v)
          span = true;
    if (!span)
      return false;
    cout << "FOUND " << label << " " << out.size() + A.size() + C.size() << " ";
    for (auto L : {A, out, C}) {
      cout << "[";
      for (auto [x0, y0] : L)
        cout << "(" << x0 << "," << y0 << "),";
      cout << "] ";
    }
    cout << endl;
    hits++;
    return true;
  }
  void dfs(int idx, int budget, B w, T t) {
    auto &b = blocks[idx];
    for (auto &[mask, h] : b.opts) {
      int left = budget + b.lo - mask.count();
      if (left < 0)
        break;
      if (idx + 1 < (int)blocks.size()) {
        T u;
        for (int j = 0; j < 8; j++)
          u[j] = t[j] | h[j];
        dfs(idx + 1, left, w | mask, u);
      } else {
        cnt++;
        bool ok = true;
        for (int j = 0; j < 8; j++)
          if (__builtin_parityll(t[j] | h[j]) != want[j]) {
            ok = false;
            break;
          }
        if (ok)
          complete(w | mask);
        if (hits > 20)
          return;
      }
    }
  }
};
int main() {
  string name;
  while (cin >> name) {
    Search s;
    s.label = name;
    cin >> s.limit;
    for (auto L : {&s.A, &s.C, &s.G}) {
      int k;
      cin >> k;
      for (int i = 0; i < k; i++) {
        int x, y;
        cin >> x >> y;
        L->push_back({x, y});
      }
    }
    s.limit -= s.A.size() + s.C.size();
    if (s.init())
      cerr << s.label << " " << s.dim << " " << s.cnt << endl;
  }
}
