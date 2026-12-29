// Normalized syndrome min-sum; order-zero reprocessing by binary elimination.
// Column elimination carries logical coordinates instead of the full inverse.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U = uint64_t;
constexpr int WIDTH = 20;
struct Mask {
  array<U, WIDTH> a{};
  void set(int i) { a[i / 64] |= U(1) << (i % 64); }
  bool bit(int i) const { return (a[i / 64] >> (i % 64)) & 1; }
  void flip(const Mask &v) {
    for (int j = 0; j < WIDTH; j++)
      a[j] ^= v.a[j];
  }
  int low() const {
    for (int j = 0; j < WIDTH; j++)
      if (a[j])
        return j * 64 + __builtin_ctzll(a[j]);
    return -1;
  }
};
struct Column {
  Mask v;
  U label;
};
struct Decoder {
  int n, m, iters;
  vector<Column> matrix, base;
  vector<int> cols, ptr, order, prior, post, temp, msg;
  vector<U> threshold;
  vector<bool> active;
  int osd = 0;
  void read(double p, int it) {
    cin >> n >> m;
    if (!cin || m > WIDTH * 64 || n <= 0)
      exit(2);
    matrix.resize(n);
    base.resize(m);
    active.resize(m);
    vector<vector<int>> rows(m);
    iters = it;
    for (int i = 0; i < n; i++) {
      int mult, w;
      cin >> mult >> matrix[i].label >> w;
      while (w--) {
        int r;
        cin >> r;
        if (!cin || r < 0 || r >= m)
          exit(3);
        rows[r].push_back(i);
        matrix[i].v.set(r);
      }
      double q = (1 - pow(1 - 2 * p, mult)) * 0.5;
      prior.push_back(lround(256 * log((1 - q) / q)));
      threshold.push_back(U(ldexp(q, 64)));
    }
    for (auto &r : rows) {
      ptr.push_back(cols.size());
      cols.insert(cols.end(), r.begin(), r.end());
    }
    ptr.push_back(cols.size());
    order.resize(n);
    msg.resize(cols.size());
  }
  U osd0(Mask s, U pred) {
    osd++;
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int i, int j) {
      int a = abs(post[i]), b = abs(post[j]);
      return a != b ? a < b : i < j;
    });
    fill(active.begin(), active.end(), false);
    for (int i : order) {
      Column c = matrix[i];
      for (int k = c.v.low(); k >= 0; k = c.v.low()) {
        if (!active[k]) {
          base[k] = c;
          active[k] = true;
          break;
        }
        c.v.flip(base[k].v);
        c.label ^= base[k].label;
      }
      while (true) {
        int j = s.low();
        if (j < 0)
          return pred;
        if (!active[j])
          break;
        s.flip(base[j].v);
        pred ^= base[j].label;
      }
    }
    exit(4); // Residual syndrome must be in the column span.
  }
  U decode(Mask s) {
    if (s.low() < 0)
      return 0;
    fill(msg.begin(), msg.end(), 0);
    post = prior;
    for (int it = 0; it < iters; it++) {
      temp = prior;
      for (int r = 0; r < m; r++) {
        int best = 8192, next = 8192, index = -1;
        bool sign = s.bit(r);
        for (int e = ptr[r]; e < ptr[r + 1]; e++) {
          int v = post[cols[e]] - msg[e];
          sign ^= (v < 0);
          msg[e] = v;
          v = abs(v);
          if (v < best) {
            next = best;
            best = v;
            index = e;
          } else if (v < next)
            next = v;
        }
        for (int e = ptr[r]; e < ptr[r + 1]; e++) {
          int a = 4 * (e == index ? next : best) / 5;
          msg[e] = sign ^ (msg[e] < 0) ? -a : a;
          temp[cols[e]] += msg[e];
        }
      }
      post.swap(temp);
      Mask residual = s;
      U pred = 0;
      for (int i = 0; i < n; i++)
        if (post[i] < 0) {
          pred ^= matrix[i].label;
          residual.flip(matrix[i].v);
        }
      if (residual.low() < 0)
        return pred;
      if (it + 1 == iters)
        return osd0(residual, pred);
    }
    exit(5);
  }
  bool trial(mt19937_64 &random) {
    Mask s;
    U truth = 0;
    for (int i = 0; i < n; i++)
      if (random() < threshold[i]) {
        s.flip(matrix[i].v);
        truth ^= matrix[i].label;
      }
    return truth != decode(s);
  }
};
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  double p;
  int shots, it;
  U seed;
  cin >> p >> shots >> it >> seed;
  Decoder a, b;
  a.read(p, it);
  b.read(p, it);
  int fx = 0, fz = 0, fail = 0;
  for (int j = 0; j < shots; j++) {
    // Each (shot, sector) has a common initial stream across all codes.
    mt19937_64 rx(seed + 2 * j), rz(seed + 2 * j + 1);
    bool x = a.trial(rx), z = b.trial(rz);
    fx += x;
    fz += z;
    fail += (x || z);
  }
  cout << fail << " " << fx << " " << fz << " " << a.osd << " " << b.osd
       << "\n";
}
