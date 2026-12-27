#include <bits/stdc++.h>
using namespace std;
using U = __uint128_t;
U one = 1;
int pc(U a) { return __builtin_popcountll(a) + __builtin_popcountll(a >> 64); }
int bit(U a) {
  return (uint64_t)a ? __builtin_ctzll(a) : 64 + __builtin_ctzll(a >> 64);
}
int n, b, q;
int sc(U *a, char k) {
  int s = 0;
  U x = a[0];
  if (k == 'C' || k == 'B' || k == 'D') {
    int m = k == 'C' ? 1 : k == 'B' ? 2 : 3;
    for (int i = 1; i < n; i++) {
      int z = pc(x & a[i]) - m;
      if (z > 0)
        s += z * (z + 1) / 2;
    }
  } else if (k == 'T' || k == 'J') {
    while (x) {
      int i = bit(x);
      x &= x - 1;
      int z = pc(a[0] & a[i]);
      s += k == 'T' ? z : z * (z - 1) / 2;
    }
  } else if (k == 'K') {
    while (x) {
      int i = bit(x);
      x &= x - 1;
      U y = x & a[i];
      while (y) {
        int j = bit(y);
        y &= y - 1;
        s += pc(y & a[j]);
      }
    }
  } else if (k == 'X') {
    for (int i = 1; i < n; i++)
      for (int j = 1; j < i; j++)
        s += max(0, pc(x & a[i] & a[j]) - 2);
  }
  return s;
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  mt19937 gen(23817);
  int rounds = atoi(argv[1]);
  string typ;
  int n0, n1;
  while (cin >> typ >> n0 >> n1) {
    int nc = typ.size();
    for (n = n0; n <= n1; n++) {
      int best = INT_MAX;
      for (int it = 0; it < rounds && best; it++) {
        int m = 1;
        if (n % 2 == 0 && it % 3)
          m = 2;
        if (n % 3 == 0 && it % 3 == 1)
          m = 3;
        int l = n / m;
        auto diff = [&](int x, int y) {
          return (x / l + m - y / l) % m * l + (x % l + l - y % l) % l;
        };
        vector<int> o(n, -1);
        int z = 0;
        for (int i = 1; i < n; i++)
          if (o[i] < 0)
            o[i] = o[diff(0, i)] = z++;
        vector<array<U, 128>> p(z);
        U a[8][128] = {};
        vector<int> col(z);
        for (int i = 0; i < n; i++)
          for (int j = 0; j < n; j++)
            if (i != j)
              p[o[diff(i, j)]][i] |= one << j;
        auto toggle = [&](int i, int c) {
          for (int j = 0; j < n; j++)
            a[c][j] ^= p[i][j];
        };
        for (int i = 0; i < z; i++) {
          col[i] = gen() % nc;
          toggle(i, col[i]);
        }
        int val[8] = {}, s = 0;
        for (int c = 0; c < nc; c++)
          s += val[c] = sc(a[c], typ[c]);
        for (int step = 0; step < 3500 && best; step++) {
          int i = gen() % z, from = col[i],
              to = (from + 1 + gen() % (nc - 1)) % nc;
          bool swapit = gen() % 3 == 0;
          int j = gen() % z;
          if (swapit) {
            to = col[j];
            if (from == to)
              continue;
          }
          auto change = [&]() {
            toggle(i, from);
            toggle(i, to);
            if (swapit) {
              toggle(j, from);
              toggle(j, to);
            }
          };
          change();
          int u = sc(a[from], typ[from]), v = sc(a[to], typ[to]);
          int d = u + v - val[from] - val[to];
          if (d <= 0 || gen() / 4294967296. <
                            exp(-d / (.15 + 6. * pow(1. - step / 3500., 2)))) {
            s += d;
            col[i] = to;
            if (swapit)
              col[j] = from;
            val[from] = u;
            val[to] = v;
            if (s < best) {
              best = s;
              if (!best) {
                cout << typ << " " << n << " " << m << " ";
                for (int h = 1; h < n; h++)
                  cout << col[o[h]];
                cout << endl;
              }
            }
          } else
            change();
        }
      }
      cerr << typ << " " << n << " " << best << endl;
    }
  }
}
