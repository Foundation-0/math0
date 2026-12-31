#include <bits/stdc++.h>
using namespace std;
using U = __uint128_t;
int pc(U a) { return __builtin_popcountll(a) + __builtin_popcountll(a >> 64); }
int bit(U a) {
  return (uint64_t)a ? __builtin_ctzll(a) : 64 + __builtin_ctzll(a >> 64);
}
U A[2][128], one = 1;
int n;
bool fail(U *a, U all, U later, int depth, int req) {
  if (!depth)
    return pc(all) >= req;
  if (pc(later) < depth || pc(all) < depth + req - 1)
    return false;
  while (later) {
    int i = bit(later);
    later &= later - 1;
    if (fail(a, all & a[i], later & a[i], depth - 1, req))
      return true;
  }
  return false;
}
bool bad(U *a, int sign) {
  int k = abs(sign);
  int r = sign < 0 ? 2 : 1;
  return fail(a, a[0], a[0], k - r - 1, r);
}
bool bi(U *a, U b, int from, int s, int t) {
  if (!s)
    return pc(b) >= t;
  for (int i = from; i < n; i++)
    if (pc(b & a[i]) >= t && bi(a, b & a[i], i + 1, s - 1, t))
      return true;
  return false;
}
vector<array<int, 3>> tgt = {
    {-4, -8, 30}, {-4, -9, 36}, {-4, -10, 43}, {-4, 7, 28},  {-4, 8, 36},
    {-4, 9, 41},  {-4, 10, 49}, {-4, -16, 82}, {-5, -8, 66}, {-5, -9, 69},
    {-5, 6, 43},  {-5, 7, 65},  {-5, 8, 69},   {-5, 9, 75},  {-6, -6, 45},
    {-6, -7, 66}, {-6, -8, 83}, {-6, 6, 58},   {-6, 7, 80},  {4, -7, 37},
    {4, -8, 52},  {4, -9, 62},  {5, -6, 43},   {5, -7, 65},  {5, -8, 81},
    {5, -9, 121}, {3, -11, 42}, {3, -12, 49},  {3, -13, 55}, {3, -14, 61},
    {3, -15, 69}, {3, -16, 74}};
vector<array<int, 5>> bib = {
    {3, 6, 3, 6, 38},  {3, 7, 3, 7, 42},  {3, 9, 3, 9, 54},  {4, 4, 4, 4, 33},
    {5, 5, 5, 5, 54},  {3, 3, 3, 4, 19},  {2, 4, 3, 5, 19},  {2, 5, 3, 5, 21},
    {3, 3, 3, 5, 21},  {3, 4, 3, 5, 25},  {2, 5, 2, 8, 22},  {2, 6, 2, 10, 27},
    {2, 7, 2, 10, 29}, {2, 3, 2, 11, 22}, {2, 4, 2, 11, 25}, {2, 5, 2, 11, 28},
    {2, 6, 2, 11, 29}, {2, 7, 2, 11, 33}, {2, 2, 2, 19, 28}};
int typ, mul;
void show(string title) {
  cout << title << " n=" << n << " typ=" << typ << " g=" << mul << " ";
  for (int i = 1; i < n; i++)
    if ((A[0][0] >> i) & 1)
      cout << i << ",";
  cout << endl;
}
void test(int what) {
  int d = pc(A[0][0]);
  if (what != 1)
    for (auto &[x, y, b] : tgt)
      if (n >= b && n <= b + 20 && !(x == 3 && d > n * 0.35) &&
          !(x == -4 && d > n * .41) && !bad(A[0], x) && !bad(A[1], y)) {
        show(to_string(x) + " " + to_string(y));
        b = n + 1;
      }
  if (what != 2)
    for (auto &[s, t, u, v, b] : bib)
      if (n >= b && n <= b + 11 && !bi(A[0], A[0][0], 1, s - 1, t) &&
          !bi(A[1], A[1][0], 1, u - 1, v)) {
        show("bi " + to_string(s) + "," + to_string(t) + " " + to_string(u) +
             "," + to_string(v));
        b = n + 1;
      }
}
int main(int argc, char **argv) {
  if (argc != 5)
    return 2;
  int limit = atoi(argv[1]), what = atoi(argv[2]);
  for (n = atoi(argv[3]); n <= atoi(argv[4]); n++) {
    if (n < 3 || n > 127 || limit > 24)
      return 2;
    for (typ = 1; typ * typ <= n; typ++) {
      if (n % typ)
        continue;
      int b = n / typ;
      auto diff = [&](int x, int y) {
        return ((x / b + typ - y / b) % typ) * b + (x % b + b - y % b) % b;
      };
      set<vector<int>> past;
      for (mul = 1; mul < b; mul++) {
        if (gcd(mul, n) > 1)
          continue;
        vector<int> t(n, -1);
        int z = 0;
        for (int i = 1; i < n; i++)
          if (t[i] < 0) {
            int v = i;
            do {
              t[v] = t[diff(0, v)] = z;
              v = (v / b * mul % typ) * b + (v % b * mul % b);
            } while (t[v] < 0);
            z++;
          }
        if (z > limit || !past.insert(t).second)
          continue;
        vector<array<U, 128>> p(z);
        for (int i = 0; i < n; i++)
          for (int j = 0; j < n; j++)
            if (i != j)
              p[t[diff(i, j)]][i] |= one << j;
        fill_n(A[0], n, U(0));
        for (int r = 1; r < (1 << z); r++) {
          auto &u = p[__builtin_ctz(r)];
          for (int i = 0; i < n; i++) {
            A[0][i] ^= u[i];
            A[1][i] = ((one << n) - 1) ^ (one << i) ^ A[0][i];
          }
          if (pc(A[0][0]) <= n / 2)
            test(what);
        }
      }
    }
  }
}
