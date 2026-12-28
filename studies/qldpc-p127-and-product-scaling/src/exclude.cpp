// Exhaustive search on the pair-deleted rectangle. No random choices.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int N = 1270, M = 508;
using Bits = bitset<N>;
void require(bool b) {
  if (!b)
    throw runtime_error("invalid search input or state");
}
struct Column {
  int size = 0, r[4], bit[4];
};
struct Edge {
  int q, ends[3], count;
  unsigned soft;
};
struct State {
  int n = 0, m = 0;
  short packed[100], extra[100];
};
struct Search {
  int p, n, m, limit, part, parts, branch = 0;
  int A[M][8], B[M][8], first[M], hits[M] = {}, available[M] = {};
  Column col[N], stab[N];
  Edge edge[M][8];
  unsigned touch[M][M] = {}, contact[M][M] = {}, cheap[M] = {};
  Bits basis[N];
  int path[32];
  uint64_t nodes = 0, leaves = 0;
  bool independent(Bits v, bool insert = false) {
    while (v.any()) {
      int i = v._Find_first();
      if (!basis[i][i]) {
        if (insert)
          basis[i] = v;
        return true;
      }
      v ^= basis[i];
    }
    return false;
  }
  int order(int q) const { return (q + 2 * p) % n; }
  void read() {
    int z;
    require(bool(cin >> n >> p >> m >> z) && p >= 1 && p <= 127 &&
            n == 10 * p && m == 4 * p && z == m);
    for (int t = 0; t < 2; t++)
      for (int i = 0; i < m; i++) {
        Bits v;
        for (int k = 0; k < 8; k++) {
          int q;
          require(bool(cin >> q) && q >= 0 && q < n && !v[q]);
          v.set(q);
          (t ? B : A)[i][k] = q;
          auto &c = (t ? stab : col)[q];
          require(c.size < 4);
          c.r[c.size] = i;
          c.bit[c.size++] = 1 << k;
          if (!k || order(q) < order(first[i]))
            first[i] = q;
        }
        if (t)
          independent(v, true);
        available[i] = 255;
      }
    for (auto H : {A, B})
      for (int i = 0; i < m; i++)
        for (int k = 0; k < 8; k++) {
          int q = H[i][k];
          auto &next = H[i / p * p + (i + 1) % p];
          require(find(next, next + 8, q / p * p + (q + 1) % p) != next + 8);
        }
    for (int i = 0; i < m; i++) {
      Bits v;
      for (int q : A[i])
        v.set(q);
      for (int j = 0; j < m; j++) {
        int a = 0;
        for (int q : B[j])
          a ^= v[q];
        require(!a);
      }
      for (int k = 0; k < 8; k++) {
        auto &e = edge[i][k];
        int q = A[i][k];
        auto &c = col[q];
        require(c.size >= 3);
        e.q = q;
        e.count = 0;
        e.soft = 0;
        for (int a = 0; a < c.size; a++)
          if (c.r[a] != i) {
            int j = c.r[a];
            e.ends[e.count] = j;
            touch[i][j] |= 1u << (k + 8 * e.count++);
          }
        if (c.size == 3)
          cheap[i] |= 1u << (k + 16);
      }
    }
    // A second common column can connect two fresh endpoints after q is spent.
    for (int i = 0; i < m; i++)
      for (int k = 0; k < 8; k++) {
        auto &e = edge[i][k];
        for (int a = 0; a < e.count; a++) {
          int j = e.ends[a];
          unsigned bit = 1u << (k + 8 * a);
          for (int b = 0; b < a; b++)
            if (__builtin_popcount(touch[j][e.ends[b]]) > 1)
              e.soft |= bit;
          for (int q : A[j])
            if (q != e.q)
              for (int b = 0; b < col[q].size; b++) {
                int l = col[q].r[b];
                if (l != j)
                  contact[i][l] |= bit;
              }
        }
        cheap[i] |= e.soft;
      }
  }
  void flip(int q) {
    auto &c = col[q];
    for (int l = 0; l < c.size; l++)
      available[c.r[l]] ^= c.bit[l];
  }
  void mark(int q, int sign) {
    auto &c = stab[q];
    for (int l = 0; l < c.size; l++) {
      int j = c.r[l];
      hits[j] += sign * (2 - (first[j] == q));
    }
  }
  bool dfs(State &s, int depth) {
    ++nodes;
    if (!s.n) {
      require(!s.m);
      leaves++;
      Bits v;
      for (int h = 0; h < depth; h++)
        v.set(path[h]);
      if (!independent(v))
        return false;
      cout << "witness";
      for (int h = 0; h < depth; h++)
        cout << ' ' << path[h];
      cout << endl;
      return true;
    }
    int room = limit - depth, slack = room - s.n;
    int best = 999, ix = 0, options = 0;
    unsigned mask = 0;
    for (int h = 0; h < s.n; h++) {
      int i = s.packed[h], o = available[i];
      unsigned r = cheap[i];
      for (int l = 0; l < s.n; l++)
        r |= contact[i][s.packed[l]];
      if (slack <= 2) {
        for (int l = 0; l < s.m; l++)
          r |= touch[i][s.extra[l]];
        unsigned b = r >> 8, c = r >> 16;
        if (slack == 0)
          o &= r & b & c;
        if (slack == 1)
          o &= (r & b) | (r & c) | (b & c);
        if (slack == 2)
          o &= r | b | c;
      }
      if (!o)
        return false;
      int cost =
          __builtin_popcount(o) * 8 + __builtin_popcount(r & (o * 65793u));
      if (cost < best) {
        best = cost;
        ix = h;
        options = o;
        mask = r;
      }
      if (slack >= 2 && (__builtin_popcount(r & (o * 65793u)) == 0))
        break;
    }
    int i = s.packed[ix];
    swap(s.packed[ix], s.packed[s.n - 1]);
    int banned = options;
    while (options) {
      int k = __builtin_ctz(options);
      options &= options - 1;
      auto &e = edge[i][k];
      int q = e.q;
      flip(q);
      auto &c = stab[q];
      bool skip = false;
      for (int a = 0; a < c.size; a++) {
        int j = c.r[a];
        skip |= hits[j] + 2 - (first[j] == q) >= 8;
      }
      if (skip)
        continue;
      State t;
      t.n = s.n - 1;
      t.m = s.m;
      copy_n(s.packed, t.n, t.packed);
      copy_n(s.extra, t.m, t.extra);
      for (int a = 0; a < e.count; a++) {
        int j = e.ends[a], l = 0;
        while (l < t.m && t.extra[l] != j)
          l++;
        if (l < t.m)
          t.extra[l] = t.extra[--t.m];
        else if (mask & (1u << (k + 8 * a)))
          t.extra[t.m++] = j;
        else
          t.packed[t.n++] = j;
      }
      if (t.n >= room)
        continue;
      for (int a = 0; a < t.m;) {
        int j = t.extra[a];
        unsigned linked = 0;
        for (int l = 0; l < t.n; l++)
          linked |= touch[j][t.packed[l]];
        if (linked)
          a++;
        else {
          t.packed[t.n++] = j;
          t.extra[a] = t.extra[--t.m];
          if (t.n >= room)
            break;
        }
      }
      if (t.n >= room)
        continue;
      path[depth] = q;
      mark(q, 1);
      if ((depth != 3 || (branch++ % parts) == part) && dfs(t, depth + 1))
        return true;
      mark(q, -1);
    }
    while (banned) {
      int k = __builtin_ctz(banned);
      banned &= banned - 1;
      flip(A[i][k]);
    }
    return false;
  }
  void run(int lo, int hi) {
    for (int root = 0; root < hi; root++) {
      int q = (root + 8) % 10 * p;
      if (root >= lo) {
        nodes = leaves = 0;
        State s;
        path[0] = q;
        mark(q, 1);
        flip(q);
        for (int a = 0; a < col[q].size; a++) {
          int j = col[q].r[a];
          bool conflict = false;
          for (int b = 0; b < s.n; b++)
            conflict |= __builtin_popcount(touch[j][s.packed[b]]) > 1;
          if (conflict)
            s.extra[s.m++] = j;
          else
            s.packed[s.n++] = j;
        }
        bool found = dfs(s, 1);
        cout << p << ' ' << limit << ' ' << root << ' ' << part << ' ' << parts
             << ' ' << q / p << ' ' << nodes << ' ' << leaves << ' '
             << (found ? "SAT" : "UNSAT") << endl;
        if (found)
          return;
        flip(q);
        mark(q, -1);
      }
      for (int j = q; j < q + p; j++)
        flip(j);
    }
  }
};
static Search engine;
int main(int argc, char **argv) {
  require(argc == 6);
  engine.part = stoi(argv[4]);
  engine.parts = stoi(argv[5]);
  require(engine.part >= 0 && engine.part < engine.parts);
  engine.limit = stoi(argv[1]);
  int lo = stoi(argv[2]), hi = stoi(argv[3]);
  require(engine.limit >= 5 && engine.limit <= 30 && 0 <= lo && lo < hi &&
          hi <= 10);
  engine.read();
  engine.run(lo, hi);
}
