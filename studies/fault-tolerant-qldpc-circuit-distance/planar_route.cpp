#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <numeric>
#include <random>
using namespace std;
constexpr int M = 3000;
int n, m, org[M];
mt19937 gen;
int pick(int x) { return (uint32_t(gen()) * uint64_t(x)) >> 32; }
double u() { return gen() / 4294967296.; }
struct State {
  int prev[M], next[M], head[M], deg[M], layer[M], site[M], loose[M], num;
  void add(int a, int v, int b) {
    deg[v]++;
    if (b < 0) {
      head[v] = prev[a] = next[a] = a;
    } else {
      int c = next[b];
      next[b] = a;
      prev[a] = b;
      next[a] = c;
      prev[c] = a;
    }
  }
  int del(int a, int v) {
    deg[v]--;
    if (prev[a] == a) {
      head[v] = -1;
      return -1;
    }
    next[prev[a]] = next[a];
    prev[next[a]] = prev[a];
    if (head[v] == a)
      head[v] = next[a];
    return prev[a];
  }
  int rnd(int v) {
    int x = head[v];
    if (deg[v] > 1)
      for (int r = pick(deg[v]); r-- > 0;)
        x = next[x];
    return x;
  }
  void drop(int e) {
    site[e] = num;
    loose[num++] = e;
    layer[e] = 2;
  }
  void fill(int e) {
    int j = site[e];
    loose[j] = loose[--num];
    site[loose[j]] = j;
  }
  void init() {
    num = 0;
    fill_n(head, 3 * n, -1);
    fill_n(deg, 3 * n, 0);
    for (int i = 0; i < 2 * n; i++) {
      int t, a, b = -1;
      if (scanf("%d", &t) != 1 || t < 0 || t > m)
        exit(2);
      while (t--) {
        if (scanf("%d", &a) != 1 || a < 0 || a >= 2 * m || org[a] != i % n)
          exit(2);
        add(a, i, b);
        b = a;
        layer[a / 2] = i / n;
      }
    }
    int t, a;
    if (scanf("%d", &t) != 1 || t <= 0 || t > m)
      exit(2);
    while (t--) {
      if (scanf("%d", &a) != 1 || a < 0 || a >= m)
        exit(2);
      drop(a);
    }
  }
  void save(const char *path) {
    FILE *out = fopen(path, "w");
    for (int v = 0; v < 2 * n; v++) {
      fprintf(out, "%d ", deg[v]);
      int a = head[v];
      if (a >= 0) {
        int x = a;
        do {
          fprintf(out, "%d ", x);
          x = next[x];
        } while (x != a);
      }
      fprintf(out, "\n");
    }
    fprintf(out, "%d ", num);
    for (int i = 0; i < num; i++)
      fprintf(out, "%d ", loose[i]);
    fprintf(out, "\n");
    fclose(out);
  }
  // Dual breadth-first search starts at all faces touching the first endpoint.
  // Crossing a primal edge marks it for eviction into the residual pool.
  // The cutoff avoids spending a full traversal on a costly insertion.
  int eject(int e, int col, int maxd, int *path, int &p, int &q) {
    static int stamp = 0, mark[M], queue[M], from[M], dist[M];
    int a = 2 * e, src = org[a] + n * col, tgt = org[a + 1] + n * col;
    p = rnd(src);
    q = rnd(tgt);
    if (p < 0 || q < 0)
      return 0;
    ++stamp;
    int cnt = 0, i = p;
    do {
      int j = i ^ 1;
      queue[cnt++] = j;
      from[j] = -1;
      dist[j] = 0;
      i = next[i];
    } while (i != p);
    bool full = true;

    for (int r = 0; r < cnt; r++) {
      int first = queue[r];
      if (mark[first] == stamp)
        continue;
      int x = first;
      do {
        mark[x] = stamp;
        if (org[x ^ 1] == org[a + 1]) {
          q = x ^ 1;
          int d = dist[first];
          for (int j = d; j > 0; j--) {
            path[j - 1] = first / 2;
            first = from[first];
          }
          p = first ^ 1;
          return d;
        }
        x = next[x ^ 1];
      } while (x != first);
      do {
        int b = x ^ 1;
        if (mark[b] != stamp) {
          if (dist[first] < maxd) {
            queue[cnt++] = b;
            from[b] = first;
            dist[b] = dist[first] + 1;
          } else
            full = false;
        }
        x = next[x ^ 1];
      } while (x != first);
    }
    return full ? 0 : 100;
  }
  int penalty = 0;
  int imbalance(int d) { return d == 0 ? 8 : (d == 1 ? 2 : 0); }
  void setpen() {
    penalty = 0;
    for (int i = 0; i < 2 * n; i++)
      penalty += imbalance(deg[i]);
  }
  // Try inserting one unused edge into a layer. The energy is the number
  // of unused edges plus a small penalty for leaves and isolated vertices.
  int step(double temp, double factor) {
    int e = loose[pick(num)], col = pick(2);
    int path[10], p, q, r[10], s[10];
    int limit = 1;
    double tol = -log(u() + 1e-15) * temp;
    if (tol > .5)
      limit = 2;
    if (tol > 1.5)
      limit++;
    int d = eject(e, col, limit, path, p, q);
    if (d == 100)
      return 0;
    int x = org[2 * e] + n * col, y = org[2 * e + 1] + n * col;
    int old = penalty;
    for (int j = 0; j < d; j++) {
      int a = 2 * path[j], v = org[a] + n * col, w = org[a + 1] + n * col;
      penalty -= imbalance(deg[v]) + imbalance(deg[w]);
      r[j] = del(a, v);
      s[j] = del(a + 1, w);
      penalty += imbalance(deg[v]) + imbalance(deg[w]);
      if (p == a)
        p = r[j];
      if (q == a + 1)
        q = s[j];
    }
    penalty += imbalance(deg[x] + 1) + imbalance(deg[y] + 1) -
               imbalance(deg[x]) - imbalance(deg[y]);
    if (d - 1 + (penalty - old) * factor > tol) {
      for (int j = d - 1; j >= 0; j--) {
        int a = 2 * path[j];
        add(a, org[a] + n * col, r[j]);
        add(a + 1, org[a + 1] + n * col, s[j]);
      }
      penalty = old;
      return 0;
    }
    fill(e);
    add(2 * e, x, p);
    add(2 * e + 1, y, q);
    layer[e] = col;
    for (int j = 0; j < d; j++)
      drop(path[j]);
    return 1;
  }
};
int main(int argc, char **argv) {
  if (argc != 7)
    return 1;
  gen.seed(atoi(argv[1]));
  int steps = atoi(argv[2]), reps = atoi(argv[3]);
  if (scanf("%d%d", &n, &m) != 2 || n <= 0 || m <= 0 || 3 * n >= M ||
      2 * m + n >= M)
    return 1;
  for (int a = 0; a < 2 * m; a += 2)
    if (scanf("%d%d", org + a, org + a + 1) != 2)
      return 1;
  State start{};
  start.init();
  start.setpen();
  State s;
  int best = 999;
  for (int run = 0; run < reps; run++) {
    s = start;
    double t = atof(argv[4]), decay = pow(.035 / t, 1. / steps);
    int count = 0;
    for (int i = 0; i < steps; i++, t *= decay) {
      count += s.step(t, atof(argv[5]));
      if (s.num < best) {
        best = s.num;
        s.save(argv[6]);
        fprintf(stderr,
                "run %d step %d/%d changes %d miss %d pen %d t %.3f cpu %.2f\n",
                run, i, steps, count, best, s.penalty, t,
                double(clock()) / CLOCKS_PER_SEC);
        if (!best)
          return 0;
      }
    }
  }
}
