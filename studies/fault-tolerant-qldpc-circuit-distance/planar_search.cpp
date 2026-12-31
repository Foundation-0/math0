#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <numeric>
#include <random>
#include <vector>
using namespace std;

constexpr int MAXD = 2500;
int n, m, k, l, org[MAXD], vol[MAXD], target;
int cost[MAXD * 22], vis[MAXD], stamp, volt[MAXD], buf[MAXD];
mt19937 gen;
int pick(int x) { return (uint32_t(gen()) * uint64_t(x)) >> 32; }
double u() { return gen() / 4294967296.; }
struct State {
  int prev[MAXD], next[MAXD], head[MAXD], deg[MAXD], layer[MAXD];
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
  void del(int a, int v) {
    deg[v]--;
    if (prev[a] == a) {
      head[v] = -1;
    } else {
      next[prev[a]] = next[a];
      prev[next[a]] = prev[a];
      if (head[v] == a)
        head[v] = next[a];
    }
  }
  int random_dart(int v) {
    int x = head[v];
    if (deg[v] > 1)
      for (int r = pick(deg[v]); r-- > 0;)
        x = next[x];
    return x;
  }
  void init() {
    for (int v = 0; v < n * l; v++)
      head[v] = -1, deg[v] = 0;
    for (int a = 0; a < 2 * m; a += 2) {
      int col = layer[a / 2] = pick(l);
      for (int b : {a, a + 1}) {
        int v = org[b] + n * col;
        add(b, v, random_dart(v));
      }
    }
  }
  // Each facial walk lifts to gcd(shift, k) walks. Subtract twice the
  // number of lifted components using the subgroup of cycle shifts.
  // An isolated vertex contributes one face before this subtraction.
  int score(int &pen) {
    int f = 0;
    pen = 0;
    stamp++;
    for (int a = 0; a < 2 * m; a++)
      if (vis[a] != stamp) {
        int x = a, delta = 0;
        do {
          vis[x] = stamp;
          delta += vol[x];
          x = next[x ^ 1];
        } while (x != a);
        f += cost[delta < 0 ? -delta : delta];
      }
    for (int i = 0; i < n * l; i++)
      if (deg[i] <= 1)
        pen += deg[i] ? 1 : 5;
    stamp++;
    for (int i = 0; i < n * l; i++)
      if (vis[i] != stamp) {
        vis[i] = stamp;
        if (!deg[i]) {
          f -= k;
          continue;
        }
        int g = k;
        buf[0] = i;
        volt[i] = 0;
        int size = 1;
        for (int j = 0; j < size; j++) {
          int u = buf[j];
          int a = head[u];
          do {
            int v = org[a ^ 1] + u - u % n;
            if (vis[v] != stamp) {
              buf[size++] = v;
              volt[v] = volt[u] + vol[a];
              vis[v] = stamp;
            } else if (g != 1) {
              g = gcd(g, abs(volt[u] + vol[a] - volt[v]));
            }
            a = next[a];
          } while (a != head[u]);
        }
        f -= 2 * g;
      }
    return f + 2 * l;
  }
  void save(const char *path) {
    FILE *out = fopen(path, "w");
    for (int v = 0; v < n * l; v++) {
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
    fclose(out);
  }
};

int main(int argc, char **argv) {
  if (argc != 6)
    return 1;
  gen.seed(atoi(argv[1]));
  l = atoi(argv[2]);
  int steps = atoi(argv[3]), reps = atoi(argv[4]);
  if (scanf("%d%d%d", &n, &m, &k) != 3 || l < 2 || l > 3 || n < 1 ||
      n > MAXD / l || m < 1 || m > MAXD / 2 || k < 1 || k > 22)
    return 1;
  for (int a = 0; a < 2 * m; a += 2) {
    if (scanf("%d%d%d", org + a, org + a + 1, vol + a) != 3)
      return 1;
    if (vol[a] < 0 || vol[a] >= k || org[a] < 0 || org[a] >= n ||
        org[a + 1] < 0 || org[a + 1] >= n)
      return 1;
    vol[a + 1] = -vol[a];
  }
  for (int i = 0; i < MAXD * 22; i++)
    cost[i] = gcd(i, k);
  target = (m - n * l) * k + 2 * l;
  State s{};
  int best = -100000;
  for (int run = 0; run < reps; run++) {
    s.init();
    int pen, f = s.score(pen);
    double t = 0.56 * k, decay = pow(.04 / .56, 1. / steps);
    for (int trial = 0; trial < steps; trial++, t *= decay) {
      int a = 2 * pick(m);
      int c = s.layer[a / 2], d = pick(l);
      int x = org[a] + n * c, y = org[a + 1] + n * c;
      int r = org[a] + n * d, q = org[a + 1] + n * d;
      int prev = s.prev[a] == a ? -1 : s.prev[a],
          pr2 = s.prev[a + 1] == a + 1 ? -1 : s.prev[a + 1];
      s.del(a, x);
      s.del(a + 1, y);
      int b = s.random_dart(r), e = s.random_dart(q);
      s.add(a, r, b);
      s.add(a + 1, q, e);
      int p, g = s.score(p);
      double delta = (g - f) + .065 * k * (pen - p);
      if (delta >= 0 || u() < exp(delta / t)) {
        s.layer[a / 2] = d;
        f = g;
        pen = p;
        if (f > best) {
          best = f;
          s.save(argv[5]);
          fprintf(stderr,
                  "run %d step %d/%d score %d target %d pen %d deficit %d t "
                  "%.2f time %.2f\n",
                  run, trial, steps, f, target, pen, target - f, t / k,
                  double(clock()) / CLOCKS_PER_SEC);
          if (f >= target)
            return 0;
        }
      } else {
        s.del(a, r);
        s.del(a + 1, q);
        s.add(a, x, prev);
        s.add(a + 1, y, pr2);
      }
    }
  }
}
