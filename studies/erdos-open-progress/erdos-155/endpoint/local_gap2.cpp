// Second search for Local(m,h), same specification as endpoint/local_gap.c but a different
// search order. Write Q' = {h - q : q in Q} = {q'_0 < ... < q'_m}, so q'_m = h, and
// P = {0 = p_0 < ... < p_m}. The split inequalities for all i are equivalent to p_j <= q'_j for
// every j. P and Q are Sidon with disjoint positive-difference sets exactly when all 2*C(m+1,2)
// differences of P and of Q' are pairwise distinct, tracked by one 64-bit mask (h <= 63).
// P and Q' are built level by level (p_j, then q'_j), unlike local_gap.c, which builds all of P first.
// usage: local_gap2 m mixed hstart [hend]
#include <cstdio>
#include <cstdlib>
typedef unsigned long long u64;
static int m, h, mixed, p[16], q[16];
static long long nodes;
// Least lengths of Sidon sets with 1..8 marks (A003022): a set with t marks has length >= LEN[t].
static const int LEN[9] = {0, 0, 1, 3, 6, 11, 17, 25, 34};
static bool add(const int *a, int k, int x, u64 &mask) {
  for (int j = 0; j < k; j++) {
    u64 bit = 1ULL << (x - a[j]);
    if (mask & bit) return false;
    mask |= bit;
  }
  return true;
}
static bool level(int j, u64 mask) {
  nodes++;
  if (j > m) return true;
  for (int x = p[j - 1] + 1; x <= h; x++) {
    u64 mx = mask;
    if (!add(p, j, x, mx)) continue;
    if (x + LEN[m - j + 1] > h) break;
    p[j] = x;
    int lo = q[j - 1] + 1;
    if (mixed && lo < x) lo = x;
    if (j == m && lo < h) lo = h;
    for (int y = lo; y + LEN[m - j + 1] <= h; y++) {
      u64 my = mx;
      if (!add(q, j, y, my)) continue;
      q[j] = y;
      if (level(j + 1, my)) return true;
    }
  }
  return false;
}
static bool feasible(void) {
  p[0] = 0;
  for (int q0 = 0; q0 <= h; q0++) {
    q[0] = q0;
    if (level(1, 0)) return true;
  }
  return false;
}
int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: local_gap2 m mixed hstart [hend]\n"); return 2; }
  m = atoi(argv[1]); mixed = atoi(argv[2]);
  int h0 = atoi(argv[3]), h1 = argc > 4 ? atoi(argv[4]) : 63;
  if (m + 1 > 15 || h1 > 63) return 2;
  for (h = h0; h <= h1; h++) {
    nodes = 0;
    if (!feasible()) { printf("m=%d mixed=%d h=%d infeasible\n", m, mixed, h); continue; }
    printf("m=%d mixed=%d h=%d feasible P=", m, mixed, h);
    for (int j = 0; j <= m; j++) printf("%d%c", p[j], j == m ? ' ' : ',');
    printf("Q=");
    for (int j = m; j >= 0; j--) printf("%d%c", h - q[j], j == 0 ? '\n' : ',');
    if (argc <= 4) return 0;
  }
  return 0;
}
