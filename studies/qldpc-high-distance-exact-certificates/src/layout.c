/* Bilayer embeddings. Swap assignments to triangular lattice sites.
 * All costs and the final distance test use integer squared lengths. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
enum { LIMIT = 192 };
typedef struct {
    int x, y, d;
} Point;
static uint64_t state = 570001;
static uint32_t rnd(void) {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state >> 32;
}
static int cmp(const void *a, const void *b) {
    const Point *p = a, *q = b;
    return p->d != q->d ? p->d - q->d : p->x != q->x ? p->x - q->x : p->y - q->y;
}
static int edges[LIMIT][LIMIT], deg[LIMIT], adj[LIMIT][LIMIT], site[LIMIT], cost[LIMIT][LIMIT];
static int delta(int i, int j) {
    int v = 0;
    for (int t = 0; t < deg[i]; t++) {
        int k = site[adj[i][t]];
        v += cost[site[j]][k] - cost[site[i]][k];
    }
    return v;
}
static int norm(int x, int y) {
    return x * x + x * y + y * y;
}
int main(void) {
    int n, m, l;
    if (scanf("%d%d%d", &n, &m, &l) != 3 || n < 1 || n > LIMIT)
        return 2;
    for (int t = 0; t < m + l; t++) {
        int r, q[LIMIT];
        if (scanf("%d", &r) != 1 || r < 1 || r > n)
            return 2;
        for (int i = 0; i < r; i++)
            if (scanf("%d", &q[i]) != 1 || q[i] < 0 || q[i] >= n)
                return 2;
        for (int i = 0; i < r; i++)
            for (int j = 0; j < r; j++) {
                int a = q[i], b = q[j];
                if (a != b && !edges[a][b]++)
                    adj[a][deg[a]++] = b;
            }
    }
    int best = 1000000;
    for (int pass = 0; pass < 4; pass++) {
        Point p[441];
        int z = 0;
        for (int x = -10; x <= 10; x++)
            for (int y = -10; y <= 10; y++)
                p[z++] = (Point){x, y, norm(6 * x - pass, 6 * y - (pass % 3))};
        qsort(p, z, sizeof *p, cmp);
        for (int i = 0; i < n; i++) {
            site[i] = i / 2;
            for (int j = 0; j < n; j++) {
                int d = norm(p[i].x - p[j].x, p[i].y - p[j].y);
                cost[i][j] = d > 49 ? d - 44 : 0;
            }
        }
        int score = 0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < i; j++)
                if (edges[i][j])
                    score += cost[site[i]][site[j]];
        int count = 1200000;
        double temp = 18, factor = pow(0.09 / temp, 1. / count);
        for (int u = 0; u < count && score; u++, temp *= factor) {
            int i = rnd() % n, j = rnd() % n;
            if (site[i] == site[j])
                continue;
            int d = delta(i, j) + delta(j, i) + (edges[i][j] ? 2 * cost[site[i]][site[j]] : 0);
            if (d <= 0 || rnd() < 4294967296. * exp(-d / temp)) {
                int h = site[i];
                site[i] = site[j];
                site[j] = h;
                score += d;
                if (score < best)
                    best = score;
            }
        }
        if (!score) {
            printf("[");
            for (int i = 0; i < n; i++) {
                for (int j = 0; j < i; j++)
                    if (edges[i][j] && cost[site[i]][site[j]])
                        return 2;
                printf("%s[%d,%d]", i ? "," : "", p[site[i]].x, p[site[i]].y);
            }
            puts("]");
            return 0;
        }
    }
    fprintf(stderr, "residual penalty %d\n", best);
    return 1;
}
