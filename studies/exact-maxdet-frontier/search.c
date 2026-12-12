/* Deterministic sign-matrix search, for the six orders in this study.
 * gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror search.c -o search
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { N = 34 };
typedef __int128 wide;
typedef int64_t small;
typedef uint32_t mask;
typedef struct { int x[N][N]; } Matrix;
typedef struct {
    Matrix m;
    small d;               /* signed scale, |d| = |det X| / 2^(n-1) */
    small c[N][N];         /* 2d X^(-1) */
} State;

static int n;
static Matrix best;
static small record;
static int report, archive;
static uint64_t rng;

static void require(int ok) {
    if (!ok) {
        fputs("internal search check failed\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static unsigned random_word(void) {
    rng ^= rng << 13;
    rng ^= rng >> 7;
    rng ^= rng << 17;
    return (unsigned)(rng >> 32);
}

static int sign(void) { return random_word() & 1 ? 1 : -1; }
static int bit(mask v, int i) { return (v >> i) & 1 ? 1 : -1; }
static int weight(mask v) { return __builtin_popcount(v); }
static small mag(small d) { return d < 0 ? -d : d; }

static small quotient(wide v, small d) {
    wide q = v / d;
    require(q * d == v && q > -((wide)1 << 60) && q < ((wide)1 << 60));
    return (small)q;
}

/* Fraction-free Gauss-Jordan on [B|I]. The left block finishes diagonal,
 * the right block is d times the inverse, including the pivoting sign. */
static int initialize(State *s) {
    int (*x)[N] = s->m.x;
    small a[N][2*N] = {{0}};
    int r[N], t[N], k = n-1;
    for (int i = 0; i < n; i++) {
        r[i] = x[i][0];
        t[i] = x[0][i] * x[0][0];
        for (int j = 0; j < n; j++)
            require(x[i][j] == 1 || x[i][j] == -1);
    }
    for (int i = 0; i < k; i++) {
        a[i][i+k] = 1;
        for (int j = 0; j < k; j++)
            a[i][j] = (1 - r[i+1] * x[i+1][j+1] * t[j+1]) / 2;
    }
    small d = 1;
    for (int h = 0; h < k; h++) {
        int p = h;
        while (p < k && !a[p][h]) p++;
        if (p == k) return 0;
        if (p != h) {
            for (int j = 0; j < 2*k; j++) {
                small z = a[h][j];
                a[h][j] = a[p][j];
                a[p][j] = z;
            }
        }
        small pivot = a[h][h];
        for (int i = 0; i < k; i++) if (i != h) {
            for (int j = 0; j < 2*k; j++) if (j != h)
                a[i][j] = quotient((wide)pivot * a[i][j] -
                                    (wide)a[i][h] * a[h][j], d);
            a[i][h] = 0;
        }
        d = pivot;
    }
    s->d = d;
    memset(s->c, 0, sizeof s->c);
    s->c[0][0] = 2*d;
    for (int i = 1; i < n; i++) {
        for (int j = 1; j < n; j++) {
            small v = a[i-1][k+j-1];
            s->c[i][j] = -v;
            s->c[0][j] += v;
            s->c[i][0] += v;
            s->c[0][0] -= v;
        }
    }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) s->c[i][j] *= t[i] * r[j];
    return 1;
}

static small power(small x, small e, small p) {
    small a = 1;
    for (; e; e >>= 1) {
        if (e & 1) a = a*x % p;
        x = x*x % p;
    }
    return a;
}

static small residue(const Matrix *m, small p) {
    small a[N][N], z = 1;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) a[i][j] = m->x[i][j] == 1 ? 1 : p-1;
    for (int i = 0; i < n; i++) {
        int h = i;
        while (h < n && !a[h][i]) h++;
        if (h == n) return 0;
        if (h != i) {
            z = p-z;
            for (int j = i; j < n; j++) {
                small t = a[i][j];
                a[i][j] = a[h][j];
                a[h][j] = t;
            }
        }
        z = z*a[i][i] % p;
        small inv = power(a[i][i], p-2, p);
        for (int j = i+1; j < n; j++) {
            small f = a[j][i]*inv % p;
            for (int k = i+1; k < n; k++)
                a[j][k] = (p + a[j][k] - f*a[i][k] % p) % p;
        }
    }
    return z;
}

/* Centered CRT on the original signs. The modulus exceeds 2 * 34^17. */
static small certify(const Matrix *m) {
    const small prime[] = {998244353, 1000000007, 1000000009};
    wide d = 0, mod = 1;
    for (int i = 0; i < 3; i++) {
        small p = prime[i];
        small a = (p + residue(m, p) - (small)(d % p)) % p;
        d += mod * (a * power((small)(mod % p), p-2, p) % p);
        mod *= p;
    }
    if (2*d > mod) d = mod-d;
    return quotient(d, (small)1 << (n-1));
}

static void emit(const Matrix *m, small value) {
    printf("%d %" PRId64 " ", n, value);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) putchar(m->x[i][j] > 0 ? '+' : '-');
    putchar('\n');
}

static void consider(const State *s, const char *method) {
    small value = mag(s->d);
    require(certify(&s->m) == value);
    if (archive) emit(&s->m, value);
    if (value > record) {
        best = s->m;
        record = value;
        if (report) fprintf(stderr, "%d %s %" PRId64 "\n", n, method, value);
    }
}

/* Sherman-Morrison for replacing a single entry by its negative. */
static void flip(State *s, int i, int j) {
    int x = s->m.x[i][j];
    small next = s->d - x*s->c[j][i], col[N], row[N];
    require(next != 0);
    for (int a = 0; a < n; a++) {
        col[a] = x*s->c[a][i];
        row[a] = s->c[j][a];
    }
    for (int a = 0; a < n; a++)
        for (int b = 0; b < n; b++)
            s->c[a][b] = quotient((wide)next*s->c[a][b] + (wide)col[a]*row[b], s->d);
    s->m.x[i][j] = -x;
    s->d = next;
}

static void swap_rows(State *s, int i, int j) {
    for (int k = 0; k < n; k++) {
        int x = s->m.x[i][k];
        s->m.x[i][k] = s->m.x[j][k];
        s->m.x[j][k] = x;
        small v = s->c[k][i];
        s->c[k][i] = s->c[k][j];
        s->c[k][j] = v;
    }
    /* Our d has arbitrary sign. Preserve it and permute inverse columns. */
}

static void climb(State *s) {
    for (;;) {
        small peak = mag(s->d);
        int i0 = -1, j0 = -1, k0 = -1, l0 = -1;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                small v = mag(s->d - s->m.x[i][j] * s->c[j][i]);
                if (v > peak) {
                    peak = v;
                    i0 = i;
                    j0 = j;
                }
            }
        if (i0 >= 0) {
            flip(s, i0, j0);
            continue;
        }
        /* Rank two determinant lemma. Keep the common denominator d. */
        wide top = (wide)peak*peak;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                int a = s->m.x[i][j];
                small first = s->d - a*s->c[j][i];
                for (int k = i; k < n; k++)
                    for (int l = (k == i ? j+1 : 0); l < n; l++) {
                        int b = s->m.x[k][l];
                        small second = s->d - b*s->c[l][k];
                        wide v = (wide)first*second - (wide)a*b*s->c[j][k]*s->c[l][i];
                        if (v < 0) v = -v;
                        if (v > top) {
                            top = v;
                            i0 = i;
                            j0 = j;
                            k0 = k;
                            l0 = l;
                        }
                    }
            }
        if (i0 < 0) return;
        if (s->d == s->m.x[i0][j0]*s->c[j0][i0]) {
            /* A singular intermediate step cannot be inverted. */
            s->m.x[i0][j0] *= -1;
            s->m.x[k0][l0] *= -1;
            require(initialize(s));
        } else {
            flip(s, i0, j0);
            flip(s, k0, l0);
        }
        require((wide)peak*mag(s->d) == top);
    }
}

/* Periodic autocorrelations on binary necklaces, quotiented by global sign. */
typedef struct { mask v; int corr[9]; } Word;

static int necklaces(int k, Word *list, int capacity) {
    mask all = (1u << k) - 1u;
    int count = 0;
    for (mask v = 0; v <= all; v++) {
        Word w = {.v = v};
        int first = 1;
        for (int j = 1; j <= k; j++) {
            mask z = ((v << j) & all) | (v >> (k-j));
            if (z < v || (all ^ z) < v) {
                first = 0;
                break;
            }
            if (j <= k/2) w.corr[j] = k - 2*weight(z ^ v);
        }
        if (first) {
            require(count < capacity);
            list[count++] = w;
        }
    }
    return count;
}

static int pair_seed(Matrix *seed, int goal) {
    int k = (n-1)/2;
    static Word w[4096];
    int count = necklaces(k, w, 4096);
    for (int a = 0; a < count; a++) {
        for (int b = a; b < count; b++) {
            int j = 1;
            for (; j <= k/2; j++) {
                int target = goal == 0 ? -4*(j%2) : goal;
                if (w[a].corr[j] + w[b].corr[j] != target) break;
            }
            if (j <= k/2) continue;
            for (int r = 0; r < k; r++)
                for (int c = 0; c < k; c++) {
                    int t = (k+c-r)%k;
                    seed->x[r][c] = bit(w[a].v, t);
                    seed->x[r][c+k] = bit(w[b].v, t);
                    seed->x[c+k][r] = -seed->x[r][c+k];
                    seed->x[c+k][r+k] = seed->x[r][c];
                }
            for (int r = 2*k; r < n; r++)
                for (int c = 0; c < n; c++) {
                    int v = r == 2*k || c < k || c == 2*k ? 1 : -1;
                    seed->x[r][c] = v;
                    seed->x[c][r] = v;
                }
            return 1;
        }
    }
    return 0;
}

/* Four complementary circulants with a Goethals-Seidel sign pattern. */
static void gs_seed(Matrix *seed) {
    int k = n/4;
    Word w[64];
    int count = necklaces(k, w, 64);
    static const int slot[4][4] = {
        {1,2,3,4}, {-2,1,4,-3}, {-3,-4,1,2}, {-4,3,-2,1}
    };
    for (int a = 0; a < count; a++)
        for (int b = a; b < count; b++)
            for (int c = b; c < count; c++)
                for (int d = c; d < count; d++) {
                    int j = 1;
                    for (; j <= k/2; j++)
                        if (w[a].corr[j] + w[b].corr[j] +
                            w[c].corr[j] + w[d].corr[j]) break;
                    if (j <= k/2) continue;
                    int idx[] = {a,b,c,d};
                    for (int r = 0; r < 4*k; r++)
                        for (int h = 0; h < 4*k; h++) {
                            int u = r/k, v = h/k;
                            int pos = u == v ? h-r : -r-h-1;
                            if (u != v && u && v) pos = -pos;
                            int block = slot[u][v];
                            seed->x[r][h] = (block < 0 ? -1 : 1) *
                                bit(w[idx[abs(block)-1]].v, (pos + 8*k)%k);
                        }
                    for (int r = 0; r < 4*k; r++)
                        for (int h = 0; h < r; h++) {
                            int dot = 0;
                            for (int l = 0; l < 4*k; l++)
                                dot += seed->x[r][l] * seed->x[h][l];
                            require(!dot);
                        }
                    return;
                }
    require(0);
}

static void trials(const Matrix *seed, int core, const char *method, int count) {
    for (int t = 0; t < count; t++) {
        State s = {.m = *seed};
        if (core < n)
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if (i >= core || j >= core) s.m.x[i][j] = sign();
        if (!initialize(&s)) {
            require(certify(&s.m) == 0);
            continue;
        }
        if (!t) consider(&s, method);
        unsigned i = random_word() % n;
        swap_rows(&s, (int)i, (int)((i+1) % n));
        if (t) {
            int changes = 1 + t % n;
            for (int h = 0; h < changes; h++) {
                int r = (int)(random_word() % n);
                int c = (int)(random_word() % n);
                if (s.d != s.m.x[r][c] * s.c[c][r]) flip(&s, r, c);
            }
        }
        climb(&s);
        consider(&s, method);
    }
}

/* Search for XX^T = X^TX = G at orders 19 and 23. R=G-(n-3)I.
 * Each candidate row x must match the diagonal of GR^h for h=1,2,3.
 * We first enumerate the sums in the twin classes of R. */
enum { GROUPS=11, LIMIT=4096 };
typedef struct { mask v; int y[GROUPS]; } Row;
static int groups, width[GROUPS], start[GROUPS], owner[N];
static int gram[N][N], moment[4][N][N];
static int length[GROUPS];
static Row pool[GROUPS][LIMIT];
static Row *selected[N];

static int target(int i, int j) {
    if (i == j) return n;
    if (i > j) return target(j, i);
    if (n == 19)
        return (i ? (i-1)/3 == (j-1)/3 : j < 7) ? 3 : -1;
    if (i >= 3) return (i-3)/4 == (j-3)/4 ? 3 : -1;
    if (j < 3) return 3;
    int q = (j-3)/4;
    return q < 3 && (j-3)%4 >= 2 && i != (q+1)%3 ? 3 : -1;
}

static void expand_row(const int *sum, Row row, int dest, int t) {
    if (t == groups) {
        require(length[dest] < LIMIT);
        pool[dest][length[dest]++] = row;
        return;
    }
    for (mask v = 0; v < (1u << width[t]); v++) {
        if (2*weight(v) - width[t] == sum[t]) {
            Row z = row;
            z.v |= v << start[t];
            expand_row(sum, z, dest, t+1);
        }
    }
}

static void profiles(int *sum, int t, int total) {
    if (t < groups) {
        for (int j = -width[t]; j <= width[t]; j += 2) {
            sum[t] = j;
            profiles(sum, t+1, total+j);
        }
        return;
    }
    if ((n-total)%4) return;
    Row row = {0};
    int a = 0, b = 0, c = 0;
    for (int i = 0; i < groups; i++) {
        for (int j = 0; j < groups; j++)
            row.y[i] += gram[start[i]][start[j]] * sum[j];
        a += row.y[i] * sum[i];
        b += row.y[i] * row.y[i] * width[i];
    }
    for (int i = 0; i < groups; i++)
        for (int j = 0; j < groups; j++)
            c += row.y[i] * row.y[j] * width[i] * width[j] * gram[start[i]][start[j]];
    for (int h = 0; h < groups; h++) {
        int s = start[h];
        if (a == moment[1][s][s] && b == moment[2][s][s] && c == moment[3][s][s])
            expand_row(sum, row, h, 0);
    }
}

/* Equal partial columns inside a twin class can still be permuted. */
static int extend(int i, mask tied) {
    if (i == n) return 1;
    int g = owner[i];
    for (int h = 0; h < length[g]; h++) {
        Row *row = &pool[g][h];
        mask x = row->v;
        if (tied & ~x & (x >> 1)) continue;
        int j = 0;
        for (; j < i; j++) {
            if (n - 2*weight(x ^ selected[j]->v) != gram[i][j]) break;
            int z = 0;
            for (int u = 0; u < groups; u++) {
                mask v = (x >> start[u]) & ((1u << width[u])-1u);
                z += (2*weight(v)-width[u]) * selected[j]->y[u];
            }
            if (z != moment[1][i][j]) break;
        }
        if (j == i) {
            selected[i] = row;
            if (extend(i+1, tied & ~(x ^ (x >> 1)))) return 1;
        }
    }
    return 0;
}

static void moment_seed(Matrix *m) {
    groups = 0;
    mask tied = 0;
    for (int s = 0; s < n; ) {
        int w = n == 19 ? (s ? 3 : 1) : (s < 3 ? 1 : s < 15 ? 2 : 4);
        require(groups < GROUPS && s+w <= n);
        start[groups] = s;
        width[groups] = w;
        length[groups] = 0;
        for (int j = s; j < s+w; j++) {
            owner[j] = groups;
            if (j > s) tied |= 1u << (j-1);
        }
        s += w;
        groups++;
    }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
            moment[0][i][j] = target(i,j);
            gram[i][j] = i == j ? 3 : target(i,j);
        }
    for (int t = 1; t <= 3; t++)
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                int v = 0;
                for (int k = 0; k < n; k++) v += moment[t-1][i][k] * gram[k][j];
                moment[t][i][j] = v;
            }
    int sum[GROUPS];
    profiles(sum, 0, 0);
    require(extend(0, tied));
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            m->x[i][j] = bit(selected[i]->v, j);
}

/* For orders 15 and 27, use a constrained decomposition of the
 * (k,k,k,k-1) Ehlich pattern. Encode the last k-1 rows by incidences. */
static mask choices[N][128], fixed[N];
static int size[N];

static int compatible(int k, int i) {
    if (i == 3*k) return 1;
    for (int h = 0; h < size[i]; h++) {
        mask x = choices[i][h];
        int j = 0;
        for (; j < i; j++)
            if (n - 2*weight(x ^ fixed[j]) != (i/k == j/k ? 3 : -1)) break;
        if (j == i) {
            fixed[i] = x;
            if (compatible(k, i+1)) return 1;
        }
    }
    return 0;
}

static int incidence(int k, mask z[3][7]) {
    mask max = 1u << k;
    for (int r = 0; r < k-1; r++) {
        mask y = k == 4 ? 0 : (63u ^ (1u << r)) << (3*k);
        for (int i = 0; i < 3*k; i++)
            if (z[i/k][i%k] & (1u << r)) y |= 1u << i;
        fixed[3*k+r] = y;
    }
    int base[3] = {0,2,3};
    if (k == 7) {
        base[0] = 3;
        base[2] = 6;
    }
    for (int i = 0; i < 3*k; i++) {
        int u = i/k, h = k == 4 ? (i%k == 3) : -(i%k < 2);
        size[i] = 0;
        for (mask a = 0; a < max; a++) if (weight(a) == base[(3-u)%3]+h)
            for (mask b = 0; b < max; b++) if (weight(b) == base[(4-u)%3]+h)
                for (mask c = 0; c < max; c++) if (weight(c) == base[(5-u)%3]+h) {
                    mask x = a | (b << k) | (c << (2*k)) | (z[u][i%k] << (3*k));
                    int j = 3*k;
                    while (j < n && n-2*weight(x ^ fixed[j]) == -1) j++;
                    if (j == n) {
                        require(size[i] < 128);
                        choices[i][size[i]++] = x;
                    }
                }
        if (!size[i]) return 0;
    }
    return compatible(k, 0);
}

static int split_edges(mask z[3][7]) {
    /* Fix the path 0,5,1,4,2,3 by symmetry within the path ansatz. */
    int path[6] = {0,5,1,4,2,3};
    z[0][0] = 1u << path[0];
    z[0][1] = 1u << path[5];
    for (int i = 0; i < 5; i++)
        z[0][2+i] = (1u << path[i]) | (1u << path[i+1]);
    mask edge[10];
    int m = 0;
    for (mask x = 1; x < 64; x++) if (weight(x) == 2) {
        int i = 2;
        while (i < 7 && z[0][i] != x) i++;
        if (i == 7) {
            require(m < 10);
            edge[m++] = x;
        }
    }
    require(m == 10);
    for (mask f = 0; f < 1024; f++) if (weight(f) == 5) {
        int ok = 1;
        for (int u = 1; u <= 2; u++) {
            int h = 2;
            for (int i = 0; i < 10; i++)
                if (((f >> i) & 1u) == (unsigned)(u-1)) z[u][h++] = edge[i];
            int single = 0;
            for (int j = 0; j < 6; j++) {
                int degree = 0;
                for (int a = 2; a < 7; a++) degree += (z[u][a] >> j) & 1u;
                if (degree == 1 && single < 2) z[u][single++] = 1u << j;
                else if (degree != 2) ok = 0;
            }
            if (single != 2) ok = 0;
        }
        if (ok && incidence(7, z)) return 1;
    }
    return 0;
}

static void incidence_seed(Matrix *m) {
    mask z[3][7] = {{0}};
    if (n == 15) {
        for (int u = 0; u < 3; u++)
            for (int j = 0; j < 4; j++) z[u][j] = 7u & ~(1u << j);
        require(incidence(4, z));
    } else {
        require(n == 27 && split_edges(z));
    }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            m->x[i][j] = bit(fixed[i], j);
}

/* Exact two-row replacement. With u_h = (C_hi,C_hj), a replacement
 * row s maps to sum_h s_h u_h. At a polygon vertex the signs come
 * from a supporting direction. Visit both sides of every event. */
typedef struct {
    wide top, alternative;
    int row[2][N];
} Pair;

static wide area(small a, small b, small c, small d) {
    return (wide)a*d - (wide)b*c;
}

static Pair optimize(const State *s, int i, int j) {
    Pair out = {0};
    for (int e = 0; e < n; e++) {
        small a = s->c[e][i], b = s->c[e][j];
        if (!a && !b) continue;
        for (int side = -1; side <= 1; side += 2) {
            int r[2][N] = {{0}};
            small p = 0, q = 0;
            for (int h = 0; h < n; h++) {
                small c = s->c[h][i], d = s->c[h][j];
                wide t = area(a,b,c,d);
                if (!t) t = side*((wide)a*c + (wide)b*d);
                r[0][h] = t < 0 ? -1 : 1;
                p += r[0][h]*c;
                q += r[0][h]*d;
            }
            wide v = 0;
            int dot_i = 0, dot_j = 0;
            for (int h = 0; h < n; h++) {
                wide t = area(p,q,s->c[h][i],s->c[h][j]);
                r[1][h] = t < 0 ? -1 : 1;
                v += r[1][h]*t;
                dot_i += r[0][h]*s->m.x[i][h];
                dot_j += r[0][h]*s->m.x[j][h];
            }
            if (v > out.top) out.top = v;
            if (v > out.alternative && abs(dot_i) < n && abs(dot_j) < n) {
                out.alternative = v;
                memcpy(out.row, r, sizeof r);
            }
        }
    }
    require(out.top >= (wide)4*s->d*s->d);
    return out;
}

static void transpose(Matrix *m) {
    for (int i = 0; i < n; i++)
        for (int j = 0; j < i; j++) {
            int t = m->x[i][j];
            m->x[i][j] = m->x[j][i];
            m->x[j][i] = t;
        }
}

static void replace_pair(State *s, int i, int j, const Pair *v) {
    small d = mag(s->d);
    memcpy(s->m.x[i], v->row[0], sizeof v->row[0]);
    memcpy(s->m.x[j], v->row[1], sizeof v->row[1]);
    require(initialize(s));
    require((wide)4*d*mag(s->d) == v->alternative);
}

static void escape(int count) {
    int returns = 0, changed = 0, gains = 0, kicks = 0;
    for (int t = 0; t < count; t++) {
        State s = {.m = best};
        if (t%2) transpose(&s.m);
        require(initialize(&s));
        /* Replace several disjoint pairs before allowing a return.
         * The schedule intentionally includes moves with lower scores. */
        int perm[N];
        for (int i = 0; i < n; i++) perm[i] = i;
        int moves = 1 + t%(n/2);
        for (int k = 0; k < 2*moves; k++) {
            int h = k + (int)(random_word() % (n-k));
            int temp = perm[k];
            perm[k] = perm[h];
            perm[h] = temp;
        }
        for (int k = 0; k < 2*moves; k += 2) {
            int i = perm[k], j = perm[k+1];
            Pair v = optimize(&s, i, j);
            if (v.alternative) {
                replace_pair(&s, i, j, &v);
                kicks++;
            }
        }
        for (int k = 0; k < t%8; k++) {
            int r = (int)(random_word() % n);
            int c = (int)(random_word() % n);
            if (s.d != s.m.x[r][c] * s.c[c][r]) flip(&s, r, c);
        }
        climb(&s);
        if (t%2) transpose(&s.m);
        if (mag(s.d) == record) returns++;
        if (memcmp(&s.m, &best, sizeof best)) changed++;
        if (mag(s.d) > record) gains++;
        consider(&s, "escape");
    }
    if (report)
        fprintf(stderr, "%d escapes=%d pair_changes=%d changed=%d ties=%d gains=%d\n",
                n, count, kicks, changed, returns, gains);
}

/* Exhaust every pair on both axes, restarting on improvement. */
static void polish(void) {
    int inspected = 0;
    for (int axis = 0; axis < 2; axis++) {
        State s = {.m = best};
        if (axis) transpose(&s.m);
        require(initialize(&s));
        for (int i = 0; i < n; i++) {
            for (int j = i+1; j < n; j++) {
                Pair v = optimize(&s, i, j);
                inspected++;
                if (v.top > (wide)4*s.d*s.d) {
                    require(v.alternative == v.top);
                    replace_pair(&s, i, j, &v);
                    climb(&s);
                    consider(&s, "two-row");
                    polish();
                    return;
                }
            }
        }
    }
    if (report) fprintf(stderr, "%d final_axis_pairs=%d\n", n, inspected);
}

static void run(int count) {
    Matrix seed = {0};
    record = 0;
    rng = 107u + n;
    gs_seed(&seed);
    trials(&seed, n/4*4, "Goethals-Seidel", count);
    if (n%2) {
        require(pair_seed(&seed, -2));
        trials(&seed, n-1, "Legendre", count);
        if (pair_seed(&seed, 2))
            trials(&seed, n-1, "D-optimal", count);
        if (n == 15 || n == 27) incidence_seed(&seed);
        else moment_seed(&seed);
        trials(&seed, n, "Gram", count);
    } else {
        require(pair_seed(&seed, 0));
        trials(&seed, n, "two-circulant", count);
    }
    escape(count);
    polish();
    require(record && certify(&best) == record);
    if (!archive) emit(&best, record);
}

int main(int argc, char **argv) {
    int orders[] = {15,19,22,23,27,34};
    int count = 32;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--log")) report = 1;
        else if (!strcmp(argv[i], "--archive")) archive = 1;
        else if (!strcmp(argv[i], "--deep")) count = 512;
        else {
            fputs("usage: search [--log] [--deep] [--archive]\n", stderr);
            return EXIT_FAILURE;
        }
    }
    for (int i = 0; i < 6; i++) {
        n = orders[i];
        run(count);
    }
    return fflush(stdout) == 0 ? 0 : EXIT_FAILURE;
}
