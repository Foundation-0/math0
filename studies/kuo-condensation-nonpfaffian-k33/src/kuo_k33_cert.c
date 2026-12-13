/* Fixed-input replay. The file under test never supplies expected values. */
#include <float.h>
#include <limits.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

__extension__ typedef __int128 Z;
enum { CAP = 20, SEEDS = 16, BYTES = 32768 };
typedef struct { int n; Z a[CAP][CAP]; } Matrix;
typedef struct { int signs, holes, graphs, inputs, killed, classes; } Stats;

static void require(bool ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "verification failed: %s\n", why);
        exit(EXIT_FAILURE);
    }
}

static Z add(Z a, Z b) {
    Z z;
    require(!__builtin_add_overflow(a, b, &z), "addition overflow");
    return z;
}
static Z sub(Z a, Z b) {
    Z z;
    require(!__builtin_sub_overflow(a, b, &z), "subtraction overflow");
    return z;
}
static Z mul(Z a, Z b) {
    Z z;
    require(!__builtin_mul_overflow(a, b, &z), "multiplication overflow");
    return z;
}
static Z magnitude(Z x) { return x < 0 ? sub(0, x) : x; }
static Z quotient(Z a, Z b) {
    if (b == -1) return sub(0, a);
    require(b != 0 && a % b == 0, "inexact division");
    return a / b;
}

/* Bareiss elimination with a nonzero pivot in the active column. */
static Z det(const Matrix *input) {
    Matrix m = *input;
    Z previous = 1, sign = 1;
    for (int k = 0; k < m.n; ++k) {
        int p = k;
        while (p < m.n && !m.a[p][k]) ++p;
        if (p == m.n) return 0;
        if (p != k) {
            for (int j = k; j < m.n; ++j) {
                Z tmp = m.a[k][j];
                m.a[k][j] = m.a[p][j];
                m.a[p][j] = tmp;
            }
            sign = sub(0, sign);
        }
        Z pivot = m.a[k][k];
        for (int i = k+1; i < m.n; ++i)
            for (int j = k+1; j < m.n; ++j)
                m.a[i][j] = quotient(sub(mul(pivot, m.a[i][j]),
                                          mul(m.a[i][k], m.a[k][j])), previous);
        previous = pivot;
    }
    return mul(sign, previous);
}

/* Branch on the remaining row of minimum degree. */
static Z enumerate(const unsigned *adj, unsigned rows, unsigned cols) {
    if (!rows) return 1;
    unsigned chosen = 0, options = 0;
    int best = CAP+1;
    for (unsigned r = rows; r; r &= r-1) {
        unsigned available = adj[__builtin_ctz(r)] & cols;
        int degree = __builtin_popcount(available);
        if (degree < best) {
            best = degree;
            options = available;
            chosen = r & (0u-r);
        }
    }
    Z total = 0;
    for (; options; options &= options-1)
        total = add(total, enumerate(adj, rows ^ chosen, cols ^ (options & (0u-options))));
    return total;
}
static Z permanent(const Matrix *m) {
    unsigned adj[CAP] = {0};
    for (int i = 0; i < m->n; ++i)
        for (int j = 0; j < m->n; ++j)
            if (m->a[i][j]) adj[i] |= 1u << j;
    unsigned all = (1u << m->n)-1;
    return enumerate(adj, all, all);
}

/* Canonical JSON, one section per line. Track the numeric tokens used for
   mutation separately from punctuation and digits in the key names. */
typedef struct {
    char buf[BYTES];
    size_t used, offsets[16][10];
    int fields, count[16];
} Output;

static void put(Output *o, const char *s) {
    size_t len = strlen(s);
    require(len < BYTES-o->used, "certificate size");
    memcpy(o->buf+o->used, s, len+1);
    o->used += len;
}
static void field(Output *o, const char *key) {
    put(o, o->used ? "],\n\"" : "{\n\"");
    put(o, key);
    put(o, "\":[");
    require(o->fields < 16, "section count");
    ++o->fields;
}
static void number(Output *o, Z x) {
    char s[32];
    require(x >= LLONG_MIN && x <= LLONG_MAX, "serialization range");
    int n = snprintf(s, sizeof s, "%lld", (long long)x);
    require(n > 0 && (size_t)n < sizeof s, "integer formatting");
    if (o->buf[o->used-1] != '[') put(o, ",");
    put(o, s);
    int f = o->fields-1;
    if (o->count[f] < 10) o->offsets[f][o->count[f]++] = o->used-1;
}
static void numbers(Output *o, const Z *a, int n) {
    for (int i = 0; i < n; ++i) number(o, a[i]);
}
static void start_row(Output *o) {
    put(o, o->buf[o->used-1] == '[' ? "[" : ",[");
}

static void sign_matrix(Matrix *m, int mask, int hole) {
    for (int k = 0; k < 9; ++k)
        m->a[k/3][k%3] = k == hole ? 0 : (mask & (1 << k)) ? -1 : 1;
}

static void obstruction(Output *o, Stats *stats) {
    Matrix m = {.n = 3};
    sign_matrix(&m, 0, -1);
    Z perm = permanent(&m), bound = 0, hist[3] = {0};
    field(o, "signings");
    for (int mask = 0; mask < (1 << 9); ++mask) {
        sign_matrix(&m, mask, -1);
        Z d = det(&m);
        require(d % 4 == 0 && magnitude(d) < perm, "K33 obstruction");
        if (magnitude(d) > bound) bound = magnitude(d);
        int bin = (d > 0) - (d < 0) + 1;
        hist[bin] = add(hist[bin], 1);
        number(o, d);
        ++stats->signs;
    }
    require(hist[0] == hist[2] && bound == 4 && perm == 6, "sharpness");
    field(o, "histogram");
    number(o, perm);
    number(o, bound);
    numbers(o, hist, 3);
    field(o, "deletions");
    for (int k = 0; k < 9; ++k) {
        sign_matrix(&m, 0, k);
        Z count = permanent(&m);
        int mask = 0;
        while (mask < (1 << 9)) {
            sign_matrix(&m, mask, k);
            if (det(&m) == count) break;
            ++mask;
        }
        require(count == 4 && mask < (1 << 9), "deletion signing");
        start_row(o);
        numbers(o, (Z[]){k, mask, count, det(&m)}, 4);
        put(o, "]");
        ++stats->holes;
    }
}

/* Bits of a deletion mask refer to a,b,c,d in cyclic order. */
static Z kuo(Output *o, Stats *stats, const Matrix *g, int a, int b, int c, int d) {
    const unsigned masks[] = {0, 15, 3, 12, 9, 6};
    Z count[6];
    require(a != c && b != d && a >= 0 && b >= 0 && c >= 0 && d >= 0 &&
            a < g->n && b < g->n && c < g->n && d < g->n,
            "boundary vertices");
    for (int t = 0; t < 6; ++t) {
        unsigned mask = masks[t];
        Matrix m = {0};
        for (int i = 0; i < g->n; ++i) {
            if ((i == a && (mask & 1)) || (i == c && (mask & 4))) continue;
            int col = 0;
            for (int j = 0; j < g->n; ++j) {
                if ((j == b && (mask & 2)) || (j == d && (mask & 8))) continue;
                m.a[m.n][col++] = g->a[i][j];
            }
            ++m.n;
        }
        count[t] = permanent(&m);
        Z signed_count = det(&m);
        require(count[t] == magnitude(signed_count), "Kasteleyn count");
        number(o, count[t]);
        number(o, signed_count);
    }
    require(mul(count[0],count[1]) == add(mul(count[2],count[3]),mul(count[4],count[5])),
            "Kuo identity");
    ++stats->graphs;
    put(o, "]");
    return count[0];
}

static void cycles(Output *o, Stats *stats) {
    field(o, "cycles");
    for (int m = 2; m <= 6; ++m) {
        Matrix g = {.n = m};
        for (int j = 0; j < m; ++j)
            g.a[j][j] = g.a[(j+1)%m][j] = 1;
        Z plain = det(&g);
        require(plain == (m%2 ? 2 : 0), "cycle parity");
        if (m%2 == 0) g.a[0][m-1] = -1;
        start_row(o);
        number(o, 2*m);
        number(o, plain);
        require(kuo(o, stats, &g, 0, 0, 1, 1) == 2, "cycle matchings");
    }
}

static void lattice(Output *o, Stats *stats, int w, int h, bool diamond) {
    /* Construct contiguous rows, widening toward the equator. The top and
       bottom endpoints are respectively first and last in each color. */
    int id[8][8] = {{0}}, size[2] = {0};
    int offset = diamond ? h/2-1 : 0;
    Matrix g = {0};
    for (int y = 0; y < h; ++y) {
        int inset = diamond ? (y < h/2 ? offset-y : y-h/2) : 0;
        for (int x = inset; x < w-inset; ++x) {
            int color = (x+y+offset)%2;
            require(size[color] < CAP, "matrix size");
            int here = size[color]++;
            id[y][x] = here+1;
            for (int up = 0; up <= 1; ++up) {
                int i = x-1+up, j = y-up;
                if (i < 0 || j < 0 || !id[j][i]) continue;
                int there = id[j][i]-1;
                g.a[color ? there : here][color ? here : there] = up && x%2 ? -1 : 1;
            }
        }
    }
    require(size[0] == size[1], "color balance");
    g.n = size[0];
    start_row(o);
    number(o, w);
    number(o, h);
    Z count = kuo(o, stats, &g, 0, id[0][w-offset-1]-1, g.n-1, id[h-1][offset]-1);
    if (diamond) {
        Z formula = 1;
        for (int i = 1; i <= h/2; ++i) formula = mul(formula, 1 << i);
        require(count == formula, "diamond formula");
    } else if (w == 4 && h == 4) require(count == 36, "square count");
}

static Z block(const Matrix *m, int i, int j, int n) {
    Matrix b = {.n = n};
    for (int x = 0; x < n; ++x)
        for (int y = 0; y < n; ++y) b.a[x][y] = m->a[i+x][j+y];
    return det(&b);
}

static void dodgson(Output *o, const Matrix *m) {
    int k = m->n-1;
    Z d = det(m), center = block(m, 1, 1, k-1);
    Z nw = block(m, 0, 0, k), se = block(m, 1, 1, k);
    Z ne = block(m, 0, 1, k), sw = block(m, 1, 0, k);
    require(mul(d, center) == sub(mul(nw, se), mul(ne, sw)), "Dodgson identity");
    numbers(o, (Z[]){d, center, nw, se, ne, sw}, 6);
}

/* Pair the last live vertex with each possible partner, in order. */
static Z pf(const Matrix *s, unsigned live) {
    if (!live) return 1;
    int last = s->n-1;
    while (!(live & (1u << last))) --last;
    live ^= 1u << last;
    Z total = 0;
    bool minus = false;
    for (int i = 0; i < last; ++i) {
        if (!(live & (1u << i))) continue;
        Z term = mul(s->a[i][last], pf(s, live ^ (1u << i)));
        total = minus ? sub(total, term) : add(total, term);
        minus = !minus;
    }
    return total;
}

static void algebra(Output *o, Stats *stats) {
    const char *keys[] = {"dj3", "dj4", "pf4", "pf6", "plucker"};
    for (int task = 0; task < 5; ++task) {
        field(o, keys[task]);
        for (int seed = 0; seed < SEEDS; ++seed) {
            int state = seed;
            Z data[16];
            for (int k = 0; k < 16; ++k) {
                state = (109*state+89)%1021;
                data[k] = state%19-9;
            }
            start_row(o);
            if (task < 2) {
                Matrix m = {.n = task+3};
                for (int k = 0; k < m.n*m.n; ++k) m.a[k/m.n][k%m.n] = data[k];
                dodgson(o, &m);
            } else {
                Matrix s = {.n = 6};
                int k = 0;
                for (int i = 0; i < s.n; ++i)
                    for (int j = i+1; j < s.n; ++j) {
                        s.a[i][j] = data[k++];
                        s.a[j][i] = sub(0, s.a[i][j]);
                    }
                if (task == 4) {
                    const unsigned gone[] = {0, 15, 3, 12, 5, 10, 9, 6};
                    Z p[8];
                    for (int i = 0; i < 8; ++i) p[i] = pf(&s, 63 ^ gone[i]);
                    require(mul(p[0],p[1]) == add(sub(mul(p[2],p[3]),mul(p[4],p[5])),
                                                   mul(p[6],p[7])), "Plucker identity");
                    numbers(o, p, 8);
                    ++stats->inputs;
                } else {
                    s.n = task == 2 ? 4 : 6;
                    Z p = pf(&s, (1u << s.n)-1), d = det(&s);
                    require(mul(p,p) == d, "Pfaffian square");
                    numbers(o, (Z[]){p, d}, 2);
                }
            }
            put(o, "]");
        }
    }
}

static void negative_control(Output *o) {
    _Static_assert(FLT_RADIX == 2 && DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024,
                   "binary64 required");
    Z n = (Z)1 << 54;
    Matrix m = {.n = 3, .a = {{add(n, 2),0,n},{0,1,0},{1,0,1}}};
    field(o, "rounding");
    number(o, n);
    dodgson(o, &m);
    volatile double nw = (double)block(&m, 0, 0, 2), ne = (double)block(&m, 0, 1, 2);
    volatile double se = (double)block(&m, 1, 1, 2), sw = (double)block(&m, 1, 0, 2);
    volatile double diff = nw*se-ne*sw;
    require(det(&m) == 2 && diff == 0, "binary64 control");
    number(o, (Z)diff);
}

static bool accepts(const Output *o, const char *bytes, size_t n) {
    return n == o->used && memcmp(bytes, o->buf, n) == 0;
}
static void mutations(const Output *o, Stats *stats) {
    char forged[BYTES];
    memcpy(forged, o->buf, o->used);
    require(accepts(o, forged, o->used), "positive control");
    for (int f = 0; f < o->fields; ++f) {
        if (o->count[f] < 10) continue;
        ++stats->classes;
        for (int i = 0; i < o->count[f]; ++i) {
            size_t pos = o->offsets[f][i];
            char c = forged[pos];
            require(c >= '0' && c <= '9', "mutation offset");
            forged[pos] = c == '9' ? '8' : (char)(c+1);
            require(!accepts(o, forged, o->used), "accepted mutant");
            forged[pos] = c;
            ++stats->killed;
        }
    }
    require(stats->classes >= 8 && stats->killed >= 80, "mutation coverage");
}

static Stats replay(Output *o) {
    Stats stats = {0};
    *o = (Output){0};
    obstruction(o, &stats);
    cycles(o, &stats);
    field(o, "grids");
    lattice(o, &stats, 2, 2, false);
    lattice(o, &stats, 4, 2, false);
    lattice(o, &stats, 4, 4, false);
    field(o, "diamonds");
    for (int n = 1; n <= 4; ++n) lattice(o, &stats, 2*n, 2*n, true);
    algebra(o, &stats);
    negative_control(o);
    put(o, "]\n}\n");
    mutations(o, &stats);
    return stats;
}

int main(int argc, char **argv) {
    Output o;
    Stats s = replay(&o);
    if (argc == 2 && !strcmp(argv[1], "--emit")) {
        require(fwrite(o.buf, 1, o.used, stdout) == o.used, "output");
        return 0;
    }
    bool bench = argc == 2 && !strcmp(argv[1], "--bench");
    require(argc == 1 || bench, "expected --emit, --bench or no arguments");
    FILE *in = fopen("certificate.json", "rb");
    require(in != NULL, "open certificate");
    char bytes[BYTES];
    size_t n = fread(bytes, 1, sizeof bytes, in);
    require(!ferror(in) && feof(in) && !fclose(in), "read certificate");
    require(accepts(&o, bytes, n), "certificate mismatch");
    if (bench) {
        int runs = 0;
        clock_t start = clock(), stop;
        require(start != (clock_t)-1, "clock");
        do {
            s = replay(&o);
            require(accepts(&o, bytes, n), "benchmark replay");
            ++runs;
            stop = clock();
            require(stop >= start, "clock");
        } while (stop-start < CLOCKS_PER_SEC);
        fprintf(stderr, "%lld complete certificate checks/s (%d runs)\n",
                (long long)runs*CLOCKS_PER_SEC/(stop-start), runs);
    }
    printf("verified %d signings, %d deletions, %d graphs, %d algebra inputs, "
           "%d rejected in %d classes\n",
           s.signs, s.holes, s.graphs, s.inputs, s.killed, s.classes);
    return 0;
}
