/* Exact CSS distance. stdin: n #X #Z, then X and Z rows, each length
 * followed by zero-based indices. Default: prove both minima, emit JSON.
 * X|Z cap [all] lists a bounded witness or, with all, all logical leaves
 * reached (a superset of all support-minimal logicals within the cap). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <time.h>
enum { MAXN = 192 };
typedef struct {
    uint64_t a, b, c;
} Bits;
static const Bits nil = {0, 0, 0};
static inline Bits bit(int i) {
    uint64_t x = UINT64_C(1) << (i & 63);
    return (Bits){i < 64 ? x : 0, (i >= 64 && i < 128) ? x : 0, i >= 128 ? x : 0};
}
static inline Bits plus(Bits x, Bits y) {
    return (Bits){x.a ^ y.a, x.b ^ y.b, x.c ^ y.c};
}
static inline Bits either(Bits x, Bits y) {
    return (Bits){x.a | y.a, x.b | y.b, x.c | y.c};
}
static inline Bits meet(Bits x, Bits y) {
    return (Bits){x.a & y.a, x.b & y.b, x.c & y.c};
}
static inline Bits minus(Bits x, Bits y) {
    return (Bits){x.a & ~y.a, x.b & ~y.b, x.c & ~y.c};
}
static inline int any(Bits x) {
    return (x.a | x.b | x.c) != 0;
}
static inline int wt(Bits x) {
    return __builtin_popcountll(x.a) + __builtin_popcountll(x.b) + __builtin_popcountll(x.c);
}
static inline int at(Bits x, int i) {
    return ((i < 64 ? x.a : (i < 128 ? x.b : x.c)) >> (i & 63)) & 1;
}
static inline int lead(Bits x) {
    return x.a   ? __builtin_ctzll(x.a)
           : x.b ? 64 + __builtin_ctzll(x.b)
                 : 128 + __builtin_ctzll(x.c);
}
static inline int take(Bits *x) {
    int i = lead(*x);
    *x = plus(*x, bit(i));
    return i;
}
static void die(const char *why) {
    fprintf(stderr, "%s\n", why);
    exit(2);
}
static void show(Bits x) {
    putchar('[');
    while (any(x)) {
        int i = take(&x);
        printf("%d%s", i, any(x) ? "," : "");
    }
    putchar(']');
}
typedef struct {
    Bits p[MAXN];
    int rank;
} Basis;
static Bits reduce(const Basis *b, Bits x) {
    while (any(x)) {
        int i = lead(x);
        if (!any(b->p[i]))
            break;
        x = plus(x, b->p[i]);
    }
    return x;
}
static int insert(Basis *b, Bits x) {
    x = reduce(b, x);
    if (!any(x))
        return 0;
    b->p[lead(x)] = x;
    ++b->rank;
    return 1;
}
typedef struct {
    Bits row[MAXN], col[MAXN];
    Basis span;
    int n, m, maxdeg;
} Matrix;
static void init(Matrix *h, int n, int m) {
    h->n = n;
    h->m = m;
    h->maxdeg = 0;
    memset(&h->span, 0, sizeof h->span);
    memset(h->col, 0, n * sizeof(Bits));
    for (int j = 0; j < m; ++j) {
        Bits r = h->row[j];
        insert(&h->span, r);
        while (any(r)) {
            int i = take(&r);
            h->col[i] = either(h->col[i], bit(j));
        }
    }
    for (int i = 0; i < n; i++)
        if (wt(h->col[i]) > h->maxdeg)
            h->maxdeg = wt(h->col[i]);
}
static int commutes(const Matrix *x, const Matrix *z) {
    for (int i = 0; i < x->m; i++) {
        Bits r = x->row[i], s = nil;
        while (any(r))
            s = plus(s, z->col[take(&r)]);
        if (any(s))
            return 0;
    }
    return 1;
}
/* Extend the stabilizer basis by a free-coordinate basis of ker(check)
 * built by back substitution, measuring the quotient dimension. */
static int quotient(const Matrix *check, const Matrix *own) {
    Basis b = own->span;
    for (int j = 0; j < check->n; j++)
        if (!any(check->span.p[j])) {
            Bits r = bit(j);
            for (int i = j - 1; i >= 0; i--)
                if (wt(meet(r, check->span.p[i])) & 1)
                    r = plus(r, bit(i));
            insert(&b, r);
        }
    return b.rank - own->span.rank;
}
typedef struct {
    const Matrix *h;
    const Basis *stab;
    Bits witness;
    uint64_t visits, degree, packing, trivial, found;
    int all;
} Walk;
/* A minimum logical has no proper nonempty zero-syndrome subset: that
 * subset is logical or can be subtracted. Each odd check needs at least
 * one further qubit. Branch by its FIRST remaining selected qubit,
 * forbidding earlier siblings. Disjoint odd checks need distinct qubits. */
static int visit(Walk *a, Bits used, Bits banned, Bits syn, int left) {
    a->visits++;
    if (!any(syn)) {
        if (!any(reduce(a->stab, used))) {
            a->trivial++;
            return 0;
        }
        a->found++;
        a->witness = used;
        if (a->all) {
            show(used);
            putchar('\n');
            return 0;
        }
        return 1;
    }
    const Matrix *h = a->h;
    if (wt(syn) > left * h->maxdeg) {
        a->degree++;
        return 0;
    }
    Bits choices = nil, packed = nil, scan = syn;
    int best = MAXN + 1, need = 0;
    while (any(scan)) {
        int j = take(&scan);
        Bits avail = minus(h->row[j], banned);
        int size = wt(avail);
        if (!size) {
            a->packing++;
            return 0;
        }
        if (size < best) {
            best = size;
            choices = avail;
        }
        if (!any(meet(avail, packed))) {
            if (++need > left) {
                a->packing++;
                return 0;
            }
            packed = either(packed, avail);
        }
    }
    while (any(choices)) {
        int i = take(&choices);
        Bits e = bit(i);
        banned = either(banned, e);
        Bits next = plus(syn, h->col[i]);
        if (left == 1 && any(next))
            continue;
        if (visit(a, plus(used, e), banned, next, left - 1))
            return 1;
    }
    return 0;
}
static int bounded(Walk *a, int cap) {
    Bits banned = nil;
    for (int i = 0; i < a->h->n; i++) {
        Bits e = bit(i);
        banned = either(banned, e);
        if (visit(a, e, banned, a->h->col[i], cap - 1))
            return 1;
    }
    return 0;
}
#ifndef CSS_LIBRARY
static int getint(int lo, int hi) {
    int i;
    if (scanf("%d", &i) != 1 || i < lo || i > hi)
        die("bad matrix input");
    return i;
}
static void read_matrix(Matrix *h, int n, int m, int *w) {
    for (int j = 0; j < m; j++) {
        int s = getint(1, n);
        if (s > *w)
            *w = s;
        Bits r = nil;
        for (int l = 0; l < s; l++) {
            int i = getint(0, n - 1);
            if (at(r, i))
                die("repeated qubit");
            r = plus(r, bit(i));
        }
        h->row[j] = r;
    }
    init(h, n, m);
}
static int certify(const Matrix *own, const Matrix *h, char side) {
    double start = (double)clock();
    printf(",\"%c_search\":[", side);
    for (int d = 1; d <= h->n; ++d) {
        Walk a = {.h = h, .stab = &own->span};
        int hit = bounded(&a, d);
        printf("%s{\"cap\":%d,\"visits\":%" PRIu64 ",\"degree\":%" PRIu64 ",\"packing\":%" PRIu64
               ",\"stabilizer_leaves\":%" PRIu64 ",\"hit\":%s}",
               d > 1 ? "," : "", d, a.visits, a.degree, a.packing, a.trivial,
               hit ? "true" : "false");
        if (hit) {
            if (wt(a.witness) != d)
                die("inconsistent ladder");
            printf("],\"d%c\":%d,\"L%c\":", side == 'X' ? 'x' : 'z', d, side);
            show(a.witness);
            printf(",\"%c_cpu_seconds\":%.6f", side, ((double)clock() - start) / CLOCKS_PER_SEC);
            return d;
        }
    }
    die("empty quotient");
    return 0;
}
int main(int argc, char **argv) {
    int n = getint(1, MAXN), mx = getint(0, MAXN), mz = getint(0, MAXN), w = 0, q = 0;
    Matrix x, z;
    read_matrix(&x, n, mx, &w);
    read_matrix(&z, n, mz, &w);
    char tail;
    if (scanf(" %c", &tail) == 1)
        die("trailing data");
    if (!commutes(&x, &z))
        die("noncommuting CSS checks");
    int k = n - x.span.rank - z.span.rank;
    if (k < 1 || quotient(&x, &z) != k || quotient(&z, &x) != k)
        die("invalid logical dimension");
    for (int i = 0; i < n; i++) {
        int t = wt(x.col[i]) + wt(z.col[i]);
        if (t > q)
            q = t;
    }
    if (argc == 1) {
        printf("{\"n\":%d,\"k\":%d,\"w\":%d,\"q\":%d,\"rank_x\":%d,\"rank_z\":%d", n, k, w, q,
               x.span.rank, z.span.rank);
        int dx = certify(&x, &z, 'X'), dz = certify(&z, &x, 'Z');
        printf(",\"d\":%d}\n", dx < dz ? dx : dz);
        return 0;
    }
    if ((argc != 3 && argc != 4) || (strcmp(argv[1], "X") && strcmp(argv[1], "Z")) ||
        (argc == 4 && strcmp(argv[3], "all")))
        die("usage: [X|Z cap [all]]");
    int cap = atoi(argv[2]);
    if (cap < 1 || cap > n)
        die("invalid cap");
    int side = *argv[1] == 'X';
    Walk a = {.h = side ? &z : &x, .stab = side ? &x.span : &z.span, .all = argc == 4};
    if (bounded(&a, cap)) {
        show(a.witness);
        putchar('\n');
    }
    return 0;
}
#endif
