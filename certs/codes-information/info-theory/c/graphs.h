#ifndef ITC_GRAPHS_H
#define ITC_GRAPHS_H
#include "exact.h"

/* Zero-error capacity witnesses. The matrix test subtracts positive rank-one
   terms in Q(sqrt(5)) from the dual slack until every entry is zero. */
typedef struct { Q rational, root; } GrQuad;

static GrQuad gr_read(const Q *v, int k) {
    return (GrQuad){v[2*k], v[2*k + 1]};
}

static GrQuad gr_mul(GrQuad x, GrQuad y) {
    Q ac = mul(x.rational, y.rational);
    Q bd = mul(x.root, y.root);
    return (GrQuad){add(ac, mul(z(5), bd)),
                    add(mul(x.root, y.rational), mul(x.rational, y.root))};
}

static GrQuad gr_sub(GrQuad x, GrQuad y) {
    return (GrQuad){sub(x.rational, y.rational), sub(x.root, y.root)};
}

static bool gr_equal(GrQuad x, GrQuad y) {
    return eq(x.rational, y.rational) && eq(x.root, y.root);
}

static int gr_sign(GrQuad x) {
    int sa = cmp(x.rational, z(0)), sb = cmp(x.root, z(0));
    if (sa == 0) return sb;
    if (sb == 0 || sa == sb) return sa;
    Q a2 = mul(x.rational, x.rational);
    Q b2 = mul(x.root, x.root);
    return cmp(a2, mul(z(5), b2)) > 0 ? sa : sb;
}

static bool gr_dual(const char *name, const Q *v, int n) {
    bool exact = strcmp(name, "c5exact") == 0;
    CHECK((exact || strcmp(name, "c5outer") == 0) && n == 82);
    GrQuad zero = {z(0), z(0)}, one = {z(1), z(0)}, five = {z(5), z(0)};
    GrQuad t = gr_read(v, 0);
    CHECK(gr_sign(t) > 0);
    if (exact) {
        CHECK(gr_equal(gr_mul(t, t), five));
    } else {
        CHECK(eq(t.rational, q(559017, 250000)));
        for (int i = 1; i < n; i += 2) CHECK(eq(v[i], z(0)));
        CHECK(gr_sign(gr_sub(gr_mul(t, t), five)) > 0);
    }
    GrQuad residual[5][5], lower[5][5];
    int offset = 31;
    for (int i = 0; i < 5; ++i) {
        for (int j = 0; j < 5; ++j) {
            GrQuad x = gr_read(v, 1 + 5*i + j);
            int gap = (5 + i - j) % 5;
            if (gap == 0) CHECK(gr_equal(x, one));
            if (gap == 2 || gap == 3) CHECK(gr_equal(x, zero));
            residual[i][j] = gr_sub(gr_mul(t, x), one);
            lower[i][j] = j < i ? gr_read(v, offset++) : (j == i ? one : zero);
        }
    }
    int rank = 0;
    for (int k = 0; k < 5; ++k) {
        GrQuad d = gr_read(v, 26 + k);
        int sign = gr_sign(d);
        CHECK(sign >= 0);
        if (sign == 0) {
            for (int i = k + 1; i < 5; ++i) CHECK(gr_equal(lower[i][k], zero));
            continue;
        }
        ++rank;
        for (int i = k; i < 5; ++i) {
            GrQuad u = gr_mul(d, lower[i][k]);
            for (int j = k; j < 5; ++j)
                residual[i][j] = gr_sub(residual[i][j], gr_mul(u, lower[j][k]));
        }
    }
    CHECK(rank == (exact ? 2 : 4));
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            CHECK(gr_equal(residual[i][j], zero));
    return true;
}

static bool gr_edge(int i, int j, int order, int left) {
    if (left) return (i < left) != (j < left);
    return (i + 1) % order == j || (j + 1) % order == i;
}

/* Equal symbols and adjacent symbols are confusable. */
static bool gr_distinct(int i, int j) {
    return i != j && !gr_edge(i, j, 5, 0);
}

static bool gr_pentagon(const Q *words) {
    /* Enumerate subsets of the cycle to check both alpha and omega. */
    for (int mask = 1; mask < 32; ++mask) {
        int count = 0, edges = 0;
        for (int i = 0; i < 5; ++i) {
            if (!(mask & (1 << i))) continue;
            ++count;
            if (mask & (1 << ((i + 1) % 5))) ++edges;
        }
        if (count >= 3) CHECK(edges > 0 && 2*edges < count*(count-1));
    }
    int x[5];
    for (int i = 0; i < 5; ++i) {
        x[i] = integer(words[i], 0, 24);
        for (int j = 0; j < i; ++j)
            CHECK(gr_distinct(x[i] / 5, x[j] / 5) || gr_distinct(x[i] % 5, x[j] % 5));
    }
    return true;
}

static bool graphs(const char *kind, const char *name, const Q *v, int n) {
    if (strcmp(kind, "theta") == 0) return gr_dual(name, v, n);
    bool pentagon = strcmp(kind, "pentagon") == 0;
    if (!pentagon && strcmp(kind, "sandwich") != 0) return false;
    int order, left = 0;
    if (pentagon) {
        CHECK(strcmp(name, "c5") == 0);
        order = 5;
    } else if (strcmp(name, "c4") == 0) {
        order = 4;
    } else if (strcmp(name, "c6") == 0) {
        order = 6;
    } else if (strcmp(name, "k23") == 0) {
        order = 5;
        left = 2;
    } else if (strcmp(name, "k35") == 0) {
        order = 8;
        left = 3;
    } else {
        return false;
    }
    CHECK(n >= 2 && eq(v[0], z(order)));
    int alpha = integer(v[1], 1, order);
    CHECK(n == 2 + alpha + order + (pentagon ? 5 : 0));
    if (pentagon) CHECK(alpha == 2);
    int chosen[8], color[8], used = 0;
    for (int i = 0; i < alpha; ++i) {
        chosen[i] = integer(v[2+i], 0, order - 1);
        for (int j = 0; j < i; ++j) {
            CHECK(chosen[i] != chosen[j]);
            CHECK(!gr_edge(chosen[i], chosen[j], order, left));
        }
    }
    int cover = alpha + (pentagon ? 1 : 0);
    for (int i = 0; i < order; ++i) {
        color[i] = integer(v[2+alpha+i], 0, cover - 1);
        used |= 1 << color[i];
        for (int j = 0; j < i; ++j)
            CHECK(color[i] != color[j] || gr_edge(i, j, order, left));
    }
    CHECK(used == (1 << cover) - 1);
    return !pentagon || gr_pentagon(v + 2 + alpha + order);
}
#endif
