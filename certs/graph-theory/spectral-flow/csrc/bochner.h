#ifndef SPECTRAL_BOCHNER_H
#define SPECTRAL_BOCHNER_H

/* Sparse sums c sqrt(k), with distinct squarefree positive k. */
typedef struct { int k; Q c; } Term;

static void bc_accumulate(Term *a, int *count, Q weight, Q factor) {
    if (factor.n == 0) return;
    int k = (int)(weight.n * weight.d), scale = 1;
    for (int f = 2; f*f <= k; ++f)
        while (k % (f*f) == 0) {
            k /= f*f;
            scale *= f;
        }
    Q c = mul(factor, q(scale, weight.d));
    int i = 0;
    while (i < *count && a[i].k < k) ++i;
    if (i < *count && a[i].k == k) {
        a[i].c = add(a[i].c, c);
        if (a[i].c.n == 0) {
            --*count;
            for (int j = i; j < *count; ++j) a[j] = a[j+1];
        }
    } else {
        require(*count < MAXV, "radical capacity");
        for (int j = *count; j > i; --j) a[j] = a[j-1];
        a[i] = (Term){k,c};
        ++*count;
    }
}

static void bc_check(const Term *a, int count) {
    require(read_int() == count, "radical count");
    for (int i = 0; i < count; ++i)
        require(read_int() == a[i].k && eq(read_q(),a[i].c), "radical term");
}

static void verify_bochner(int a, int n, int b) {
    require(a >= 0 && a <= MAXV && n > 0 && n <= MAXV && b >= 0 && b <= MAXV,
            "incidence dimensions");
    Q w[3*MAXV], *d = w+a;
    for (int i = 0; i < a+n+b; ++i) {
        w[i] = read_q();
        require(w[i].n > 0 && w[i].n <= 32 && w[i].d <= 32, "cell weight");
    }
    int down[MAXV][MAXV], up[MAXV][MAXV];
    for (int k = 0; k < a; ++k)
        for (int i = 0; i < n; ++i) {
            int x = read_int();
            require(x >= -1 && x <= 1, "lower incidence");
            down[k][i] = x;
        }
    for (int i = 0; i < n; ++i)
        for (int k = 0; k < b; ++k) {
            int x = read_int();
            require(x >= -1 && x <= 1, "upper incidence");
            up[i][k] = x;
        }
    for (int j = 0; j < a; ++j)
        for (int k = 0; k < b; ++k) {
            int total = 0;
            for (int i = 0; i < n; ++i) total += down[j][i] * up[i][k];
            require(total == 0, "boundary squared");
        }
    for (int i = 0; i < n; ++i) {
        Term degree[MAXV], curvature[MAXV];
        int nd = 0, nc = 0;
        for (int j = 0; j < n; ++j) {
            Q v = qi(0), product = mul(d[i], d[j]);
            for (int k = 0; k < a; ++k)
                v = add(v, mul(qi(down[k][i]*down[k][j]), w[k]));
            v = divide(v, product);
            for (int k = 0; k < b; ++k)
                v = add(v, divide(qi(up[i][k]*up[j][k]), w[a+n+k]));
            require(eq(read_q(), v), "weighted Laplacian");
            if (j == i) {
                bc_accumulate(curvature, &nc, qi(1), mul(product, v));
            } else {
                if (v.n < 0) v = neg(v);
                bc_accumulate(degree, &nd, product, v);
                bc_accumulate(curvature, &nc, product, neg(mul(d[i], v)));
            }
        }
        bc_check(degree, nd);
        bc_check(curvature, nc);
    }
}
#endif
