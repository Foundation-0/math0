/* Independent integer derivation for the ten fixed tableaux. All arrays and
   bounds are internal. A, b, c have common denominator d. Use z = d*t for
   integral stability coefficients and scale the k-th defect by k!. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 4, DEG = 8 };
typedef int64_t Z;
typedef Z Matrix[N][N];

struct method {
    const char *name;
    int n, d, order, a_stable, l_stable, algebraic;
    Matrix a;
    Z b[N], c[N];
};

static const struct method catalogue[] = {
    {"euler", 1, 1, 1, 0, 0, 0, {{0}}, {1}, {0}},
    {"midpoint", 2, 2, 2, 0, 0, 0, {{0}, {1}}, {0,2}, {0,1}},
    {"heun", 2, 2, 2, 0, 0, 0, {{0}, {2}}, {1,1}, {0,2}},
    {"rk4", 4, 6, 4, 0, 0, 0, {{0}, {3}, {0,3}, {0,0,6}},
        {1,2,2,1}, {0,3,3,6}},
    {"backward_euler", 1, 1, 1, 1, 1, 1, {{1}}, {1}, {1}},
    {"gauss1", 1, 2, 2, 1, 0, 1, {{1}}, {2}, {1}},
    {"trapezoidal", 2, 2, 2, 1, 0, 0, {{0}, {1,1}}, {1,1}, {0,2}},
    {"radau2", 2, 12, 3, 1, 1, 1, {{5,-1}, {9,3}}, {9,3}, {4,12}},
    {"lobatto_iiic2", 2, 2, 2, 1, 1, 1, {{1,-1}, {1,1}}, {1,1}, {0,2}},
    {"lobatto_iiic3", 3, 12, 4, 1, 1, 1, {{2,-4,2}, {2,5,-1}, {2,8,2}},
        {2,8,2}, {0,6,12}}
};

static void require(int ok, const char *message)
{
    if (!ok) {
        fprintf(stderr, "certificate failure: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static void moments(const struct method *m, Z out[8])
{
    const int n = m->n;
    for (int i = 0; i < n; ++i) {
        Z b = m->b[i], c = m->c[i], row = 0;
        out[0] += b;
        out[1] += b*c;
        out[2] += b*c*c;
        out[4] += b*c*c*c;
        for (int j = 0; j < n; ++j) {
            Z a = m->a[i][j], x = m->c[j];
            row += a;
            out[3] += b*a*x;
            out[5] += b*c*a*x;
            out[6] += b*a*x*x;
            for (int k = 0; k < n; ++k)
                out[7] += b*a*m->a[j][k]*m->c[k];
        }
        require(row == c, "row sum");
    }
    const int weight[] = {1,2,3,6,4,8,12,24};
    const int degree[] = {1,2,3,3,4,4,4,4};
    int order = 4;
    for (int i = 0; i < 8; ++i) {
        Z scale = 1;
        for (int j = 0; j < degree[i]; ++j)
            scale *= m->d;
        if (weight[i]*out[i] != scale) {
            order = degree[i] - 1;
            break;
        }
    }
    require(order == m->order, "tree order");
}

/* Newton identities on traces give det(I - t*d*A). Recover P from the
   first n coefficients of R = 1 + sum_{j>=1} t^j (db)^T(dA)^(j-1)1. */
static void polynomials(const struct method *m, Z *p, Z *q)
{
    Z trace[N+1] = {0}, series[N+1] = {1};
    Matrix power = {{0}};
    int n = m->n;
    for (int i = 0; i < n; ++i)
        power[i][i] = 1;
    p[0] = q[0] = 1;
    for (int k = 1; k <= n; ++k) {
        Matrix next = {{0}};
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                series[k] += m->b[i]*power[i][j];
                for (int r = 0; r < n; ++r)
                    next[i][j] += power[i][r]*m->a[r][j];
            }
            trace[k] += next[i][i];
        }
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                power[i][j] = next[i][j];
        for (int j = 1; j <= k; ++j)
            q[k] -= q[k-j]*trace[j];
        require(q[k] % k == 0, "nonintegral determinant coefficient");
        q[k] /= k;
        for (int j = 0; j <= k; ++j)
            p[k] += series[j]*q[k-j];
    }
}

static int degree(const Z *a)
{
    int k = N;
    while (k && !a[k])
        --k;
    return k;
}

static Z minor(Matrix a, unsigned rows, unsigned cols)
{
    if (!rows)
        return 1;
    unsigned i = 0;
    while (!(rows & (1u << i)))
        ++i;
    Z total = 0, sign = 1;
    for (int j = 0; j < N; ++j) {
        if (cols & (1u << j)) {
            total += sign * a[i][j] * minor(a, rows ^ (1u << i), cols ^ (1u << j));
            sign = -sign;
        }
    }
    return total;
}

static int algebraic(const struct method *m)
{
    Matrix a = {{0}};
    for (int i = 0; i < m->n; ++i) {
        require(m->b[i] >= 0, "negative weight");
        for (int j = 0; j < m->n; ++j)
            a[i][j] = m->b[i]*m->a[i][j] + m->b[j]*m->a[j][i] - m->b[i]*m->b[j];
    }
    int psd = 1;
    for (unsigned mask = 1; mask < (1u << m->n); ++mask)
        if (minor(a, mask, mask) < 0)
            psd = 0;
    return psd;
}

/* Real and imaginary parts of f(i*y), squared separately. */
static void add_norm(Z *e, const Z *f, Z sign)
{
    for (int i = 0; i <= N; ++i)
        for (int j = i % 2; j <= N; j += 2) {
            Z term = sign*f[i]*f[j];
            e[(i+j)/2] += (i/2 + j/2) % 2 ? -term : term;
        }
}

static int a_stable(const Z *q, int dq, int dp, const Z *e)
{
    /* For Q(-s) up to degree three, positive coefficients suffice except
       for the cubic inequality a2*a1 > a3*a0 (ascending coefficients). */
    require(dq <= 3, "unsupported pole degree");
    for (int k = 0; k <= dq; ++k)
        require((k % 2 ? -q[k] : q[k]) > 0, "pole coefficient");
    if (dq == 3)
        require(q[1]*q[2] < q[0]*q[3], "cubic pole test");
    int positive = 1;
    for (int i = 0; i <= N; ++i)
        if (e[i] < 0)
            positive = 0;
    if (positive)
        return dp <= dq;
    /* t=4 is outside the stability interval of every explicit entry. */
    Z value = 0;
    for (int i = N; i >= 0; --i)
        value = value*16 + e[i];
    require(value < 0, "inconclusive imaginary axis test");
    return 0;
}

static void array(const char *name, const Z *v, int count)
{
    printf(",\"%s\":[", name);
    for (int i = 0; i < count; ++i)
        printf("%s%" PRId64, i ? "," : "", v[i]);
    putchar(']');
}

static void verify(const struct method *m)
{
    Z trees[8] = {0}, p[N+1] = {0}, q[N+1] = {0}, e[N+1] = {0};
    Z defect[DEG+1] = {0}, fact = 1;
    moments(m, trees);
    polynomials(m, p, q);
    int dp = degree(p), dq = degree(q);
    require(dp + dq == m->order, "Pade degree");
    for (int k = 0; k <= DEG; ++k) {
        if (k)
            fact *= k;
        Z power = 1, coefficient = fact;
        for (int j = k; j >= 0; --j) {
            if (j <= dq)
                defect[k] += coefficient*power*q[j];
            power *= m->d;
            coefficient /= k - j + 1;
        }
        if (k <= dp)
            defect[k] -= fact*p[k];
        if (k <= m->order + 1)
            require((defect[k] == 0) == (k <= m->order), "exponential defect");
    }
    add_norm(e, q, 1);
    add_norm(e, p, -1);
    int stable = a_stable(q, dq, dp, e);
    int psd = algebraic(m);
    require(stable == m->a_stable && (stable && dp < dq) == m->l_stable &&
            psd == m->algebraic, "stability classification");

    printf("{\"id\":\"%s\",\"d\":%d,\"a\":%d,\"l\":%d,\"psd\":%d",
           m->name, m->d, stable, stable && dp < dq, psd);
    for (int i = 0; i < m->n; ++i) {
        char key[] = {'A', (char)('0' + i), '\0'};
        array(key, m->a[i], m->n);
    }
    array("b", m->b, m->n);
    array("c", m->c, m->n);
    array("moments", trees, 8);
    array("P", p, dp+1);
    array("Q", q, dq+1);
    array("E", e, degree(e)+1);
    array("defect", defect, DEG+1);
    puts("}");
}

int main(void)
{
    for (size_t i = 0; i < sizeof(catalogue)/sizeof(catalogue[0]); ++i)
        verify(&catalogue[i]);
    return (fflush(stdout) == EOF || ferror(stdout)) ? EXIT_FAILURE : EXIT_SUCCESS;
}
