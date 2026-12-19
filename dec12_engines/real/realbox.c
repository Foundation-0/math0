/* Standalone exact rational Krawczyk test for square systems.
   n, n endpoint pairs, then for each polynomial its term count followed
   by rows: coefficient, n powers of x, n powers of exp(x). */
#include <errno.h>
#include <stdio.h>
#include <ctype.h>
#include <stdlib.h>
#include <gmp.h>

enum { MAX_N = 8 };
typedef struct { mpq_t lo, hi; } interval;
static interval box[MAX_N], center[MAX_N], ex[MAX_N], ec[MAX_N];
static interval f[MAX_N], fc[MAX_N], jac[MAX_N][MAX_N];
static mpq_t matrix[MAX_N][2 * MAX_N];
static int n;

static void init(interval *v)
{
    mpq_inits(v->lo, v->hi, NULL);
}

static void clear(interval *v)
{
    mpq_clears(v->lo, v->hi, NULL);
}

static void assign(interval *r, const mpq_t a)
{
    mpq_set(r->lo, a);
    mpq_set(r->hi, a);
}

static void add(interval *r, const interval *a)
{
    mpq_add(r->lo, r->lo, a->lo);
    mpq_add(r->hi, r->hi, a->hi);
}

static void multiply(interval *r, const interval *a)
{
    mpq_t p[4];
    for (int i = 0; i < 4; i++) {
        mpq_init(p[i]);
        mpq_mul(p[i], i & 1 ? r->hi : r->lo, i & 2 ? a->hi : a->lo);
    }
    assign(r, p[0]);
    for (int i = 0; i < 4; i++) {
        if (mpq_cmp(p[i], r->lo) < 0) mpq_set(r->lo, p[i]);
        if (mpq_cmp(p[i], r->hi) > 0) mpq_set(r->hi, p[i]);
        mpq_clear(p[i]);
    }
}

static void mid(mpq_t r, const interval *a)
{
    mpq_add(r, a->lo, a->hi);
    mpq_div_2exp(r, r, 1);
}

/* At |x| <= 16 the tail from term 97 is bounded by twice that term.
   Round outwards once, after the sum and possible reciprocal. */
static void exponential(mpq_t out, const mpq_t x, int upper)
{
    mpq_t t, y, d;
    mpq_inits(t, y, d, NULL);
    mpq_abs(y, x);
    mpq_set_ui(out, 1, 1);
    mpq_set_ui(t, 1, 1);
    int neg = mpq_sgn(x) < 0;
    for (int i = 1; i <= 97; i++) {
        mpq_mul(t, t, y);
        mpq_set_ui(d, i, 1);
        mpq_div(t, t, d);
        if (i == 97) {
            if (upper == neg) break;
            mpq_mul_2exp(t, t, 1);
        }
        mpq_add(out, out, t);
    }
    if (neg) mpq_inv(out, out);
    mpq_mul_2exp(t, out, 128);
    if (upper) mpz_cdiv_q(mpq_numref(out), mpq_numref(t), mpq_denref(t));
    else mpz_fdiv_q(mpq_numref(out), mpq_numref(t), mpq_denref(t));
    mpz_set_ui(mpq_denref(out), 1);
    mpq_div_2exp(out, out, 128);
    mpq_clears(t, y, d, NULL);
}

static void evaluate(interval *dest, const mpq_t c, const int *p, const int *k,
                     const interval *x, const interval *e, int deriv)
{
    interval t;
    init(&t);
    assign(&t, c);
    for (int j = 0; j < n; j++) {
        for (int a = (j == deriv); a < p[j]; a++) multiply(&t, &x[j]);
        for (int a = 0; a < k[j]; a++) multiply(&t, &e[j]);
    }
    add(dest, &t);
    clear(&t);
}

static int token(char *buf)
{
    int c, n = 0;
    do c = getchar(); while (c != EOF && isspace(c));
    while (c != EOF && !isspace(c)) {
        if (!c || n == 126) return 0;
        buf[n++] = (char)c;
        c = getchar();
    }
    buf[n] = '\0';
    return n > 0 && !ferror(stdin);
}

static int integer(int max)
{
    char buf[128], *end;
    if (!token(buf)) return -1;
    errno = 0;
    long a = strtol(buf, &end, 10);
    return errno || *end || a < 0 || a > max ? -1 : (int)a;
}

static int rational(mpq_t v)
{
    char buf[128];
    if (!token(buf) || mpq_set_str(v, buf, 10) ||
        !mpz_sgn(mpq_denref(v))) return 0;
    mpq_canonicalize(v);
    return 1;
}

static int read_system(mpq_t c, mpq_t d)
{
    for (int i = 0; i < n; i++) {
        if (!rational(box[i].lo) || !rational(box[i].hi) ||
            mpq_cmp(box[i].lo, box[i].hi) > 0 ||
            mpq_cmp_si(box[i].lo, -16, 1) < 0 || mpq_cmp_ui(box[i].hi, 16, 1) > 0)
            return 0;
        mid(c, &box[i]);
        assign(&center[i], c);
        exponential(ex[i].lo, box[i].lo, 0);
        exponential(ex[i].hi, box[i].hi, 1);
        exponential(ec[i].lo, c, 0);
        exponential(ec[i].hi, c, 1);
    }
    for (int i = 0; i < n; i++) {
        int terms = integer(4096);
        if (terms < 0) return 0;
        while (terms--) {
            int p[MAX_N], k[MAX_N];
            if (!rational(c)) return 0;
            for (int j = 0; j < n; j++) if ((p[j] = integer(32)) < 0) return 0;
            for (int j = 0; j < n; j++) if ((k[j] = integer(32)) < 0) return 0;
            evaluate(&f[i], c, p, k, box, ex, -1);
            evaluate(&fc[i], c, p, k, center, ec, -1);
            for (int j = 0; j < n; j++) {
                if (p[j]) {
                    mpq_set_ui(d, p[j], 1);
                    mpq_mul(d, d, c);
                    evaluate(&jac[i][j], d, p, k, box, ex, j);
                }
                if (k[j]) {
                    mpq_set_ui(d, k[j], 1);
                    mpq_mul(d, d, c);
                    evaluate(&jac[i][j], d, p, k, box, ex, -1);
                }
            }
        }
    }
    char extra;
    return scanf(" %c", &extra) == EOF && !ferror(stdin);
}

/* Use the midpoint of the interval Jacobian as preconditioner input. */
static int invert(mpq_t a, mpq_t b)
{
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) mid(matrix[i][j], &jac[i][j]);
        mpq_set_ui(matrix[i][i+n], 1, 1);
    }
    for (int j = 0; j < n; j++) {
        int k = j;
        while (k < n && !mpq_sgn(matrix[k][j])) k++;
        if (k == n) return 0;
        for (int t = 0; t < 2*n; t++) mpq_swap(matrix[j][t], matrix[k][t]);
        mpq_set(a, matrix[j][j]);
        for (int t = 0; t < 2*n; t++) mpq_div(matrix[j][t], matrix[j][t], a);
        for (int i = 0; i < n; i++) {
            if (i == j) continue;
            mpq_set(a, matrix[i][j]);
            for (int t = 0; t < 2*n; t++) {
                mpq_mul(b, matrix[j][t], a);
                mpq_sub(matrix[i][t], matrix[i][t], b);
            }
        }
    }
    return 1;
}

static const char *certify(mpq_t a, mpq_t b)
{
    for (int i = 0; i < n; i++)
        if (mpq_sgn(f[i].lo) > 0 || mpq_sgn(f[i].hi) < 0) return "excluded";
    if (!invert(a, b)) return "unknown";
    interval image, defect, tmp;
    init(&image);
    init(&defect);
    init(&tmp);
    int unique = 1, excluded = 0;
    for (int i = 0; i < n; i++) {
        assign(&image, center[i].lo);
        for (int j = 0; j < n; j++) {
            mpq_neg(a, matrix[i][n+j]);
            assign(&tmp, a);
            multiply(&tmp, &fc[j]);
            add(&image, &tmp);
        }
        mpq_set_ui(b, 0, 1);
        for (int j = 0; j < n; j++) {
            mpq_set_ui(a, i == j, 1);
            assign(&defect, a);
            for (int k = 0; k < n; k++) {
                mpq_neg(a, matrix[i][n+k]);
                assign(&tmp, a);
                multiply(&tmp, &jac[k][j]);
                add(&defect, &tmp);
            }
            mpq_neg(a, defect.lo);
            mpq_add(b, b, mpq_cmp(a, defect.hi) > 0 ? a : defect.hi);
            mpq_sub(tmp.lo, box[j].lo, center[j].lo);
            mpq_neg(tmp.hi, tmp.lo);
            multiply(&defect, &tmp);
            add(&image, &defect);
        }
        if (mpq_cmp_ui(b, 1, 1) >= 0 || mpq_cmp(image.lo, box[i].lo) < 0 ||
            mpq_cmp(image.hi, box[i].hi) > 0) unique = 0;
        if (mpq_cmp(image.hi, box[i].lo) < 0 || mpq_cmp(image.lo, box[i].hi) > 0)
            excluded = 1;
    }
    clear(&image);
    clear(&defect);
    clear(&tmp);
    return excluded ? "excluded" : unique ? "unique" : "unknown";
}

int main(void)
{
    n = integer(MAX_N);
    if (n < 1) return 2;
    mpq_t a, b;
    mpq_inits(a, b, NULL);
    for (int i = 0; i < n; i++) {
        init(&box[i]); init(&center[i]); init(&ex[i]); init(&ec[i]);
        init(&f[i]); init(&fc[i]);
        for (int j = 0; j < n; j++) init(&jac[i][j]);
        for (int j = 0; j < 2*n; j++) mpq_init(matrix[i][j]);
    }
    int ok = read_system(a, b);
    if (ok) puts(certify(a, b));
    for (int i = 0; i < n; i++) {
        clear(&box[i]); clear(&center[i]); clear(&ex[i]); clear(&ec[i]);
        clear(&f[i]); clear(&fc[i]);
        for (int j = 0; j < n; j++) clear(&jac[i][j]);
        for (int j = 0; j < 2*n; j++) mpq_clear(matrix[i][j]);
    }
    mpq_clears(a, b, NULL);
    return ok ? 0 : 2;
}
