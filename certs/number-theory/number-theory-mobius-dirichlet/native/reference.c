#include "checks.h"

#include <stdio.h>
#include <stdlib.h>

static int mu[LIMIT + 1], phi[LIMIT + 1];
static int64_t left[PAIRS][LIMIT + 1], right[PAIRS][LIMIT + 1];
static int64_t sums[PAIRS][LIMIT + 1], ramanujan[Q_MAX + 1][Q_MAX + 1];
static struct horner polys;

void require(int success, const char *message)
{
    if (!success) {
        fprintf(stderr, "FAIL: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static int64_t add(int64_t a, int64_t b)
{
    int64_t r;
    require(!__builtin_add_overflow(a, b, &r), "addition overflow");
    return r;
}

static int64_t mul(int64_t a, int64_t b)
{
    int64_t r;
    require(!__builtin_mul_overflow(a, b, &r), "multiplication overflow");
    return r;
}

static void *allocate(int count, size_t size)
{
    void *ptr = calloc((size_t)count, size);
    require(ptr != NULL, "allocation");
    return ptr;
}

static void outputs(struct test *test, int count)
{
    test->count = count;
    test->expected = allocate(count, sizeof(int64_t));
    test->baseline = allocate(count, sizeof(int64_t));
    test->result = allocate(count, sizeof(int64_t));
}

static int gcd(int a, int b)
{
    while (b) {
        int r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static void arithmetic(void)
{
    for (int n = 1; n <= LIMIT; ++n) {
        int t = n;
        mu[n] = 1;
        phi[n] = n;
        for (int d = 2; d <= t; ++d) {
            if (t % d)
                continue;
            phi[n] -= phi[n] / d;
            mu[n] = (t / d) % d == 0 ? 0 : -mu[n];
            while (t % d == 0)
                t /= d;
        }
        left[0][n] = mu[n];
        left[1][n] = phi[n];
        right[0][n] = right[1][n] = 1;
        /* Exercise signs on both sides and high bits on the left.
           |left| <= 2^39, |right| < 2^14. */
        left[2][n] = (n - 2048) * INT64_C(211111111) + 11;
        right[2][n] = (37 * n) % 19001 - 9500;
        sums[0][n] = n == 1;
        sums[1][n] = n;
    }
    /* Products of indices provide the reference without a divisor table. */
    for (int a = 1; a <= LIMIT; ++a)
        for (int b = 1; a * b <= LIMIT; ++b)
            sums[2][a*b] = add(sums[2][a*b], mul(left[2][a], right[2][b]));

    for (int q = 1; q <= Q_MAX; ++q) {
        for (int k = 0; k < q; ++k) {
            int g = gcd(q, k), value = 0;
            for (int d = 1; d <= g; ++d)
                if (g % d == 0)
                    value += d * mu[q / d];
            int t = q / g;
            require(value * phi[t] == mu[t] * phi[q], "Ramanujan value");
            ramanujan[q][k] = value;
        }
    }
}

struct row {
    int length, a, b;
};

static int by_length(const void *l, const void *r)
{
    const struct row *a = l, *b = r;
    if (a->length != b->length)
        return a->length - b->length;
    return a->a == b->a ? a->b - b->b : a->a - b->a;
}

static int pack(struct test *test, int orthogonal)
{
    const int count = orthogonal ? Q_MAX * Q_MAX : PAIRS * LIMIT;
    struct row *rows = allocate(count, sizeof(*rows));
    test->groups = orthogonal ? 1 : PAIRS;
    int terms = 0;
    for (int i = 0; i < count; ++i) {
        if (orthogonal) {
            int q = 1 + i / Q_MAX, r = 1 + i % Q_MAX;
            rows[i] = (struct row){q * r / gcd(q, r), q, r};
        } else {
            int n = 1 + i % LIMIT, len = 0;
            for (int d = 1; d <= n; ++d)
                len += n % d == 0;
            rows[i] = (struct row){len, i / LIMIT, n};
        }
        terms += rows[i].length;
    }
    qsort(rows, count, sizeof(*rows), by_length);
    require(count % LANES == 0, "incomplete block");
    outputs(test, count);
    struct packed *p = &test->dots;
    p->blocks = count / LANES;
    p->offset = allocate(p->blocks + 1, sizeof(*p->offset));
    for (int b = 0; b < p->blocks; ++b)
        p->offset[b + 1] = p->offset[b] + rows[(b + 1) * LANES - 1].length;
    p->terms = allocate(p->offset[p->blocks], sizeof(*p->terms));
    for (int i = 0; i < count; ++i) {
        int a = rows[i].a, b = rows[i].b, lane = i % LANES;
        struct term *row = &p->terms[p->offset[i / LANES]];
        if (orthogonal) {
            for (int k = 1; k <= rows[i].length; ++k) {
                row[k - 1].left[lane] = ramanujan[a][k % a];
                row[k - 1].right[lane] = ramanujan[b][k % b];
            }
            test->expected[i] = a == b ? a * phi[a] : 0;
        } else {
            int j = 0;
            for (int d = 1; d <= b; ++d) {
                if (b % d == 0) {
                    row[j].left[lane] = left[a][d];
                    row[j++].right[lane] = right[a][b / d];
                }
            }
            test->expected[i] = sums[a][b];
        }
        /* Certify the absolute sum, including a one-unit margin on each
           left operand for the mutation suite. */
        int64_t bound = 0;
        for (int j = 0; j < rows[i].length; ++j) {
            int64_t *target = &row[j].left[lane], delta = row[j].right[lane];
            bound = add(bound, mul(llabs(*target) + 1, llabs(delta)));
            if (delta)
                test->faults[orthogonal ? 0 : a][lane] = (struct fault){target, i, delta};
        }
        require(llabs(test->expected[i]) <= bound, "reference outside dot bound");
    }
    free(rows);
    return terms;
}

/* Divide x^n - 1 by earlier monic factors, highest degree first. */
static void divide(struct polynomial *a, const struct polynomial *b)
{
    require(a->degree >= b->degree && b->coeff[b->degree] == 1, "monic division");
    struct polynomial q = {.degree = a->degree - b->degree};
    for (int i = q.degree; i >= 0; --i) {
        q.coeff[i] = a->coeff[i + b->degree];
        for (int j = 0; j <= b->degree; ++j)
            a->coeff[i+j] = add(a->coeff[i+j], mul(mul(-1, q.coeff[i]), b->coeff[j]));
    }
    for (int i = 0; i <= a->degree; ++i)
        require(a->coeff[i] == 0, "polynomial remainder");
    *a = q;
}

/* Reconstruct in ascending powers and reverse divisor order. */
int factorization_ok(const struct horner *p, int n)
{
    struct polynomial acc = {.coeff = {1}};
    for (int d = n; d >= 1; --d) {
        if (n % d)
            continue;
        const struct polynomial *a = &p->phi[d];
        if (a->degree != phi[d] || a->coeff[a->degree] != 1 || acc.degree + a->degree > n)
            return 0;
        struct polynomial next = {.degree = acc.degree + a->degree};
        for (int i = 0; i <= a->degree; ++i)
            for (int j = 0; j <= acc.degree; ++j)
                next.coeff[i+j] = add(next.coeff[i+j], mul(a->coeff[i], acc.coeff[j]));
        acc = next;
    }
    for (int i = 0; i <= n; ++i)
        if (acc.coeff[i] != (i == n) - (i == 0))
            return 0;
    return acc.degree == n;
}

static int allowed(int x, int n)
{
    const int64_t limit = INT64_C(1) << 60;
    int64_t power = 1;
    for (int i = 0; i < n; ++i) {
        if (power > limit / x)
            return 0;
        power *= x;
    }
    return 1;
}

static int prepare_polys(struct test *test)
{
    struct horner *p = &polys;
    test->polys = p;
    int words = 0, points = 0;
    for (int n = 1; n <= PHI_MAX; ++n) {
        struct polynomial *a = &p->phi[n];
        struct factors *f = &p->factors[n];
        a->degree = n;
        a->coeff[n] = 1;
        a->coeff[0] = -1;
        for (int d = 1; d <= n; ++d) {
            if (n % d)
                continue;
            f->index[f->count++] = d;
            if (d < n)
                divide(a, &p->phi[d]);
        }
        require(factorization_ok(p, n), "coefficient product");
        /* |c| <= 2 and |x|^n <= 2^60 bound every Horner prefix below
           2^62 by a geometric sum for |x| >= 2 and by 242 otherwise. */
        int height = n < 105 ? 1 : 2;
        for (int j = 0; j <= a->degree; ++j)
            require(-height <= a->coeff[j] && a->coeff[j] <= height, "coefficient height");
        int max = X_MAX;
        while (!allowed(max, n))
            --max;
        points += 2 * max + 1;
        for (int x = -max; x <= max; x += LANES) {
            struct batch *b = &p->input[p->batches++];
            b->n = n;
            for (int i = 0; i < LANES && x + i <= max; ++i)
                b->x[i] = x + i;
            words += LANES * (f->count + 1);
        }
    }
    require(p->phi[105].coeff[7] == -2 && p->phi[105].coeff[41] == -2, "Phi_105");
    /* First batch evaluates Phi_1(x) = x - 1 on small negative inputs. */
    test->groups = 1;
    for (int i = 0; i < LANES; ++i)
        test->faults[0][i] = (struct fault){&p->input[0].x[i], i, 1};
    outputs(test, words);
    int64_t *out = test->expected;
    for (int b = 0; b < p->batches; ++b) {
        const struct batch *batch = &p->input[b];
        int n = batch->n;
        const struct factors *f = &p->factors[n];
        for (int lane = 0; lane < LANES; ++lane) {
            int64_t powers[PHI_MAX + 1] = {1}, product = 1;
            for (int i = 1; i <= n; ++i)
                powers[i] = mul(powers[i - 1], batch->x[lane]);
            for (int j = 0; j < f->count; ++j) {
                const struct polynomial *a = &p->phi[f->index[j]];
                int64_t value = 0;
                for (int i = 0; i <= a->degree; ++i)
                    value = add(value, mul(a->coeff[i], powers[i]));
                out[j * LANES + lane] = value;
                product = mul(product, value);
            }
            require(product == powers[n] - 1, "direct evaluation");
            out[f->count * LANES + lane] = powers[n] - 1;
        }
        out += LANES * (f->count + 1);
    }
    return points;
}

void setup(struct test *conv, struct test *poly, struct test *ram)
{
    arithmetic();
    int terms = pack(conv, 0);
    int points = prepare_polys(poly);
    int period_sum = pack(ram, 1);
    printf("convolutions=%d terms=%d factorizations=%d points=%d "
           "periods=%d period_terms=%d\n", conv->count, terms, PHI_MAX, points,
           ram->count, period_sum);
}
