#include "check.h"
#include "kernel.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static Engine active[3];
static size_t nactive;

void select_engines(void)
{
    nactive = engines(active);
    printf("native dispatch=%s tested=", active[nactive-1].name);
    for (size_t i = 0; i < nactive; ++i)
        printf("%s%s", i ? "," : "", active[i].name);
    putchar('\n');
}

typedef struct {
    char kind;
    Product p, q;       /* q consumes p.out for Smith records only */
    size_t words;       /* combined size of the contiguous outputs */
    int64_t *expected;  /* matrix entries or Farkas denominators */
} Batch;

static void unpack(int64_t *dst, size_t w, size_t cells, const int64_t **src)
{
    for (size_t i = 0; i < cells; ++i)
        dst[i*w] = *(*src)++;
}

static Batch pack(const Record *r, size_t count)
{
    size_t m = r->m, n = r->n, w = (count + 7) / 8 * 8;
    bool farkas = r->kind == 'F', smith = r->kind == 'S';
    size_t rows = farkas ? 1 : m;
    size_t inner = r->kind == 'R' ? n : m;
    size_t cols = farkas ? n + 1 : (r->kind == 'R' ? 1 : n);
    size_t inputs = rows*inner + inner*cols + (smith ? n*n : 0);
    size_t outputs = rows*cols * (smith ? 2 : 1);
    size_t targets = farkas ? 1 : rows*cols;
    /* A lane group occupies a multiple of a 64-byte cache line. Keep
       each vector within a line, including the first one in the batch. */
    size_t bytes = (inputs + outputs + targets)*w*sizeof(int64_t);
    int64_t *a = aligned_alloc(64, bytes);
    if (!a)
        fail("batch allocation failed");
    memset(a, 0, bytes);
    int64_t *b = a + rows*inner*w, *v = b + inner*cols*w;
    int64_t *out = a + inputs*w, *expected = out + outputs*w;
    Batch batch = {
        .kind = r->kind,
        .p = {rows, inner, cols, w, a, b, out, false},
        .words = outputs*w, .expected = expected
    };
    if (smith)
        batch.q = (Product){m, n, n, w, out, v, out + m*n*w, false};

    /* Duplicate the final valid instance in padding lanes. */
    for (size_t t = 0; t < w; ++t) {
        const int64_t *src = r[t < count ? t : count-1].data;
        if (farkas) {
            /* num^T [A | b] computes all column tests and the obstruction. */
            for (size_t i = 0; i < m; ++i) {
                unpack(b + i*cols*w + t, w, n, &src);
                b[(i*cols+n)*w+t] = r[t < count ? t : count-1].data[m*n+i];
            }
            src += m;
            unpack(a + t, w, m, &src);
            expected[t] = *src;
        } else {
            unpack(a + t, w, rows*inner, &src);
            unpack(b + t, w, inner*cols, &src);
            if (smith)
                unpack(v + t, w, n*n, &src);
            if (r->kind == 'I') {
                for (size_t i = 0; i < n; ++i)
                    expected[(i*n+i)*w+t] = 1;
            } else {
                unpack(expected + t, w, rows*cols, &src);
            }
        }
    }
    return batch;
}

static uint64_t magnitude(int64_t x)
{
    return x < 0 ? UINT64_C(0) - (uint64_t)x : (uint64_t)x;
}

/* Require sum_h |a_ih b_hj| <= INT64_MAX for every dot product. This
   covers all evaluation orders, including the individual multiplications. */
static bool bounded(Product *p)
{
    p->narrow = true;
    for (size_t i = 0; i < p->m; ++i)
        for (size_t j = 0; j < p->n; ++j)
            for (size_t t = 0; t < p->w; ++t) {
                uint64_t room = INT64_MAX;
                for (size_t h = 0; h < p->k; ++h) {
                    int64_t a = p->a[(i*p->k+h)*p->w+t];
                    int64_t b = p->b[(h*p->n+j)*p->w+t];
                    uint64_t x = magnitude(a), y = magnitude(b);
                    if (x && y > room / x)
                        return false;
                    room -= x*y;
                    if (a < INT32_MIN || a > INT32_MAX || b < INT32_MIN || b > INT32_MAX)
                        p->narrow = false;
                }
            }
    return true;
}

static bool canonical(const Batch *b)
{
    const Product *p = &b->p;
    for (size_t t = 0; t < p->w; ++t) {
        int64_t last = 1;
        for (size_t i = 0; i < p->m; ++i)
            for (size_t j = 0; j < p->n; ++j) {
                int64_t s = b->expected[(i*p->n+j)*p->w+t];
                if (i == j) {
                    if (s < 0 || (s && (!last || s % last)))
                        return false;
                    last = s;
                } else if (s) {
                    return false;
                }
            }
    }
    return true;
}

static bool prepare(Batch *b)
{
    if (!bounded(&b->p))
        return false;
    if (b->kind == 'S') {
        active[0].multiply(&b->p);
        return bounded(&b->q) && canonical(b);
    }
    if (b->kind == 'F')
        for (size_t t = 0; t < b->p.w; ++t)
            if (b->expected[t] <= 1)
                return false;
    return true;
}

static bool verdict(const Batch *b)
{
    const Product *p = b->kind == 'S' ? &b->q : &b->p;
    if (b->kind != 'F') {
        /* Equality avoids a potentially overflowing residual subtraction. */
        return memcmp(p->out, b->expected, p->m*p->n*p->w*sizeof(int64_t)) == 0;
    }
    for (size_t t = 0; t < p->w; ++t) {
        int64_t den = b->expected[t];
        for (size_t j = 0; j < p->n; ++j) {
            int64_t dot = p->out[j*p->w+t];
            bool divisible = dot % den == 0;
            if (divisible == (j == p->n-1))
                return false;
        }
    }
    return true;
}

static bool execute(const Batch *b, Engine engine)
{
    engine.multiply(&b->p);
    if (b->kind == 'S')
        engine.multiply(&b->q);
    return verdict(b);
}

bool check(const Record *records, size_t count, bool inject_fault)
{
    Batch b = pack(records, count);
    if (!prepare(&b)) {
        free(b.p.a);
        return false;
    }
    bool valid = execute(&b, active[0]);
    size_t bytes = b.words * sizeof(int64_t);
    int64_t *golden = allocate(b.words, sizeof(int64_t));
    memcpy(golden, b.p.out, bytes);
    for (size_t i = 0; i < nactive; ++i) {
        /* Poison all lanes to detect omitted stores, even for zero outputs. */
        for (size_t j = 0; j < b.words; ++j)
            b.p.out[j] = ~golden[j];
        if (execute(&b, active[i]) != valid || memcmp(golden, b.p.out, bytes))
            fail("backend disagreeing with scalar output or verdict");
        if (inject_fault) {
            Product *last = b.kind == 'S' ? &b.q : &b.p;
            last->out[count-1] ^= 1;
            if (!valid || verdict(&b))
                fail("undetected result corruption");
        }
    }
    free(golden);
    free(b.p.a);
    return valid;
}

enum { SAMPLES = 5 };

static double median(double samples[SAMPLES])
{
    for (size_t i = 1; i < SAMPLES; ++i)
        for (size_t j = i; j > 0 && samples[j] < samples[j-1]; --j) {
            double tmp = samples[j];
            samples[j] = samples[j-1];
            samples[j-1] = tmp;
        }
    return samples[SAMPLES/2];
}

void benchmark(const Record *records, size_t count)
{
    Batch b = pack(records, count);
    if (!prepare(&b))
        fail("invalid benchmark");
    size_t reps = b.kind == 'I' ? 128 : (b.kind == 'S' ? 64 : 1024);
    double seconds[3][SAMPLES];
    for (size_t s = 0; s < SAMPLES; ++s)
        for (size_t i = 0; i < nactive; ++i) {
            size_t e = (i+s) % nactive;
            clock_t start = clock();
            for (size_t r = 0; r < reps; ++r)
                if (!execute(&b, active[e]))
                    fail("benchmark certificate rejected");
            clock_t end = clock();
            if (start == (clock_t)-1 || end == (clock_t)-1 || end <= start)
                fail("unavailable CPU timer");
            seconds[e][s] = (double)(end-start) / CLOCKS_PER_SEC;
        }

    printf("bench %c %zux%zu batch=%zu reps=%zu", b.kind, records->m,
           records->n, count, reps);
    double baseline = median(seconds[0]);
    for (size_t i = 0; i < nactive; ++i) {
        double elapsed = median(seconds[i]);
        printf(" %s=%.2fns/record", active[i].name, elapsed*1e9/(reps*count));
        if (i)
            printf("(%.2fx)", baseline / elapsed);
    }
    putchar('\n');
    free(b.p.a);
}
