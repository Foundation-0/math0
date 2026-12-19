#include "check.h"

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Noreturn void fail(const char *reason)
{
    fprintf(stderr, "native: %s\n", reason);
    exit(EXIT_FAILURE);
}

void *allocate(size_t count, size_t size)
{
    void *p = calloc(count, size);
    if (!p)
        fail("allocation failed");
    return p;
}

static int token(void)
{
    int c;
    do {
        c = getchar();
    } while (isspace(c));
    return c;
}

/* Parse decimal integers without out-of-range scanf conversions. */
static int64_t integer(void)
{
    int c = token();
    bool negative = c == '-';
    if (negative)
        c = getchar();
    if (!isdigit(c))
        fail("expected decimal integer");
    uint64_t limit = (uint64_t)INT64_MAX + negative, x = 0;
    do {
        unsigned d = (unsigned)(c - '0');
        if (x > (limit-d)/10)
            fail("integer outside int64 range");
        x = x*10 + d;
        c = getchar();
    } while (isdigit(c));
    if (c != EOF && !isspace(c))
        fail("unexpected character after integer");
    if (x > INT64_MAX)
        return INT64_MIN;
    return negative ? -(int64_t)x : (int64_t)x;
}

static size_t positive(size_t max)
{
    int64_t x = integer();
    if (x < 1 || (uint64_t)x > max)
        fail("count or dimension out of bounds");
    return (size_t)x;
}

static size_t words(Record r)
{
    size_t m = r.m, n = r.n;
    switch (r.kind) {
    case 'I': return 2*n*n;             /* U, inverse */
    case 'S': return (m+n)*(m+n);       /* U, A, V, S */
    case 'R': return m*n+n+m;           /* A, x, b */
    case 'F': return m*n+2*m+1;          /* A, b, numerator, denominator */
    default: fail("unknown record type");
    }
}

static int shape(const void *x, const void *y)
{
    const Record *a = x, *b = y;
    if (a->kind != b->kind)
        return a->kind - b->kind;
    if (a->m != b->m)
        return (int)a->m - (int)b->m;
    return (int)a->n - (int)b->n;
}

/* Tie each Smith multiplier to an actual identity check. A product alone
   could accept an arbitrary singular change of basis. Sort only the I
   records and let each successful lookup reuse its inverse certificate. */
static int by_matrix(const void *x, const void *y)
{
    const Record *a = x, *b = y;
    if (a->n != b->n)
        return (int)a->n - (int)b->n;
    return memcmp(a->data, b->data, a->n*a->n*sizeof(int64_t));
}

static void link_smith(Record *records, size_t count, size_t identities)
{
    Record *index = records;
    while (index->kind != 'I')
        ++index;  /* caller requires a nonempty group of I records */
    qsort(index, identities, sizeof *index, by_matrix);
    for (size_t i = 0; i < count; ++i) {
        Record *r = records + i;
        if (r->kind == 'S') {
            Record u = {'I', r->m, r->m, r->data};
            Record v = {'I', r->n, r->n, r->data + r->m*(r->m + r->n)};
            if (!bsearch(&u, index, identities, sizeof *index, by_matrix) ||
                !bsearch(&v, index, identities, sizeof *index, by_matrix))
                fail("Smith multiplier without an identity certificate");
        }
    }
}

static void verify_stream(void)
{
    size_t count = positive(65536), remaining = 8388608, batches = 0;
    Record *records = allocate(count, sizeof *records);
    size_t stats[256] = {0};
    for (size_t i = 0; i < count; ++i) {
        Record *r = records+i;
        int c = token();
        if (c == EOF || !isspace(getchar()))
            fail("expected record type");
        r->kind = (char)c;
        r->m = positive(MAX_DIM);
        r->n = c == 'I' ? r->m : positive(MAX_DIM);
        size_t length = words(*r);
        if (length > remaining)
            fail("stream too large");
        remaining -= length;
        r->data = allocate(length, sizeof(int64_t));
        for (size_t j = 0; j < length; ++j)
            r->data[j] = integer();
        ++stats[c];
    }
    if (token() != EOF || ferror(stdin))
        fail("trailing data or input error");
    if (!stats['I'] || !stats['S'] || !stats['R'] || !stats['F'])
        fail("missing certificate type");

    qsort(records, count, sizeof *records, shape);
    link_smith(records, count, stats['I']);
    for (size_t i = 0; i < count;) {
        size_t end = i+1;
        while (end < count && end-i < MAX_BATCH && !shape(records+i, records+end))
            ++end;
        if (!check(records+i, end-i, false)) {
            fprintf(stderr, "kind=%c m=%zu n=%zu\n", records[i].kind, records[i].m, records[i].n);
            fail("invalid certificate or unsafe arithmetic");
        }
        ++batches;
        i = end;
    }
    for (size_t i = 0; i < count; ++i)
        free(records[i].data);
    free(records);
    printf("native records=%zu I=%zu S=%zu R=%zu F=%zu batches=%zu differing_bits=0\n",
           count, stats['I'], stats['S'], stats['R'], stats['F'], batches);
}

static void self_test(void)
{
    int64_t wide = (INT64_C(1)<<46) + 17;
    int64_t identity[] = {1,wide,0,1, 1,-wide,0,1};
    int64_t smith[] = {1,1,0,1, -4,-6,6,6, 1,0,-1,1, 2,0,0,6};
    int64_t residual[] = {-5,4,1,3,6,0, -1,3,2, 19,15};
    int64_t farkas[] = {2,4, 1, 1,2};
    Record valid[] = {
        {'I',2,2,identity}, {'S',2,2,smith}, {'R',2,3,residual}, {'F',1,2,farkas}
    };
    size_t mutations = 0;
    for (size_t i = 0; i < sizeof valid/sizeof *valid; ++i) {
        /* One full eight-lane group, then a partial group. */
        Record group[13];
        for (size_t j = 0; j < 13; ++j)
            group[j] = valid[i];
        int64_t changed[16];
        size_t n = words(valid[i]);
        memcpy(changed, valid[i].data, n * sizeof *changed);
        group[12].data = changed;
        if (!check(group, 13, true))
            fail("positive control rejected");
        for (size_t j = 0; j < n; ++j) {
            ++changed[j];
            if (check(group, 13, false))
                fail("undetected input mutation");
            --changed[j];
            ++mutations;
        }
    }

    int64_t a = -INT64_C(4294967297), x = -INT64_C(2147483647);
    Record edge[] = {
        {'R',1,1,(int64_t[]){a,x,a*x}},
        {'R',1,1,(int64_t[]){INT64_MIN,0,0}},
        {'F',1,2,(int64_t[]){6,-3,1,-2,3}}
    };
    for (size_t i = 0; i < sizeof edge/sizeof *edge; ++i)
        if (!check(edge+i, 1, false))
            fail("edge case rejected");

    Record bad[] = {
        {'R',1,1,(int64_t[]){INT64_MIN,-1,INT64_MIN}},
        {'R',1,2,(int64_t[]){INT64_MAX,1, 1,1, INT64_MIN}},
        {'R',1,2,(int64_t[]){INT64_MAX,-INT64_MAX, 1,1, 0}},
        {'S',1,1,(int64_t[]){1,INT64_MAX,2,-2}},
        {'S',2,2,(int64_t[]){1,0,0,1, 2,0,0,3, 1,0,0,1, 2,0,0,3}},
        {'F',1,1,(int64_t[]){2,1,1,0}},
        {'F',1,1,(int64_t[]){2,1,1,-1}}
    };
    for (size_t i = 0; i < sizeof bad/sizeof *bad; ++i)
        if (check(bad+i, 1, false))
            fail("invalid edge case accepted");
    printf("native input_mutations=%zu result_faults=4 invalid_edges=%zu rejected\n",
           mutations, sizeof bad/sizeof *bad);
}

/* U = I + uv^T with v_i = (-1)^i u_i and u_i in {-1,1}. Even dimension
   gives v^T u = 0, so U^-1 = I - uv^T. Construct V the same way. */
enum { N = 12, BATCH = 128 };

static void shear(int64_t *u, int64_t *inv, size_t seed)
{
    for (size_t i = 0; i < N; ++i)
        for (size_t j = 0; j < N; ++j) {
            int sign = (((seed>>i) ^ (seed>>j) ^ j) & 1) ? -1 : 1;
            u[i*N+j] = (i == j) + sign;
            inv[i*N+j] = (i == j) - sign;
        }
}

static void fixture(char kind, size_t lane, int64_t *dst)
{
    int64_t u[N*N], ui[N*N], v[N*N], vi[N*N], s[N*N] = {0}, a[N*N];
    shear(u, ui, 137*lane + 23);
    shear(v, vi, 269*lane + 11);
    size_t col = lane % N, square = sizeof u;
    for (size_t k = 0; k < N; ++k)
        s[k*N+k] = 1 << (k/2);
    for (size_t i = 0; i < N; ++i)
        for (size_t j = 0; j < N; ++j) {
            int64_t sum = 0;
            for (size_t k = 0; k < N; ++k)
                sum += ui[i*N+k] * s[k*N+k] * vi[k*N+j];
            a[i*N+j] = sum;
        }
    if (kind == 'I') {
        memcpy(dst, u, square);
        memcpy(dst+N*N, ui, square);
    } else if (kind == 'S') {
        memcpy(dst, u, square);
        memcpy(dst+N*N, a, square);
        memcpy(dst+2*N*N, v, square);
        memcpy(dst+3*N*N, s, square);
    } else if (kind == 'R') {
        /* (S V^-1) V[:,col] = S[:,col], one Hermite column. */
        for (size_t i = 0; i < N; ++i) {
            for (size_t j = 0; j < N; ++j)
                dst[i*N+j] = s[i*N+i] * vi[i*N+j];
            dst[N*N+i] = v[i*N+col];
            dst[N*N+N+i] = s[i*N+col];
        }
    } else {
        /* Last row of U paired with the last column of U^-1 gives 1. */
        memcpy(dst, a, square);
        for (size_t i = 0; i < N; ++i) {
            dst[N*N+i] = ui[i*N+N-1];
            dst[N*N+N+i] = u[(N-1)*N+i];
        }
        dst[N*N+2*N] = s[N*N-1];
    }
}

static void run_benchmarks(void)
{
    Record records[BATCH];
    int64_t *data = allocate(BATCH*4*N*N, sizeof *data);
    for (const char *kind = "ISRF"; *kind; ++kind) {
        for (size_t i = 0; i < BATCH; ++i) {
            records[i] = (Record){*kind, N, N, data + i*4*N*N};
            fixture(*kind, i, records[i].data);
        }
        if (!check(records, BATCH, false))
            fail("benchmark control failed");
        benchmark(records, BATCH);
    }
    free(data);
}

int main(int argc, char **argv)
{
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--bench")))
        fail("usage: native [--bench] < stream");
    select_engines();
    self_test();
    verify_stream();
    if (argc == 2)
        run_benchmarks();
    return 0;
}
