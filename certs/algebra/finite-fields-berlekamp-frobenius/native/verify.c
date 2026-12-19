#include "native.h"

#include <ctype.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void require(bool ok, const char *test)
{
    if (!ok) {
        fprintf(stderr, "native verification failed: %s\n", test);
        exit(EXIT_FAILURE);
    }
}

/* Consume one whitespace-delimited decimal integer, with checked bounds
   before every narrowing or indexing operation on external data. */
static uint32_t read_word(uint32_t limit)
{
    int ch;
    do {
        ch = getchar();
    } while (isspace(ch));
    require(isdigit(ch), "expected unsigned integer");
    uint64_t v = 0;
    do {
        v = v * 10 + (unsigned)(ch - '0');
        require(v <= limit, "integer out of range");
        ch = getchar();
    } while (isdigit(ch));
    require(isspace(ch) || ch == EOF, "missing separator");
    return (uint32_t)v;
}

static void read_field(Field *f, uint32_t p, uint32_t n, uint32_t q)
{
    require(read_word(7) == p && read_word(DEG) == n, "field order");
    f->p = p;
    f->n = n;
    f->q = q;
    f->code = read_word(2 * q - 1);
    require(f->code >= q, "nonmonic field modulus");
    uint32_t low = f->code - q;
    for (uint32_t j = 0; j < n; ++j, low /= p)
        f->coeff[j] = low % p;
    for (uint32_t a = 0; a < q; ++a) {
        f->inverse[a] = read_word(q - 1);
        f->trace[a] = read_word(p - 1);
        f->norm[a] = read_word(p - 1);
    }
}

/* Reference arithmetic works directly on radix-p codes. Horner evaluation
   reduces once per input digit, independently of the batch convolution. */
static uint32_t sum(const Field *f, uint32_t a, uint32_t b)
{
    uint32_t r = 0;
    for (uint32_t place = 1; place < f->q; place *= f->p) {
        r += place * ((a + b) % f->p);
        a /= f->p;
        b /= f->p;
    }
    return r;
}

static uint32_t product(const Field *f, uint32_t a, uint32_t b)
{
    const uint32_t p = f->p;
    uint32_t r = 0;
    for (uint32_t div = f->q / p; div; div /= p) {
        uint32_t lead = (r * p) / f->q;
        uint32_t shift = (r * p) % f->q, digit = (b / div) % p;
        uint32_t value = a, mod = f->code;
        r = 0;
        for (uint32_t place = 1; place < f->q; place *= p) {
            r += place * ((shift + digit * value + (p - lead) * mod) % p);
            shift /= p;
            value /= p;
            mod /= p;
        }
    }
    return r;
}

static bool field_identity(const Field *f)
{
    if (f->inverse[0] != 0)
        return false;
    for (uint32_t a = 0; a < f->q; ++a) {
        if (a && product(f, a, f->inverse[a]) != 1)
            return false;
        uint32_t tr = 0, norm = 1, x = a;
        for (uint32_t i = 0; i < f->n; ++i) {
            tr = sum(f, tr, x);
            norm = product(f, norm, x);
            uint32_t base = x;
            for (uint32_t e = 1; e < f->p; ++e)
                x = product(f, x, base);
        }
        if (x != a || tr != f->trace[a] || norm != f->norm[a])
            return false;
    }
    return true;
}

enum Fault { CLEAN, MUL32, MUL64, SQR32, SQR64, INV32, INV64, TRACE, NORM };

static bool verify_conjugates(const Field *f, const Engine *e, enum Fault fault)
{
    for (uint32_t base = 0; base < f->q; base += LANES) {
        Elements in, tr, norm;
        for (uint32_t l = 0; l < LANES; ++l) {
            uint32_t x = (base + l) % f->q;
            for (uint32_t i = 0; i < f->n; ++i, x /= f->p)
                in.c[i][l] = x % f->p;
        }
        e->conjugates(f, &in, &tr, &norm);
        if (fault == TRACE)
            tr.c[f->n - 1][LANES - 1] ^= 1u;
        if (fault == NORM)
            norm.c[0][0] ^= 1u;
        for (uint32_t l = 0; l < LANES; ++l) {
            uint32_t a = (base + l) % f->q;
            for (uint32_t i = 0; i < f->n; ++i)
                if (tr.c[i][l] != (i ? 0 : f->trace[a]) ||
                    norm.c[i][l] != (i ? 0 : f->norm[a]))
                    return false;
        }
    }
    return true;
}

/* Binary reference forms the full carryless product before long division. */
static uint32_t remainder2(const Field *f, uint32_t a, uint32_t b)
{
    uint32_t value = 0;
    for (uint32_t j = 0; j < f->n; ++j)
        if (b & (1u << j))
            value ^= a << j;
    for (uint32_t k = 2 * f->n - 1; k-- > f->n;)
        if (value & (1u << k))
            value ^= f->code << (k - f->n);
    return value;
}

static bool binary_rows(const Field *f, const Engine *e, enum Fault fault)
{
    uint32_t a[ORDER], b[ORDER], z[ORDER];
    uint64_t wide_a[ORDER], wide_b[ORDER], wide_z[ORDER];
    const uint32_t count = f->q < LANES ? LANES : f->q;
    for (uint32_t i = 0; i < count; ++i)
        wide_a[i] = a[i] = i % f->q;
    /* Two special rows for squaring and inversion, then all ordered pairs. */
    for (uint32_t r = 0; r < f->q + 2; ++r) {
        for (uint32_t i = 0; i < count; ++i)
            wide_b[i] = b[i] = r == 0 ? a[i] : r == 1 ? f->inverse[a[i]] : r - 2;
        e->binary32(f, count, a, b, z);
        e->binary64(f, count, wide_a, wide_b, wide_z);
        if (fault == (r == 0 ? SQR32 : r == 1 ? INV32 : MUL32))
            z[count - 1] ^= 1u;
        if (fault == (r == 0 ? SQR64 : r == 1 ? INV64 : MUL64))
            wide_z[count - 1] ^= UINT64_C(1) << 63;
        for (uint32_t i = 0; i < count; ++i) {
            uint32_t expected = r == 1 ? (uint32_t)(a[i] != 0) : remainder2(f, a[i], b[i]);
            if (z[i] != expected || wide_z[i] != expected)
                return false;
        }
    }
    return true;
}

typedef struct {
    uint32_t p, d, k, f[DIM + 1];
    Matrix q, left;
} Case;

static void read_case(Case *m)
{
    m->p = read_word(7);
    require(m->p == 2 || m->p == 3 || m->p == 5 || m->p == 7, "characteristic");
    m->d = read_word(DIM);
    m->k = read_word(m->d);
    require(m->k > 0, "dimension");
    for (uint32_t i = 0; i <= m->d; ++i)
        m->f[i] = read_word(m->p - 1);
    require(m->f[m->d] == 1, "nonmonic polynomial");
    for (uint32_t i = 0; i < m->d; ++i)
        for (uint32_t j = 0; j < m->d; ++j)
            m->q.c[i][j] = read_word(m->p - 1);
    for (uint32_t i = 0; i < m->k; ++i)
        for (uint32_t j = 0; j < m->d; ++j)
            m->left.c[i][j] = read_word(m->p - 1);
}

/* Eliminate on a private copy. Each free column gives one right kernel
   vector, recorded as a row for convenient batching. */
static uint32_t rank_mod(Matrix a, uint32_t rows, uint32_t d, uint32_t p, Matrix *kernel)
{
    uint32_t rank = 0, pivot[DIM] = {0};
    for (uint32_t j = 0; j < d; ++j) {
        uint32_t h = rank;
        while (h < rows && !a.c[h][j])
            ++h;
        if (h == rows)
            continue;
        uint32_t inv = 1;
        while (a.c[h][j] * inv % p != 1)
            ++inv;
        for (uint32_t i = 0; i < d; ++i) {
            uint32_t tmp = a.c[h][i];
            a.c[h][i] = a.c[rank][i];
            a.c[rank][i] = tmp * inv % p;
        }
        for (uint32_t r = 0; r < rows; ++r) {
            if (r == rank)
                continue;
            uint32_t minus = p - a.c[r][j];
            for (uint32_t i = 0; i < d; ++i)
                a.c[r][i] = (a.c[r][i] + minus * a.c[rank][i]) % p;
        }
        pivot[j] = ++rank;
    }
    if (kernel) {
        uint32_t k = 0;
        for (uint32_t j = 0; j < d; ++j) {
            if (pivot[j])
                continue;
            for (uint32_t i = 0; i < d; ++i)
                kernel->c[k][i] = pivot[i] ? (p - a.c[pivot[i] - 1][j]) % p : (i == j);
            ++k;
        }
    }
    return rank;
}

static bool prepare(const Case *m, Matrix *a, Matrix *transpose, Matrix *right)
{
    const uint32_t d = m->d, p = m->p;
    uint32_t x[DIM] = {1};
    for (uint32_t i = 0; i < d; ++i) {
        for (uint32_t j = 0; j < d; ++j) {
            if (x[j] != m->q.c[i][j])
                return false;
            transpose->c[j][i] = a->c[i][j] = (x[j] + p - (i == j)) % p;
        }
        for (uint32_t t = 0; t < p; ++t) {
            uint32_t neg = p - x[d - 1];
            for (uint32_t j = d; j-- > 0;)
                x[j] = ((j ? x[j - 1] : 0) + neg * m->f[j]) % p;
        }
    }
    return rank_mod(*a, d, d, p, right) == d - m->k &&
           rank_mod(m->left, m->k, d, p, NULL) == m->k;
}

static bool verify_basis(const Case *m, const Engine *e, const Matrix *a,
                         const Matrix *basis, bool inject)
{
    /* Check the kernel vectors, all coordinate probes and dense probes.
       This also rejects a kernel that always returns a zero vector. */
    for (uint32_t base = 0; base < m->k + m->d + LANES; base += LANES) {
        Vectors in, out;
        for (uint32_t l = 0; l < LANES; ++l) {
            uint32_t t = base + l;
            for (uint32_t j = 0; j < m->d; ++j)
                in.c[j][l] = t < m->k ? basis->c[t][j] :
                    t < m->k + m->d ? (j == t - m->k) : (t * (j + 1) + j * j) % m->p;
        }
        e->matvec(m->p, m->d, a, &in, &out);
        if (inject)
            out.c[m->d - 1][0] ^= 1u;
        for (uint32_t i = 0; i < m->d; ++i)
            for (uint32_t l = 0; l < LANES; ++l) {
                uint32_t v = 0;
                for (uint32_t j = 0; j < m->d; ++j)
                    v = (v + a->c[i][j] * in.c[j][l]) % m->p;
                if ((base + l < m->k && v) || v != out.c[i][l])
                    return false;
            }
    }
    return true;
}

static unsigned field_faults(const Field *f, const Engine *engines[], size_t count)
{
    unsigned killed = 0;
    Field bad = *f;
    bad.inverse[1] = 0;
    require(!field_identity(&bad), "accepted wrong inverse");
    bad = *f;
    bad.trace[1] = (bad.trace[1] + 1) % f->p;
    require(!field_identity(&bad), "accepted wrong trace");
    bad = *f;
    bad.norm[1] = 0;
    require(!field_identity(&bad), "accepted wrong norm");
    killed += 3;
    for (size_t i = 0; i < count; ++i) {
        if (f->p == 2)
            for (enum Fault fault = MUL32; fault <= INV64; ++fault) {
                require(!binary_rows(f, engines[i], fault), "accepted packed bit flip");
                ++killed;
            }
        for (enum Fault fault = TRACE; fault <= NORM; ++fault) {
            require(!verify_conjugates(f, engines[i], fault), "accepted conjugate fault");
            ++killed;
        }
    }
    return killed;
}

static unsigned matrix_faults(Case m, const Engine *engines[], size_t count)
{
    Matrix a = {0}, t = {0}, r = {0};
    unsigned killed = 0;
    require(prepare(&m, &a, &t, &r), "fault test precondition");
    for (size_t i = 0; i < count; ++i) {
        require(!verify_basis(&m, engines[i], &t, &m.left, true), "accepted left residual");
        require(!verify_basis(&m, engines[i], &a, &r, true), "accepted right residual");
        killed += 2;
    }
    m.q.c[0][0] = 0;
    require(!prepare(&m, &a, &t, &r), "accepted wrong Q");
    m.q.c[0][0] = 1;
    if (m.d > 1) {
        uint32_t k = m.k;
        m.k = k == 1 ? 2 : k - 1;
        require(!prepare(&m, &a, &t, &r), "accepted wrong nullity");
        ++killed;
        m.k = k;
    }
    memset(m.left.c[0], 0, sizeof m.left.c[0]);
    require(!prepare(&m, &a, &t, &r), "accepted zero basis vector");
    return killed + 2;
}

int main(int argc, char **argv)
{
    bool bench = argc == 2 && strcmp(argv[1], "--bench") == 0;
    require(bench || argc == 1, "usage: verifier [--bench] < input");
    const Engine *engines[3];
    size_t count = dispatch(engines);
    printf("native dispatch=%s checking", engines[0]->name);
    for (size_t i = 0; i < count; ++i)
        printf(" %s", engines[i]->name);
    putchar('\n');

    const uint32_t primes[] = {2, 3, 5, 7}, degrees[] = {10, 6, 4, 3};
    uint32_t fields = 0, elements = 0, pairs = 0, vectors = 0;
    Field binary = {0}, odd = {0};
    unsigned killed = 0;
    for (size_t j = 0; j < 4; ++j) {
        uint32_t q = 1;
        for (uint32_t n = 1; n <= degrees[j]; ++n) {
            Field f = {0};
            q *= primes[j];
            read_field(&f, primes[j], n, q);
            require(field_identity(&f), "field identity");
            for (size_t i = 0; i < count; ++i) {
                require(verify_conjugates(&f, engines[i], CLEAN), "trace or norm");
                if (f.p == 2)
                    require(binary_rows(&f, engines[i], CLEAN), "binary arithmetic");
            }
            ++fields;
            elements += q;
            if (f.p == 2) {
                pairs += q * q;
                binary = f;
            }
            killed += field_faults(&f, engines, count);
            if (f.p == 3)
                odd = f;
        }
    }
    uint32_t cases = read_word(107);
    require(cases == 107, "case count");
    Matrix largest = {0};
    uint32_t p = 0, d = 0;
    for (uint32_t j = 0; j < cases; ++j) {
        Case m = {0};
        Matrix a = {0}, t = {0}, r = {0};
        read_case(&m);
        require(prepare(&m, &a, &t, &r), "Q, rank or independence");
        for (size_t i = 0; i < count; ++i) {
            require(verify_basis(&m, engines[i], &t, &m.left, false), "left kernel");
            require(verify_basis(&m, engines[i], &a, &r, false), "right kernel");
        }
        vectors += m.k;
        if (m.d > d) {
            largest = a;
            p = m.p;
            d = m.d;
        }
        killed += matrix_faults(m, engines, count);
    }
    int ch;
    do {
        ch = getchar();
    } while (isspace(ch));
    require(ch == EOF && !ferror(stdin), "trailing data or read error");
    require(vectors == 197, "basis coverage");
    printf("native fields=%" PRIu32 " elements=%" PRIu32 " binary_pairs=%" PRIu32
           " Q=%" PRIu32 " left=%" PRIu32 " right=%" PRIu32
           " differing_bits=0 mutants_rejected=%u\n",
           fields, elements, pairs, cases, vectors, vectors, killed);
    if (bench)
        benchmark(engines, count, &binary, &odd, p, d, &largest);
    return 0;
}
