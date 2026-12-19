#define _POSIX_C_SOURCE 200809L
/* Reduced Burau specialization. Each inverse contributes a factor t so all
 * intermediate matrices and all comparisons are over the integers. */
#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

int verify_packed(int benchmark);

enum { DIM = 5, MAX_LEN = 260, BITS = 27, BASE = 1 << BITS,
       DIGITS = 1 + 4 * MAX_LEN / BITS, POINTS = 5, LANES = 32 };
static const int points[POINTS] = {-3, -2, 2, 3, 5};

typedef struct {
    int d, len, letter[MAX_LEN];
} Word;

static void append(Word *w, int g)
{
    if (g == 0 || g < -w->d || g > w->d || w->len >= MAX_LEN) {
        fputs("invalid braid generator or word length\n", stderr);
        exit(EXIT_FAILURE);
    }
    w->letter[w->len++] = g;
}

static Word product(Word a, Word b)
{
    if (a.d != b.d) {
        fputs("inconsistent strand counts\n", stderr);
        exit(EXIT_FAILURE);
    }
    for (int i = 0; i < b.len; ++i)
        append(&a, b.letter[i]);
    return a;
}

static Word inverse(Word w)
{
    Word r = {.d = w.d};
    for (int i = w.len; i > 0; --i)
        append(&r, -w.letter[i-1]);
    return r;
}

static Word conjugate(Word h, Word a)
{
    return product(product(inverse(h), a), h);
}

static Word commutator(Word a, Word b)
{
    return product(product(inverse(a), inverse(b)), product(a, b));
}

/* Bigelow, "The Burau representation is not faithful for n = 5", section 3,
 * and a derived pair of conjugates of sigma_3. */
static void kernel_words(Word *original, Word *derived)
{
    Word p = {4, 10, {-3, 2, 1, 1, 2, 4, 4, 4, 3, 2}};
    Word q = {4, 16, {-4, 3, 2, -1, -1, 2, 1, 1, 2, 2, 1, 4, 4, 4, 4, 4}};
    Word a = conjugate(p, (Word){4, 1, {4}});
    Word b = conjugate(q, (Word){4, 8, {4, 3, 2, 1, 1, 2, 3, 4}});
    *original = commutator(a, b);

    Word s = {4, 1, {3}}, h = product((Word){4, 2, {-4, -3}}, p);
    Word k = product(h, b);
    *derived = commutator(conjugate(h, s), conjugate(k, s));
}

/* Rows 0 and d+1 are zero sentinels. Lane c*POINTS+k holds column c at
 * points[k]. Each entry has unsigned low digits and a signed top digit.
 * The maximum row sum per cleared generator is 11 < 16. Thus every prefix
 * of a length L evaluation has entries bounded by 11^L <= 2^(4L).
 * With 1+floor(4L/27) digits, the top digit stays in [-BASE, BASE).
 * Each unnormalized step has magnitude <= 11*BASE+12 < INT32_MAX. */
typedef struct {
    int32_t row[DIM+2][DIGITS][LANES];
} Batch;

typedef void (*Evaluate)(const Word *, Batch *);
typedef struct {
    const char *name;
    Evaluate evaluate;
} Engine;

static int digits(const Word *w)
{
    return 1 + 4 * w->len / BITS;
}

/* Euclidean division by BASE, avoiding right shift of a signed negative. */
static int32_t quotient(int32_t x)
{
    return (int32_t)(((uint32_t)x ^ UINT32_C(0x80000000)) >> BITS) - 16;
}

static void scalar(const Word *w, Batch *out)
{
    int top = digits(w) - 1;
    memset(out, 0, sizeof(*out));
    for (int h = 0; h < POINTS * w->d; ++h) {
        int t = points[h % POINTS];
        int32_t a[DIM+2][DIGITS] = {{0}};
        a[h / POINTS + 1][0] = 1;
        for (int j = w->len; j > 0; --j) {
            int g = w->letter[j-1], i = abs(g);
            /* Update i first while both neighboring rows are unscaled. */
            for (int u = 0; u < (g > 0 ? 1 : w->d); ++u) {
                int r = 1 + (i - 1 + u) % w->d;
                int32_t carry = 0;
                for (int b = 0; b <= top; ++b) {
                    int32_t x = a[r][b];
                    if (r == i)
                        x = t*a[i-1][b] - (g > 0 ? t : 1)*x + a[i+1][b];
                    else
                        x *= t;
                    x += carry;
                    carry = quotient(x);
                    a[r][b] = b == top ? x : x - carry*BASE;
                }
            }
        }
        for (int r = 1; r <= w->d; ++r)
            for (int b = 0; b <= top; ++b)
                out->row[r][b][h] = a[r][b];
    }
}

#if defined(__x86_64__) || defined(__i386__)
#define FUNCTION avx2
#define TARGET "avx2"
#define WIDTH 8
#include "burau_vector.h"
#define FUNCTION avx512f
#define TARGET "avx512f"
#define WIDTH 16
#include "burau_vector.h"
#endif

static Engine engines[3] = {{"scalar", scalar}};
static int engine_count = 1;

static void dispatch(void)
{
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[engine_count++] = (Engine){"AVX2", avx2};
    if (__builtin_cpu_supports("avx512f"))
        engines[engine_count++] = (Engine){"AVX-512F", avx512f};
#endif
}

/* An unbounded reference multiplies on the right, updating columns in
 * forward word order. No digit arithmetic, SIMD, or row update is reused. */
typedef struct { mpz_t entry[DIM][DIM]; } Matrix;

static void init_matrix(Matrix *a, int d)
{
    for (int r = 0; r < d; ++r)
        for (int c = 0; c < d; ++c)
            mpz_init(a->entry[r][c]);
}

static void clear_matrix(Matrix *a, int d)
{
    for (int r = 0; r < d; ++r)
        for (int c = 0; c < d; ++c)
            mpz_clear(a->entry[r][c]);
}

static int reference(Matrix *a, const Word *w, int t)
{
    mpz_t tmp;
    mpz_init(tmp);
    int negatives = 0;
    for (int i = 0; i < w->d; ++i)
        mpz_set_ui(a->entry[i][i], 1);
    for (int j = 0; j < w->len; ++j) {
        int g = w->letter[j], i = abs(g)-1;
        negatives += g < 0;
        for (int r = 0; r < w->d; ++r) {
            mpz_t *row = a->entry[r];
            if (g < 0)
                for (int c = 0; c < w->d; ++c)
                    if (c != i)
                        mpz_mul_si(row[c], row[c], t);
            mpz_mul_si(tmp, row[i], t);
            if (i > 0)
                mpz_add(row[i-1], row[i-1], tmp);
            if (i+1 < w->d)
                mpz_add(row[i+1], row[i+1], row[i]);
            mpz_neg(row[i], g < 0 ? row[i] : tmp);
        }
    }
    mpz_clear(tmp);
    return negatives;
}

static void decode(Matrix *a, const Word *w, const Batch *batch, int point)
{
    int top = digits(w) - 1;
    for (int r = 0; r < w->d; ++r) {
        for (int c = 0; c < w->d; ++c) {
            int h = c*POINTS + point;
            mpz_ptr x = a->entry[r][c];
            mpz_set_si(x, batch->row[r+1][top][h]);
            for (int b = top-1; b >= 0; --b) {
                mpz_mul_2exp(x, x, BITS);
                mpz_add_ui(x, x, batch->row[r+1][b][h]);
            }
        }
    }
}

/* Laplace expansion over the remaining columns, d <= 5. */
static void determinant(mpz_t result, const Matrix *a, int row, unsigned cols)
{
    if (!cols) {
        mpz_set_ui(result, 1);
        return;
    }
    mpz_set_ui(result, 0);
    mpz_t minor;
    mpz_init(minor);
    int positive = 1;
    for (int c = 0; c < DIM; ++c) {
        unsigned bit = 1u << c;
        if (!(cols & bit))
            continue;
        mpz_srcptr entry = a->entry[row][c];
        if (mpz_sgn(entry)) {
            determinant(minor, a, row+1, cols ^ bit);
            if (positive)
                mpz_addmul(result, entry, minor);
            else
                mpz_submul(result, entry, minor);
        }
        positive = !positive;
    }
    mpz_clear(minor);
}

static int determinant_ok(const Matrix *a, const Word *w, int t, int negatives)
{
    mpz_t actual, expected;
    mpz_inits(actual, expected, NULL);
    determinant(actual, a, 0, (1u << w->d) - 1u);
    int e = w->len - 2*negatives;
    /* det(t^q M) = t^(qd) (-t)^e. Here qd+e >= 0. */
    mpz_set_si(expected, t);
    mpz_pow_ui(expected, expected, negatives*w->d + e);
    if (e % 2)
        mpz_neg(expected, expected);
    int ok = mpz_cmp(actual, expected) == 0;
    mpz_clears(actual, expected, NULL);
    return ok;
}

/* Compare t^left * A to t^right * B, with nonnegative powers. */
static int same(const Matrix *a, int left, const Matrix *b, int right, int d, int t)
{
    mpz_t p, q, u, v;
    mpz_inits(p, q, u, v, NULL);
    mpz_set_si(p, t);
    mpz_pow_ui(p, p, left);
    mpz_set_si(q, t);
    mpz_pow_ui(q, q, right);
    int equal = 1;
    for (int r = 0; r < d; ++r)
        for (int c = 0; c < d; ++c) {
            mpz_mul(u, p, a->entry[r][c]);
            mpz_mul(v, q, b->entry[r][c]);
            equal &= mpz_cmp(u, v) == 0;
        }
    mpz_clears(p, q, u, v, NULL);
    return equal;
}

static int cases, mutations;

static void require(int ok, const char *name, int n, int t, const char *detail)
{
    if (!ok) {
        fprintf(stderr, "Burau %s B%d t=%d failed: %s\n", name, n, t, detail);
        exit(EXIT_FAILURE);
    }
}

static void evaluate_all(const Word *w, Batch *batch, const char *name)
{
    Batch other;
    scalar(w, batch);
    for (int i = 1; i < engine_count; ++i) {
        engines[i].evaluate(w, &other);
        require(memcmp(batch, &other, sizeof(other)) == 0,
                name, w->d+1, 0, engines[i].name);
    }
}

static int check_one(Matrix *a, const Batch *batch, const Word *w, int k,
                     const char *name)
{
    int t = points[k];
    Matrix oracle;
    init_matrix(&oracle, w->d);
    int q = reference(&oracle, w, t);
    decode(a, w, batch, k);
    require(same(a, 0, &oracle, 0, w->d, t), name, w->d+1, t, "integer reference");
    require(determinant_ok(a, w, t, q), name, w->d+1, t, "determinant");
    clear_matrix(&oracle, w->d);
    return q;
}

enum Relation { EQUAL, DISTINCT, FULL_TWIST };

static void check(const char *name, Word lhs, Word rhs, enum Relation relation)
{
    Batch x, y;
    Matrix a, b;
    int d = lhs.d;
    require(d == rhs.d, name, d+1, 0, "dimension");
    evaluate_all(&lhs, &x, name);
    evaluate_all(&rhs, &y, name);
    init_matrix(&a, d);
    init_matrix(&b, d);
    for (int k = 0; k < POINTS; ++k) {
        int p = check_one(&a, &x, &lhs, k, name);
        int q = check_one(&b, &y, &rhs, k, name);
        int extra = relation == FULL_TWIST ? d+1 : 0;
        int equal = same(&a, q, &b, p+extra, d, points[k]);
        require(equal == (relation != DISTINCT), name, d+1, points[k], "relation");
    }
    clear_matrix(&a, d);
    clear_matrix(&b, d);
    ++cases;
}

static void relations(int n)
{
    int d = n-1;
    Word id = {.d = d}, delta = id;
    for (int j = d; j >= 1; --j)
        for (int i = 1; i <= j; ++i)
            append(&delta, i);
    Word full = product(delta, delta);
    check("full twist scalar", full, id, FULL_TWIST);
    for (int i = 1; i <= d; ++i) {
        Word s = {d, 1, {i}}, flip = {d, 1, {n-i}};
        check("generator vs inverse", s, inverse(s), DISTINCT);
        check("right inverse", product(s, inverse(s)), id, EQUAL);
        check("left inverse", product(inverse(s), s), id, EQUAL);
        check("flip", product(delta, s), product(flip, delta), EQUAL);
        check("centrality", product(full, s), product(s, full), EQUAL);
        if (i < d)
            check("Artin", (Word){d, 3, {i, i+1, i}},
                  (Word){d, 3, {i+1, i, i+1}}, EQUAL);
        for (int j = i+2; j <= d; ++j)
            check("far", (Word){d, 2, {i, j}}, (Word){d, 2, {j, i}}, EQUAL);
    }
    check("noncommutativity", (Word){d, 2, {1, 2}}, (Word){d, 2, {2, 1}}, DISTINCT);
}

static void mutation_tests(Word w)
{
    Matrix a, id;
    Batch good, bad;
    scalar(&w, &good);
    init_matrix(&a, w.d);
    init_matrix(&id, w.d);
    for (int i = 0; i < w.d; ++i)
        mpz_set_ui(id.entry[i][i], 1);
    int q = 0;
    for (int j = 0; j < w.len; ++j)
        q += w.letter[j] < 0;
    require(q == 61 && w.len == 122, "kernel", 5, 0, "word counts");
    for (int k = 0; k < POINTS; ++k) {
        int t = points[k];
        decode(&a, &w, &good, k);
        mpz_add_ui(a.entry[0][0], a.entry[0][0], 1);
        require(!determinant_ok(&a, &w, t, q), "mutation", 5, t, "determinant");
        ++mutations;
    }
    /* Change one generator, preserving the exponent sum, then check that
     * every specialization detects the broken identity on each engine. */
    int first = w.letter[0];
    w.letter[0] = (first > 0 ? 1 : -1) * (abs(first) == 1 ? 2 : 1);
    for (int i = 0; i < engine_count; ++i) {
        engines[i].evaluate(&w, &bad);
        for (int k = 0; k < POINTS; ++k) {
            decode(&a, &w, &bad, k);
            require(!same(&a, 0, &id, q, w.d, points[k]), "mutation", 5,
                    points[k], engines[i].name);
            ++mutations;
        }
    }
    w.letter[0] = first;
    /* Corrupt one bit in each output entry, varying its digit and position. */
    bad = good;
    for (int r = 1; r <= w.d; ++r)
        for (int h = 0; h < POINTS*w.d; ++h) {
            int b = (h+r) % digits(&w);
            bad.row[r][b][h] ^= 1 << ((h+2*r) % BITS);
            int t = points[h % POINTS];
            decode(&a, &w, &bad, h % POINTS);
            require(memcmp(&good, &bad, sizeof(good)) != 0 &&
                    !same(&a, 0, &id, q, w.d, t), "mutation", 5, t, "bit comparison");
            bad.row[r][b][h] = good.row[r][b][h];
            ++mutations;
        }
    clear_matrix(&a, w.d);
    clear_matrix(&id, w.d);
}

static double measure(Evaluate run, const Word *w, const Batch *expected)
{
    enum { SAMPLES = 7, REPEATS = 64 };
    Evaluate volatile call = run;
    Batch out;
    double samples[SAMPLES];
    call(w, &out);
    for (int i = 0; i < SAMPLES; ++i) {
        struct timespec start, end;
        if (clock_gettime(CLOCK_MONOTONIC, &start))
            return 0;
        for (int j = 0; j < REPEATS; ++j)
            call(w, &out);
        if (clock_gettime(CLOCK_MONOTONIC, &end) || memcmp(&out, expected, sizeof(out)))
            return 0;
        double ns = 1e9 * (end.tv_sec - start.tv_sec) + (end.tv_nsec - start.tv_nsec);
        int slot = i;
        while (slot > 0 && samples[slot-1] > ns) {
            samples[slot] = samples[slot-1];
            --slot;
        }
        samples[slot] = ns;
    }
    return samples[SAMPLES / 2] / REPEATS;
}

static void benchmark(Word w)
{
    Batch expected;
    scalar(&w, &expected);
    double baseline = 0;
    for (int i = 0; i < engine_count; ++i) {
        double ns = measure(engines[i].evaluate, &w, &expected);
        require(ns > 0, "benchmark", 5, 0, engines[i].name);
        if (i == 0)
            baseline = ns;
        printf("Burau %s %.2f ns/5-point batch speedup=%.2fx\n",
               engines[i].name, ns, baseline / ns);
    }
}

int main(int argc, char **argv)
{
    int timing = argc == 2 && strcmp(argv[1], "--bench") == 0;
    if (argc != 1 && !timing) {
        fputs("usage: verifier [--bench]\n", stderr);
        return EXIT_FAILURE;
    }
    dispatch();
    for (int n = 3; n <= 6; ++n)
        relations(n);
    Word w, derived;
    kernel_words(&w, &derived);
    require(derived.len == 260, "derived", 5, 0, "word length");
    check("Bigelow", w, (Word){.d = 4}, EQUAL);
    check("derived conjugates", derived, (Word){.d = 4}, EQUAL);
    mutation_tests(w);
    printf("Burau pairs=%d points=%d determinants=%d engines=%d "
           "differing_bits=0 mutations_rejected=%d\n",
           cases, POINTS, 2*cases*POINTS, engine_count, mutations);
    if (timing)
        benchmark(w);
    return verify_packed(timing) ? EXIT_FAILURE : EXIT_SUCCESS;
}
