#include "kernels.h"

#include <limits.h>
#include <string.h>

#if (defined(__x86_64__) || defined(__i386__)) && \
    (defined(__GNUC__) || defined(__clang__))
#define OP_X86 1
#include <immintrin.h>
#else
#define OP_X86 0
#endif

enum { LIMIT = 64 };

int op_supported(int isa)
{
    switch (isa) {
    case OP_SCALAR:
    case OP_AUTO:
        return 1;
#if OP_X86
    case OP_AVX2:
        return !!__builtin_cpu_supports("avx2");
    case OP_AVX512F:
        return !!__builtin_cpu_supports("avx512f");
#endif
    default:
        return 0;
    }
}

static int resolve(int isa)
{
    if (isa != OP_AUTO)
        return isa;
    if (op_supported(OP_AVX512F))
        return OP_AVX512F;
    return op_supported(OP_AVX2) ? OP_AVX2 : OP_SCALAR;
}

/* Input is always either a widened int32_t or proved in [-INT64_MAX,INT64_MAX]. */
static int64_t magnitude(int64_t x)
{
    return x < 0 ? -x : x;
}

static int64_t max_abs(const int32_t *data, size_t count)
{
    int64_t maximum = 0;
    for (size_t i = 0; i < count; ++i) {
        int64_t v = magnitude(data[i]);
        if (v > maximum)
            maximum = v;
    }
    return maximum;
}

/* All three arguments are nonnegative. Bound the product before forming it. */
static int within_limit(int64_t *sum, int64_t x, int64_t y)
{
    if (x && y > (INT64_MAX - *sum) / x)
        return 0;
    *sum += x * y;
    return 1;
}

typedef struct {
    int64_t alpha[LIMIT];
    int64_t beta_next[LIMIT];
    const int32_t *coeff;
    int degree;
    int narrow;
} Clenshaw;

static int prepare(Clenshaw *p, int family, int q, int64_t xmax)
{
    int64_t next = magnitude(p->coeff[p->degree]), after = 0;
    for (int k = p->degree - 1; k >= 0; --k) {
        int a = 2, b = 1;
        if (family == OP_LEGENDRE) {
            a = 2 * k + 1;
            b = (k + 1) * (k + 1);
        } else if (family == OP_HERMITE_H) {
            b = 2 * (k + 1);
        } else if (k == 0) {
            a = 1;
        }
        p->alpha[k] = a;
        p->beta_next[k] = (int64_t)b * q * q;
        int64_t ax = a * xmax, bound = magnitude(p->coeff[k]);
        if (!within_limit(&bound, ax, next) ||
            !within_limit(&bound, p->beta_next[k], after))
            return OP_OVERFLOW;
        if (ax > INT32_MAX || next > INT32_MAX ||
            p->beta_next[k] > INT32_MAX || after > INT32_MAX)
            p->narrow = 0;
        after = next;
        next = bound;
    }
    return OP_OK;
}

static void scalar_eval(const Clenshaw *p, const int32_t *x, size_t count,
                        int64_t *out)
{
    for (size_t i = 0; i < count; ++i) {
        int64_t next = p->coeff[p->degree], after = 0;
        for (int k = p->degree - 1; k >= 0; --k) {
            int64_t v = p->coeff[k] + p->alpha[k] * x[i] * next
                        - p->beta_next[k] * after;
            after = next;
            next = v;
        }
        out[i] = next;
    }
}

typedef struct {
    int64_t row[LIMIT][LIMIT];
    int nodes;
    int degree;
    int narrow;
} Transform;

static int basis(Transform *t, int64_t maximum)
{
    int n = t->nodes;
    for (int j = 0; j < n; ++j)
        t->row[0][j] = 1;
    for (int k = 0; k <= t->degree; ++k) {
        int64_t bound = 0;
        for (int j = 0; j < n; ++j) {
            int64_t v = magnitude(t->row[k][j]);
            if (v > INT32_MAX)
                t->narrow = 0;
            if (!within_limit(&bound, v, maximum))
                return OP_OVERFLOW;

            if (k == t->degree)
                continue;
            int64_t prior = k ? t->row[k - 1][j] : 0;
            int64_t a = (2 * k + 1) * (2 * j + 1 - n);
            int64_t b = k * k * (n * n - k * k);
            int64_t limit = 0;
            if (!within_limit(&limit, magnitude(a), v) ||
                !within_limit(&limit, b, magnitude(prior)))
                return OP_OVERFLOW;
            t->row[k + 1][j] = a * t->row[k][j] - b * prior;
        }
    }
    return OP_OK;
}

static void scalar_project(const Transform *t, const int32_t *samples,
                           size_t count, size_t start, int64_t *out)
{
    for (int k = 0; k <= t->degree; ++k) {
        for (size_t i = start; i < count; ++i) {
            int64_t sum = 0;
            for (int j = 0; j < t->nodes; ++j)
                sum += t->row[k][j] * samples[j * count + i];
            out[k * count + i] = sum;
        }
    }
}

#if OP_X86
/*
 * The narrow case uses signed 32 x 32 -> 64 multiplication only after
 * checking both operands. The wide case uses vector 64-bit multiplication.
 * The per-function ISA target lowers this to partial products on processors
 * without packed 64-bit multiply. No extra instruction sets are required.
 * memcpy keeps loads and stores valid for any naturally aligned caller.
 */
#define VECTOR_KERNELS(NAME, TARGET, LANES, PRODUCT)                             \
typedef int64_t NAME##_v __attribute__((vector_size((LANES) * 8)));             \
typedef int32_t NAME##_input __attribute__((vector_size((LANES) * 4)));         \
__attribute__((target(TARGET)))                                                \
static void NAME##_eval(const Clenshaw *p, const int32_t *x, size_t count,      \
                        int64_t *out)                                          \
{                                                                              \
    typedef NAME##_v V;                                                        \
    size_t i = 0;                                                              \
    for (; i + (LANES) <= count; i += (LANES)) {                               \
        NAME##_input src;                                                      \
        memcpy(&src, x + i, sizeof src);                                       \
        V point = __builtin_convertvector(src, V);                             \
        V after = {0}, next = after + (int64_t)p->coeff[p->degree];            \
        for (int k = p->degree - 1; k >= 0; --k) {                             \
            V ax = PRODUCT(point, ((V){0} + p->alpha[k]));                     \
            V scale = (V){0} + p->beta_next[k];                                \
            V v = PRODUCT(ax, next) + (int64_t)p->coeff[k]                     \
                  - PRODUCT(scale, after);                                     \
            after = next;                                                      \
            next = v;                                                          \
        }                                                                      \
        memcpy(out + i, &next, sizeof next);                                   \
    }                                                                          \
    scalar_eval(p, x + i, count - i, out + i);                                 \
}                                                                              \
__attribute__((target(TARGET)))                                                \
static void NAME##_project(const Transform *t, const int32_t *samples,          \
                           size_t count, int64_t *out)                         \
{                                                                              \
    typedef NAME##_v V;                                                        \
    for (int k = 0; k <= t->degree; ++k) {                                     \
        for (size_t i = 0; i + (LANES) <= count; i += (LANES)) {               \
            V sum = {0};                                                       \
            for (int j = 0; j < t->nodes; ++j) {                               \
                NAME##_input src;                                              \
                memcpy(&src, samples + j * count + i, sizeof src);             \
                V value = __builtin_convertvector(src, V);                      \
                sum += PRODUCT(value, ((V){0} + t->row[k][j]));                \
            }                                                                  \
            memcpy(out + k * count + i, &sum, sizeof sum);                     \
        }                                                                      \
    }                                                                          \
    scalar_project(t, samples, count, count - count % (LANES), out);           \
}

#define NARROW4(A, B) ((V)_mm256_mul_epi32((__m256i)(A), (__m256i)(B)))
#define NARROW8(A, B) ((V)_mm512_mul_epi32((__m512i)(A), (__m512i)(B)))
#define WIDE(A, B) ((A) * (B))
VECTOR_KERNELS(narrow4, "avx2", 4, NARROW4)
VECTOR_KERNELS(wide4, "avx2", 4, WIDE)
VECTOR_KERNELS(narrow8, "avx512f", 8, NARROW8)
VECTOR_KERNELS(wide8, "avx512f", 8, WIDE)
#endif

int op_clenshaw(int isa, int family, int q, int degree, const int32_t *coeff,
                const int32_t *x, size_t count, int64_t *out)
{
    if (!coeff || !x || !out || count > SIZE_MAX / sizeof *out ||
        degree < 0 || degree > LIMIT || family < 0 || family > OP_HERMITE_H ||
        q <= 0 || q > 32768 || (q & (q - 1)) || isa < 0 || isa > OP_AUTO)
        return OP_INVALID;
    isa = resolve(isa);
    if (!op_supported(isa))
        return OP_UNSUPPORTED;
    Clenshaw p = {.coeff = coeff, .degree = degree, .narrow = 1};
    int status = prepare(&p, family, q, max_abs(x, count));
    if (status)
        return status;
#if OP_X86
    if (isa == OP_AVX512F)
        (p.narrow ? narrow8_eval : wide8_eval)(&p, x, count, out);
    else if (isa == OP_AVX2)
        (p.narrow ? narrow4_eval : wide4_eval)(&p, x, count, out);
    else
#endif
        scalar_eval(&p, x, count, out);
    return OP_OK;
}

int op_transform(int isa, int nodes, int degree, const int32_t *samples,
                 size_t count, int64_t *out)
{
    if (!samples || !out || nodes < 1 || nodes > LIMIT ||
        degree < 0 || degree >= nodes || count > SIZE_MAX / nodes / sizeof *out ||
        isa < 0 || isa > OP_AUTO)
        return OP_INVALID;
    isa = resolve(isa);
    if (!op_supported(isa))
        return OP_UNSUPPORTED;
    Transform t;
    t.nodes = nodes;
    t.degree = degree;
    t.narrow = 1;
    int status = basis(&t, max_abs(samples, nodes * count));
    if (status)
        return status;
#if OP_X86
    if (isa == OP_AVX512F)
        (t.narrow ? narrow8_project : wide8_project)(&t, samples, count, out);
    else if (isa == OP_AVX2)
        (t.narrow ? narrow4_project : wide4_project)(&t, samples, count, out);
    else
#endif
        scalar_project(&t, samples, count, 0, out);
    return OP_OK;
}
