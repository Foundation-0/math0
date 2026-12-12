/* Compile this arithmetic once per instruction set. Each lane works in its
   own prime field. There are no reductions across lanes or scalar tails. */
#include "engine.h"

#include <stddef.h>
#include <string.h>

#if defined(USE_AVX512F)
#include <immintrin.h>
typedef __m512i word;
#define RUN avx512f
#define ADD _mm512_add_epi32
#define SUB _mm512_sub_epi32
#define MUL _mm512_mullo_epi32
#define MIN _mm512_min_epu32
#define SHR _mm512_srli_epi32
#define SPLAT(k) _mm512_set1_epi32((int)(k))
#define ZERO _mm512_setzero_si512()
#elif defined(USE_AVX2)
#include <immintrin.h>
typedef __m256i word;
#define RUN avx2
#define ADD _mm256_add_epi32
#define SUB _mm256_sub_epi32
#define MUL _mm256_mullo_epi32
#define MIN _mm256_min_epu32
#define SHR _mm256_srli_epi32
#define SPLAT(k) _mm256_set1_epi32((int)(k))
#define ZERO _mm256_setzero_si256()
#else
typedef uint32_t word;
#define RUN scalar
#define ADD(a,b) ((a) + (b))
#define SUB(a,b) ((a) - (b))
#define MUL(a,b) ((a) * (b))
#define SHR(a,b) ((a) >> (b))
#define SPLAT(k) ((uint32_t)(k))
#define ZERO UINT32_C(0)
static inline word MIN(word a, word b)
{
    return a < b ? a : b;
}
#endif

#define ONE SPLAT(1)

enum { LANES = sizeof(word) / sizeof(uint32_t) };
_Static_assert(PRIMES % LANES == 0, "partial SIMD group");

static inline word load(const uint32_t *src)
{
    word v;
    memcpy(&v, src, sizeof v);
    return v;
}

static inline void store(uint32_t *dst, word v)
{
    memcpy(dst, &v, sizeof v);
}

/* x < 2q. An unsigned underflow makes x-q the larger candidate. */
static inline word normalise(word x, word q)
{
    return MIN(x, SUB(x, q));
}

/* For 0 <= a,b <= q < 1024, x = ab < 2^20. With t = floor(2^20/q),
   xt <= q 2^20 < 2^30, and floor(xt/2^20) misses floor(x/q) by at most
   one. A single conditional subtraction completes the reduction. */
static inline word product(word a, word b, word q, word t)
{
    word x = MUL(a, b);
    word quotient = SHR(MUL(x, t), SHIFT);
    return normalise(SUB(x, MUL(quotient, q)), q);
}

static int is_prime(unsigned n)
{
    for (unsigned k = 2; k * k <= n; ++k)
        if (n % k == 0)
            return 0;
    return n >= 2;
}

void RUN(const fields *f, results *out, enum fault fault)
{
    for (size_t i = 0; i < PRIMES; i += LANES) {
        word q = load(f->prime + i);
        word t = load(f->reciprocal + i);
        word b[LIMIT + 1];
        word choose[LIMIT + 2] = {ONE};

        for (unsigned m = 0; m <= LIMIT; ++m) {
            /* Update Pascal's row backwards, then solve for B_m. */
            for (unsigned j = m + 1; j > 0; --j)
                choose[j] = normalise(ADD(choose[j], choose[j - 1]), q);
            word inv = load(f->inverse[m + 1] + i);
            word sum = ZERO;
            unsigned first = (fault == DROP_CONSTANT && m == LIMIT) ? 1u : 0u;
            for (unsigned k = first; k < m; ++k) {
                word term = product(choose[k], b[k], q, t);
                sum = normalise(ADD(sum, term), q);
            }
            b[m] = m ? product(SUB(q, sum), inv, q, t) : ONE;
            store(out->data[BERNOULLI + m] + i, b[m]);

            if (m > 0 && m % 2 == 0) {
                word shifted = b[m], den = ONE;
                for (unsigned r = 2; r <= m + 1; ++r) {
                    if (m % (r - 1) != 0 || !is_prime(r))
                        continue;
                    if (fault != DROP_RECIPROCAL || r != 3)
                        shifted = normalise(ADD(shifted, load(f->inverse[r] + i)), q);
                    if (fault != DROP_FACTOR || r != 5)
                        den = product(den, SPLAT(r), q, t);
                }
                store(out->data[SHIFTED + m / 2 - 1] + i, shifted);
                store(out->data[DENOMINATOR + m / 2 - 1] + i, den);
            }

            if (m >= EXPONENTS)
                continue;
            /* Faulhaber's polynomial uses B1 = +1/2 and ends in x. */
            word coeff[EXPONENTS];
            for (unsigned k = 1; k <= m; ++k) {
                word c = (k == 1 && fault != NEGATIVE_B1) ? SUB(q, b[k]) : b[k];
                coeff[k] = product(choose[k], c, q, t);
            }
            if (fault == WRONG_DIVISOR)
                inv = load(f->inverse[m + 2] + i);
            for (unsigned s = 0; s < SAMPLES; ++s) {
                word x = load(f->argument[s] + i);
                word value = ONE;
                for (unsigned k = 1; k <= m; ++k)
                    value = normalise(ADD(product(value, x, q, t), coeff[k]), q);
                if (fault != MISSING_POWER)
                    value = product(value, x, q, t);
                store(out->data[SUMS + m * SAMPLES + s] + i, product(value, inv, q, t));
            }
        }
    }
}
