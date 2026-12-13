/* Included once per width. A 64-bit lane accumulates one prime's
 * contribution. All reads and writes allow unaligned vectors. */
#if AC_WIDTH == 256
#define TARGET AVX2
#define VEC __m256i
#define OP(name) _mm256_##name
#define LOCAL(name) name##_256
#define BROADCAST _mm256_set1_epi64x
#define AND _mm256_and_si256

static inline TARGET VEC LOCAL(load)(const uint32_t *x)
{
    return _mm256_cvtepu32_epi64(_mm_loadu_si128((const __m128i_u *)x));
}

static inline TARGET void LOCAL(store)(uint32_t *x, VEC v)
{
    const VEC index = _mm256_setr_epi32(0, 2, 4, 6, 0, 0, 0, 0);
    VEC packed = _mm256_permutevar8x32_epi32(v, index);
    _mm_storeu_si128((__m128i_u *)x, _mm256_castsi256_si128(packed));
}
#else
#define TARGET AVX512
#define VEC __m512i
#define OP(name) _mm512_##name
#define LOCAL(name) name##_512
#define BROADCAST _mm512_set1_epi64
#define AND _mm512_and_si512

static inline TARGET VEC LOCAL(load)(const uint32_t *x)
{
    return _mm512_cvtepu32_epi64(_mm256_loadu_si256((const __m256i_u *)x));
}

static inline TARGET void LOCAL(store)(uint32_t *x, VEC v)
{
    _mm256_storeu_si256((__m256i_u *)x, _mm512_cvtepi64_epi32(v));
}
#endif

/* For v < 2^42, replace each factor of B by d = B - p. The result is
 * below B + 4096*153 < 2p. Select the smaller unsigned low word of
 * r and r-p, since underflow puts that low word above 2^31. */
static inline TARGET VEC LOCAL(reduce)(VEC v, VEC p, VEC d)
{
    VEC r = OP(add_epi64)(AND(v, BROADCAST((1u << 30) - 1)),
                          OP(mul_epu32)(OP(srli_epi64)(v, 30), d));
    return OP(min_epu32)(r, OP(sub_epi64)(r, p));
}

static TARGET void LOCAL(partition)(size_t count, const uint32_t *offset, uint32_t *out)
{
    for (size_t j = 0; j < AC_PRIMES; j += AC_WIDTH / 64) {
        const VEC p = LOCAL(load)(primes + j);
        const VEC d = OP(sub_epi64)(BROADCAST(1u << 30), p);
        const VEC bias = OP(mul_epu32)(BROADCAST(BIAS), p);
        size_t used = 0;
        LOCAL(store)(out + j, BROADCAST(1));
        for (size_t n = 1; n < count; ++n) {
            while (offset[used] <= n)
                ++used;
            uint32_t *row = out + n * AC_PRIMES + j;
            VEC sum = bias;
            size_t i = 0;
            for (; i + 3 < used; i += 4) {
                VEC a = LOCAL(load)(row - offset[i] * AC_PRIMES);
                VEC b = LOCAL(load)(row - offset[i + 1] * AC_PRIMES);
                VEC c = LOCAL(load)(row - offset[i + 2] * AC_PRIMES);
                VEC e = LOCAL(load)(row - offset[i + 3] * AC_PRIMES);
                sum = OP(add_epi64)(sum, OP(add_epi64)(a, b));
                sum = OP(sub_epi64)(sum, OP(add_epi64)(c, e));
            }
            for (; i < used; ++i) {
                VEC term = LOCAL(load)(row - offset[i] * AC_PRIMES);
                sum = i & 2 ? OP(sub_epi64)(sum, term) : OP(add_epi64)(sum, term);
            }
            LOCAL(store)(row, LOCAL(reduce)(sum, p, d));
        }
    }
}

/* Fold at 32 bits using 2^32 = 4B. Even for a full 64-bit v this
 * yields less than 613*2^32 < 2^42. Adding another eight products
 * costs less than 8*2^60, so the next block cannot overflow. */
static inline TARGET VEC LOCAL(fold)(VEC v, VEC d4)
{
    return OP(add_epi64)(AND(v, BROADCAST(UINT32_MAX)),
                         OP(mul_epu32)(OP(srli_epi64)(v, 32), d4));
}

static inline TARGET VEC LOCAL(term)(const uint32_t *a, const uint32_t *b,
                                     size_t n, size_t i)
{
    VEC u = LOCAL(load)(a + i * AC_PRIMES);
    VEC v = LOCAL(load)(b + (n - i) * AC_PRIMES);
    return OP(mul_epu32)(u, v);
}

static TARGET void LOCAL(product)(size_t count, const uint32_t *a,
                                  const uint32_t *b, uint32_t *out)
{
    for (size_t j = 0; j < AC_PRIMES; j += AC_WIDTH / 64) {
        const VEC p = LOCAL(load)(primes + j);
        const VEC d = OP(sub_epi64)(BROADCAST(1u << 30), p);
        const VEC d4 = OP(slli_epi64)(d, 2);
        for (size_t n = 0; n < count; ++n) {
            VEC sum = BROADCAST(0);
            size_t start = 0;
            for (; start + 7 < n; start += 8) {
                VEC block = BROADCAST(0);
                for (size_t i = start; i < start + 8; ++i)
                    block = OP(add_epi64)(block, LOCAL(term)(a + j, b + j, n, i));
                sum = OP(add_epi64)(sum, block);
                sum = LOCAL(fold)(sum, d4);
            }
            for (size_t i = start; i <= n; ++i)
                sum = OP(add_epi64)(sum, LOCAL(term)(a + j, b + j, n, i));
            sum = LOCAL(fold)(sum, d4);
            LOCAL(store)(out + n * AC_PRIMES + j, LOCAL(reduce)(sum, p, d));
        }
    }
}

#undef TARGET
#undef VEC
#undef OP
#undef LOCAL
#undef BROADCAST
#undef AND
