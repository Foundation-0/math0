/* Included once per instruction set. Only these functions may issue
   vector instructions, so the surrounding code can test CPU support. */
#if LANES == 4
#define TARGET __attribute__((target("avx2")))
#define FN(name) avx2_##name
#define V __m256i
#define OP(name) _mm256_##name
#define LOAD(ptr) _mm256_loadu_si256((const void *)(ptr))
#define STORE(ptr, x) _mm256_storeu_si256((void *)(ptr), (x))
#define SPLAT(x) _mm256_set1_epi64x((long long)(x))
#define AND _mm256_and_si256
#else
#define TARGET __attribute__((target("avx512f")))
#define FN(name) avx512_##name
#define V __m512i
#define OP(name) _mm512_##name
#define LOAD(ptr) _mm512_loadu_si512(ptr)
#define STORE(ptr, x) _mm512_storeu_si512((ptr), (x))
#define SPLAT(x) _mm512_set1_epi64((long long)(x))
#define AND _mm512_and_si512
#endif
#define ADD OP(add_epi64)
#define SUB OP(sub_epi64)
#define MUL OP(mul_epu32)
#define SHL OP(slli_epi64)
#define SHR OP(srli_epi64)

/* Subtract p once if x >= p. Both inputs are below 2^63. */
TARGET static inline V FN(reduce)(V x, V p)
{
#if LANES == 4
    return SUB(x, _mm256_andnot_si256(_mm256_cmpgt_epi64(p, x), p));
#else
    return _mm512_min_epu64(x, SUB(x, p));
#endif
}

/* Split x and y into low 32 and high 29 bits. The three product
   coefficients have weights 1, 2^32 and 2^64 = 8 modulo P. The cross
   term fits in 62 bits. Its upper bits start at weight 2^61.
   Each of the three folded terms is below 2^61 + 2^33, as is the
   running residue. Their sum therefore fits in an unsigned lane.
   One final fold leaves at most P + 7 until the row is normalised. */
TARGET static inline V FN(multiply_add)(V x, V xh, V y, V residue)
{
    const V p = SPLAT(MODULUS);
    V yh = SHR(y, 32);
    V cross = ADD(MUL(x, yh), MUL(xh, y));
    V low = MUL(x, y);
    V high = SHL(MUL(xh, yh), 3);
    low = ADD(AND(low, p), SHR(low, 61));
    cross = ADD(AND(SHL(cross, 32), p), SHR(cross, 29));
    V sum = ADD(ADD(low, cross), ADD(high, residue));
    return ADD(AND(sum, p), SHR(sum, 61));
}

TARGET static void FN(triangle)(size_t n, size_t stride, const uint64_t *a,
                                const uint64_t *b, uint64_t *out)
{
    memset(out, 0, n * stride * sizeof *out);
    for (size_t i = 0; i < n; ++i) {
        uint64_t *row = out + i * stride;
        for (size_t k = 0; k <= i; ++k) {
            uint64_t factor = a[i * stride + k];
            if (factor == 0)
                continue;
            V x = SPLAT(factor), xh = SHR(x, 32);
            /* At the right edge the extra lanes of b are zero. */
            for (size_t j = 0; j <= k; j += LANES) {
                V y = LOAD(b + k * stride + j);
                STORE(row + j, FN(multiply_add)(x, xh, y, LOAD(row + j)));
            }
        }
        for (size_t j = 0; j <= i; j += LANES)
            STORE(row + j, FN(reduce)(LOAD(row + j), SPLAT(MODULUS)));
    }
}

TARGET static void FN(touchard)(size_t count, const uint64_t *lhs,
                                const uint64_t *b0, const uint64_t *b1,
                                const uint64_t *p, uint64_t *out)
{
    for (size_t i = 0; i < count; i += LANES) {
        V m = LOAD(p + i);
        V sum = ADD(LOAD(b0 + i), LOAD(b1 + i));
        /* Adding 2p puts the difference in [0, 3p). */
        V v = SUB(ADD(LOAD(lhs + i), ADD(m, m)), sum);
        STORE(out + i, FN(reduce)(FN(reduce)(v, m), m));
    }
}

/* Signed floor division by 2^30. Each signed coefficient including
   its carry has magnitude below 2^62. The bias on four lanes lets
   a logical right shift handle both signs. */
TARGET static inline V FN(carry)(V v)
{
#if LANES == 4
    return SUB(SHR(ADD(v, SPLAT(UINT64_C(1) << 62)), 30),
               SPLAT(UINT64_C(1) << 32));
#else
    return _mm512_srai_epi64(v, 30);
#endif
}

TARGET static void FN(harper)(size_t count, const uint64_t *left,
                              const uint64_t *centre, const uint64_t *right,
                              uint64_t *out)
{
    for (size_t i = 0; i < count; i += LANES) {
        V a = LOAD(left + i), b = LOAD(left + count + i);
        V c = LOAD(left + 2 * count + i);
        V d = LOAD(right + i), e = LOAD(right + count + i);
        V f = LOAD(right + 2 * count + i);
        V x = LOAD(centre + i), y = LOAD(centre + count + i);
        V z = LOAD(centre + 2 * count + i);

        /* Convolve left * right - centre^2 in base 2^30. */
        V t0 = SUB(MUL(a, d), MUL(x, x));
        V t1 = SUB(ADD(MUL(a, e), MUL(b, d)), SHL(MUL(x, y), 1));
        V t2 = SUB(ADD(ADD(MUL(a, f), MUL(b, e)), MUL(c, d)),
                   ADD(SHL(MUL(x, z), 1), MUL(y, y)));
        V t3 = SUB(ADD(MUL(b, f), MUL(c, e)), SHL(MUL(y, z), 1));
        V t4 = SUB(MUL(c, f), MUL(z, z));

        /* After four carries the sign bit tests strict inequality,
           including differences as small as minus one. */
        t1 = ADD(t1, FN(carry)(t0));
        t2 = ADD(t2, FN(carry)(t1));
        t3 = ADD(t3, FN(carry)(t2));
        t4 = ADD(t4, FN(carry)(t3));
        STORE(out + i, SHR(t4, 63));
    }
}

#undef TARGET
#undef FN
#undef V
#undef OP
#undef LOAD
#undef STORE
#undef SPLAT
#undef AND
#undef ADD
#undef SUB
#undef MUL
#undef SHL
#undef SHR
