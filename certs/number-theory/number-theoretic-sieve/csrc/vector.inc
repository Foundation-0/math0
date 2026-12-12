/* Included at each supported width by kernels.c. Vector operators give
   lane-wise integer arithmetic. Explicit intrinsics select the low-word
   product and pack primality flags without floating-point operations. */
#if WIDTH == 32
#define FN(name) name##_avx2
#define TARGET __attribute__((target("avx2")))
#else
#define FN(name) name##_avx512
#define TARGET __attribute__((target("avx512f")))
#endif
#define U64 FN(u64)
#define U32 FN(u32)
#define I32 FN(i32)
#define I8 FN(i8)

typedef uint64_t U64 __attribute__((vector_size(WIDTH)));
typedef uint32_t U32 __attribute__((vector_size(WIDTH)));
typedef int32_t I32 __attribute__((vector_size(WIDTH)));
typedef int8_t I8 __attribute__((vector_size(WIDTH / 4)));

static TARGET size_t FN(finish)(const struct segment *s, uint32_t low, size_t len,
                                uint8_t *bits, int8_t *mu, uint32_t *phi, struct totals *t)
{
    enum { LANES = WIDTH / 4 };
    U32 index;
    for (unsigned j = 0; j < LANES; ++j)
        index[j] = low + j;
    I32 sum_mu = {0};
    U64 sum_phi = {0};
    size_t i = 0;
    for (; i + LANES <= len; i += LANES) {
        U32 rem, partial;
        I32 sign;
        memcpy(&rem, s->rem + i, WIDTH);
        memcpy(&partial, phi + i, WIDTH);
        memcpy(&sign, s->sign + i, WIDTH);
#if WIDTH == 32
        unsigned mask = (unsigned)_mm256_movemask_ps(_mm256_castsi256_ps((__m256i)(rem == index)));
#else
        unsigned mask = _mm512_cmpeq_epi32_mask((__m512i)rem, (__m512i)index);
        bits[i / 8 + 1] = (uint8_t)(mask >> 8);
#endif
        bits[i / 8] = (uint8_t)mask;
        t->pi += (unsigned)__builtin_popcount(mask);
        index += LANES;

        I32 extra = (I32)(rem > 1u);
        sign = (sign ^ extra) - extra;
        sum_mu += sign;
        I8 narrow = __builtin_convertvector(sign, I8);
        memcpy(mu + i, &narrow, sizeof(narrow));

        U32 factor = ((rem - 1u) & (U32)extra) | (1u & ~(U32)extra);
        U32 result = partial * factor;
        memcpy(phi + i, &result, WIDTH);
        sum_phi += ((U64)result & UINT32_MAX) + ((U64)result >> 32);
    }
    for (unsigned j = 0; j < LANES; ++j)
        t->mertens += sum_mu[j];
    for (unsigned j = 0; j < LANES / 2; ++j)
        t->phi += sum_phi[j];
    return i;
}

/* One 32 x 32 -> 64 product in each lane. */
static inline TARGET U64 FN(mul32)(U64 a, U64 b)
{
#if WIDTH == 32
    return (U64)_mm256_mul_epu32((__m256i)a, (__m256i)b);
#else
    return (U64)_mm512_mul_epu32((__m512i)a, (__m512i)b);
#endif
}

/* Compose the two halves of a 64 x 64 product from four limb products.
   Each intermediate combines a limb product and at most one extra limb. */
static inline TARGET U64 FN(wide)(U64 x, U64 y, U64 *lo)
{
    U64 p = FN(mul32)(x, y);
    U64 a = FN(mul32)(x >> 32, y) + (p >> 32);
    U64 b = FN(mul32)(x, y >> 32) + (a & UINT32_MAX);
    *lo = (b << 32) | (p & UINT32_MAX);
    return FN(mul32)(x >> 32, y >> 32) + (a >> 32) + (b >> 32);
}

/* Montgomery reduction with positive inverse. For R = 2^32 or 2^64,
   q = xy n^-1 mod R makes xy - qn exactly divisible by R. The low
   halves cancel, and the quotient lies strictly between -n and n. */
static inline TARGET U64 FN(mont)(U64 x, U64 y, U64 n, U64 inv, int small)
{
    U64 hi, correction;
    if (small) {
        U64 p = FN(mul32)(x, y);
        hi = p >> 32;
        correction = FN(mul32)(FN(mul32)(p, inv), n) >> 32;
    } else {
        U64 lo;
        hi = FN(wide)(x, y, &lo);
        U64 q = FN(mul32)(lo, inv) +
                ((FN(mul32)(lo >> 32, inv) + FN(mul32)(lo, inv >> 32)) << 32);
        correction = FN(wide)(q, n, &lo);
    }
    return (hi - correction) + ((U64)(hi < correction) & n);
}

static inline TARGET int FN(all_pass)(U64 passed)
{
#if WIDTH == 32
    return _mm256_movemask_epi8((__m256i)passed) == -1;
#else
    return _mm512_cmpeq_epi64_mask((__m512i)passed, _mm512_set1_epi64(-1)) == 0xff;
#endif
}

/* Lanes hold independent bases of the same candidate, so they use
   one modulus, odd exponent and squaring schedule. */
static TARGET int FN(strong)(uint64_t n, const uint64_t *bases, int count,
                             uint64_t d, unsigned s)
{
    enum { LANES = WIDTH / 8 };
    const int small = n <= UINT32_MAX;
    uint64_t r = (uint64_t)(((__uint128_t)1 << (small ? 32 : 64)) % n);
    U64 zero = {0}, one = zero + r, modulus = zero + n, inv = zero + inverse_odd(n);
    U64 minus_one = modulus - one;
    uint64_t start = UINT64_C(1) << (63 - __builtin_clzll(d));
    for (int i = 0; i < count; i += LANES) {
        U64 base = one;
        for (int j = 0; j < LANES && i + j < count; ++j) {
            uint64_t a = bases[i + j];
            uint64_t residue = (uint64_t)((__uint128_t)a * r % n);
            if (residue)
                base[j] = residue;
        }
        U64 x = base;
        for (uint64_t bit = start >> 1; bit; bit >>= 1) {
            x = FN(mont)(x, x, modulus, inv, small);
            if (bit & d)
                x = FN(mont)(x, base, modulus, inv, small);
        }
        U64 passed = (U64)((x == one) | (x == minus_one));
        for (unsigned j = 1; j < s && !FN(all_pass)(passed); ++j) {
            x = FN(mont)(x, x, modulus, inv, small);
            passed |= (U64)(x == minus_one);
        }
        if (!FN(all_pass)(passed))
            return 0;
    }
    return 1;
}

#undef U64
#undef U32
#undef I32
#undef I8
#undef TARGET
#undef FN
