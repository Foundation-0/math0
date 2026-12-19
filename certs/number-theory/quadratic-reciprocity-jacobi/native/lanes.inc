/* Included twice by simd.c. All calculations wrap modulo 2^64 per lane. */
#define INLINE static inline TARGET __attribute__((always_inline))
#define ADD OP(add_epi64)
#define SUB OP(sub_epi64)
#define SHL OP(slli_epi64)
#define SHR OP(srli_epi64)
#define MUL OP(mul_epu32)
#define ZERO() WORD(0)

INLINE MASK FN(less)(VEC x, VEC y)
{
#if LANES == 4
    VEC top = WORD(INT64_MIN);
    return _mm256_cmpgt_epi64(XOR(y, top), XOR(x, top));
#else
    return _mm512_cmplt_epu64_mask(x, y);
#endif
}

INLINE int FN(any)(VEC x)
{
#if LANES == 4
    return !_mm256_testz_si256(x, x);
#else
    return _mm512_test_epi64_mask(x, x) != 0;
#endif
}

/* Masked loads and stores keep a final partial vector in bounds. */
INLINE MASK FN(active)(size_t k)
{
#if LANES == 4
    return _mm256_cmpgt_epi64(WORD((int64_t)k), _mm256_setr_epi64x(0, 1, 2, 3));
#else
    return (MASK)((1u << k) - 1);
#endif
}

INLINE VEC FN(load)(const void *p, size_t k)
{
#if LANES == 4
    return _mm256_maskload_epi64(p, FN(active)(k));
#else
    return _mm512_maskz_loadu_epi64(FN(active)(k), p);
#endif
}

INLINE void FN(store)(void *p, VEC x, size_t k)
{
#if LANES == 4
    _mm256_maskstore_epi64(p, FN(active)(k), x);
#else
    _mm512_mask_storeu_epi64(p, FN(active)(k), x);
#endif
}

INLINE MASK FN(odd)(VEC x)
{
#if LANES == 4
    return EQ(AND(x, WORD(1)), WORD(1));
#else
    return _mm512_test_epi64_mask(x, WORD(1));
#endif
}

TARGET void FN(jacobi)(const int64_t *a, const uint64_t *n, int64_t *j,
                       int64_t *flip, size_t count)
{
    const VEC one = WORD(1), two = WORD(2);
    while (count) {
        size_t k = count < LANES ? count : LANES;
        VEC x = FN(load)(a, k), y = FN(load)(n, k);
        /* Both low bits set in x & y means both inputs are 3 mod 4. */
        MASK reverse = EQ(AND(AND(x, y), WORD(3)), WORD(3));
        FN(store)(flip, SUB(one, KEEP(reverse, two)), k);

        /* Store sign parity in bit 1. Take |a| with unsigned arithmetic
           so the most negative representable input stays in range. */
        MASK neg = NEG(x);
        VEC parity = KEEP(neg, y);
        x = SELECT(neg, SUB(ZERO(), x), x);
        while (FN(any)(x)) {
            /* For odd x subtract the smaller from the larger. Swapping
               odd arguments contributes the reciprocity sign. */
            MASK odd = FN(odd)(x);
            MASK swap = odd & FN(less)(x, y);
            parity = XOR(parity, KEEP(swap, AND(x, y)));
            VEC diff = SELECT(swap, SUB(y, x), SUB(x, KEEP(odd, y)));
            y = SELECT(swap, x, y);
            x = SHR(diff, 1);
            /* (2/y) is negative iff bits 1 and 2 differ. Lanes with
               x = 0 have stabilized: y = 1 contributes no sign change,
               and all other terminal denominators give symbol zero. */
            parity = XOR(parity, XOR(y, SHR(y, 1)));
        }
        FN(store)(j, KEEP(EQ(y, one), SUB(one, AND(parity, two))), k);
        a += k;
        n += k;
        j += k;
        flip += k;
        count -= k;
    }
}

/* High and (optionally) low halves of x*y. Accumulate the middle limb
   before shifting, so neither of its possible two carry bits is lost. */
INLINE VEC FN(wide)(VEC x, VEC y, VEC *low)
{
    VEC mask = WORD(UINT32_MAX);
    VEC xh = SHR(x, 32), yh = SHR(y, 32);
    VEC ll = MUL(x, y), lh = MUL(x, yh);
    VEC hl = MUL(xh, y), hh = MUL(xh, yh);
    VEC mid = ADD(SHR(ll, 32), ADD(AND(lh, mask), AND(hl, mask)));
    if (low)
        *low = ADD(ll, SHL(ADD(lh, hl), 32));
    return ADD(ADD(hh, SHR(mid, 32)), ADD(SHR(lh, 32), SHR(hl, 32)));
}

INLINE VEC FN(low)(VEC x, VEC y)
{
    VEC cross = ADD(MUL(x, SHR(y, 32)), MUL(SHR(x, 32), y));
    return ADD(MUL(x, y), SHL(cross, 32));
}

/* Subtractive Montgomery reduction, R = 2^64 and inv = n^-1 mod R.
   x*y and m*n have identical low words. Thus (x*y - m*n)/R is exactly
   the difference of high words, in (-n,n), with no 129-bit carry. */
INLINE VEC FN(mont)(VEC x, VEC y, VEC n, VEC inv)
{
    VEC lo;
    VEC hi = FN(wide)(x, y, &lo);
    VEC m = FN(low)(lo, inv);
    VEC correction = FN(wide)(m, n, NULL);
    return ADD(SUB(hi, correction), KEEP(FN(less)(hi, correction), n));
}

TARGET void FN(power)(const uint64_t *a, const uint64_t *n,
                      uint64_t *euler, uint64_t *strong, size_t count)
{
    while (count) {
        size_t k = count < LANES ? count : LANES;
        uint64_t unity[LANES], base[LANES], inverse[LANES];
        uint64_t exponent[LANES], extra[LANES];
        /* Convert to Montgomery form and split the exponent per lane.
           Masked-out lanes never reach a scalar divide or bit scan. */
        for (size_t i = 0; i < k; ++i) {
            uint64_t mod = n[i], h = mod >> 1;
            unity[i] = (uint64_t)(((__uint128_t)1 << 64) % mod);
            base[i] = (uint64_t)((__uint128_t)a[i] * unity[i] % mod);
            /* mod*mod = 1 (mod 8). Each Newton step doubles precision. */
            uint64_t v = mod;
            for (int r = 0; r < 5; ++r)
                v *= 2 - mod * v;
            inverse[i] = v;
            unsigned s = (unsigned)__builtin_ctzll(h);
            exponent[i] = (h >> s) >> 1;
            extra[i] = (UINT64_C(1) << s) >> 1;
        }
        VEC mod = FN(load)(n, k), inv = FN(load)(inverse, k);
        VEC one = FN(load)(unity, k), acc = FN(load)(base, k);
        VEC bits = FN(load)(exponent, k), tail = FN(load)(extra, k);
        VEC factor = FN(mont)(acc, acc, mod, inv);
        /* n-1 = d*2^(s+1), d odd. The initial accumulator covers bit 0
           of d, then factor and accumulator products are independent. */
        while (FN(any)(bits)) {
            MASK set = FN(odd)(bits);
            acc = SELECT(set, FN(mont)(acc, factor, mod, inv), acc);
            factor = FN(mont)(factor, factor, mod, inv);
            bits = SHR(bits, 1);
        }
        /* Accept +1 only at a^d, and -1 anywhere through a^((n-1)/2).
           The bit length of tail gives exactly s further squarings. */
        VEC minus = SUB(mod, one);
        MASK pass = EQ(acc, one) | EQ(acc, minus);
        while (FN(any)(tail)) {
            MASK done = EQ(tail, ZERO());
            acc = SELECT(done, acc, FN(mont)(acc, acc, mod, inv));
            pass |= EQ(acc, minus);
            tail = SHR(tail, 1);
        }
        FN(store)(strong, KEEP(pass, WORD(1)), k);
        FN(store)(euler, FN(mont)(acc, WORD(1), mod, inv), k);
        a += k;
        n += k;
        euler += k;
        strong += k;
        count -= k;
    }
}

#undef INLINE
#undef ADD
#undef SUB
#undef SHL
#undef SHR
#undef MUL
#undef WORD
#undef ZERO
#undef LANES
#undef TARGET
#undef FN
#undef OP
#undef VEC
#undef MASK
#undef EQ
#undef NEG
#undef KEEP
#undef SELECT
#undef AND
#undef XOR
