/* Internal template included twice by engine.c. Each lane holds a complete
 * residue. The 32-bit kernel uses the spare half for double-width products. */
#if LANES == 4
#define FN(name) narrow_##name
#define ISA __attribute__((target("avx2")))
#define V __m256i
#define MASK __m256i
#define OP(name) _mm256_##name
#define SET(x) OP(set1_epi64x)(x)
#define LOAD(p) OP(loadu_si256)((const void *)(p))
#define STORE(p, x) OP(storeu_si256)((void *)(p), (x))
#define XOR(a, b) OP(xor_si256)(a, b)
#define AND(a, b) OP(and_si256)(a, b)
#define OR(a, b) OP(or_si256)(a, b)
#define EQ(a, b) OP(cmpeq_epi64)(a, b)
#define GT(a, b) OP(cmpgt_epi64)(OP(xor_si256)(a, SET(INT64_MIN)), \
                                 OP(xor_si256)(b, SET(INT64_MIN)))
#define PICK(mask, yes, no) OP(blendv_epi8)(no, yes, mask)
#define ANY(mask) (OP(movemask_epi8)(mask) != 0)
#else
#define FN(name) wide_##name
#define ISA __attribute__((target("avx512f")))
#define V __m512i
#define MASK __mmask8
#define OP(name) _mm512_##name
#define SET(x) OP(set1_epi64)(x)
#define LOAD(p) OP(loadu_si512)(p)
#define STORE(p, x) OP(storeu_si512)(p, x)
#define XOR(a, b) OP(xor_si512)(a, b)
#define AND(a, b) OP(and_si512)(a, b)
#define OR(a, b) OP(or_si512)(a, b)
#define EQ(a, b) OP(cmpeq_epi64_mask)(a, b)
#define GT(a, b) OP(cmpgt_epu64_mask)(a, b)
#define PICK(mask, yes, no) OP(mask_blend_epi64)(mask, no, yes)
#define ANY(mask) ((mask) != 0)
#endif

#define ADD(a, b) OP(add_epi64)(a, b)
#define SUB(a, b) OP(sub_epi64)(a, b)
#define MUL32(a, b) OP(mul_epu32)(a, b)
#define SHR(a, k) OP(srli_epi64)(a, k)
#define SHL(a, k) OP(slli_epi64)(a, k)
#define LO(a) AND(a, SET(UINT32_MAX))
#define HI(a) SHR(a, 32)

/* Low 64 bits. Neither target needs a packed 64-bit multiply instruction. */
static inline ISA V FN(low)(V x, V y)
{
    V cross = ADD(MUL32(HI(x), y), MUL32(x, HI(y)));
    return ADD(MUL32(x, y), SHL(cross, 32));
}

/* Exact 128-bit product split into two vectors. Adding one cross term at
 * a time bounds each middle sum by (2^32-1)^2 + (2^32-1). */
static inline ISA V FN(product)(V x, V y, V *low)
{
    V p = MUL32(x, y);
    V t = ADD(MUL32(HI(x), y), HI(p));
    V u = ADD(MUL32(x, HI(y)), LO(t));
    if (low)
        *low = OR(LO(p), SHL(u, 32));
    return ADD(MUL32(HI(x), HI(y)), ADD(HI(t), HI(u)));
}

static inline ISA V FN(inv)(V n, unsigned bits)
{
    /* For odd n, (3*n) XOR 2 gives 5 correct bits (check n mod 32).
     * Three Newton steps give the complete low word of n^-1. */
    V x = XOR(ADD(n, ADD(n, n)), SET(2));
    for (int i = 0; i < 3; ++i)
        x = MUL32(x, SUB(SET(2), MUL32(n, x)));
    if (bits == 32)
        return x;
    /* One final step from 32 to 64 bits. With x truncated to 32 bits,
     * n*x = 1 + c*2^32. Hence the missing high word is -x*c mod 2^32. */
    V c = ADD(HI(MUL32(n, x)), MUL32(HI(n), x));
    return SUB(LO(x), SHL(MUL32(x, c), 32));
}

static inline ISA V FN(mont)(V x, V y, V n, V inv, unsigned bits)
{
    V hi, sub;
    if (bits == 32) {
        V t = MUL32(x, y);
        V m = MUL32(t, inv);
        hi = HI(t);
        sub = HI(MUL32(m, n));
    } else {
        V low;
        hi = FN(product)(x, y, &low);
        V m = FN(low)(low, inv);
        sub = FN(product)(m, n, NULL);
    }
    return ADD(SUB(hi, sub), PICK(GT(sub, hi), n, SET(0)));
}

/* Consume exponent bits from the right. The two Montgomery products in a
 * round are independent. Lanes with an exhausted exponent retain v. */
static inline ISA V FN(power)(V n, V x, V one, V e, V s, unsigned bits, int strong)
{
    V inv = FN(inv)(n, bits);
    V v = one;
    while (ANY(GT(e, SET(0)))) {
        V candidate = FN(mont)(v, x, n, inv, bits);
        x = FN(mont)(x, x, n, inv, bits);
        v = PICK(EQ(AND(e, SET(1)), SET(1)), candidate, v);
        e = SHR(e, 1);
    }
    if (!strong)
        return FN(mont)(v, SET(1), n, inv, bits);

    V neg = SUB(n, one);
    MASK pass = EQ(v, one) | EQ(v, neg);
    for (int i = 1; ANY(GT(s, SET(i)) & ~pass); ++i) {
        v = FN(mont)(v, v, n, inv, bits);
        pass |= GT(s, SET(i)) & EQ(v, neg);
    }
    return PICK(pass, SET(1), SET(0));
}

/* Conversion into Montgomery form uses one exact scalar division per
 * input and one per identity. All exponent and MR rounds are packed. */
#define PACKED_POWER(BITS, T)                                                     \
static ISA size_t FN(power##BITS)(size_t count, const T *n, const T *a,           \
                                  const T *exp, T *out)                           \
{                                                                                 \
    size_t i = 0;                                                                 \
    for (; count - i >= LANES; i += LANES) {                                      \
        uint64_t mod[LANES], x[LANES], unit[LANES], e[LANES], s[LANES] = {0};     \
        for (size_t j = 0; j < LANES; ++j) {                                      \
            mod[j] = n[i + j];                                                    \
            unit[j] = encode(1, mod[j], BITS);                                    \
            x[j] = encode(a[i + j], mod[j], BITS);                                \
            if (exp) {                                                            \
                e[j] = exp[i + j];                                                \
            } else {                                                              \
                s[j] = (unsigned)__builtin_ctzll(mod[j] - 1);                      \
                e[j] = (mod[j] - 1) >> s[j];                                      \
            }                                                                     \
        }                                                                         \
        V result = FN(power)(LOAD(mod), LOAD(x), LOAD(unit), LOAD(e), LOAD(s),    \
                             BITS, exp == NULL);                                  \
        STORE(x, result);                                                         \
        for (size_t j = 0; j < LANES; ++j)                                        \
            out[i + j] = (T)x[j];                                                 \
    }                                                                             \
    return i;                                                                     \
}
PACKED_POWER(32, uint32_t)
PACKED_POWER(64, uint64_t)
#undef PACKED_POWER

static ISA size_t FN(pock)(size_t count, const uint64_t *n, const uint64_t *f,
                           const uint64_t *r, uint64_t *out)
{
    size_t i = 0;
    const V zero = SET(0), one = SET(1);
    for (; count - i >= LANES; i += LANES) {
        V m = LOAD(n + i), x = LOAD(f + i), y = LOAD(r + i);
        V lo, hi = FN(product)(x, y, &lo);
        MASK ok = GT(m, SET(2)) & EQ(lo, SUB(m, one)) & EQ(hi, zero);
        hi = FN(product)(x, x, &lo);
        ok &= GT(hi, zero) | GT(lo, m);

        /* Binary gcd. Discard pairs with a common factor 2, then keep a
         * odd. Every step halves b or replaces the larger odd operand
         * by half the difference. Finished lanes keep b = 0. */
        MASK odd = EQ(AND(x, one), one);
        ok &= odd | EQ(AND(y, one), one);
        V a = PICK(odd, x, y);
        V b = PICK(ok, PICK(odd, y, x), zero);
        while (ANY(GT(b, zero))) {
            MASK subtract = EQ(AND(b, one), one);
            MASK swap = subtract & GT(a, b);
            V small = PICK(swap, b, a);
            V large = PICK(swap, a, b);
            a = small;
            b = SHR(SUB(large, PICK(subtract, small, zero)), 1);
        }
        STORE(out + i, PICK(ok & EQ(a, one), one, zero));
    }
    return i;
}

/* If d is odd, k = t/d is uniquely determined modulo 2^64.
 * Multiplying the candidate quotient back needs only the high word. */
static inline ISA MASK FN(divides_odd)(V d, V t)
{
    V k = FN(low)(t, FN(inv)(d, 64));
    return EQ(FN(product)(d, k, NULL), SET(0));
}

static ISA size_t FN(korselt)(size_t count, const uint64_t *n, const uint64_t *q,
                              uint64_t *out)
{
    size_t i = 0;
    const V zero = SET(0), one = SET(1);
    for (; count - i >= LANES; i += LANES) {
        /* q | n and (q-1) | (n-1) iff q(q-1) | (n-q), by coprimality.
         * A proper divisor satisfying both has n >= q + q(q-1) = q^2.
         * Thus q fits in 32 bits and q(q-1) fits in 64. */
        V m = LOAD(n + i), d = LOAD(q + i);
        MASK ok = GT(d, one) & GT(m, d) & EQ(HI(d), zero);
        V a = MUL32(d, SUB(d, one)), t = SUB(m, d);
        V power = AND(a, SUB(zero, a));
        ok &= EQ(AND(t, SUB(power, one)), zero);
        /* The even one of q, q-1 has at most 31 trailing zeros. */
        for (int s = 16; s > 0; s >>= 1) {
            MASK shift = EQ(AND(a, SET((INT64_C(1) << s) - 1)), zero);
            a = PICK(shift, SHR(a, s), a);
        }
        ok &= FN(divides_odd)(a, t);
        STORE(out + i, PICK(ok, one, zero));
    }
    return i;
}

#undef HI
#undef LO
#undef SHL
#undef SHR
#undef MUL32
#undef SUB
#undef ADD
#undef ANY
#undef PICK
#undef GT
#undef EQ
#undef OR
#undef XOR
#undef AND
#undef STORE
#undef LOAD
#undef SET
#undef OP
#undef MASK
#undef V
#undef ISA
#undef FN
