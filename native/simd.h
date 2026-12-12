/* Included once per register width. The baseline translation unit needs
   neither instruction set. All loads and stores allow unaligned pointers. */
#if LANES == 8
#define TARGET __attribute__((target("avx2")))
#define FN(name) avx2_##name
#define V __m256i
#define SET64 _mm256_set1_epi64x
#define AND _mm256_and_si256
#define XOR _mm256_xor_si256
#define OP(name) _mm256_##name
#define LOAD(p) _mm256_loadu_si256((const void *)(p))
#define STORE(p, v) _mm256_storeu_si256((void *)(p), (v))
#define GT(a, b) ((uint32_t)_mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpgt_epi64((a), (b)))))
#else
#define TARGET __attribute__((target("avx512f")))
#define FN(name) avx512_##name
#define V __m512i
#define SET64 _mm512_set1_epi64
#define AND _mm512_and_si512
#define XOR _mm512_xor_si512
#define OP(name) _mm512_##name
#define LOAD(p) _mm512_loadu_si512(p)
#define STORE(p, v) _mm512_storeu_si512((p), (v))
#define GT(a, b) ((uint32_t)_mm512_cmpgt_epi64_mask((a), (b)))
#endif

/* The low 64 bits of a signed product and unsigned product coincide.
   With base B=2^32 we only need a0*b0 + B*(a1*b0 + a0*b1).
   in_range() guarantees the signed mathematical result fits. */
TARGET static inline V FN(product)(V a, V b, bool narrow)
{
    if (narrow)
        return OP(mul_epi32)(a, b);
    V cross = OP(add_epi64)(OP(mul_epu32)(OP(srli_epi64)(a, 32), b),
                            OP(mul_epu32)(a, OP(srli_epi64)(b, 32)));
    return OP(add_epi64)(OP(mul_epu32)(a, b), OP(slli_epi64)(cross, 32));
}

TARGET static void FN(multiply)(const struct product *p, int64_t *y)
{
    for (unsigned i = 0; i < p->m; i += LANES) {
        V lo = OP(set1_epi32)(0), hi = lo;
        for (unsigned j = 0; j < p->m; ++j) {
            V b = SET64(p->x[j]);
            V a0 = LOAD(&p->col[j][i]), a1 = LOAD(&p->col[j][i + LANES / 2]);
            lo = OP(add_epi64)(lo, FN(product)(a0, b, p->narrow));
            hi = OP(add_epi64)(hi, FN(product)(a1, b, p->narrow));
        }
        STORE(y + i, lo);
        STORE(y + i + LANES / 2, hi);
    }
}

TARGET static bool FN(signs)(const struct product *p, const int64_t *y)
{
    V zero = OP(set1_epi32)(0);
    uint32_t negative = 0, positive = 0;
    for (unsigned i = 0; i < p->m; i += LANES / 2) {
        negative |= GT(zero, LOAD(p->x + i)) << i;
        positive |= GT(LOAD(y + i), zero) << i;
    }
    uint32_t active = UINT32_MAX >> (CAP - p->m);
    return p->x[0] > 0 && !(negative & active) &&
           !(positive & active & (UINT32_MAX << p->d));
}

TARGET static inline V FN(weight)(V x)
{
    V m1 = OP(set1_epi32)(0x55555555), m2 = OP(set1_epi32)(0x33333333);
    x = OP(sub_epi32)(x, AND(OP(srli_epi32)(x, 1), m1));
    x = OP(add_epi32)(AND(x, m2), AND(OP(srli_epi32)(x, 2), m2));
    x = AND(OP(add_epi32)(x, OP(srli_epi32)(x, 4)), OP(set1_epi32)(0x0f0f0f0f));
    return OP(srli_epi32)(OP(mullo_epi32)(x, OP(set1_epi32)(0x01010101)), 24);
}

TARGET static void FN(enumerate)(const struct binary *code, struct enumeration *out)
{
    uint32_t *words = out->words;
    words[0] = 0;
    for (unsigned b = 0; b < code->k; ++b) {
        unsigned half = 1u << b;
        V row = OP(set1_epi32)((int)code->rows[b]);
        if (half < LANES) {
            for (unsigned i = 0; i < half; ++i)
                words[half + i] = words[i] ^ code->rows[b];
        } else {
            for (unsigned i = 0; i < half; i += LANES)
                STORE(&words[half + i], XOR(LOAD(&words[i]), row));
        }
    }
    memset(out->histogram, 0, sizeof out->histogram);
    unsigned total = 1u << code->k;
    if (total < LANES) {
        for (unsigned i = 0; i < total; ++i)
            ++out->histogram[weight(words[i])];
        return;
    }

    /* Each lane owns 32 byte counters, packed four to a 32-bit element.
       Variable shifts >=32 produce zero. Only the group containing the
       weight increments a byte. Flush before any byte can carry. */
    for (unsigned base = 0; base < total; base += 255 * LANES) {
        unsigned end = base + 255 * LANES;
        if (end > total)
            end = total;
        V counts[CAP / 4] = {0};
        for (unsigned i = base; i < end; i += LANES) {
            V shift = OP(slli_epi32)(FN(weight)(LOAD(words + i)), 3);
            for (unsigned g = 0; g < CAP / 4; ++g) {
                V offset = OP(sub_epi32)(shift, OP(set1_epi32)((int)(32 * g)));
                V delta = OP(sllv_epi32)(OP(set1_epi32)(1), offset);
                counts[g] = OP(add_epi32)(counts[g], delta);
            }
        }
        for (unsigned g = 0; g < CAP / 4; ++g) {
            uint32_t packed[LANES];
            STORE(packed, counts[g]);
            for (unsigned lane = 0; lane < LANES; ++lane)
                for (unsigned b = 0; b < 4; ++b)
                    out->histogram[4 * g + b] += (packed[lane] >> (8 * b)) & 255u;
        }
    }
}

#undef GT
#undef STORE
#undef LOAD
#undef OP
#undef V
#undef FN
#undef TARGET
#undef SET64
#undef AND
#undef XOR
