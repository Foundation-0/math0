/* Generate both backends from one lane-wise algorithm. Only the
   comparisons, packing and memory intrinsics depend on mask format. */
#if LANES == 8
#define TARGET __attribute__((target("avx2")))
#define NAME(x) avx2_##x
#define V __m256i
#define OP(x) _mm256_##x
#define LOAD(ptr) _mm256_loadu_si256((const __m256i_u *)(ptr))
#define STORE(ptr, x) _mm256_storeu_si256((__m256i_u *)(ptr), (x))
#else
#define TARGET __attribute__((target("avx512f")))
#define NAME(x) avx512_##x
#define V __m512i
#define OP(x) _mm512_##x
#define LOAD(ptr) _mm512_loadu_si512(ptr)
#define STORE(ptr, x) _mm512_storeu_si512((ptr), (x))
#endif

static TARGET inline int NAME(in_range)(V ax, V ay, V bx, V by, V cx, V cy, V dx, V dy)
{
    /* Unsigned modular addition maps the input interval to [0, 2L],
       even for INT32_MIN. Include 2L in the maximum for an equality test. */
    const V bias = OP(set1_epi32)(DC_LIMIT), limit = OP(set1_epi32)(2*DC_LIMIT);
    V a = OP(max_epu32)(OP(add_epi32)(ax,bias), OP(add_epi32)(ay,bias));
    V b = OP(max_epu32)(OP(add_epi32)(bx,bias), OP(add_epi32)(by,bias));
    V c = OP(max_epu32)(OP(add_epi32)(cx,bias), OP(add_epi32)(cy,bias));
    V d = OP(max_epu32)(OP(add_epi32)(dx,bias), OP(add_epi32)(dy,bias));
    V high = OP(max_epu32)(OP(max_epu32)(a,b), OP(max_epu32)(c,d));
    high = OP(max_epu32)(high,limit);
#if LANES == 8
    return _mm256_movemask_epi8(_mm256_cmpeq_epi32(high, limit)) == -1;
#else
    return _mm512_cmpeq_epi32_mask(high, limit) == 0xffff;
#endif
}

static TARGET inline V NAME(sign32)(V value)
{
    const V zero = OP(set1_epi32)(0);
#if LANES == 8
    return OP(sub_epi32)(OP(cmpgt_epi32)(zero,value), OP(cmpgt_epi32)(value,zero));
#else
    V neg = OP(maskz_set1_epi32)(OP(cmpgt_epi32_mask)(zero,value), -1);
    return OP(mask_set1_epi32)(neg, OP(cmpgt_epi32_mask)(value,zero), 1);
#endif
}

static TARGET inline V NAME(sign64)(V value)
{
    const V zero = OP(set1_epi32)(0);
#if LANES == 8
    return OP(sub_epi64)(OP(cmpgt_epi64)(zero,value), OP(cmpgt_epi64)(value,zero));
#else
    V neg = OP(maskz_set1_epi64)(OP(cmpgt_epi64_mask)(zero,value), -1);
    return OP(mask_set1_epi64)(neg, OP(cmpgt_epi64_mask)(value,zero), 1);
#endif
}

static TARGET inline V NAME(cross)(V x, V y, V s, V t)
{
    return OP(sub_epi32)(OP(mullo_epi32)(x,t), OP(mullo_epi32)(y,s));
}

static TARGET inline V NAME(lift)(V x, V y)
{
    return OP(add_epi32)(OP(mullo_epi32)(x,x), OP(mullo_epi32)(y,y));
}

static TARGET inline V NAME(lifted_sum)(V a, V bc, V b, V ca, V c, V ab)
{
    V pair = OP(add_epi64)(OP(mul_epi32)(a,bc), OP(mul_epi32)(b,ca));
    return NAME(sign64)(OP(add_epi64)(pair, OP(mul_epi32)(c,ab)));
}

static TARGET int NAME(batch)(int pred, size_t n, const int32_t *v, int32_t *out)
{
    size_t i = 0;
    for (; i + LANES <= n; i += LANES) {
        V x = LOAD(v+i), y = LOAD(v+n+i), s = LOAD(v+2*n+i), t = LOAD(v+3*n+i);
        V u = LOAD(v+4*n+i), w = LOAD(v+5*n+i);
        V dx = u, dy = w;
        if (pred == DC_INCIRCLE) {
            dx = LOAD(v+6*n+i);
            dy = LOAD(v+7*n+i);
        }
        if (!NAME(in_range)(x,y,s,t,u,w,dx,dy))
            return DC_RANGE;
        x = OP(sub_epi32)(x,dx);
        y = OP(sub_epi32)(y,dy);
        s = OP(sub_epi32)(s,dx);
        t = OP(sub_epi32)(t,dy);
        const V ab = NAME(cross)(x,y,s,t);
        if (pred == DC_ORIENT2D) {
            STORE(out+i, NAME(sign32)(ab));
            continue;
        }

        u = OP(sub_epi32)(u,dx);
        w = OP(sub_epi32)(w,dy);
        const V a = NAME(lift)(x,y), b = NAME(lift)(s,t), c = NAME(lift)(u,w);
        const V bc = NAME(cross)(s,t,u,w), ca = NAME(cross)(u,w,x,y);

        /* The signed 32x32 -> 64 multiply reads only the low half of each
           pair. Shift the other inputs down, then interleave the signs. */
        const V even = NAME(lifted_sum)(a,bc,b,ca,c,ab);
#define ODD(r) OP(srli_epi64)((r),32)
        V odd = NAME(lifted_sum)(ODD(a), ODD(bc), ODD(b), ODD(ca), ODD(c), ODD(ab));
#undef ODD
        odd = OP(slli_epi64)(odd,32);
#if LANES == 8
        STORE(out+i, _mm256_blend_epi32(even, odd, 0xaa));
#else
        STORE(out+i, _mm512_mask_blend_epi32(0xaaaa, even, odd));
#endif
    }
    return scalar(pred, i, n, v, out);
}

#undef TARGET
#undef NAME
#undef V
#undef OP
#undef LOAD
#undef STORE
