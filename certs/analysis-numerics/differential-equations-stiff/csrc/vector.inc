/* Included once per vector width. Each lane is an independent mode. */
#define ADD(a,b) INTRIN(add_epi64)((a), (b))
#define SUB(a,b) INTRIN(sub_epi64)((a), (b))
#define MUL(a,b) INTRIN(mul_epu32)((a), (b))
#define HI(a) INTRIN(srli_epi64)((a), 32)

/* High half of an unsigned 64 by 64 product, including both middle carries. */
static inline TARGET V FN(mulhi)(V a, V b)
{
    V ah = HI(a), bh = HI(b);
    V t = ADD(MUL(ah, b), HI(MUL(a, b)));
    V low = SUB(t, INTRIN(slli_epi64)(HI(t), 32));
    V u = ADD(MUL(a, bh), low);
    return ADD(MUL(ah, bh), ADD(HI(t), HI(u)));
}

static inline TARGET V FN(apply_sign)(V a, V mask)
{
    return SUB(XOR(a, mask), mask);
}

static TARGET void FN(step)(int method, size_t n, uint32_t steps, const int64_t *x,
                            int64_t *state, int64_t *prev)
{
    size_t i = 0;
    for (; i + LANES <= n; i += LANES) {
        uint64_t mult[LANES], extra[LANES];
        int64_t negate[LANES];
        for (size_t j = 0; j < LANES; ++j) {
            int64_t p, q;
            factor(method, x[i+j], &p, &q);
            extra[j] = q > (INT64_C(1) << 24) ? 8 : 0;
            mult[j] = multiplier((uint64_t)(p < 0 ? -p : p) << extra[j], q);
            negate[j] = p < 0 && (steps & 1) ? -1 : 0;
        }
        V m = LOAD(mult);
        V u = LOAD(state + i);
        if (method == STIFF_BDF2) {
            V v = LOAD(prev + i);
            for (uint32_t k = 0; k < steps; ++k) {
                V a = SUB(INTRIN(slli_epi64)(u, 2), v);
                V sign = SIGN(a);
                v = u;
                u = FN(apply_sign)(FN(mulhi)(FN(apply_sign)(a, sign), m), sign);
            }
            STORE(prev + i, v);
        } else {
            V sign = SIGN(u);
            V mag = FN(apply_sign)(u, sign);
            if (method == STIFF_RADAU2) {
                V shifts = LOAD(extra);
                for (uint32_t k = 0; k < steps; ++k)
                    mag = INTRIN(srlv_epi64)(FN(mulhi)(mag, m), shifts);
            } else {
                for (uint32_t k = 0; k < steps; ++k)
                    mag = FN(mulhi)(mag, m);
            }
            V result = FN(apply_sign)(mag, XOR(sign, LOAD(negate)));
            u = KEEP_ZERO(LOAD(x + i), u, result);
        }
        STORE(state + i, u);
    }
    step_scalar(method, n - i, steps, x + i, state + i,
                method == STIFF_BDF2 ? prev + i : NULL);
}

static TARGET void FN(margin)(int method, size_t n, const int64_t *y, int64_t *out)
{
    size_t i = 0;
    for (; i + LANES <= n; i += LANES) {
        V z = LOAD(y + i), t = INTRIN(mul_epi32)(z, z), r;
        switch (method) {
        case STIFF_E_BE:     r = t; break;
        case STIFF_E_CN:     r = ZERO; break;
        case STIFF_E_RADAU2: r = MUL(t, t); break;
        case STIFF_E_EULER:  r = SUB(ZERO, t); break;
        default: {
            V tail = INTRIN(mul_epi32)(t, SUB(SET1(8), t));
            r = INTRIN(mul_epi32)(MUL(t, t), tail);
            break;
        }
        }
        STORE(out + i, r);
    }
    margin_scalar(method, n - i, y + i, out + i);
}

#undef ADD
#undef SUB
#undef MUL
#undef HI
#undef V
#undef LANES
#undef FN
#undef TARGET
#undef INTRIN
#undef LOAD
#undef STORE
#undef SIGN
#undef ZERO
#undef SET1
#undef XOR
#undef KEEP_ZERO
