/* Included twice to specialize the same integer operations at two widths.
 * Each lane holds a signed 64-bit result. Every multiply consumes two signed
 * 32-bit factors in the low halves of the lanes. See README.md for bounds. */
#if LANES == 4
#define VECTOR __m256i
#define BACKEND __attribute__((target("avx2"))) static void avx2
#define LOAD(p) _mm256_loadu_si256((const __m256i *)(p))
#define STORE(p,v) _mm256_storeu_si256((__m256i *)(p),v)
#define CONST(x) _mm256_set1_epi64x(x)
#define ADD _mm256_add_epi64
#define SUB _mm256_sub_epi64
#define MUL _mm256_mul_epi32
#define OR _mm256_or_si256
#define GE_BIT(v,k) _mm256_and_si256(_mm256_cmpgt_epi64((v),CONST(-1)),CONST(k))
#define EQ_BIT(a,b,k) _mm256_and_si256(_mm256_cmpeq_epi64((a),(b)),CONST(k))
#elif LANES == 8
#define VECTOR __m512i
#define BACKEND __attribute__((target("avx512f"))) static void avx512f
#define LOAD(p) _mm512_loadu_si512(p)
#define STORE(p,v) _mm512_storeu_si512((p),v)
#define CONST(x) _mm512_set1_epi64(x)
#define ADD _mm512_add_epi64
#define SUB _mm512_sub_epi64
#define MUL _mm512_mul_epi32
#define OR _mm512_or_si512
#define GE_BIT(v,k) _mm512_maskz_set1_epi64(_mm512_cmpge_epi64_mask((v),CONST(0)),k)
#define EQ_BIT(a,b,k) _mm512_maskz_set1_epi64(_mm512_cmpeq_epi64_mask((a),(b)),k)
#else
#error Unsupported vector width
#endif

#define GET(field) LOAD(&in->field[i])
#define PUT(col,v) STORE(&out->col[i],v)
#define SQUARE(a) MUL((a),(a))

BACKEND(const Inputs *in, Outputs *out, size_t n)
{
    size_t i = 0;
    for (; i + LANES <= n; i += LANES) {
        const VECTOR x = GET(x), y = GET(y), yy = SQUARE(y);

        /* On the imaginary axis the numerator and denominator of
         * midpoint and Gauss have opposite imaginary parts. */
        VECTOR be = SUB(ADD(CONST(16), yy), CONST(16));
        VECTOR im = SUB(ADD(CONST(64), yy), ADD(CONST(64), SQUARE(SUB(CONST(0), y))));
        VECTOR ra = SUB(ADD(SQUARE(SUB(CONST(96), yy)), MUL(CONST(256), yy)),
                        ADD(CONST(9216), MUL(CONST(64), yy)));
        VECTOR gr = SUB(CONST(192), yy), gi = MUL(CONST(24), y);
        VECTOR ga = SUB(ADD(SQUARE(gr), SQUARE(gi)),
                        ADD(SQUARE(gr), SQUARE(SUB(CONST(0), gi))));
        PUT(e_be, be);
        PUT(e_mid, im);
        PUT(e_radau, ra);
        PUT(e_gauss, ga);

        /* Evaluate 6144 R_4 by complex Horner steps at x + i y. */
        VECTOR fe = SUB(CONST(16), ADD(SQUARE(ADD(x, CONST(4))), yy));
        VECTOR a = ADD(CONST(16), x), b = y;
        for (size_t j = 0; j < 3; ++j) {
            const int64_t coeff[] = {192, 1536, 6144};
            VECTOR ar = ADD(CONST(coeff[j]), SUB(MUL(a,x), MUL(b,y)));
            b = ADD(MUL(a,y), MUL(b,x));
            a = ar;
        }
        VECTOR rk4 = SUB(CONST(6144 * 6144), ADD(SQUARE(a), SQUARE(b)));
        PUT(disk_fe, fe);
        PUT(disk_rk4, rk4);

        const VECTOR t = GET(t), d = GET(d), q = GET(q), p = GET(p);
        VECTOR four_dd = MUL(CONST(4), SQUARE(d)), tt = SQUARE(t);
        VECTOR u = SUB(four_dd, tt), v = MUL(CONST(4), MUL(t,d));
        VECTOR den = ADD(four_dd, tt);
        VECTOR qn = ADD(MUL(u,q), MUL(v,p));
        VECTOR pn = SUB(MUL(u,p), MUL(v,q));
        VECTOR old = ADD(SQUARE(MUL(den,q)), SQUARE(MUL(den,p)));
        VECTOR next = ADD(SQUARE(qn), SQUARE(pn));
        PUT(q_num, qn);
        PUT(p_num, pn);
        PUT(den, den);
        PUT(energy_before, old);
        PUT(energy_after, next);

        VECTOR bi = GET(bi), bj = GET(bj);
        VECTOR m0 = SUB(ADD(MUL(bi,GET(aij)), MUL(bj,GET(aji))), MUL(bi,bj));
        VECTOR m1 = ADD(MUL(bi,GET(rij)), MUL(bj,GET(rji)));
        PUT(m0, m0);
        PUT(m1, m1);

        VECTOR flags = ADD(GE_BIT(be,1), GE_BIT(im,2));
        flags = ADD(flags, ADD(GE_BIT(ra,4), GE_BIT(ga,8)));
        flags = ADD(flags, ADD(GE_BIT(fe,16), GE_BIT(rk4,32)));
        flags = ADD(flags, EQ_BIT(old,next,64));
        flags = ADD(flags, EQ_BIT(OR(m0,m1),CONST(0),128));
        PUT(flags, flags);
    }
    for (; i < n; ++i)
        scalar_row(in, out, i);
}

#undef GET
#undef PUT
#undef SQUARE
#undef VECTOR
#undef BACKEND
#undef LOAD
#undef STORE
#undef CONST
#undef ADD
#undef SUB
#undef MUL
#undef OR
#undef GE_BIT
#undef EQ_BIT
