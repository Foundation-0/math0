/* Instantiate once per register width. The caller defines the load, store,
   intrinsic prefix, target and function name for that width. */
__attribute__((target(ISA)))
static void KERNEL(const Batch *in, Results *out, size_t count)
{
    size_t end = count - count % WIDTH;
    for (size_t row = 0; row < end; row += WIDTH) {
        for (int k = 1; k <= DEG; ++k) {
            VEC ng = OP(mullo_epi32)(LOAD(&in->e[k][row]), OP(set1_epi32)(k));
            VEC wr = LOAD(&in->h[k][row]);
            for (int j = 1; j <= k; ++j) {
                VEC ep = OP(mullo_epi32)(LOAD(&in->e[k-j][row]), LOAD(&in->p[j][row]));
                VEC eh = OP(mullo_epi32)(LOAD(&in->e[j][row]), LOAD(&in->h[k-j][row]));
                if (j % 2) {
                    ng = OP(sub_epi32)(ng, ep);
                    wr = OP(sub_epi32)(wr, eh);
                } else {
                    ng = OP(add_epi32)(ng, ep);
                    wr = OP(add_epi32)(wr, eh);
                }
            }
            STORE(&out->newton[k-1][row], ng);
            STORE(&out->wronski[k-1][row], wr);
        }
    }

    /* mul_epi32 multiplies the signed low halves of two 64-bit lanes.
       Every operand, including the scaled coefficient and unsquared
       Vandermonde, still fits in 32 signed bits. The squares need 64. */
    for (size_t row = 0; row < end; row += WIDTH / 2) {
        VEC prev = WIDEN(&in->e[0][row]);
        VEC cur = WIDEN(&in->e[1][row]);
        for (int k = 1; k < VARS; ++k) {
            VEC next = WIDEN(&in->e[k+1][row]);
            VEC a = OP(set1_epi32)(k * (VARS-k));
            VEC b = OP(set1_epi32)((k+1) * (VARS-k+1));
            VEC left = OP(mul_epi32)(OP(mul_epi32)(a, cur), cur);
            VEC right = OP(mul_epi32)(OP(mul_epi32)(b, prev), next);
            STORE(&out->gap[k-1][row], OP(sub_epi64)(left, right));
            prev = cur;
            cur = next;
        }
        VEC a = WIDEN(&in->x[0][row]), b = WIDEN(&in->x[1][row]);
        VEC c = WIDEN(&in->x[2][row]), d = WIDEN(&in->x[3][row]);
        VEC ab = OP(sub_epi64)(a, b), ac = OP(sub_epi64)(a, c);
        VEC bc = OP(sub_epi64)(b, c), ad = OP(sub_epi64)(a, d);
        VEC bd = OP(sub_epi64)(b, d), cd = OP(sub_epi64)(c, d);
        VEC d3 = OP(mul_epi32)(OP(mul_epi32)(ab, ac), bc);
        VEC extra = OP(mul_epi32)(OP(mul_epi32)(ad, bd), cd);
        VEC d4 = OP(mul_epi32)(d3, extra);
        STORE(&out->disc[0][row], OP(mul_epi32)(d3, d3));
        STORE(&out->disc[1][row], OP(mul_epi32)(d4, d4));
    }
    scalar_range(in, out, end, count);
}

#undef VEC
#undef WIDTH
#undef OP
#undef ISA
#undef KERNEL
#undef LOAD
#undef STORE
#undef WIDEN
