/* Instantiate the same integer identities for each lane width.
 * MUL multiplies signed 32-bit operands into a full 64-bit result.
 * WIDE accepts full-width operands. The checked instantiation enforces
 * both contracts for every lane before a hardware path runs.
 */

#if LANES > 1
/* AVX2 and AVX-512F lack packed 64-bit integer multiplication. Split each
 * operand in base 2^32. The two cross products contribute their low halves.
 * This gives the exact low 64 bits even for negative two's complement x,y.
 */
static TARGET inline V NAME(wide)(V x, V y)
{
    V cross = ADD(UMUL(HIGH(x), y), UMUL(x, HIGH(y)));
    return ADD(UMUL(x, y), SHIFT(cross));
}
#define WIDE NAME(wide)
#endif

static TARGET void NAME(grid)(const Inputs *in, Results *out,
                              size_t start, size_t end)
{
    size_t i;
    for (i = start; i + LANES <= end; i += LANES) {
        V a = LOAD(in->a + i), b = LOAD(in->b + i), d = LOAD(in->d + i);
        V d2 = MUL(d, d);
        V p0 = BROADCAST(0), q0 = p0, h0 = p0, he0 = p0, l0 = p0;
        V p = BROADCAST(1), q = p, h = p, he = p, l = p;
        V kernel = p0;

        for (int n = 0; n <= DEG; ++n) {
            STORE(out->value[P + n] + i, p);
            STORE(out->value[H + n] + i, h);
            STORE(out->value[HE + n] + i, he);
            STORE(out->value[L + n] + i, l);
            if (n == DEG)
                break;

            V odd = BROADCAST(2 * n + 1);
            V nd2 = MUL(BROADCAST(n), d2), n2d2 = MUL(BROADCAST(n), nd2);
            V p1 = SUB(MUL(MUL(odd, a), p), MUL(n2d2, p0));
            V q1 = SUB(MUL(MUL(odd, b), q), MUL(n2d2, q0));
            V l1 = SUB(MUL(SUB(MUL(odd, d), a), l), MUL(n2d2, l0));
            V h1 = SUB(MUL(a, h), MUL(nd2, h0));
            V he1 = SUB(MUL(a, he), MUL(nd2, he0));

            /* A_n = n! d^n P_n. Rescale the preceding kernel by n^2 d^2
             * to obtain K_n = (n! d^n)^2 sum (2j+1) P_j(x) P_j(y).
             */
            kernel = ADD(WIDE(n2d2, kernel), MUL(MUL(odd, p), q));
            V residual = SUB(WIDE(SUB(a, b), kernel),
                             SUB(MUL(p1, q), MUL(p, q1)));
            STORE(out->value[K + n] + i, kernel);
            STORE(out->value[CD + n] + i, residual);
            if (n > 0) {
                V delta = SUB(MUL(MUL(BROADCAST(n + 1), p), p),
                              MUL(MUL(BROADCAST(n), p0), p1));
                STORE(out->value[T + n - 1] + i, delta);
            }

            p0 = p; p = p1;
            q0 = q; q = q1;
            h0 = h; h = ADD(h1, h1);
            he0 = he; he = he1;
            l0 = l; l = l1;
        }
    }
#if LANES > 1
    if (i < end)
        scalar_grid(in, out, i, end);
#endif
}

static TARGET void NAME(gram)(const Inputs *in, Results *out,
                              size_t start, size_t end)
{
    size_t i;
    for (i = start; i + LANES <= end; i += LANES) {
        V sum = BROADCAST(0);
        for (int j = 0; j <= DEG; ++j) {
            V left = LOAD(in->left[j] + i);
            for (int k = 0; k <= DEG; ++k) {
                V product = MUL(left, LOAD(in->right[k] + i));
                V moment = LOAD(in->moment[j + k] + i);
                sum = ADD(sum, MUL(product, moment));
            }
        }
        STORE(out->gram + i, sum);
    }
#if LANES > 1
    if (i < end)
        scalar_gram(in, out, i, end);
#endif
}

#undef WIDE
#undef MUL
#undef SUB
#undef ADD
#undef NAME
#undef TARGET
#undef V
#undef LOAD
#undef STORE
#undef BROADCAST
#undef LANES
#undef HIGH
#undef SHIFT
#undef UMUL
