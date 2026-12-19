/* Instantiated for four and eight signed 64-bit lanes. */
TARGET void NAME(const Batch *g, Result *out)
{
    const unsigned n = g->n, size = 1u << n, full = size - 1;
    const int64_t fact[] = {1, 1, 2, 6, 24, 120, 720};
    const V zero = SPLAT(0);
    for (unsigned k = 0; k < LANES; k += WIDTH) {
        V phi[PLAYERS], cover[PLAYERS], sum[SETS], value[SETS];
        V lhs = zero;
        const V d = LOAD(g->denominator + k);
        MASK valid = ALL(EQ(LOAD(g->weight[0] + k), zero),
                         EQ(LOAD(g->weight[full] + k), zero));
        MASK core = EQ(zero, zero), convex = EQ(zero, zero);
        for (unsigned i = 0; i < n; ++i)
            phi[i] = cover[i] = zero;
        for (unsigned s = 0; s < size; ++s) {
            value[s] = LOAD(g->v[s] + k);
            const V w = LOAD(g->weight[s] + k);
            valid = ALL(valid, NOT(GT(zero, w)));
            lhs = ADD(lhs, MUL(w, value[s]));
            if (s == 0) {
                sum[s] = zero;
            } else {
                unsigned i = (unsigned)__builtin_ctz(s);
                sum[s] = ADD(sum[s & (s - 1)], LOAD(g->x[i] + k));
                const unsigned count = (unsigned)__builtin_popcount(s);
                const V multiplicity = SPLAT(fact[count - 1] * fact[n - count]);
                /* Remove each possible last arrival from s. */
                for (unsigned bits = s; bits; bits &= bits - 1) {
                    unsigned p = (unsigned)__builtin_ctz(bits);
                    V delta = SUB(value[s], value[s ^ (1u << p)]);
                    phi[p] = ADD(phi[p], MUL(delta, multiplicity));
                    cover[p] = ADD(cover[p], w);
                }
            }
            V e = SUB(value[s], sum[s]);
            STORE(out->answer.excess[s] + k, e);
            core = ALL(core, NOT(GT(e, zero)));
        }
        core = ALL(core, EQ(value[full], sum[full]));
        for (unsigned i = 0; i < n; ++i) {
            valid = ALL(valid, EQ(cover[i], d));
            STORE(out->incidence[i] + k, cover[i]);
            STORE(out->answer.shapley[i] + k, phi[i]);
        }
        V rhs = MUL(d, value[full]);
        STORE(out->lhs + k, lhs);
        STORE(out->rhs + k, rhs);
        STORE(out->answer.obstruction + k, BIT(ALL(valid, GT(lhs, rhs))));
        STORE(out->answer.core + k, BIT(core));
        for (unsigned s = 0; s < size; ++s) {
            for (unsigned t = 0; t < size; ++t) {
                V slack = SUB(ADD(value[s & t], value[s | t]),
                              ADD(value[s], value[t]));
                STORE(out->slack[s * size + t] + k, slack);
                convex = ALL(convex, NOT(GT(zero, slack)));
            }
        }
        STORE(out->answer.convex + k, BIT(convex));
    }
}

#undef TARGET
#undef NAME
#undef WIDTH
#undef V
#undef MASK
#undef LOAD
#undef STORE
#undef SPLAT
#undef ADD
#undef SUB
#undef MUL
#undef GT
#undef EQ
#undef ALL
#undef NOT
#undef BIT
