/* Included once per arithmetic backend. All arrays use consecutive int64_t
 * elements. NARROW multiplies two signed 32-bit inputs into a 64-bit lane.
 * MUL retains all 64 bits of a product with unrestricted input lanes. */
static ATTR void RUN(const struct plan *p, const struct inputs *in,
                     struct results *out, size_t i, size_t end)
{
    const int n = p->n;
    if (p->family == CHEBYSHEV) {
        const WORD d2 = SET(p->d * p->d);
        for (; i + WIDTH <= end; i += WIDTH) {
            const WORD x = LOAD(in->x + i);
            const WORD twice = ADD(x, x);
            WORD t0 = SET(1), t1 = x, u0 = SET(0), u1 = SET(1);
            WORD b1 = SET(p->coeff[n]), b2 = SET(0);
            for (int k = 1; k < n; ++k) {
                WORD t = SUB(NARROW(twice, t1), NARROW(d2, t0));
                WORD u = SUB(NARROW(twice, u1), NARROW(d2, u0));
                WORD b = ADD(SET(p->coeff[n-k]),
                             SUB(MUL(twice, b1), MUL(d2, b2)));
                t0 = t1;
                t1 = t;
                u0 = u1;
                u1 = u;
                b2 = b1;
                b1 = b;
            }
            WORD sum = ADD(SET(p->coeff[0]), SUB(MUL(x, b1), MUL(d2, b2)));
            /* At an endpoint u1*u1 can overflow even though the term is 0. */
            WORD factor = SUB(NARROW(x, x), d2);
            WORD pell = SUB(NARROW(t1, t1), MUL(MUL(factor, u1), u1));
            STORE(out->v[0] + i, t1);
            STORE(out->v[1] + i, u1);
            STORE(out->v[2] + i, sum);
            STORE(out->v[3] + i, SUB(pell, SET(p->target)));
        }
    } else {
        const WORD offset = SET(p->offset);
        for (; i + WIDTH <= end; i += WIDTH) {
            const WORD x = LOAD(in->x + i), y = LOAD(in->y + i);
            WORD px = SET(1), py = SET(1), qx = SET(0), qy = SET(0);
            WORD kernel = SET(0);
            for (int k = 0; k <= n; ++k) {
                WORD a = SET(p->slope[k]), b = SET(p->back[k]);
                WORD ax = ADD(NARROW(a, x), offset);
                WORD ay = ADD(NARROW(a, y), offset);
                WORD nx = SUB(NARROW(ax, px), NARROW(b, qx));
                WORD ny = SUB(NARROW(ay, py), NARROW(b, qy));
                kernel = ADD(kernel, MUL(SET(p->weight[k]), NARROW(px, py)));
                qx = px;
                qy = py;
                px = nx;
                py = ny;
            }
            WORD det = SUB(MUL(px, qy), MUL(py, qx));
            WORD cd = SUB(MUL(SUB(x, y), kernel), det);
            STORE(out->v[0] + i, qx);
            STORE(out->v[1] + i, qy);
            STORE(out->v[2] + i, px);
            STORE(out->v[3] + i, py);
            STORE(out->v[4] + i, kernel);
            STORE(out->v[5] + i, cd);
        }
    }
#if WIDTH > 1
    if (i < end)
        scalar(p, in, out, i, end);
#endif
}

#undef ATTR
#undef RUN
#undef WIDTH
#undef WORD
#undef SET
#undef ADD
#undef SUB
#undef MUL
#undef NARROW
#undef LOAD
#undef STORE
