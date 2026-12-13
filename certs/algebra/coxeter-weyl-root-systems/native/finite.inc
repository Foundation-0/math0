/* Widen signed low halves to 64-bit products. All root coefficients are
 * bounded by 6 and all Cartan entries and dual pairings by 3 in magnitude.
 * Final batches use zero-filled padding, marked by id == 0. */
#define LANES ((int)(sizeof(V) / sizeof(int64_t)))
TARGET static bool CHECK(const struct family *f, struct trace *out)
{
    V bad = {0};
    for (int j = 0; j < f->n; j += LANES) {
        V id = LOAD(&f->id[j]);
        for (int i = 0; i < f->n; ++i) {
            V q = {0}, r = {0};
            for (int d = 0; d < f->r; ++d) {
                q += MUL(SPLAT(f->x[d][i]), LOAD(&f->y[d][j]));
                r += MUL(SPLAT(f->y[d][i]), LOAD(&f->x[d][j]));
            }
            V p = MUL(q, r);
            V parallel = (id == f->id[i]) | (id == f->opposite[i]);
            bad |= (p < 0) | (p > 4) | ((p == 4) ^ parallel);
            STORE(&out->product[i][j], p);
        }
        V v[D];
        for (int d = 0; d < f->r; ++d)
            v[d] = LOAD(&f->x[d][j]);
        for (int t = 0; t < f->h; ++t) {
            for (int s = f->r - 1; s >= 0; --s) {
                V q = {0};
                for (int d = 0; d < f->r; ++d)
                    q += MUL(v[d], SPLAT(f->a[d][s]));
                v[s] -= q;
            }
            V diff = {0};
            for (int d = 0; d < f->r; ++d) {
                STORE(&out->orbit[t][d][j], v[d]);
                diff |= v[d] ^ LOAD(&f->x[d][j]);
            }
            bad |= (id != 0) & (t + 1 == f->h ? diff != 0 : diff == 0);
        }
    }
    for (int i = 0; i < LANES; ++i)
        if (bad[i])
            return false;
    return true;
}
#undef LANES
#undef TARGET
#undef CHECK
#undef V
#undef MUL
#undef SPLAT
#undef LOAD
#undef STORE
