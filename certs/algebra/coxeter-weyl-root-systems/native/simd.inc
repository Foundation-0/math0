/* Instantiate the same exact lane operations at both vector widths.
 * Each batch fixes alpha and advances across consecutive beta indices.
 * For negative dot products the arithmetic right shift is exact because
 * divisibility by four is checked separately. */
#define LANES ((int)(sizeof(VECTOR) / sizeof(int64_t)))
#define INDEX(key) (FETCH(e->table, ((key) >> 2) & (SLOTS - 1)) - STRIDE * (key))

TARGET static bool PAIRS(const struct lattice *e, struct result *out)
{
    VECTOR bad = {0};
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; j += LANES) {
            VECTOR dot = {0};
            for (int d = 0; d < D; ++d)
                dot += MUL(SPLAT(e->x[d][i]), LOAD(&e->x[d][j]));
            VECTOR q = dot >> 2;
            VECTOR product = MUL(q, q);
            VECTOR beta = LOAD(&e->id[j]);
            VECTOR same = beta == i;
            VECTOR opposite = beta == (N - 1 - i);
            bad |= dot & 3;
            bad |= (dot < -8) | (dot > 8);
            bad |= (q == 2) ^ same;
            bad |= (q == -2) ^ opposite;
            bad |= (product > 3) & ~(same | opposite);
            VECTOR key = LOAD(&e->key[j]) - MUL(q, SPLAT(e->key[i]));
            VECTOR image = INDEX(key);
            bad |= (image < 0) | (image >= N);
            STORE(&out->dot[i][j], dot);
            STORE(&out->product[i][j], product);
            STORE(&out->image[i][j], image);
        }
    }
    for (int lane = 0; lane < LANES; ++lane)
        if (bad[lane])
            return false;
    return true;
}

TARGET static bool ORBIT(const struct lattice *e, struct result *out)
{
    VECTOR bad = {0};
    for (int j = 0; j < N; j += LANES) {
        VECTOR v[D];
        for (int d = 0; d < D; ++d)
            v[d] = LOAD(&e->x[d][j]);
        for (int t = 0; t < H; ++t) {
            for (int s = D - 1; s >= 0; --s) {
                VECTOR dot = {0};
                for (int d = 0; d < D; ++d)
                    dot += MUL(v[d], SPLAT(e->simple[s][d]));
                bad |= dot & 3;
                VECTOR q = dot >> 2;
                for (int d = 0; d < D; ++d)
                    v[d] -= MUL(q, SPLAT(e->simple[s][d]));
            }
            VECTOR key = {0};
            for (int d = D - 1; d >= 0; --d)
                key = MUL(SPLAT(RADIX), key) + v[d];
            VECTOR image = INDEX(key);
            bad |= (image < 0) | (image >= N);
            VECTOR initial = LOAD(&e->id[j]);
            bad |= t == H - 1 ? image != initial : image == initial;
            STORE(&out->orbit[t][j], image);
        }
        for (int d = 0; d < D; ++d)
            bad |= v[d] ^ LOAD(&e->x[d][j]);
    }
    for (int lane = 0; lane < LANES; ++lane)
        if (bad[lane])
            return false;
    return true;
}

#undef INDEX
#undef LANES
#undef TARGET
#undef VECTOR
#undef SPLAT
#undef MUL
#undef LOAD
#undef STORE
#undef FETCH
#undef PAIRS
#undef ORBIT
