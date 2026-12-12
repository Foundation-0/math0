/* Included once for each instruction set. No horizontal reductions. */
#define WIDTH (sizeof(VEC) / sizeof(int64_t))

TARGET static void FN(reflect)(const Inputs *a, Outputs *b, size_t n)
{
    size_t k = 0;
    for (; k + WIDTH <= n; k += WIDTH) {
        VEC d = ZERO(), t = ZERO();
        for (int r = 0; r < DIM; ++r) {
            VEC v = LOAD(&a->v[r][k]);
            VEC x = LOAD(&a->x[r][k]);
            d = ADD(d, MUL(v, v));
            t = ADD(t, MUL(v, x));
        }
        t = ADD(t, t);
        for (int r = 0; r < DIM; ++r) {
            VEC dx = MUL(d, LOAD(&a->x[r][k]));
            VEC tv = MUL(t, LOAD(&a->v[r][k]));
            STORE(&b->y[r][k], SUB(dx, tv));
        }
    }
    for (; k < n; ++k)
        reflect_one(a, b, k);
}

TARGET static void FN(gram)(const Inputs *a, Outputs *b, size_t n)
{
    size_t k = 0;
    for (; k + WIDTH <= n; k += WIDTH) {
        for (int i = 0; i < COLS; ++i) {
            for (int j = i; j < COLS; ++j) {
                VEC s = ZERO();
                for (int r = 0; r < DIM; ++r) {
                    VEC u = LOAD(&a->q[i][r][k]);
                    VEC v = LOAD(&a->q[j][r][k]);
                    s = ADD(s, MUL(u, v));
                }
                STORE(&b->gram[i][j][k], s);
                if (j != i)
                    STORE(&b->gram[j][i][k], s);
            }
        }
    }
    for (; k < n; ++k)
        gram_one(a, b, k);
}

TARGET static void FN(project)(const Inputs *a, Outputs *b, size_t n)
{
    size_t k = 0;
    for (; k + WIDTH <= n; k += WIDTH) {
        for (int i = 0; i < COLS; ++i) {
            VEC s = ZERO();
            for (int r = 0; r < DIM; ++r) {
                VEC q = LOAD(&a->q[i][r][k]);
                VEC x = LOAD(&a->x[r][k]);
                s = ADD(s, MUL(q, x));
            }
            STORE(&b->projection[i][k], s);
        }
    }
    for (; k < n; ++k)
        project_one(a, b, k);
}

#undef WIDTH
#undef TARGET
#undef FN
#undef VEC
#undef ZERO
#undef LOAD
#undef STORE
#undef ADD
#undef SUB
#undef MUL
