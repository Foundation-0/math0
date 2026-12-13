/* Each row has LANES entries. A final vector may read/write initialized
 * padding within that row. Only the first n results belong to the batch. */
TARGET static void PICK(const Areas *a, size_t n, int64_t *out)
{
    for (size_t i = 0; i < n; i += sizeof(V)/sizeof(int64_t)) {
        V inside = LOAD(a->interior + i);
        V lhs = ADD(LOAD(a->area2 + i), SET(2));
        V rhs = ADD(ADD(inside, inside), LOAD(a->boundary + i));
        STORE(out + i, SUB(lhs, rhs));
    }
}

TARGET static void EHRHART(const Terms *a, size_t n, Residuals *out)
{
    for (size_t i = 0; i < n; i += sizeof(V)/sizeof(int64_t)) {
        V t = LOAD(a->t + i), t2 = MUL(t, t), t3 = MUL(t2, t);
        V l = LOAD(a->closed + i), interior = LOAD(a->interior + i);
        V even = ADD(LOAD(a->c6[0] + i), MUL(LOAD(a->c6[2] + i), t2));
        V odd = ADD(MUL(LOAD(a->c6[1] + i), t), MUL(LOAD(a->c6[3] + i), t3));
        STORE(out->even + i, SUB(MUL(SET(6), SUB(l, interior)), ADD(even, even)));
        STORE(out->odd + i, SUB(MUL(SET(6), ADD(l, interior)), ADD(odd, odd)));

        V left = MUL(ADD(t, SET(2)), ADD(t, SET(1)));
        V right = MUL(t, SUB(t, SET(1)));
        V h0 = MUL(LOAD(a->h[0] + i), MUL(left, ADD(t, SET(3))));
        V h1 = MUL(LOAD(a->h[1] + i), MUL(left, t));
        V h2 = MUL(LOAD(a->h[2] + i), MUL(right, ADD(t, SET(1))));
        V h3 = MUL(LOAD(a->h[3] + i), MUL(right, SUB(t, SET(2))));
        V h = ADD(ADD(h0, h1), ADD(h2, h3));
        STORE(out->hstar + i, SUB(MUL(SET(6), l), h));
    }
}

#undef TARGET
#undef V
#undef LOAD
#undef STORE
#undef SET
#undef ADD
#undef SUB
#undef MUL
#undef PICK
#undef EHRHART
