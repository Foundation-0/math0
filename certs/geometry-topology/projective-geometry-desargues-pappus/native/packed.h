/* One packed implementation instantiated for each width by simd.c. */
#define ADD OP(add_epi64)
#define SUB OP(sub_epi64)
#define MUL OP(mul_epi32)
#define V3 FN(triple)

typedef struct { V x, y, z; } V3;

TARGET static inline V3 FN(load)(const Triple *p, size_t i)
{
    return (V3){LOAD(p->x+i), LOAD(p->y+i), LOAD(p->z+i)};
}

TARGET static inline void FN(store)(Triple *p, size_t i, V3 v)
{
    STORE(p->x+i, v.x);
    STORE(p->y+i, v.y);
    STORE(p->z+i, v.z);
}

TARGET static inline void FN(record)(Test *test, size_t i, V v)
{
    STORE(test->residual+i, v);
    STORE(test->zero+i, ZERO_MASK(v));
}

/* Products of bounded signed 32-bit coordinates widen to signed 64 bits.
   The last dot products and ratio comparisons need both halves of each
   factor. Reconstruct ab modulo 2^64. The bounds guarantee a unique signed
   result, and neither target needs a 64-bit packed multiply instruction. */
TARGET static inline V FN(wide)(V a, V b)
{
    V u = OP(mul_epu32)(a, OP(srli_epi64)(b, 32));
    V v = OP(mul_epu32)(OP(srli_epi64)(a, 32), b);
    return ADD(OP(mul_epu32)(a, b), OP(slli_epi64)(ADD(u, v), 32));
}

TARGET static inline V FN(minor)(V a, V b, V c, V d)
{
    return SUB(MUL(a, d), MUL(b, c));
}

TARGET static inline V3 FN(cross)(V3 a, V3 b)
{
    return (V3){FN(minor)(a.y, a.z, b.y, b.z),
                FN(minor)(a.z, a.x, b.z, b.x),
                FN(minor)(a.x, a.y, b.x, b.y)};
}

TARGET static inline V FN(dot)(V3 a, V3 b)
{
    return ADD(ADD(MUL(a.x, b.x), MUL(a.y, b.y)), MUL(a.z, b.z));
}

TARGET static inline V FN(wide_dot)(V3 a, V3 b)
{
    return ADD(ADD(FN(wide)(a.x, b.x), FN(wide)(a.y, b.y)), FN(wide)(a.z, b.z));
}

TARGET static void FN(hex)(const Triple p[6], unsigned f, HexResult *r)
{
    for (size_t i = 0; i < LANES; i += sizeof(V)/sizeof(int64_t)) {
        V3 m[3];
        for (unsigned j = 0; j < 3; ++j) {
            unsigned a = j, b = j + 1;
            if (f == DESARGUES) {
                a = (j + 1) % 3;
                b = (j + 2) % 3;
            } else if (f == PAPPUS) {
                b = 3 + (j + 1) % 3;
            }
            V3 e = FN(cross)(FN(load)(&p[a], i), FN(load)(&p[b], i));
            V3 h = FN(cross)(FN(load)(&p[a+3], i), FN(load)(&p[(b+3)%6], i));
            m[j] = FN(cross)(e, h);
            FN(store)(&r->side[j], i, e);
            FN(store)(&r->side[j+3], i, h);
            FN(store)(&r->meet[j], i, m[j]);
        }
        V residual = FN(wide_dot)(m[0], FN(cross)(m[1], m[2]));
        FN(record)(&r->test, i, residual);
    }
}

TARGET static inline V FN(project)(V3 q, V3 bc)
{
    return IF_ZERO(bc.z, IF_ZERO(bc.x, q.y, q.x), q.z);
}

TARGET static inline void FN(ratio)(const V3 p[4], V *u, V *v)
{
    V3 bc = FN(cross)(p[1], p[2]);
    V ac = FN(project)(FN(cross)(p[0], p[2]), bc);
    V bd = FN(project)(FN(cross)(p[1], p[3]), bc);
    V ad = FN(project)(FN(cross)(p[0], p[3]), bc);
    *u = MUL(ac, bd);
    *v = MUL(ad, FN(project)(bc, bc));
}

TARGET static void FN(run)(const Batch *b, Results *r)
{
    for (unsigned f = 0; f < FAMILIES; ++f)
        FN(hex)(b->hex[f], f, &r->hex[f]);
    for (size_t i = 0; i < LANES; i += sizeof(V)/sizeof(int64_t)) {
        V3 q = FN(cross)(FN(load)(&b->det[0], i), FN(load)(&b->det[1], i));
        FN(store)(&r->product, i, q);
        FN(record)(&r->det, i, FN(wide_dot)(q, FN(load)(&b->det[2], i)));

        V3 p[4], h[4];
        V3 x = FN(load)(&b->row[0], i), y = FN(load)(&b->row[1], i);
        V3 z = FN(load)(&b->row[2], i);
        for (int j = 0; j < 4; ++j) {
            p[j] = FN(load)(&b->point[j], i);
            h[j] = (V3){FN(dot)(x, p[j]), FN(dot)(y, p[j]), FN(dot)(z, p[j])};
            FN(store)(&r->image[j], i, h[j]);
        }
        V u, v, s, t;
        FN(ratio)(p, &u, &v);
        FN(ratio)(h, &s, &t);
        STORE(r->num+i, u);
        STORE(r->den+i, v);
        STORE(r->hnum+i, s);
        STORE(r->hden+i, t);
        FN(record)(&r->ratio, i, SUB(FN(wide)(u, t), FN(wide)(v, s)));
    }
}

#undef V3
#undef ADD
#undef SUB
#undef MUL
#undef FN
#undef TARGET
#undef V
#undef OP
#undef LOAD
#undef STORE
#undef ZERO_MASK
#undef IF_ZERO
