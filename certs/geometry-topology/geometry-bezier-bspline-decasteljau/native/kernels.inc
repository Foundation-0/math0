/* One arithmetic program for scalar and packed lanes. Each input to MUL
   fits signed 32 bits. The product occupies the entire signed 64-bit lane.
   In particular, the last (possibly wide) sums are never multiplied again.
   With q <= 96, |P| <= 13:
     cubic before final scaling <= 13*q^3
     elevated triangle before last blend <= 52*q^3
     homogeneous conic coordinates <= 2*q^2
     Cox basis <= (12*q)^3, controls <= 156 in magnitude.
   The largest stored magnitude is bounded by 156*(12*96)^3 < 2^38.
   No packed 64-by-64 multiply extension is needed. */
#if LANES == 1
#define FN(name) scalar_##name
#define ATTR
#define V int64_t
#define LOAD(a) (*(a))
#define STORE(a, x) (*(a) = (x))
#define SET(x) ((int64_t)(x))
#define ADD(x, y) ((x) + (y))
#define SUB(x, y) ((x) - (y))
#define MUL(x, y) ((x) * (y))
#define LT(x, y) ((int64_t)((x) < (y)))
#elif LANES == 4
#define FN(name) avx2_##name
#define ATTR __attribute__((target("avx2")))
#define V __m256i
#define LOAD(a) _mm256_loadu_si256((const __m256i *)(a))
#define STORE(a, x) _mm256_storeu_si256((__m256i *)(a), (x))
#define SET(x) _mm256_set1_epi64x(x)
#define ADD _mm256_add_epi64
#define SUB _mm256_sub_epi64
#define MUL _mm256_mul_epi32
#define LT(x, y) _mm256_and_si256(_mm256_cmpgt_epi64((y), (x)), SET(1))
#elif LANES == 8
#define FN(name) avx512_##name
#define ATTR __attribute__((target("avx512f")))
#define V __m512i
#define LOAD _mm512_loadu_si512
#define STORE _mm512_storeu_si512
#define SET _mm512_set1_epi64
#define ADD _mm512_add_epi64
#define SUB _mm512_sub_epi64
#define MUL _mm512_mul_epi32
#define LT(x, y) _mm512_maskz_set1_epi64(_mm512_cmplt_epi64_mask((x), (y)), 1)
#else
#error unsupported lane count
#endif

static ATTR inline V FN(casteljau)(V *p, int degree, V j, V b)
{
    for (int d = degree; d >= 1; --d)
        for (int i = 0; i < d; ++i)
            p[i] = ADD(MUL(b, p[i]), MUL(j, p[i + 1]));
    return p[0];
}

static ATTR V FN(cox)(const Basis *u, const V *points, V t, V q)
{
    V basis[6], scale = MUL(SET(SCALE), q);
    int p = u->p, last = u->last;
    V left = SET(0);
    /* Right-continuous spans, last span closed at the right endpoint. */
    for (int i = p; i < last; ++i) {
        V right = LT(t, MUL(SET(u->knot[i + 1]), q));
        basis[i] = SUB(right, left);
        left = right;
    }
    basis[last] = SUB(SET(1), left);

    for (int d = 1; d <= p; ++d) {
        V carry = SET(0);
        for (int i = p - d + 1; i <= last; ++i) {
            /* Split N[i,d-1] between the adjacent degree-d functions.
               On a zero span this parent is identically zero. */
            V offset = SUB(t, MUL(q, SET(u->knot[i])));
            V a = MUL(offset, SET(u->factor[d][i]));
            basis[i - 1] = ADD(carry, MUL(SUB(scale, a), basis[i]));
            carry = MUL(a, basis[i]);
        }
        basis[last] = carry;
    }
    V result = SET(0);
    for (int i = 0; i <= last; ++i)
        result = ADD(result, MUL(points[i], basis[i]));
    return result;
}

static ATTR void FN(run)(const Grid *g, const Plan *plan, Results *out)
{
    for (int row = 0; row < ROWS; row += LANES) {
        V j = LOAD(g->j + row), q = LOAD(g->q + row), b = LOAD(g->complement + row);
        V p[5], scaled[5];
        for (int i = 0; i < 5; ++i) {
            p[i] = LOAD(g->point[i] + row);
            scaled[i] = MUL(SET(SCALE), p[i]);
        }

        V jj = MUL(j, j), bb = MUL(b, b), jb = MUL(j, b);
        V ends = ADD(MUL(MUL(b, bb), p[0]), MUL(MUL(j, jj), p[3]));
        V mid = MUL(jb, ADD(MUL(b, p[1]), MUL(j, p[2])));
        V cubic = ADD(ends, MUL(SET(plan->binomial), mid));
        V common = MUL(SET(4), q);
        STORE(out->field[BERNSTEIN] + row, MUL(common, cubic));

        /* Four times the elevated control coefficients. */
        V raised[5] = {
            MUL(SET(4), p[0]), ADD(p[0], MUL(SET(3), p[1])),
            MUL(SET(plan->middle), ADD(p[1], p[2])),
            ADD(MUL(SET(3), p[2]), p[3]), MUL(SET(4), p[3])
        };
        V value = FN(casteljau)(p, 3, j, b);
        STORE(out->field[CASTELJAU] + row, MUL(common, value));
        STORE(out->field[ELEVATED] + row, FN(casteljau)(raised, 4, j, b));

        /* Quadratic Bernstein weights applied to homogeneous triples. */
        V cross = ADD(jb, jb), last = MUL(SET(plan->weight), jj);
        V x = ADD(bb, cross), y = ADD(cross, last), w = ADD(x, last);
        STORE(out->field[X] + row, x);
        STORE(out->field[Y] + row, y);
        STORE(out->field[W] + row, w);
        STORE(out->field[SUM_SQUARES] + row, ADD(MUL(x, x), MUL(y, y)));
        STORE(out->field[W_SQUARED] + row, MUL(w, w));

        V t = MUL(SET(6), j);
        for (int i = 0; i < 3; ++i) {
            V original = FN(cox)(&plan->original[i], scaled, t, q);
            STORE(out->field[ORIGINAL + i] + row, original);
        }
        for (int z = 0; z < INSERTIONS; ++z) {
            const Refinement *r = &plan->refined[z];
            int end = r->basis.last;
            V inserted[6];
            inserted[0] = scaled[0];
            inserted[1] = scaled[1];
            /* Boehm blends, including alpha=0 for an existing knot. */
            for (int i = 2; i < end; ++i) {
                V delta = SUB(LOAD(g->point[i] + row), LOAD(g->point[i - 1] + row));
                inserted[i] = ADD(scaled[i - 1], MUL(SET(r->alpha[i]), delta));
            }
            inserted[end] = scaled[end - 1];
            V refined = FN(cox)(&r->basis, inserted, t, q);
            STORE(out->field[INSERTED + z] + row, refined);
        }
    }
}

#undef FN
#undef ATTR
#undef V
#undef LOAD
#undef STORE
#undef SET
#undef ADD
#undef SUB
#undef MUL
#undef LT
#undef LANES
