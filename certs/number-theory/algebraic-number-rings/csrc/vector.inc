/* Included once per SIMD target. Comparisons give zero or all ones. */
typedef uint32_t NAME(u32) __attribute__((vector_size(LANES * 4)));
typedef int64_t NAME(i64) __attribute__((vector_size(LANES * 4)));

static TARGET int NAME(batch)(const int32_t *in, int64_t *out, size_t n,
                              int reduce, size_t *first) {
    typedef NAME(i64) vec;
    enum { STEP = LANES / 2 };
    size_t i = 0;
    for (; i + STEP <= n; i += STEP) {
        vec a, b, c;
        for (int j = 0; j < STEP; ++j) {
            a[j] = in[3*(i+j)];
            b[j] = in[3*(i+j)+1];
            c[j] = in[3*(i+j)+2];
        }
        /* Widening multiplication uses the signed low word of each lane.
           Testing the quarter first avoids overflow even for INT32_MIN. */
        vec bb = (vec)MUL(b, b);
        vec q = (bb >> 2) - (vec)MUL(a, c);
        vec bad = (q < INT64_MIN / 4) | (q > INT64_MAX / 4);
        for (int j = 0; j < STEP; ++j) {
            if (reduce && a[j] <= 0) return RINGS_INVALID;
            if (bad[j]) return RINGS_RANGE;
            if (reduce && q[j] >= 0) return RINGS_INVALID;
        }
        if (!reduce) {
            vec d = q * 4 + (bb & 3);
            memcpy(out + i, &d, sizeof d);
            continue;
        }

        /* Apply a first integral shear in parallel. Further translations
           add to this shift, producing the same matrix as scalar descent. */
        vec left = b <= -a, right = b > a;
        vec k = right - left;
        c += ((a + b) & left) | ((a - b) & right);
        b += ((2 * a) & left) - ((2 * a) & right);
        for (int j = 0; j < STEP; ++j) {
            int status = descend(a[j], b[j], c[j], k[j], out + 7*(i+j));
            if (status) return status;
        }
    }
    *first = i;
    return RINGS_OK;
}

static TARGET size_t NAME(classes)(const int32_t *in, uint32_t *out, size_t n) {
    typedef NAME(u32) vec;
    /* For m=4a, x=|delta|+b² and S=2²², approximate x*S/m from above
       by x*ceil(S/m). The error is < x <= 13249, while every nonzero
       residue of x*S/m modulo S lies in [S/m,S-S/m], S/m > 13249.
       Thus its low 22 bits decide divisibility exactly. Unsigned wrap
       leaves these bits unchanged. The bound uses a <= 57. */
    enum { SCALE = 1 << 22, MAX_X = LIMIT + MAX_A * MAX_A };
    _Static_assert(SCALE > MAX_X * 4 * MAX_A, "divisibility bound");
    size_t i = 0;
    for (; i + LANES <= n; i += LANES) {
        vec d, count = {0};
        memcpy(&d, in + i, sizeof d);
        d = -d;
        uint32_t maximum = 0;
        for (int j = 0; j < LANES; ++j)
            if (d[j] > maximum) maximum = d[j];

        for (uint32_t a = 1; 3 * a * a <= maximum; ++a) {
            uint32_t m = 4 * a;
            uint32_t reciprocal = (SCALE + m - 1) / m;
            for (uint32_t b = 0; b <= a; ++b) {
                vec x = d + b * b;
                vec residue = x * reciprocal & (SCALE - 1);
                vec yes = (vec)((residue <= MAX_X) & (x >= m * a));
                count -= yes;
                if (b && b < a) count -= yes & (vec)(x > m * a);
            }
        }
        memcpy(out + i, &count, sizeof count);
    }
    return i;
}

static TARGET size_t NAME(norms)(const uint32_t *in, uint32_t *out, size_t n,
                                 const int *squares) {
    typedef NAME(u32) vec;
    size_t i = 0;
    for (; i + LANES <= n; i += LANES) {
        vec target, found = {0};
        memcpy(&target, in + i, sizeof target);
        for (uint32_t y = 0; 5 * y * y <= LIMIT; ++y) {
            vec x2 = target - 5 * y * y;
            /* Unsigned underflows redirect to index zero and are masked out. */
            vec valid = (vec)(x2 <= LIMIT);
            found |= (vec)GATHER(squares, x2 & valid) & valid;
        }
        memcpy(out + i, &found, sizeof found);
    }
    return i;
}

#undef TARGET
#undef NAME
#undef LANES
#undef MUL
#undef GATHER
