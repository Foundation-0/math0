/* Included once per width by tropical.c. A row relaxation combines the
 * current output with x + src. The caller has skipped absorbing x values.
 * For x < 0 only underflow is possible, for x >= 0 only overflow is
 * possible. Clipping the other operand first keeps every addition in range,
 * including sums that would otherwise collide with the sentinel. */
static inline T FN(limit)(T x, int maximize)
{
    return x < 0 ? (LOW + maximize) - x : (HIGH - !maximize) - x;
}

typedef void (*FN(relax))(T *dst, const T *src, size_t n, T x, int maximize);

#if defined(__GNUC__) && !defined(__clang__)
__attribute__((optimize("no-tree-vectorize")))
#endif
static void FN(scalar)(T *dst, const T *src, size_t n, T x, int maximize)
{
    const T inf = maximize ? LOW : HIGH;
    const T cut = FN(limit)(x, maximize);
#if defined(__clang__)
#pragma clang loop vectorize(disable) interleave(disable)
#endif
    for (size_t j = 0; j < n; ++j) {
        T y = src[j];
        if (y == inf)
            continue;
        if (x < 0 ? y < cut : y > cut)
            y = cut;
        T sum = x + y;
        if (maximize ? sum > dst[j] : sum < dst[j])
            dst[j] = sum;
    }
}

#if TROP_X86
static AVX2 void FN(avx2_)(T *dst, const T *src, size_t n, T x, int maximize)
{
    const size_t lanes = 256 / BITS;
    const __m256i inf = FN(splat256_)(maximize ? LOW : HIGH);
    const __m256i cut = FN(splat256_)(FN(limit)(x, maximize));
    const __m256i left = FN(splat256_)(x);
    size_t j = 0;
    for (; j + lanes <= n; j += lanes) {
        __m256i y = _mm256_loadu_si256((const void *)(src + j));
        __m256i old = _mm256_loadu_si256((const void *)(dst + j));
        __m256i skip = FN(_mm256_cmpeq_epi)(y, inf);
        __m256i clipped = x < 0 ? FN(max256_)(cut, y) : FN(min256_)(cut, y);
        __m256i sum = FN(_mm256_add_epi)(left, clipped);
        __m256i best = maximize ? FN(max256_)(sum, old) : FN(min256_)(sum, old);
        _mm256_storeu_si256((void *)(dst + j), _mm256_blendv_epi8(best, old, skip));
    }
    if (j < n)
        FN(scalar)(dst + j, src + j, n - j, x, maximize);
}

static AVX512F void FN(avx512_)(T *dst, const T *src, size_t n, T x, int maximize)
{
    const size_t lanes = 512 / BITS;
    const __m512i inf = FN(_mm512_set1_epi)(maximize ? LOW : HIGH);
    const __m512i cut = FN(_mm512_set1_epi)(FN(limit)(x, maximize));
    const __m512i left = FN(_mm512_set1_epi)(x);
    size_t j = 0;
    for (; j + lanes <= n; j += lanes) {
        __m512i y = _mm512_loadu_si512(src + j);
        __m512i old = _mm512_loadu_si512(dst + j);
        FN(mask512_) live = JOIN(FN(_mm512_cmpneq_epi), _mask)(y, inf);
        __m512i clipped = x < 0 ? FN(_mm512_max_epi)(cut, y) : FN(_mm512_min_epi)(cut, y);
        __m512i sum = FN(_mm512_add_epi)(left, clipped);
        __m512i best = maximize ? FN(_mm512_mask_max_epi)(old, live, sum, old)
                                : FN(_mm512_mask_min_epi)(old, live, sum, old);
        _mm512_storeu_si512(dst + j, best);
    }
    if (j < n)
        FN(scalar)(dst + j, src + j, n - j, x, maximize);
}
#endif

static FN(relax) FN(select_row)(int isa)
{
    switch (choose_isa(isa)) {
    case TROP_SCALAR:
        return FN(scalar);
#if TROP_X86
    case TROP_AVX2:
        return FN(avx2_);
    case TROP_AVX512F:
        return FN(avx512_);
#endif
    default:
        return NULL;
    }
}

int FN(trop_gemm)(int isa, int maximize, size_t m, size_t n, size_t k,
                  const T *a, const T *b, T *out)
{
    if ((maximize != TROP_MIN && maximize != TROP_MAX) || !a || !b || !out ||
        !fits(m, k, sizeof(T)) || !fits(k, n, sizeof(T)) || !fits(m, n, sizeof(T)) ||
        overlaps(out, m * n * sizeof(T), a, m * k * sizeof(T)) ||
        overlaps(out, m * n * sizeof(T), b, k * n * sizeof(T)))
        return TROP_INVALID;
    FN(relax) row = FN(select_row)(isa);
    if (!row)
        return TROP_UNSUPPORTED;

    const T inf = maximize ? LOW : HIGH;
    for (size_t i = 0; i < m; ++i) {
        T *dst = out + i * n;
        for (size_t j = 0; j < n; ++j)
            dst[j] = inf;
        for (size_t h = 0; h < k; ++h) {
            T x = a[i * k + h];
            if (x != inf)
                row(dst, b + h * n, n, x, maximize);
        }
    }
    return TROP_OK;
}

int FN(trop_star)(int isa, int maximize, size_t n, const T *a, T *out)
{
    if ((maximize != TROP_MIN && maximize != TROP_MAX) || !a || !out ||
        !fits(n, n, sizeof(T)))
        return TROP_INVALID;
    FN(relax) row = FN(select_row)(isa);
    if (!row)
        return TROP_UNSUPPORTED;

    const T inf = maximize ? LOW : HIGH;
    if (a != out)
        memmove(out, a, n * n * sizeof(T));
    for (size_t i = 0; i < n; ++i) {
        T *diag = out + i * n + i;
        if (maximize ? *diag > 0 : *diag < 0)
            return TROP_CYCLE;
        *diag = 0;
    }
    for (size_t h = 0; h < n; ++h) {
        /* With a zero diagonal, the pivot row and column stay fixed. */
        for (size_t i = 0; i < n; ++i) {
            T *dst = out + i * n;
            T x = dst[h];
            if (i == h || x == inf)
                continue;
            row(dst, out + h * n, n, x, maximize);
            if (dst[i] != 0)
                return TROP_CYCLE;
        }
    }
    return TROP_OK;
}
