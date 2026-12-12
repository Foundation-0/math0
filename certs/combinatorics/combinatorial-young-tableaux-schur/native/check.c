#include "check.h"

#include <string.h>

static int64_t dominates(size_t stride, int side, const int64_t *a, const int64_t *b)
{
    int64_t x = 0, y = 0, prev_a = INT64_MAX, prev_b = INT64_MAX;
    for (int i = 0; i < side; ++i) {
        int64_t u = a[i * stride], v = b[i * stride];
        if (u < 0 || v < 0 || u > prev_a || v > prev_b ||
            x > INT64_MAX - u || y > INT64_MAX - v)
            return 0;
        x += u;
        y += v;
        if (x < y)
            return 0;
        prev_a = u;
        prev_b = v;
    }
    return x == y && x > 0;
}

static void scalar_dominance(size_t count, int side, const int64_t *a,
                             const int64_t *b, int64_t *out)
{
    for (size_t i = 0; i < count; ++i)
        out[i] = dominates(count, side, a + i, b + i);
}

static int64_t checked_product(size_t stride, int side, const int64_t *rows,
                               const int64_t *cols, int64_t claim)
{
    if (side < 1 || side > MAX_CELLS)
        return 0;
    int64_t size = 0, previous = side;
    for (int i = 0; i < side; ++i) {
        int64_t r = rows[i * stride];
        if (r < 0 || r > previous || r > MAX_CELLS - size)
            return 0;
        size += r;
        previous = r;
    }
    if (size == 0)
        return 0;
    for (int j = 0; j < side; ++j) {
        int height = 0;
        while (height < side && rows[height * stride] > j)
            ++height;
        if (cols[j * stride] != height)
            return 0;
    }
    /* Each hook lies in the unvisited row-major suffix including this
       cell. Thus the respective factors are bounded by n, n-1, ..., 1. */
    int64_t product = 1;
    for (int i = 0; i < side; ++i)
        for (int j = 0; j < rows[i * stride]; ++j)
            product *= rows[i * stride] - j + cols[j * stride] - i - 1;
    return product == claim ? product : 0;
}

static void scalar_hooks(size_t count, int side, const int64_t *rows,
                         const int64_t *cols, const int64_t *claim, int64_t *out)
{
    for (size_t i = 0; i < count; ++i)
        out[i] = checked_product(count, side, rows + i, cols + i, claim[i]);
}

/* Encode each cell's upper and left neighbors once per batch. */
struct layout {
    int n;
    int above[MAX_CELLS];
    bool left[MAX_CELLS];
};

static bool layout(int height, const int *widths, struct layout *shape)
{
    if (height < 1 || height > MAX_CELLS)
        return false;
    shape->n = 0;
    for (int i = 0; i < height; ++i) {
        if (widths[i] < 1 || widths[i] > MAX_CELLS - shape->n ||
            (i && widths[i] > widths[i - 1]))
            return false;
        for (int j = 0; j < widths[i]; ++j) {
            int p = shape->n++;
            shape->above[p] = i ? p - widths[i - 1] : -1;
            shape->left[p] = j > 0;
        }
    }
    return true;
}

#define LABEL int32_t
#define SCALAR_CELL valid32
#define SCALAR_BATCH scalar_tableau32
#include "scalar_tableau.inc"
#define LABEL int64_t
#define SCALAR_CELL valid64
#define SCALAR_BATCH scalar_tableau64
#include "scalar_tableau.inc"

static const struct engine scalar = {
    "scalar", scalar_dominance, scalar_hooks, scalar_tableau32, scalar_tableau64
};

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

#define WIDE 0
#include "simd.inc"
#undef WIDE
#define WIDE 1
#include "simd.inc"
#undef WIDE
#endif

size_t available_engines(const struct engine **out)
{
    size_t n = 0;
    out[n++] = &scalar;
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        out[n++] = &avx2;
    if (__builtin_cpu_supports("avx512f"))
        out[n++] = &avx512f;
#endif
    return n;
}
