/* All finite types, built independently of the Euclidean coordinates. */
#include "e8.h"

#include <stdio.h>
#include <string.h>

struct family {
    int r, h, n;
    int64_t a[D][D];
    row x[D], y[D], id, opposite;
};

struct trace {
    row product[N], orbit[H][D];
};

static void diagram(struct family *f, char type)
{
    const int last = f->r - 1;
    for (int i = 0; i <= last; ++i)
        f->a[i][i] = 2;
    for (int i = 1; i <= last; ++i) {
        int parent = i - 1;
        if (type == 'D' && i == last)
            parent = 1;
        if (type == 'E' && i <= 2)
            parent = i == 1 ? 3 : 0;  /* chain 0,2,3,... with leaf 1 on 3 */
        f->a[parent][i] = f->a[i][parent] = -1;
    }
    switch (type) {
    case 'B': f->a[last - 1][last] = -2; break;
    case 'C': f->a[last][last - 1] = -2; break;
    case 'F': f->a[1][2] = -2; break;
    case 'G': f->a[1][0] = -3; break;
    }
}

/* x gives root coefficients, y_i pairs simple root i with the coroot.
 * On a repeated visit the entire dual vector must agree. */
static bool insert(struct family *f, const int64_t *x, const int64_t *y)
{
    for (int j = 0; j < f->n; ++j) {
        int d = 0;
        while (d < f->r && f->x[d][j] == x[d])
            ++d;
        if (d == f->r) {
            for (d = 0; d < f->r; ++d)
                if (f->y[d][j] != y[d])
                    return false;
            return true;
        }
    }
    if (f->n == f->r * f->h)
        return false;
    for (int d = 0; d < f->r; ++d) {
        if (x[d] < -6 || x[d] > 6 || y[d] < -3 || y[d] > 3)
            return false;
        f->x[d][f->n] = x[d];
        f->y[d][f->n] = y[d];
    }
    f->id[f->n] = f->n + 1;  /* zero is reserved for padding lanes */
    ++f->n;
    return true;
}

static bool generate(struct family *f)
{
    int64_t x[D], y[D];
    for (int i = 0; i < f->r; ++i) {
        for (int d = 0; d < f->r; ++d) {
            x[d] = d == i;
            y[d] = f->a[d][i];
        }
        if (!insert(f, x, y))
            return false;
    }
    for (int j = 0; j < f->n; ++j) {
        for (int s = 0; s < f->r; ++s) {
            int64_t q = 0;
            for (int d = 0; d < f->r; ++d) {
                x[d] = f->x[d][j];
                q += x[d] * f->a[d][s];
                y[d] = f->y[d][j] - f->a[d][s] * f->y[s][j];
            }
            x[s] -= q;
            if (!insert(f, x, y))
                return false;
        }
    }
    for (int i = 0; i < f->n; ++i) {
        for (int j = 0; j < f->n; ++j) {
            int d = 0;
            while (d < f->r && f->x[d][i] == -f->x[d][j])
                ++d;
            if (d == f->r)
                f->opposite[i] = f->id[j];
        }
        if (!f->opposite[i] || f->opposite[i] == f->id[i])
            return false;
    }
    return f->n == f->r * f->h;
}

static bool scalar(const struct family *f, struct trace *out)
{
    row pairing[N];
    for (int i = 0; i < f->n; ++i) {
        for (int j = 0; j < f->n; ++j) {
            int64_t q = 0;
            for (int d = 0; d < f->r; ++d)
                q += f->x[d][i] * f->y[d][j];
            pairing[i][j] = q;
        }
    }
    for (int i = 0; i < f->n; ++i) {
        for (int j = 0; j < f->n; ++j) {
            int64_t p = pairing[i][j] * pairing[j][i];
            bool parallel = i == j || f->opposite[i] == f->id[j];
            if (parallel ? p != 4 : (p < 0 || p > 3))
                return false;
            out->product[i][j] = p;
        }
        int64_t v[D];
        for (int d = 0; d < f->r; ++d)
            v[d] = f->x[d][i];
        for (int t = 0; t < f->h; ++t) {
            for (int s = f->r - 1; s >= 0; --s) {
                int64_t q = 0;
                for (int d = 0; d < f->r; ++d)
                    q += v[d] * f->a[d][s];
                v[s] -= q;
            }
            bool same = true;
            for (int d = 0; d < f->r; ++d) {
                out->orbit[t][d][i] = v[d];
                same &= v[d] == f->x[d][i];
            }
            if (same != (t + 1 == f->h))
                return false;
        }
    }
    return true;
}

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#define TARGET __attribute__((target("avx2")))
#define CHECK avx2
#define V __m256i
#define MUL _mm256_mul_epi32
#define SPLAT _mm256_set1_epi64x
#define LOAD(p) _mm256_loadu_si256((const V *)(p))
#define STORE(p, v) _mm256_storeu_si256((V *)(p), (v))
#include "finite.inc"

#define TARGET __attribute__((target("avx512f")))
#define CHECK avx512
#define V __m512i
#define MUL _mm512_mul_epi32
#define SPLAT _mm512_set1_epi64
#define LOAD(p) _mm512_loadu_si512(p)
#define STORE(p, v) _mm512_storeu_si512((p), (v))
#include "finite.inc"
#endif

bool check_finite(void)
{
    static const struct { char type; int r, h; } types[] = {
        {'A',1,2}, {'A',2,3}, {'A',3,4}, {'A',4,5}, {'A',5,6},
        {'B',2,4}, {'B',3,6}, {'B',4,8}, {'C',2,4}, {'C',3,6}, {'C',4,8},
        {'D',4,6}, {'G',2,6}, {'F',4,12}, {'E',6,12}, {'E',7,18}, {'E',8,30}
    };
    bool (*checks[3])(const struct family *, struct trace *) = {scalar};
    int count = 1;
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        checks[count++] = avx2;
    if (__builtin_cpu_supports("avx512f"))
        checks[count++] = avx512;
#endif
    static struct trace reference, test;
    int roots = 0, pairs = 0, hist[5] = {0};
    const int expected[] = {42488, 40824, 1216, 48, 1416};
    for (size_t k = 0; k < sizeof(types) / sizeof(*types); ++k) {
        struct family f = {.r = types[k].r, .h = types[k].h};
        diagram(&f, types[k].type);
        if (!generate(&f))
            return false;
        for (int b = 0; b < count; ++b) {
            struct trace *out = b ? &test : &reference;
            memset(out, 0, sizeof(*out));
            if (!checks[b](&f, out) || (b && memcmp(&test, &reference, sizeof(test))))
                return false;
            if (types[k].type == 'G') {
                /* Raise the product of the first two roots from 3 to 6. */
                --f.y[0][1];
                if (checks[b](&f, &test))
                    return false;
                ++f.y[0][1];
                --f.h;
                if (checks[b](&f, &test))
                    return false;
                ++f.h;
            }
        }
        roots += f.n;
        pairs += f.n * f.n;
        for (int i = 0; i < f.n; ++i)
            for (int j = 0; j < f.n; ++j)
                ++hist[reference.product[i][j]];
    }
    if (roots != 708 || pairs != 85992 || memcmp(hist, expected, sizeof(hist)))
        return false;
    printf("finite PASS types=17 roots=%d pairs=%d products=%d,%d,%d,%d "
           "engines=%d differing_bits=0 mutations=%d\n",
           roots, pairs, hist[0], hist[1], hist[2], hist[3], count, count * 2);
    return true;
}
