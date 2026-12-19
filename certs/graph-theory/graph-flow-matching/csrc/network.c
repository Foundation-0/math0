#include "network.h"

#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#if defined(__x86_64__) && defined(__GNUC__) && !defined(GF_PORTABLE)
#define GF_VECTOR 1
#include <immintrin.h>
#define AVX2 __attribute__((target("avx2")))
#define AVX512 __attribute__((target("avx512f")))
#else
#define GF_VECTOR 0
#endif

int gf_available(int mode) {
    switch (mode) {
    case GF_AUTO:
    case GF_SCALAR:
        return 1;
#if GF_VECTOR
    case GF_AVX2:
        return !!__builtin_cpu_supports("avx2");
    case GF_AVX512F:
        return !!__builtin_cpu_supports("avx512f");
#endif
    default:
        return 0;
    }
}

struct workspace {
    int n, words;
    const int64_t *capacity, *flow, *side;
    int64_t *forward;
    uint64_t *rows, *in, *out;
    uint64_t cut, high;
};

/* Every input to a sum is in [0, INT64_MAX]. The first out-of-range
 * subtotal sets bit 63 before any unsigned wrap can occur. Preserve it
 * even if later additions wrap, including in the SIMD accumulators. */
static void accumulate(struct workspace *w, uint64_t *sum, uint64_t term) {
    *sum += term;
    w->high |= *sum;
}

static void connect(struct workspace *w, int from, int to) {
    w->rows[from * w->words + to / 64] |= UINT64_C(1) << (to % 64);
}

static int finish_row(struct workspace *w, int i, int j) {
    for (; j < w->n; ++j) {
        int k = i * w->n + j;
        int64_t f = w->flow[k], c = w->capacity[k];
        if (f < 0 || f > c)
            return GF_BOUNDS;
        w->forward[k] = c - f;
        if (c > f)
            connect(w, i, j);
        if (f > 0)
            connect(w, j, i);
        accumulate(w, &w->out[i], (uint64_t)f);
        accumulate(w, &w->in[j], (uint64_t)f);
        if (w->side[i] && !w->side[j])
            accumulate(w, &w->cut, (uint64_t)c);
    }
    return GF_OK;
}

static int scan_scalar(struct workspace *w) {
    for (int i = 0; i < w->n; ++i) {
        if (finish_row(w, i, 0))
            return GF_BOUNDS;
    }
    return GF_OK;
}

static int low_index(uint64_t x) {
#if defined(__GNUC__)
    return __builtin_ctzll(x);
#else
    int k = 0;
    while (!(x & 1)) {
        ++k;
        x >>= 1;
    }
    return k;
#endif
}

static void merge_scalar(uint64_t *dest, const uint64_t *row, int words) {
    for (int j = 0; j < words; ++j)
        dest[j] |= row[j];
}

#if GF_VECTOR
/* Vector blocks are aligned to their lane count within each row, hence
 * the packed forward bits always fit in one bitmap word. */
static void connect_block(struct workspace *w, int i, int j,
                          uint64_t forward, uint64_t reverse) {
    w->rows[i * w->words + j / 64] |= forward << (j % 64);
    while (reverse) {
        connect(w, j + low_index(reverse), i);
        reverse &= reverse - 1;
    }
}

static AVX2 int signs(__m256i x) {
    return _mm256_movemask_pd(_mm256_castsi256_pd(x));
}

static AVX2 int scan_256(struct workspace *w) {
    const __m256i zero = _mm256_setzero_si256();
    for (int i = 0; i < w->n; ++i) {
        __m256i out = zero, cut = zero, high = zero;
        int j = 0;
        for (; j + 4 <= w->n; j += 4) {
            int k = i * w->n + j;
            __m256i c = _mm256_loadu_si256((const void *)(w->capacity + k));
            __m256i f = _mm256_loadu_si256((const void *)(w->flow + k));
            if (signs(_mm256_or_si256(f, _mm256_cmpgt_epi64(f, c))))
                return GF_BOUNDS;
            _mm256_storeu_si256((void *)(w->forward + k), _mm256_sub_epi64(c, f));
            connect_block(w, i, j, signs(_mm256_cmpgt_epi64(c, f)),
                          signs(_mm256_cmpgt_epi64(f, zero)));
            __m256i in = _mm256_loadu_si256((const void *)(w->in + j));
            in = _mm256_add_epi64(in, f);
            _mm256_storeu_si256((void *)(w->in + j), in);
            out = _mm256_add_epi64(out, f);
            if (w->side[i]) {
                __m256i side = _mm256_loadu_si256((const void *)(w->side + j));
                cut = _mm256_add_epi64(cut, _mm256_and_si256(c, _mm256_cmpeq_epi64(side, zero)));
            }
            high = _mm256_or_si256(high, _mm256_or_si256(in, _mm256_or_si256(out, cut)));
        }
        if (signs(high))
            w->high = UINT64_MAX;
        uint64_t totals[4], cuts[4];
        _mm256_storeu_si256((void *)totals, out);
        _mm256_storeu_si256((void *)cuts, cut);
        for (int lane = 0; lane < 4; ++lane) {
            accumulate(w, &w->out[i], totals[lane]);
            accumulate(w, &w->cut, cuts[lane]);
        }
        if (finish_row(w, i, j))
            return GF_BOUNDS;
    }
    return GF_OK;
}

static AVX512 int scan_512(struct workspace *w) {
    const __m512i zero = _mm512_setzero_si512();
    for (int i = 0; i < w->n; ++i) {
        __m512i out = zero, cut = zero, high = zero;
        int j = 0;
        for (; j + 8 <= w->n; j += 8) {
            int k = i * w->n + j;
            __m512i c = _mm512_loadu_si512(w->capacity + k);
            __m512i f = _mm512_loadu_si512(w->flow + k);
            if (_mm512_cmpgt_epi64_mask(zero, f) | _mm512_cmpgt_epi64_mask(f, c))
                return GF_BOUNDS;
            _mm512_storeu_si512(w->forward + k, _mm512_sub_epi64(c, f));
            connect_block(w, i, j, _mm512_cmpgt_epi64_mask(c, f),
                          _mm512_cmpgt_epi64_mask(f, zero));
            __m512i in = _mm512_add_epi64(_mm512_loadu_si512(w->in + j), f);
            _mm512_storeu_si512(w->in + j, in);
            out = _mm512_add_epi64(out, f);
            if (w->side[i]) {
                __m512i side = _mm512_loadu_si512(w->side + j);
                cut = _mm512_mask_add_epi64(cut, _mm512_cmpeq_epi64_mask(side, zero), cut, c);
            }
            high = _mm512_or_si512(high, _mm512_or_si512(in, _mm512_or_si512(out, cut)));
        }
        if (_mm512_cmpgt_epi64_mask(zero, high))
            w->high = UINT64_MAX;
        uint64_t totals[8], cuts[8];
        _mm512_storeu_si512(totals, out);
        _mm512_storeu_si512(cuts, cut);
        for (int lane = 0; lane < 8; ++lane) {
            accumulate(w, &w->out[i], totals[lane]);
            accumulate(w, &w->cut, cuts[lane]);
        }
        if (finish_row(w, i, j))
            return GF_BOUNDS;
    }
    return GF_OK;
}

static AVX2 void merge_256(uint64_t *dest, const uint64_t *row, int words) {
    int j = 0;
    for (; j + 4 <= words; j += 4) {
        __m256i a = _mm256_loadu_si256((const void *)(dest + j));
        __m256i b = _mm256_loadu_si256((const void *)(row + j));
        _mm256_storeu_si256((void *)(dest + j), _mm256_or_si256(a, b));
    }
    merge_scalar(dest + j, row + j, words - j);
}

static AVX512 void merge_512(uint64_t *dest, const uint64_t *row, int words) {
    int j = 0;
    for (; j + 8 <= words; j += 8) {
        __m512i a = _mm512_loadu_si512(dest + j);
        __m512i b = _mm512_loadu_si512(row + j);
        _mm512_storeu_si512(dest + j, _mm512_or_si512(a, b));
    }
    merge_scalar(dest + j, row + j, words - j);
}
#endif

typedef void (*merge_fn)(uint64_t *, const uint64_t *, int);

static void bfs(const struct workspace *w, int source, uint64_t *seen, merge_fn merge) {
    uint64_t frontier[(GF_MAX_N + 63) / 64] = {0};
    uint64_t next[(GF_MAX_N + 63) / 64];
    size_t bytes = (size_t)w->words * sizeof(*seen);
    frontier[source / 64] = UINT64_C(1) << (source % 64);
    memcpy(seen, frontier, bytes);
    int active = 1;
    while (active) {
        memset(next, 0, bytes);
        for (int j = 0; j < w->words; ++j) {
            uint64_t bits = frontier[j];
            while (bits) {
                int v = 64 * j + low_index(bits);
                merge(next, w->rows + v * w->words, w->words);
                bits &= bits - 1;
            }
        }
        active = 0;
        for (int j = 0; j < w->words; ++j) {
            frontier[j] = next[j] & ~seen[j];
            seen[j] |= frontier[j];
            active |= (frontier[j] != 0);
        }
    }
}

int gf_evaluate(int mode, int n, int source, int sink,
                const int64_t *capacity, const int64_t *flow,
                const int64_t *side, int64_t *forward, int64_t *net,
                uint64_t *reachable, struct gf_result *result) {
    if (n < 2 || n > GF_MAX_N || source < 0 || source >= n || sink < 0 ||
        sink >= n || source == sink || !capacity || !flow || !side ||
        !forward || !net || !reachable || !result)
        return GF_ARGUMENT;
    if (side[source] != 1 || side[sink] != 0)
        return GF_ARGUMENT;
    for (int i = 0; i < n; ++i)
        if (side[i] != 0 && side[i] != 1)
            return GF_ARGUMENT;

    if (!gf_available(mode))
        return GF_UNSUPPORTED;
    int (*scan)(struct workspace *) = scan_scalar;
    merge_fn merge = merge_scalar;
#if GF_VECTOR
    if (mode == GF_AUTO)
        mode = gf_available(GF_AVX512F) ? GF_AVX512F :
               gf_available(GF_AVX2) ? GF_AVX2 : GF_SCALAR;
    if (mode == GF_AVX512F) {
        scan = scan_512;
        merge = merge_512;
    } else if (mode == GF_AVX2) {
        scan = scan_256;
        merge = merge_256;
    }
#endif

    int words = (n + 63) / 64;
    uint64_t *buf = calloc((size_t)n * (words + 2), sizeof(*buf));
    if (!buf)
        return GF_MEMORY;
    struct workspace w = {
        .n = n, .words = words, .capacity = capacity, .flow = flow,
        .side = side, .forward = forward, .rows = buf + 2 * n,
        .in = buf, .out = buf + n
    };
    int status = scan(&w);
    if (status == GF_OK && w.high > INT64_MAX)
        status = GF_OVERFLOW;
    if (status == GF_OK) {
        result->feasible = 1;
        for (int i = 0; i < n; ++i) {
            net[i] = (int64_t)w.out[i] - (int64_t)w.in[i];
            if (i != source && i != sink && net[i] != 0)
                result->feasible = 0;
        }
        result->value = net[source];
        result->cut = (int64_t)w.cut;
        if (net[source] < 0 || net[sink] != -net[source])
            result->feasible = 0;
        bfs(&w, source, reachable, merge);
    }
    free(buf);
    return status;
}
