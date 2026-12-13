#include "engine.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#endif

enum { LIMIT = 28, LANES = 16, BLOCKS = 1170, MODULI = 3, BINS = 11 };
static const int moduli[MODULI] = {5, 7, 11};

/* A vector spans partitions of one degree. Unused rows and lanes are zero. */
struct shapes {
    int32_t row[LIMIT][LANES];
};

struct batch {
    struct shapes input;
    int degree, used;
};

struct observations {
    struct shapes conjugate;
    int32_t rank[LANES], crank[LANES];
};

struct histogram {
    int32_t rank[MODULI][BINS], crank[MODULI][BINS];
};

struct results {
    struct observations object[BLOCKS];
    struct histogram hist[LIMIT + 1];
};

typedef void kernel(const struct shapes *, int, struct observations *, struct histogram *);

/* The reference fills Ferrers cells individually while enumerating rows. */
static void enumerate(struct batch *blocks, int *count, struct results *ref,
                      int n, int left, int cap, int depth, int32_t *rows)
{
    if (left) {
        for (int k = left < cap ? left : cap; k > 0; --k) {
            rows[depth] = k;
            enumerate(blocks, count, ref, n, left - k, k, depth + 1, rows);
        }
        return;
    }
    if (!*count || blocks[*count - 1].degree != n || blocks[*count - 1].used == LANES) {
        require(*count < BLOCKS, "partition batch capacity");
        blocks[(*count)++].degree = n;
    }
    struct batch *b = &blocks[*count - 1];
    struct observations *o = &ref->object[*count - 1];
    int lane = b->used++;
    int ones = 0;
    for (int i = 0; i < depth; ++i) {
        b->input.row[i][lane] = rows[i];
        ones += rows[i] == 1;
        for (int j = 0; j < rows[i]; ++j)
            ++o->conjugate.row[j][lane];
    }
    int largest = depth ? rows[0] : 0;
    int rank = largest - depth;
    int larger = 0;
    while (larger < depth && rows[larger] > ones)
        ++larger;
    int crank = ones ? larger - ones : largest;
    o->rank[lane] = rank;
    o->crank[lane] = crank;
    for (int k = 0; k < MODULI; ++k) {
        int m = moduli[k];
        ++ref->hist[n].rank[k][(rank % m + m) % m];
        ++ref->hist[n].crank[k][(crank % m + m) % m];
    }
}

static void scalar(const struct shapes *in, int used,
                   struct observations *out, struct histogram *hist)
{
    for (int lane = 0; lane < LANES; ++lane) {
        int height = LIMIT;
        for (int j = 0; j < LIMIT; ++j) {
            while (height && in->row[height - 1][lane] <= j)
                --height;
            out->conjugate.row[j][lane] = height;
        }
        int first = in->row[0][lane];
        int length = out->conjugate.row[0][lane];
        int ones = length - out->conjugate.row[1][lane];
        int larger = ones == LIMIT ? 0 : out->conjugate.row[ones][lane];
        int rank = first - length;
        int crank = ones ? larger - ones : first;
        out->rank[lane] = rank;
        out->crank[lane] = crank;
        if (lane < used) {
            for (int k = 0; k < MODULI; ++k) {
                int m = moduli[k];
                ++hist->rank[k][(rank + 6 * m) % m];
                ++hist->crank[k][(crank + 6 * m) % m];
            }
        }
    }
}

#if defined(__x86_64__) || defined(__i386__)
/* For x in [-28,28], 0 <= y = x + 6m <= 94. Multiplication by
   ceil(4096/m)/4096 overestimates y/m by < 94/4096 < 1/m.
   The floor is exact even when y = 0 mod m. */
#define TARGET8 __attribute__((target("avx2")))
#define TARGET16 __attribute__((target("avx512f")))

TARGET8 static __m256i residue8(__m256i x, int m)
{
    __m256i y = _mm256_add_epi32(x, _mm256_set1_epi32(6 * m));
    __m256i scaled = _mm256_mullo_epi32(y, _mm256_set1_epi32(4095 / m + 1));
    __m256i q = _mm256_srli_epi32(scaled, 12);
    return _mm256_sub_epi32(y, _mm256_mullo_epi32(q, _mm256_set1_epi32(m)));
}

TARGET8 static unsigned matches8(__m256i x, int r)
{
    __m256i match = _mm256_cmpeq_epi32(x, _mm256_set1_epi32(r));
    return (unsigned)_mm256_movemask_ps(_mm256_castsi256_ps(match));
}

TARGET8 static void avx2(const struct shapes *in, int used,
                         struct observations *out, struct histogram *hist)
{
    for (int l = 0; l < LANES; l += 8) {
        /* At most floor(28/(j+1)) rows can reach column j+1. */
        for (int j = 0; j < LIMIT; ++j) {
            __m256i h = _mm256_setzero_si256();
            for (int i = 0; i < LIMIT / (j + 1); ++i) {
                __m256i row = _mm256_loadu_si256((const __m256i_u *)&in->row[i][l]);
                h = _mm256_sub_epi32(h, _mm256_cmpgt_epi32(row, _mm256_set1_epi32(j)));
            }
            _mm256_storeu_si256((__m256i_u *)&out->conjugate.row[j][l], h);
        }
        __m256i first = _mm256_loadu_si256((const __m256i_u *)&in->row[0][l]);
        __m256i length = _mm256_loadu_si256((const __m256i_u *)&out->conjugate.row[0][l]);
        __m256i second = _mm256_loadu_si256((const __m256i_u *)&out->conjugate.row[1][l]);
        __m256i ones = _mm256_sub_epi32(length, second);
        __m256i rank = _mm256_sub_epi32(first, length);
        __m256i zero = _mm256_setzero_si256();
        __m256i larger = zero;
        /* Only lanes with positive ones need this count. */
        for (int i = 0; i < LIMIT / 2; ++i) {
            __m256i row = _mm256_loadu_si256((const __m256i_u *)&in->row[i][l]);
            larger = _mm256_sub_epi32(larger, _mm256_cmpgt_epi32(row, ones));
        }
        __m256i crank = _mm256_blendv_epi8(first, _mm256_sub_epi32(larger, ones),
                                          _mm256_cmpgt_epi32(ones, zero));
        _mm256_storeu_si256((__m256i_u *)&out->rank[l], rank);
        _mm256_storeu_si256((__m256i_u *)&out->crank[l], crank);
        unsigned mask = ((1u << used) - 1u) >> l;
        for (int k = 0; k < MODULI; ++k) {
            int m = moduli[k];
            __m256i a = residue8(rank, m);
            __m256i b = residue8(crank, m);
            for (int r = 0; r < m; ++r) {
                hist->rank[k][r] += __builtin_popcount(mask & matches8(a, r));
                hist->crank[k][r] += __builtin_popcount(mask & matches8(b, r));
            }
        }
    }
}

TARGET16 static __m512i residue16(__m512i x, int m)
{
    __m512i y = _mm512_add_epi32(x, _mm512_set1_epi32(6 * m));
    __m512i scaled = _mm512_mullo_epi32(y, _mm512_set1_epi32(4095 / m + 1));
    __m512i q = _mm512_srli_epi32(scaled, 12);
    return _mm512_sub_epi32(y, _mm512_mullo_epi32(q, _mm512_set1_epi32(m)));
}

TARGET16 static void avx512(const struct shapes *in, int used,
                            struct observations *out, struct histogram *hist)
{
    __m512i unit = _mm512_set1_epi32(1);
    for (int j = 0; j < LIMIT; ++j) {
        __m512i h = _mm512_setzero_si512();
        for (int i = 0; i < LIMIT / (j + 1); ++i) {
            __m512i row = _mm512_loadu_si512(in->row[i]);
            __mmask16 hit = _mm512_cmpgt_epi32_mask(row, _mm512_set1_epi32(j));
            h = _mm512_mask_add_epi32(h, hit, h, unit);
        }
        _mm512_storeu_si512(out->conjugate.row[j], h);
    }
    __m512i first = _mm512_loadu_si512(in->row[0]);
    __m512i length = _mm512_loadu_si512(out->conjugate.row[0]);
    __m512i ones = _mm512_sub_epi32(length, _mm512_loadu_si512(out->conjugate.row[1]));
    __m512i rank = _mm512_sub_epi32(first, length);
    __m512i larger = _mm512_setzero_si512();
    for (int i = 0; i < LIMIT / 2; ++i) {
        __m512i row = _mm512_loadu_si512(in->row[i]);
        larger = _mm512_mask_add_epi32(larger, _mm512_cmpgt_epi32_mask(row, ones), larger, unit);
    }
    __mmask16 has_ones = _mm512_cmpgt_epi32_mask(ones, _mm512_setzero_si512());
    __m512i crank = _mm512_mask_sub_epi32(first, has_ones, larger, ones);
    _mm512_storeu_si512(out->rank, rank);
    _mm512_storeu_si512(out->crank, crank);
    unsigned mask = (1u << used) - 1u;
    for (int k = 0; k < MODULI; ++k) {
        int m = moduli[k];
        __m512i a = residue16(rank, m);
        __m512i b = residue16(crank, m);
        for (int r = 0; r < m; ++r) {
            __m512i bucket = _mm512_set1_epi32(r);
            hist->rank[k][r] += __builtin_popcount(mask & _mm512_cmpeq_epi32_mask(a, bucket));
            hist->crank[k][r] += __builtin_popcount(mask & _mm512_cmpeq_epi32_mask(b, bucket));
        }
    }
}
#endif

static void apply(kernel *run, const struct batch *blocks, struct results *out)
{
    memset(out->hist, 0, sizeof out->hist);
    for (int i = 0; i < BLOCKS; ++i) {
        const struct batch *b = &blocks[i];
        run(&b->input, b->used, &out->object[i], &out->hist[b->degree]);
    }
}

static int agrees(const struct results *ref, const struct results *out)
{
    return memcmp(ref, out, sizeof *out) == 0;
}

static void check_involution(kernel *run, const struct batch *blocks, const struct results *out)
{
    struct histogram scratch = {0};
    for (int i = 0; i < BLOCKS; ++i) {
        struct observations twice;
        run(&out->object[i].conjugate, blocks[i].used, &twice, &scratch);
        require(memcmp(&twice.conjugate, &blocks[i].input, sizeof twice.conjugate) == 0,
                "double conjugate mismatch");
        for (int l = 0; l < blocks[i].used; ++l)
            require(twice.rank[l] == -out->object[i].rank[l], "rank under conjugation");
    }
}

static void check_histograms(const struct results *out)
{
    const int residue[MODULI] = {4, 5, 6};
    int p[LIMIT + 1] = {1};
    for (int k = 1; k <= LIMIT; ++k)
        for (int n = k; n <= LIMIT; ++n)
            p[n] += p[n - k];
    for (int n = 0; n <= LIMIT; ++n) {
        for (int k = 0; k < MODULI; ++k) {
            int m = moduli[k];
            int ranks = 0, cranks = 0, uniform = 1;
            for (int r = 0; r < m; ++r) {
                int a = out->hist[n].rank[k][r];
                int b = out->hist[n].crank[k][r];
                ranks += a;
                cranks += b;
                uniform &= m * a == p[n];
                if (n % m == residue[k])
                    require(m * b == p[n], "crank equidistribution");
                report_histogram(n, m, r, a, b);
            }
            require(ranks == p[n] && cranks == p[n], "histogram mass");
            if (n % m == residue[k])
                require(uniform == (m != 11), "rank equidistribution or obstruction");
        }
    }
}

static unsigned test_faults(kernel *run, struct batch *blocks, const struct results *ref,
                            struct results *out)
{
    struct batch *last = &blocks[BLOCKS - 1];
    struct observations *o = &out->object[BLOCKS - 1];
    int l = last->used - 1;
    int32_t *sites[] = {&o->conjugate.row[0][l], &o->rank[l], &o->crank[l],
                        &out->hist[6].rank[2][4], &out->hist[17].crank[2][10]};
    unsigned faults = 0;
    for (unsigned i = 0; i < sizeof sites / sizeof *sites; ++i) {
        *sites[i] ^= 1;
        require(!agrees(ref, out), "missed packed output corruption");
        *sites[i] ^= 1;
        ++faults;
    }
    /* Substitute (2,1^26) for (1^28) without changing the weight. */
    require(last->input.row[LIMIT - 1][l] == 1, "expected all-ones tail");
    last->input.row[0][l] = 2;
    last->input.row[LIMIT - 1][l] = 0;
    apply(run, blocks, out);
    require(!agrees(ref, out), "missed partition substitution");
    last->input.row[0][l] = 1;
    last->input.row[LIMIT - 1][l] = 1;
    apply(run, blocks, out);
    require(agrees(ref, out), "restored input mismatch");
    return faults + 1;
}

static void measure(enum backend mode, kernel *run, const struct batch *blocks,
                    const struct results *ref, struct results *out)
{
    enum { SAMPLES = 7, REPEATS = 24 };
    double samples[SAMPLES];
    kernel *volatile call = run;
    for (int i = 0; i < SAMPLES; ++i) {
        double start = now_seconds();
        for (int r = 0; r < REPEATS; ++r)
            apply(call, blocks, out);
        double elapsed = now_seconds() - start;
        require(elapsed > 0 && agrees(ref, out), "invalid packed sample");
        int pos = i;
        while (pos > 0 && samples[pos - 1] > elapsed) {
            samples[pos] = samples[pos - 1];
            --pos;
        }
        samples[pos] = elapsed;
    }
    double us = 1e6 * samples[SAMPLES / 2] / REPEATS;
    static double baseline;
    if (mode == SCALAR) baseline = us;
    printf("ferrers %s median_us=%.3f", backend_name(mode), us);
    if (baseline > 0) printf(" speedup=%.2fx", baseline / us);
    putchar('\n');
}

void ferrers_check(enum backend mode, int benchmark)
{
    kernel *run = scalar;
#if defined(__x86_64__) || defined(__i386__)
    if (mode == AVX2) run = avx2;
    if (mode == AVX512) run = avx512;
#else
    require(mode == SCALAR, "unsupported Ferrers backend");
#endif
    struct batch *blocks = calloc(BLOCKS, sizeof *blocks);
    struct results *ref = calloc(1, sizeof *ref);
    struct results *out = calloc(1, sizeof *out);
    require(blocks && ref && out, "packed allocation");
    int count = 0, total = 0;
    int32_t rows[LIMIT];
    for (int n = 0; n <= LIMIT; ++n)
        enumerate(blocks, &count, ref, n, n, n, 0, rows);
    for (int i = 0; i < count; ++i)
        total += blocks[i].used;
    require(count == BLOCKS && total == 18460, "packed coverage");
    apply(run, blocks, out);
    require(agrees(ref, out), "packed output differs from enumeration");
    check_involution(run, blocks, out);
    check_histograms(out);
    unsigned faults = test_faults(run, blocks, ref, out);
    require(faults == 6, "packed mutation coverage");
    printf("ferrers %s partitions=%d batches=%d differing_bits=0 mutations=%u\n",
           backend_name(mode), total, count, faults);
    if (benchmark) measure(mode, run, blocks, ref, out);
    free(out);
    free(ref);
    free(blocks);
}
