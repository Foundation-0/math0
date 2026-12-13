#include "engine.h"

#include <stdio.h>
#include <string.h>
#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#endif

/* k=20 has shifts 590 and 610. k=21 starts at 651. */
enum { EXACT = 400, LIMIT = 600, K = 20, PAD = 610, TABLES = 4 };
_Static_assert(EXACT % 8 == 0 && LIMIT % 8 == 0, "incomplete batch");
_Static_assert(K % 2 == 0 && K * (3 * K + 1) / 2 <= PAD, "short prefix");
_Static_assert((K + 1) * (3 * K + 2) / 2 > LIMIT, "missing term");

struct series {
    int limit;
    unsigned modulus;
    unsigned reciprocal;
    uint64_t padded[PAD + LIMIT + 1];
    uint64_t selected[LIMIT + 1];
};

typedef int (*convolve)(const struct series *, uint64_t *);

/* Multiply by 1/(1-q^part) in increasing degree. Check every addition
   before updating an exact coefficient or reducing a residue. */
static unsigned product(struct series *s, unsigned m, int residue)
{
    memset(s, 0, sizeof *s);
    s->limit = m ? LIMIT : EXACT;
    s->modulus = m;
    s->reciprocal = m ? (65536u + m - 1) / m : 0;
    uint64_t *p = s->padded + PAD;
    p[0] = 1;
    unsigned count = 0;
    for (int part = 1; part <= s->limit; ++part) {
        for (int n = part; n <= s->limit; ++n) {
            require(p[n] <= UINT64_MAX - p[n - part], "product overflow");
            p[n] += p[n - part];
            if (m) p[n] %= m;
        }
        if (m && part % (int)m == residue) {
            s->selected[part] = UINT64_MAX;
            ++count;
        }
    }
    if (!m) {
        for (int n = 1; n <= EXACT; ++n)
            require(p[n] >= p[n - 1], "decreasing partition counts");
        require(p[EXACT] == UINT64_C(6727090051741041926) &&
                p[EXACT] <= UINT64_MAX / 2, "exact coefficient bound");
    }
    return count;
}

/* Consecutive pairs A_k = p[n-w(k)] + p[n-w(-k)] are nonincreasing in k for
   exact counts. Every alternating partial sum lies in [0, 2*p(400)].
   For residues, K*m offsets all negative terms and the sum stays <=420.
   The quotient floor(x * ceil(2^16/m) / 2^16) is exact since the upward
   error is at most 420/65536 < 1/11. Each factor fits in 32 bits.
   The kernels return nonzero on a nonzero selected residue. */
static int scalar(const struct series *s, uint64_t *out)
{
    const uint64_t *p = s->padded + PAD;
    uint64_t bad = 0;
    out[0] = 1;
    for (int n = 1; n <= s->limit; ++n) {
        uint64_t sum = K * s->modulus;
        for (int k = 1; k <= K; k += 2) {
            const int d = n - k * (3 * k - 1) / 2;
            const int e = d - (3 * k + 1);
            sum += p[d] + p[d - k];
            sum -= p[e] + p[e - k - 1];
        }
        if (s->modulus) sum -= ((sum * s->reciprocal) >> 16) * s->modulus;
        out[n] = sum;
        bad |= sum & s->selected[n];
    }
    return bad != 0;
}

#if defined(__x86_64__) || defined(__i386__)
__attribute__((target("avx2")))
static inline __m256i load4(const uint64_t *p)
{
    return _mm256_loadu_si256((const __m256i_u *)p);
}

__attribute__((target("avx2")))
static int avx2(const struct series *s, uint64_t *out)
{
    const uint64_t *p = s->padded + PAD;
    const __m256i mod = _mm256_set1_epi64x(s->modulus);
    const __m256i inv = _mm256_set1_epi64x(s->reciprocal);
    __m256i bad = _mm256_setzero_si256();
    out[0] = 1;
    for (int n = 1; n <= s->limit; n += 4) {
        __m256i sum = _mm256_set1_epi64x(K * s->modulus);
        for (int k = 1; k <= K; k += 2) {
            const int d = n - k * (3 * k - 1) / 2;
            const int e = d - (3 * k + 1);
            sum = _mm256_add_epi64(sum, _mm256_add_epi64(
                load4(p + d), load4(p + d - k)));
            sum = _mm256_sub_epi64(sum, _mm256_add_epi64(
                load4(p + e), load4(p + e - k - 1)));
        }
        if (s->modulus) {
            __m256i q = _mm256_srli_epi64(_mm256_mul_epu32(sum, inv), 16);
            sum = _mm256_sub_epi64(sum, _mm256_mul_epu32(q, mod));
        }
        _mm256_storeu_si256((__m256i_u *)(out + n), sum);
        bad = _mm256_or_si256(bad, _mm256_and_si256(sum, load4(s->selected + n)));
    }
    return !_mm256_testz_si256(bad, bad);
}

__attribute__((target("avx512f")))
static int avx512(const struct series *s, uint64_t *out)
{
    const uint64_t *p = s->padded + PAD;
    const __m512i mod = _mm512_set1_epi64(s->modulus);
    const __m512i inv = _mm512_set1_epi64(s->reciprocal);
    __m512i bad = _mm512_setzero_si512();
    out[0] = 1;
    for (int n = 1; n <= s->limit; n += 8) {
        __m512i sum = _mm512_set1_epi64(K * s->modulus);
        for (int k = 1; k <= K; k += 2) {
            const int d = n - k * (3 * k - 1) / 2;
            const int e = d - (3 * k + 1);
            sum = _mm512_add_epi64(sum, _mm512_add_epi64(
                _mm512_loadu_si512(p + d), _mm512_loadu_si512(p + d - k)));
            sum = _mm512_sub_epi64(sum, _mm512_add_epi64(
                _mm512_loadu_si512(p + e), _mm512_loadu_si512(p + e - k - 1)));
        }
        if (s->modulus) {
            __m512i q = _mm512_srli_epi64(_mm512_mul_epu32(sum, inv), 16);
            sum = _mm512_sub_epi64(sum, _mm512_mul_epu32(q, mod));
        }
        _mm512_storeu_si512(out + n, sum);
        __m512i selected = _mm512_loadu_si512(s->selected + n);
        bad = _mm512_or_si512(bad, _mm512_and_si512(sum, selected));
    }
    return _mm512_test_epi64_mask(bad, bad) != 0;
}
#endif

static int agrees(const struct series *s, const uint64_t *out)
{
    return memcmp(s->padded + PAD, out, (s->limit + 1) * sizeof *out) == 0;
}

static unsigned test_faults(convolve run, struct series *s, uint64_t *out)
{
    out[s->limit] ^= UINT64_C(1);
    require(!agrees(s, out), "missed final coefficient corruption");
    uint64_t *p = s->padded + PAD;
    p[1] = 2;
    run(s, out);
    p[1] = 1;
    require(!agrees(s, out), "missed recurrence input corruption");
    if (!s->modulus) return 2;

    int last = s->limit;
    while (last && !s->selected[last]) --last;
    require(last >= 2, "missing progression");
    const uint64_t saved = p[last - 1];
    p[last - 1] = (saved + 1) % s->modulus;
    require(run(s, out) && out[last] == 1, "missed Ramanujan violation");
    p[last - 1] = saved;
    return 3;
}

static void measure(enum backend mode, convolve run, const struct series *tables)
{
    enum { SAMPLES = 7, REPEATS = 384 };
    double samples[SAMPLES];
    uint64_t out[TABLES][LIMIT + 1];
    convolve volatile call = run;
    for (int i = 0; i < SAMPLES; ++i) {
        int bad = 0;
        double start = now_seconds();
        for (int r = 0; r < REPEATS; ++r)
            for (int j = 0; j < TABLES; ++j)
                bad |= call(&tables[j], out[j]);
        double elapsed = now_seconds() - start;
        require(!bad && elapsed > 0, "invalid convolution sample");
        for (int j = 0; j < TABLES; ++j)
            require(agrees(&tables[j], out[j]), "timed convolution mismatch");
        int pos = i;
        while (pos > 0 && samples[pos - 1] > elapsed) {
            samples[pos] = samples[pos - 1];
            --pos;
        }
        samples[pos] = elapsed;
    }
    const double us = 1e6 * samples[SAMPLES / 2] / REPEATS;
    static double baseline;
    if (mode == SCALAR) baseline = us;
    printf("series %s median_us=%.3f", backend_name(mode), us);
    if (baseline > 0) printf(" speedup=%.2fx", baseline / us);
    putchar('\n');
}

void series_check(enum backend mode, int benchmark)
{
    convolve run = scalar;
#if defined(__x86_64__) || defined(__i386__)
    if (mode == AVX2) run = avx2;
    if (mode == AVX512) run = avx512;
#else
    require(mode == SCALAR, "unsupported series backend");
#endif
    struct series tables[TABLES];
    const unsigned moduli[TABLES] = {0, 5, 7, 11};
    const int residues[TABLES] = {0, 4, 5, 6};
    uint64_t out[LIMIT + 1];
    unsigned counts = 0, hits = 0, faults = 0;
    for (int i = 0; i < TABLES; ++i) {
        struct series *s = &tables[i];
        hits += product(s, moduli[i], residues[i]);
        require(!run(s, out), "Ramanujan failure");
        require(agrees(s, out), "convolution differs from product");
        for (int n = 0; n <= s->limit; ++n) {
            report_coefficient((unsigned)n, s->modulus, out[n]);
            ++counts;
        }
        faults += test_faults(run, s, out);
        require(!run(s, out) && agrees(s, out), "restored series mismatch");
    }
    require(counts == 2204 && hits == 261 && faults == 11, "series coverage");
    printf("series %s coefficients=%u congruences=%u differing_bits=0 mutations=%u\n",
           backend_name(mode), counts, hits, faults);
    if (benchmark) measure(mode, run, tables);
}
