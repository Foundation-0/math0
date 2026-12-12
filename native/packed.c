#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#endif

enum { LANES = 16, BLOCKS = 128, LENGTH = 64, STRANDS = 6 };
typedef struct { uint32_t code[LENGTH][LANES]; } Batch;
typedef struct { uint32_t writhe[LANES], perm[LANES]; } Images;
typedef void (*Kernel)(const Batch *, Images *);

/* A letter packs the bit offset of the lower nibble and 1 + its sign.
   Padding exchanges two unused zero nibbles. Subtract LENGTH once to
   recover signed writhe modulo 2^32, unambiguous for [-64,64]. */
static uint32_t pack(int letter)
{
    if (letter == 0)
        return (24u << 2) | 1u;
    int i = letter < 0 ? -letter : letter;
    return ((uint32_t)(i - 1) << 4) | (letter > 0 ? 2u : 0u);
}

/* Oracle on ordinary signed words, independent of the packed update.
   Product ab acts by b first. Embed S_n into S_6 by fixing larger labels. */
static void reference(const int *word, int length, Images *out, int lane)
{
    int exponent = 0;
    for (int j = 0; j < length; ++j)
        exponent += word[j] > 0 ? 1 : -1;
    uint32_t permutation = 0;
    for (int x = 1; x <= STRANDS; ++x) {
        int image = x;
        for (int j = length - 1; j >= 0; --j) {
            int i = word[j] < 0 ? -word[j] : word[j];
            if (image == i)
                ++image;
            else if (image == i + 1)
                --image;
        }
        permutation |= (uint32_t)image << (4 * (x - 1));
    }
    out->writhe[lane] = (uint32_t)exponent;
    out->perm[lane] = permutation;
}

static void generate(Batch *input, Images *oracle, int n, int full)
{
    uint32_t state = 0x821bc59du ^ (uint32_t)n;
    for (int b = 0; b < BLOCKS; ++b) {
        for (int k = 0; k < LANES; ++k) {
            int id = b * LANES + k;
            int length = full ? LENGTH : id % (LENGTH + 1);
            int word[LENGTH] = {0};
            for (int j = 0; j < length; ++j) {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                int i = 1 + (int)(state % (uint32_t)(n - 1));
                word[j] = state >> 31 ? -i : i;
                if (id == LENGTH)
                    word[j] = 1;
                if (id == 2 * LENGTH + 1)
                    word[j] = 1 - n;
            }
            reference(word, length, oracle + b, k);
            for (int j = 0; j < LENGTH; ++j)
                input[b].code[j][k] = pack(word[j]);
        }
    }
}

/* Right multiplication by (i,i+1) exchanges permutation images at
   adjacent nibbles. XOR their difference into both positions. */
static void scalar(const Batch *input, Images *out)
{
    for (int b = 0; b < BLOCKS; ++b) {
        for (int k = 0; k < LANES; ++k) {
            uint32_t w = 0u - LENGTH, p = 0x654321u;
            for (int j = 0; j < LENGTH; ++j) {
                uint32_t code = input[b].code[j][k];
                uint32_t offset = code >> 2;
                w += code & 3u;
                uint32_t d = (((p ^ (p >> 4)) >> offset) & 15u) << offset;
                p ^= d ^ (d << 4);
            }
            out[b].writhe[k] = w;
            out[b].perm[k] = p;
        }
    }
}

#if defined(__x86_64__) || defined(__i386__)
__attribute__((target("avx2")))
static void avx2(const Batch *input, Images *out)
{
    const __m256i mask = _mm256_set1_epi32(15);
    const __m256i tag = _mm256_set1_epi32(3);
    for (int b = 0; b < BLOCKS; ++b) {
        for (int k = 0; k < LANES; k += 8) {
            __m256i w = _mm256_set1_epi32(-LENGTH);
            __m256i p = _mm256_set1_epi32(0x654321);
            for (int j = 0; j < LENGTH; ++j) {
                __m256i code = _mm256_loadu_si256((const __m256i_u *)&input[b].code[j][k]);
                __m256i offset = _mm256_srli_epi32(code, 2);
                w = _mm256_add_epi32(w, _mm256_and_si256(code, tag));
                __m256i d = _mm256_xor_si256(p, _mm256_srli_epi32(p, 4));
                d = _mm256_and_si256(_mm256_srlv_epi32(d, offset), mask);
                d = _mm256_sllv_epi32(d, offset);
                p = _mm256_xor_si256(p, _mm256_xor_si256(d, _mm256_slli_epi32(d, 4)));
            }
            _mm256_storeu_si256((__m256i_u *)&out[b].writhe[k], w);
            _mm256_storeu_si256((__m256i_u *)&out[b].perm[k], p);
        }
    }
}

__attribute__((target("avx512f")))
static void avx512f(const Batch *input, Images *out)
{
    const __m512i mask = _mm512_set1_epi32(15);
    const __m512i tag = _mm512_set1_epi32(3);
    for (int b = 0; b < BLOCKS; ++b) {
        __m512i w = _mm512_set1_epi32(-LENGTH);
        __m512i p = _mm512_set1_epi32(0x654321);
        for (int j = 0; j < LENGTH; ++j) {
            __m512i code = _mm512_loadu_si512(input[b].code[j]);
            __m512i offset = _mm512_srli_epi32(code, 2);
            w = _mm512_add_epi32(w, _mm512_and_si512(code, tag));
            __m512i d = _mm512_xor_si512(p, _mm512_srli_epi32(p, 4));
            d = _mm512_and_si512(_mm512_srlv_epi32(d, offset), mask);
            d = _mm512_sllv_epi32(d, offset);
            p = _mm512_xor_si512(p, _mm512_xor_si512(d, _mm512_slli_epi32(d, 4)));
        }
        _mm512_storeu_si512(out[b].writhe, w);
        _mm512_storeu_si512(out[b].perm, p);
    }
}
#endif

static unsigned bits(uint32_t value)
{
    unsigned count = 0;
    while (value) {
        value &= value - 1u;
        ++count;
    }
    return count;
}

typedef struct { unsigned writhe, perm; } Difference;

static Difference compare(const Images *a, const Images *b)
{
    Difference diff = {0, 0};
    for (int j = 0; j < BLOCKS; ++j) {
        for (int k = 0; k < LANES; ++k) {
            diff.writhe += bits(a[j].writhe[k] ^ b[j].writhe[k]);
            diff.perm += bits(a[j].perm[k] ^ b[j].perm[k]);
        }
    }
    return diff;
}

static int test(Kernel run, Batch *input, const Images *oracle, int n)
{
    Images out[BLOCKS];
    memset(out, 0xa5, sizeof out);
    run(input, out);
    Difference d = compare(out, oracle);
    if (d.writhe || d.perm)
        return 1;

    /* Flip high output bits independently to test both comparisons. */
    out[0].writhe[0] ^= 0x80000000u;
    d = compare(out, oracle);
    if (d.writhe != 1 || d.perm)
        return 2;
    out[0].writhe[0] ^= 0x80000000u;
    out[BLOCKS - 1].perm[LANES - 1] ^= 0x80000000u;
    d = compare(out, oracle);
    if (d.writhe || d.perm != 1)
        return 3;

    /* Reverse one crossing. Only writhe changes. */
    input[0].code[0][LANES - 1] ^= 2u;
    run(input, out);
    d = compare(out, oracle);
    input[0].code[0][LANES - 1] ^= 2u;
    if (!d.writhe || d.perm)
        return 4;

    /* Replace padding in the empty word. Both projections change. */
    input[0].code[0][0] = pack(-1);
    run(input, out);
    d = compare(out, oracle);
    input[0].code[0][0] = pack(0);
    if (!d.writhe || !d.perm)
        return 5;

    if (n > 2) {
        /* Replace a generator without changing the sign. */
        uint32_t *last = &input[BLOCKS - 1].code[0][LANES - 1];
        uint32_t saved = *last;
        *last = (saved & 3u) | (saved >> 2 ? 0u : 16u);
        run(input, out);
        d = compare(out, oracle);
        *last = saved;
        if (d.writhe || !d.perm)
            return 6;
    }
    return 0;
}

static double measure(Kernel run, const Batch *input, const Images *oracle)
{
    enum { SAMPLES = 7, REPEATS = 32 };
    Kernel volatile call = run;
    Images out[BLOCKS];
    double samples[SAMPLES];
    call(input, out);
    for (int i = 0; i < SAMPLES; ++i) {
        struct timespec start, end;
        if (clock_gettime(CLOCK_MONOTONIC, &start))
            return 0;
        for (int j = 0; j < REPEATS; ++j)
            call(input, out);
        if (clock_gettime(CLOCK_MONOTONIC, &end))
            return 0;
        Difference d = compare(out, oracle);
        if (d.writhe || d.perm)
            return 0;
        double ns = 1e9 * (end.tv_sec - start.tv_sec) + (end.tv_nsec - start.tv_nsec);
        int slot = i;
        while (slot > 0 && samples[slot - 1] > ns) {
            samples[slot] = samples[slot - 1];
            --slot;
        }
        samples[slot] = ns;
    }
    return samples[SAMPLES / 2] / (REPEATS * BLOCKS * LANES);
}

int verify_packed(int benchmark)
{
    static Batch input[BLOCKS];
    static Images oracle[BLOCKS];
    struct Backend { const char *name; Kernel run; };
    struct Backend engines[3] = {{"scalar", scalar}};
    int count = 1;
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[count++] = (struct Backend){"AVX2", avx2};
    if (__builtin_cpu_supports("avx512f"))
        engines[count++] = (struct Backend){"AVX-512F", avx512f};
#endif

    int mutations = 0;
    for (int n = 2; n <= STRANDS; ++n) {
        generate(input, oracle, n, 0);
        for (int i = 0; i < count; ++i) {
            int failure = test(engines[i].run, input, oracle, n);
            if (failure) {
                fprintf(stderr, "packed %s B%d failed test %d\n", engines[i].name, n, failure);
                return 1;
            }
            mutations += 4 + (n > 2);
        }
    }
    printf("packed words=%d engines=%d differing_bits=0 mutations_rejected=%d\n",
           (STRANDS - 1) * BLOCKS * LANES, count, mutations);
    if (benchmark) {
        generate(input, oracle, STRANDS, 1);
        double baseline = 0;
        for (int i = 0; i < count; ++i) {
            double ns = measure(engines[i].run, input, oracle);
            if (ns <= 0) {
                fprintf(stderr, "packed %s timing or result failure\n", engines[i].name);
                return 1;
            }
            if (i == 0)
                baseline = ns;
            printf("packed %s %.2f ns/word speedup=%.2fx\n", engines[i].name, ns, baseline / ns);
        }
    }
    return 0;
}
