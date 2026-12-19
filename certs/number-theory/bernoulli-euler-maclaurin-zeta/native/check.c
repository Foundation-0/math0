/* Comparisons and timing stay in the baseline translation unit. */
#include "engine.h"
#include "reference.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static const struct {
    const char *name;
    kernel *run;
} engines[] = {{"scalar", scalar}, {"avx2", avx2}, {"avx512f", avx512f}};
enum { ENGINES = sizeof engines / sizeof engines[0], TRIALS = 7, REPEATS = 32 };

static fields inputs;
static results baseline, scratch;

static void prepare(void)
{
    for (size_t i = 0; i < PRIMES; ++i) {
        uint32_t q = primes[i];
        if (q <= LIMIT + 1 || q >= 1024 || (i && q <= primes[i - 1])) {
            fputs("invalid field modulus\n", stderr);
            exit(EXIT_FAILURE);
        }
        inputs.prime[i] = q;
        inputs.reciprocal[i] = (UINT32_C(1) << SHIFT) / q;
        inputs.inverse[1][i] = 1;
        for (uint32_t k = 2; k <= LIMIT + 1; ++k) {
            /* q = u k + v, so k^-1 = -u v^-1 mod q. */
            uint32_t inverse = q - (q / k) * inputs.inverse[q % k][i] % q;
            if (k * inverse % q != 1) {
                fputs("non-invertible coefficient\n", stderr);
                exit(EXIT_FAILURE);
            }
            inputs.inverse[k][i] = inverse;
        }
        for (size_t s = 0; s < SAMPLES; ++s)
            inputs.argument[s][i] = arguments[s] % q;
    }
}

static unsigned differences(const results *a, const results *b, int report)
{
    unsigned bits = 0;
    for (size_t r = 0; r < ROWS; ++r) {
        for (size_t i = 0; i < PRIMES; ++i) {
            uint32_t x = a->data[r][i] ^ b->data[r][i];
            if (report && x && !bits)
                fprintf(stderr, "first mismatch at row %zu mod %" PRIu32
                        " (%" PRIu32 " vs %" PRIu32 ")\n",
                        r, primes[i], a->data[r][i], b->data[r][i]);
            for (; x; x &= x - 1)
                ++bits;
        }
    }
    return bits;
}

/* Start with invalid residues so that skipped stores are visible even when
   the expected output is zero or two consecutive runs agree. */
static int verify(void)
{
    unsigned killed = 0;
    printf("%d primes, %d Bernoulli, %d shifts, %d denominators, %d sums\n",
           PRIMES, PRIMES * (LIMIT + 1), PRIMES * LIMIT / 2, PRIMES * LIMIT / 2,
           PRIMES * EXPONENTS * SAMPLES);
    for (size_t e = 0; e < ENGINES; ++e) {
        results *out = e == 0 ? &baseline : &scratch;
        memset(out, 0xff, sizeof *out);
        engines[e].run(&inputs, out, CLEAN);
        unsigned oracle = differences(out, &expected, 1);
        unsigned scalar_bits = differences(out, &baseline, 1);
        printf("%s: %d residues, differing bits vs exact %u, vs scalar %u\n",
               engines[e].name, ROWS * PRIMES, oracle, scalar_bits);
        if (oracle || scalar_bits)
            return 0;
        for (int m = CLEAN + 1; m < FAULT_COUNT; ++m) {
            /* The same comparison must reject every injected arithmetic fault. */
            scratch = expected;
            engines[e].run(&inputs, &scratch, (enum fault)m);
            if (!differences(&scratch, &expected, 0)) {
                fprintf(stderr, "%s mutation %d survived\n", engines[e].name, m);
                return 0;
            }
            ++killed;
        }
    }
    printf("native mutations killed: %u/%d\n", killed, ENGINES * (FAULT_COUNT - 1));
    return 1;
}

static int order(const void *a, const void *b)
{
    clock_t left = *(const clock_t *)a, right = *(const clock_t *)b;
    return (left > right) - (left < right);
}

static int benchmark(void)
{
    clock_t times[ENGINES][TRIALS];
    for (size_t trial = 0; trial < TRIALS; ++trial) {
        /* Rotate the starting implementation to spread thermal effects. */
        for (size_t j = 0; j < ENGINES; ++j) {
            size_t e = (trial + j) % ENGINES;
            clock_t start = clock();
            for (unsigned k = 0; k < REPEATS; ++k)
                engines[e].run(&inputs, &scratch, CLEAN);
            clock_t stop = clock();
            if (start == (clock_t)-1 || stop == (clock_t)-1 || stop <= start) {
                fputs("unusable CPU clock\n", stderr);
                return 0;
            }
            times[e][trial] = stop - start;
            if (differences(&scratch, &expected, 1))
                return 0;
        }
    }
    printf("CPU medians: %d trials, %d passes per trial\n", TRIALS, REPEATS);
    for (size_t e = 0; e < ENGINES; ++e) {
        qsort(times[e], TRIALS, sizeof(clock_t), order);
        uint64_t ticks = (uint64_t)times[e][TRIALS / 2];
        uint64_t ns = ticks * UINT64_C(1000000000) / CLOCKS_PER_SEC / REPEATS;
        uint64_t ratio = ((uint64_t)times[0][TRIALS / 2] * 100 + ticks / 2) / ticks;
        printf("%s: %" PRIu64 " ns/pass, %" PRIu64 ".%02" PRIu64 "x\n",
               engines[e].name, ns, ratio / 100, ratio % 100);
    }
    return 1;
}

int main(int argc, char **argv)
{
    int timed = argc == 2 && strcmp(argv[1], "--benchmark") == 0;
    if (!timed && argc != 1)
        return EXIT_FAILURE;
    if (!__builtin_cpu_supports("avx2") || !__builtin_cpu_supports("avx512f")) {
        fputs("native checks require AVX2 and AVX-512F\n", stderr);
        return EXIT_FAILURE;
    }
    prepare();
    if (!verify() || (timed && !benchmark()))
        return EXIT_FAILURE;
    return EXIT_SUCCESS;
}
