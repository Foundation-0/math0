#include "engine.h"

#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { CAP = 16384, TRIALS = 7, REPEATS = 4 };
struct results {
    int64_t j[CAP], flip[CAP];
    uint64_t euler[CAP], strong[CAP], mul[CAP];
};
struct implementation {
    const char *name;
    jacobi_batch *jacobi;
    power_batch *power;
};

static int64_t a[CAP];
static uint64_t base[CAP], n[CAP], other[CAP];
static struct results expected, got;

static void fail(const char *s)
{
    fprintf(stderr, "FAIL %s\n", s);
    exit(EXIT_FAILURE);
}

/* Parse just the canonical integer record, rejecting overflow, duplicate
   keys, alternate encodings, missing line terminators and extra fields. */
static const char *after(const char *p, const char *literal)
{
    size_t len = strlen(literal);
    if (strncmp(p, literal, len))
        fail("unexpected JSONL structure");
    return p + len;
}

static uint64_t number(const char **p, const char *field)
{
    const char *start = after(*p, field);
    if (*start < '0' || *start > '9' || (*start == '0' && start[1] >= '0' && start[1] <= '9'))
        fail("noncanonical decimal");
    char *end;
    errno = 0;
    uintmax_t value = strtoumax(start, &end, 10);
    if (errno || value > UINT64_MAX)
        fail("uint64 overflow");
    *p = end;
    return value;
}

static int64_t integer(const char **p, const char *field)
{
    *p = after(*p, field);
    int neg = (**p == '-');
    *p += neg;
    uint64_t m = number(p, "");
    if ((neg && !m) || m > (uint64_t)INT64_MAX + (uint64_t)neg)
        fail("invalid int64");
    return neg ? -(int64_t)(m - 1) - 1 : (int64_t)m;
}

static size_t read_vectors(const char *path)
{
    FILE *f = fopen(path, "rb");
    if (!f)
        fail("cannot open vector file");
    char line[512];
    size_t i = 0;
    while (fgets(line, sizeof line, f)) {
        if (i == CAP)
            fail("too many vectors");
        const char *p = line;
        a[i] = integer(&p, "{\"a\":");
        base[i] = number(&p, ",\"base\":");
        expected.euler[i] = number(&p, ",\"euler\":");
        expected.flip[i] = integer(&p, ",\"flip\":");
        expected.j[i] = integer(&p, ",\"j\":");
        expected.mul[i] = number(&p, ",\"mul\":");
        n[i] = number(&p, ",\"n\":");
        other[i] = number(&p, ",\"other\":");
        expected.strong[i] = number(&p, ",\"strong\":");
        if (strcmp(p, "}\n") || n[i] < 3 || !(n[i] & 1))
            fail("invalid record or modulus");
        ++i;
    }
    if (ferror(f) || fclose(f) || !i)
        fail("empty or unreadable input");
    return i;
}

static uint64_t diff(size_t i)
{
    return ((uint64_t)got.j[i] ^ (uint64_t)expected.j[i])
         | ((uint64_t)got.flip[i] ^ (uint64_t)expected.flip[i])
         | (got.euler[i] ^ expected.euler[i])
         | (got.strong[i] ^ expected.strong[i])
         | (got.mul[i] ^ expected.mul[i]);
}

static void compare(const char *name, size_t start, size_t count)
{
    for (size_t i = start; i < start + count; ++i) {
        if (diff(i)) {
            fprintf(stderr, "%s row %zu, XOR mask 0x%016" PRIx64 "\n", name, i + 1, diff(i));
            fail("output mismatch");
        }
    }
}

static void run(const struct implementation *impl, size_t i, size_t count)
{
    impl->jacobi(a + i, n + i, got.j + i, got.flip + i, count);
    impl->power(base + i, n + i, got.euler + i, got.strong + i, count);
    for (size_t k = i; k < i + count; ++k)
        got.mul[k] = (uint64_t)((__uint128_t)base[k] * other[k] % n[k]);
}

/* Reverse every positive odd pair representable in both argument types.
   Nonunits must give two zero symbols. Units must give the interchange sign. */
static size_t reverse_pairs(const struct implementation *impl, size_t count)
{
    static int64_t num[CAP], j[CAP], flip[CAP];
    static uint64_t den[CAP];
    static size_t indices[CAP];
    size_t k = 0;
    for (size_t i = 0; i < count; ++i) {
        if (n[i] <= INT64_MAX && a[i] >= 3 && a[i] % 2) {
            num[k] = (int64_t)n[i];
            den[k] = (uint64_t)a[i];
            indices[k++] = i;
        }
    }
    impl->jacobi(num, den, j, flip, k);
    for (size_t t = 0; t < k; ++t) {
        size_t i = indices[t];
        if (flip[t] != got.flip[i] ||
            (got.j[i] ? j[t] != got.j[i] * flip[t] : j[t] != 0))
            fail("reversed Jacobi pair");
    }
    return k;
}

static size_t verify(const struct implementation *impl, size_t count)
{
    /* An offset of one also exercises unaligned loads. Guard both ends. */
    for (size_t k = 0; k <= 17 && k + 1 < count; ++k) {
        memset(&got, 0x55, sizeof got);
        run(impl, 1, k);
        compare(impl->name, 1, k);
        for (size_t i = 0; i <= k + 1; i += k + 1) {
            const uint64_t guard = UINT64_C(0x5555555555555555);
            if ((uint64_t)got.j[i] != guard || (uint64_t)got.flip[i] != guard ||
                got.euler[i] != guard || got.strong[i] != guard)
                fail("out-of-bounds store");
        }
    }
    memset(&got, 0x55, sizeof got);
    run(impl, 0, count);
    compare(impl->name, 0, count);
    /* Test the very same discrepancy predicate on injected output faults. */
    size_t caught = 0;
    for (size_t i = 0; i < count; ++i) {
#define INJECT(field, bit) do {          \
        got.field[i] ^= (bit);           \
        if (!diff(i))                    \
            fail("undetected mutation"); \
        got.field[i] ^= (bit);           \
        ++caught;                        \
    } while (0)
        INJECT(j, 1);
        INJECT(flip, 2);
        INJECT(euler, UINT64_C(1) << (i % 64));
        INJECT(strong, 1);
        INJECT(mul, UINT64_C(1) << (63 - i % 64));
#undef INJECT
    }
    compare(impl->name, 0, count);
    printf("%s rows=%zu reversed=%zu differing_bits=0 mutations=%zu\n",
           impl->name, count, reverse_pairs(impl, count), caught);
    return caught;
}

static double measure(const struct implementation *impl, size_t count, int power)
{
    double samples[TRIALS];
    for (int t = 0; t < TRIALS; ++t) {
        clock_t start = clock();
        for (int r = 0; r < REPEATS; ++r) {
            if (power)
                impl->power(base, n, got.euler, got.strong, count);
            else
                impl->jacobi(a, n, got.j, got.flip, count);
        }
        clock_t stop = clock();
        if (start == (clock_t)-1 || stop <= start)
            fail("insufficient timer resolution");
        compare(impl->name, 0, count);
        double ns = 1e9 * (double)(stop - start) / CLOCKS_PER_SEC / (count * REPEATS);
        int j = t;
        while (j && samples[j - 1] > ns) {
            samples[j] = samples[j - 1];
            --j;
        }
        samples[j] = ns;
    }
    return samples[TRIALS / 2];
}

int main(int argc, char **argv)
{
    if (argc < 2 || argc > 3 || (argc == 3 && strcmp(argv[2], "--bench")))
        fail("usage: verify data/native.jsonl [--bench]");
    size_t count = read_vectors(argv[1]);
    struct implementation impl[3] = {{"scalar", jacobi_scalar, power_scalar}};
    size_t used = 1;
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        impl[used++] = (struct implementation){"avx2", jacobi_avx2, power_avx2};
    else
        puts("avx2 SKIP (unavailable)");
    if (__builtin_cpu_supports("avx512f"))
        impl[used++] = (struct implementation){"avx512f", jacobi_avx512, power_avx512};
    else
        puts("avx512f SKIP (unavailable)");
    size_t caught = 0;
    for (size_t i = 0; i < used; ++i)
        caught += verify(&impl[i], count);
    printf("native PASS dispatch=%s mutations=%zu\n", impl[used - 1].name, caught);
    if (argc == 3) {
        for (int power = 0; power <= 1; ++power) {
            double reference = 0;
            for (size_t i = 0; i < used; ++i) {
                double ns = measure(&impl[i], count, power);
                if (!i)
                    reference = ns;
                printf("%s %s %.2f ns/row %.3fx\n", power ? "power" : "jacobi",
                       impl[i].name, ns, reference / ns);
            }
        }
    }
    return EXIT_SUCCESS;
}
