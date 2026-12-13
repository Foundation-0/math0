/* Independent arithmetic, differential and corruption checks, CPU timings. */
#include "engine.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum kernel { POW32, MR32, POW64, MR64, POCK, KORSELT, KERNELS };
static const char *const names[] = {"pow32", "mr32", "pow64", "mr64", "pock64", "korselt64"};
static const char *const modes[] = {"scalar", "AVX2", "AVX-512F"};
enum { SIZE = 16384 };
static uint64_t n[SIZE], a[SIZE], e[SIZE], expected[SIZE], out[SIZE + 2];
static uint32_t n32[SIZE], a32[SIZE], e32[SIZE], out32[SIZE + 2];
static size_t injected, compared;

static void fail(const char *reason)
{
    fprintf(stderr, "native check failed (%s)\n", reason);
    exit(EXIT_FAILURE);
}

/* Add reduced operands without ever forming a sum >= 2^64. */
static uint64_t add(uint64_t x, uint64_t y, uint64_t m)
{
    return x >= m - y ? x - (m - y) : x + y;
}

static uint64_t mul(uint64_t x, uint64_t y, uint64_t m)
{
    if (m <= UINT32_MAX)
        return x * y % m;
    uint64_t z = 0;
    while (y) {
        if (y & 1)
            z = add(z, x, m);
        x = add(x, x, m);
        y >>= 1;
    }
    return z;
}

static uint64_t power(uint64_t base, uint64_t exponent, uint64_t m)
{
    uint64_t z = 1;
    base %= m;
    while (exponent) {
        if (exponent & 1)
            z = mul(z, base, m);
        base = mul(base, base, m);
        exponent >>= 1;
    }
    return z;
}

static uint64_t reference(enum kernel k, uint64_t m, uint64_t x, uint64_t y)
{
    if (k == POW32 || k == POW64)
        return power(x, y, m);
    if (k == MR32 || k == MR64) {
        uint64_t d = m - 1;
        while (!(d & 1))
            d >>= 1;
        uint64_t r = power(x, d, m);
        if (r == 1)
            return 1;
        for (; d < m - 1; d <<= 1) {
            if (r == m - 1)
                return 1;
            r = mul(r, r, m);
        }
        return 0;
    }
    if (k == KORSELT)
        return m >= 3 && x >= 2 && x < m && m % x == 0 && (m - 1) % (x - 1) == 0;
    if (m < 3 || !x || (m - 1) % x || (m - 1) / x != y || x <= m / x)
        return 0;
    while (y) {
        uint64_t r = x % y;
        x = y;
        y = r;
    }
    return x == 1;
}

/* End small batches exactly at the array boundary to expose overreads. */
static void run(enum kernel k, enum backend b, size_t count)
{
    size_t i = SIZE - count;
    switch (k) {
    case POW32:   pow32(b, count, n32+i, a32+i, e32+i, out32+1); break;
    case MR32:    mr32(b, count, n32+i, a32+i, out32+1); break;
    case POW64:   pow64(b, count, n+i, a+i, e+i, out+1); break;
    case MR64:    mr64(b, count, n+i, a+i, out+1); break;
    case POCK:    pock64(b, count, n+i, a+i, e+i, out+1); break;
    case KORSELT: korselt64(b, count, n+i, a+i, out+1); break;
    default:      fail("kernel");
    }
}

static uint64_t get(enum kernel k, size_t i)
{
    return k <= MR32 ? out32[i] : out[i];
}

static void put(enum kernel k, size_t i, uint64_t v)
{
    if (k <= MR32)
        out32[i] = (uint32_t)v;
    else
        out[i] = v;
}

static size_t first_difference(enum kernel k, size_t count)
{
    for (size_t j = 0; j < count; ++j)
        if (get(k, j + 1) != expected[SIZE - count + j])
            return j;
    return count;
}

static void compare(enum kernel k, enum backend b, size_t count)
{
    if (get(k, 0) != 91 || get(k, count + 1) != 73)
        fail("output guard");
    size_t j = first_difference(k, count);
    if (j != count) {
        size_t i = SIZE - count + j;
        fprintf(stderr, "%s %s lane %zu, n=%" PRIu64 " a=%" PRIu64 " e=%" PRIu64
                " expected=%" PRIu64 " got=%" PRIu64 "\n", names[k], modes[b], j,
                n[i], a[i], e[i], expected[i], get(k, j + 1));
        fail("differential");
    }
    compared += count;
}

static void set_lane(size_t i, uint64_t m, uint64_t x, uint64_t y)
{
    n[i] = m; a[i] = x; e[i] = y;
    n32[i] = (uint32_t)m; a32[i] = (uint32_t)x; e32[i] = (uint32_t)y;
}

static void check_batch(enum kernel k, size_t count, int corrupt)
{
    for (enum backend b = SCALAR; b <= AVX512F; ++b) {
        if (!available(b))
            continue;
        put(k, 0, 91);
        put(k, count + 1, 73);
        for (size_t j = 0; j < count; ++j)
            put(k, j + 1, ~expected[SIZE - count + j]);
        run(k, b, count);
        compare(k, b, count);
        if (!corrupt)
            continue;
        /* One flipped bit at a time. Exercise every output bit and tail lane. */
        for (unsigned bit = 0; bit < (k <= MR32 ? 32u : 64u); ++bit) {
            size_t j = bit % count;
            uint64_t old = get(k, j + 1);
            put(k, j + 1, old ^ (UINT64_C(1) << bit));
            if (first_difference(k, count) != j)
                fail("undetected output mutation");
            put(k, j + 1, old);
            ++injected;
        }
    }
}

/* Flip one premise in a previously accepted row inside a packed batch. */
static void corrupt_input(enum kernel k)
{
    size_t count = 32, lane = 11, i = SIZE - count + lane;
    for (size_t j = SIZE - count; j < SIZE; ++j) {
        if (k == POCK)
            set_lane(j, 31, 10, 3);
        else if (k == KORSELT)
            set_lane(j, 561, 11, 0);
        else
            set_lane(j, 2047, 2, 2046);
        expected[j] = 1;
    }
    check_batch(k, count, 0);
    if (k == POCK)
        set_lane(i, 31, 5, 6);        /* Correct split, insufficient bound. */
    else if (k == KORSELT)
        set_lane(i, 15, 5, 0);        /* 5 | 15 but 4 does not divide 14. */
    else
        set_lane(i, 2047, 3, 2046);   /* Strong base-2 liar, Fermat base-3 failure. */
    for (enum backend b = SCALAR; b <= AVX512F; ++b) {
        if (!available(b))
            continue;
        run(k, b, count);
        if (first_difference(k, count) != lane)
            fail("undetected input mutation");
        ++injected;
    }
    expected[i] = reference(k, n[i], a[i], e[i]);
    check_batch(k, count, 0);
}

static uint64_t random_word(void)
{
    static uint64_t state = UINT64_C(0x42e65ba319d078d5);
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}

static void generate(enum kernel k, int boundaries)
{
    const uint64_t half = UINT64_C(1) << 63, limb = UINT64_C(1) << 32;
    const uint64_t edges[] = {0, 1, 2, 3, 5, 17, 561, 2047, limb-5, limb-1, limb,
                              limb+1, half-1, half, half+1, UINT64_MAX-58, UINT64_MAX};
    size_t len = sizeof edges / sizeof edges[0];
    for (size_t i = 0; i < SIZE; ++i) {
        uint64_t m = random_word(), x = random_word(), y = random_word();
        if (boundaries && i < len * len * len) {
            m = edges[i % len];
            x = edges[i / len % len];
            y = edges[i / len / len];
        } else if (k == POCK && (i & 3)) {
            /* Exercise the gcd on many valid products with F > R. */
            x = limb + (uint32_t)x;
            y = (uint32_t)y >> 1;
            if ((i & 3) == 1)
                y = (limb >> 1) - 1;
            if ((i & 3) == 2) {
                x -= x % 3;
                y -= y % 3;
            }
            m = x * y + 1;
        } else if (k == KORSELT && (i & 3)) {
            /* Half the rows pass both divisions. One quarter passes
             * only q | n and the other quarter is unrestricted. */
            x = ((uint32_t)x >> 1) | 5;
            m = x * (2 * x - 1 + 2 * ((i & 3) == 3));
        }
        if (k <= MR64) {
            if (boundaries && i >= SIZE - 64)
                m = (UINT64_C(1) << (i % (k <= MR32 ? 32 : 64))) + 1;
            if (k <= MR32) {
                m = (uint32_t)m;
                x = (uint32_t)x;
                y = (uint32_t)y;
            }
            m = m < 3 ? 3 : m | 1;
        }
        set_lane(i, m, x, y);
    }
    if (boundaries && k == POCK) {
        set_lane(0, 3, half + 1, 2);         /* F*R wraps to n-1. */
        set_lane(1, limb + 1, limb, 1);      /* F^2 wraps to zero. */
        set_lane(2, UINT64_MAX, UINT64_MAX-1, 1);
        set_lane(3, 73, 12, 6);
    }
    if (boundaries && k == KORSELT) {
        /* q^2 is the first passing n for each q. Exercise both sides
         * of the 32-bit cutoff and the largest possible 2-parts. */
        const uint64_t divisors[] = {2, limb / 2, limb / 2 + 1, limb - 1};
        for (size_t i = 0; i < sizeof divisors / sizeof *divisors; ++i) {
            uint64_t q = divisors[i];
            for (size_t j = 0; j < 3; ++j)
                set_lane(3 * i + j, q * q - 1 + j, q, 0);
        }
        set_lane(12, UINT64_MAX, limb, 0);
        set_lane(13, limb + 4, limb + 2, 0);
    }
    for (size_t i = 0; i < SIZE; ++i)
        expected[i] = reference(k, n[i], a[i], e[i]);
}

/* Decimal certificate projections. Reject malformed and overflowing fields. */
static uint64_t field(FILE *fp, int delimiter)
{
    uint64_t z = 0;
    int c = fgetc(fp);
    if (c < '0' || c > '9')
        fail("expected unsigned decimal");
    do {
        unsigned d = (unsigned)(c - '0');
        if (z > (UINT64_MAX - d) / 10)
            fail("decimal overflow");
        z = z * 10 + d;
        c = fgetc(fp);
    } while (c >= '0' && c <= '9');
    if (c != delimiter)
        fail("missing delimiter");
    return z;
}

struct row {
    int kind;
    uint64_t m, x, y, residue, flag;
};
static struct row rows[SIZE];
static size_t totals[KERNELS];

static void verify_rows(size_t used)
{
    for (enum kernel k = POW32; k < KERNELS; ++k) {
        size_t count = 0;
        for (size_t j = 0; j < used; ++j) {
            struct row t = rows[j];
            if (t.kind != (k == POCK ? 'P' : k == KORSELT ? 'K' : 'M'))
                continue;
            if (k <= MR32 && (t.m > UINT32_MAX || t.x > UINT32_MAX ||
                              (k == POW32 && t.y > UINT32_MAX)))
                continue;
            size_t i = SIZE - ++count;
            set_lane(i, t.m, t.x, t.y);
            expected[i] = k == POW32 || k == POW64 ? t.residue : t.flag;
            if (reference(k, t.m, t.x, t.y) != expected[i])
                fail("fixture disagrees with independent arithmetic");
        }
        totals[k] += count;
        check_batch(k, count, 0);
    }
}

static void fixtures(const char *path)
{
    FILE *fp = fopen(path, "rb");
    if (!fp)
        fail("cannot open fixture");
    size_t count = 0;
    for (;;) {
        int kind = fgetc(fp);
        if (kind == 'E') {
            if (fgetc(fp) != 'N' || fgetc(fp) != 'D' || fgetc(fp) != ' ' ||
                field(fp, '\n') != count || fgetc(fp) != EOF || ferror(fp))
                fail("bad count or trailing data");
            break;
        }
        if ((kind != 'M' && kind != 'P' && kind != 'K') || fgetc(fp) != ' ')
            fail("bad row tag or missing footer");
        struct row t = {.kind = kind};
        t.m = field(fp, ' ');
        t.x = field(fp, ' ');
        if (kind != 'K')
            t.y = field(fp, ' ');
        if (kind == 'M') {
            if (t.m < 3 || !(t.m & 1))
                fail("invalid modulus");
            t.residue = field(fp, ' ');
        }
        t.flag = field(fp, '\n');
        rows[count % SIZE] = t;
        if (++count % SIZE == 0)
            verify_rows(SIZE);
    }
    if (fclose(fp))
        fail("fixture I/O");
    verify_rows(count % SIZE);
    for (enum kernel k = POW32; k < KERNELS; ++k)
        if (!totals[k])
            fail("missing fixture coverage");
    printf("native fixture rows=%zu M=%zu P=%zu K=%zu\n",
           count, totals[POW64], totals[POCK], totals[KORSELT]);
}

/* Median of seven CPU-time samples, including all per-batch conversions.
 * Choose enough repetitions to keep clock granularity small. */
static double sample(enum kernel k, enum backend b, size_t reps)
{
    clock_t begin = clock();
    for (size_t j = 0; j < reps; ++j)
        run(k, b, SIZE);
    clock_t end = clock();
    if (begin == (clock_t)-1 || end == (clock_t)-1 || end < begin)
        fail("CPU clock");
    compare(k, b, SIZE);
    return (double)(end - begin) / CLOCKS_PER_SEC;
}

static double measure(enum kernel k, enum backend b)
{
    double samples[7];
    size_t reps = 1;
    while (sample(k, b, reps) < 0.005) {
        if (reps >= 65536)
            fail("CPU clock resolution");
        reps *= 2;
    }
    for (int j = 0; j < 7; ++j) {
        double t = sample(k, b, reps);
        int i = j;
        while (i && t < samples[i-1]) {
            samples[i] = samples[i-1];
            --i;
        }
        samples[i] = t;
    }
    return samples[3] * 1e9 / ((double)reps * SIZE);
}

static void benchmark(void)
{
    printf("median CPU ns/lane, %d lanes, seven samples, speedup vs scalar\n", SIZE);
    for (enum kernel k = POW32; k < KERNELS; ++k) {
        generate(k, 0);
        check_batch(k, SIZE, 0);
        double base = measure(k, SCALAR);
        printf("%-10s scalar %8.2f", names[k], base);
        for (enum backend b = AVX2; b <= AVX512F; ++b) {
            if (!available(b))
                continue;
            double t = measure(k, b);
            printf("  %-8s %8.2f (%5.2fx)", modes[b], t, base / t);
        }
        putchar('\n');
    }
}

int main(int argc, char **argv)
{
    if (argc != 2)
        fail("usage: native-check INPUT | --bench");
    enum backend best = available(AVX512F) ? AVX512F : available(AVX2) ? AVX2 : SCALAR;
    if (!available(SCALAR) || fastest() != best)
        fail("dispatch");
    printf("native dispatch=%s AVX2=%d AVX-512F=%d\n", modes[best],
           available(AVX2), available(AVX512F));
    if (!strcmp(argv[1], "--bench")) {
        benchmark();
        return EXIT_SUCCESS;
    }
    fixtures(argv[1]);
    for (enum kernel k = POW32; k < KERNELS; ++k) {
        generate(k, 1);
        check_batch(k, SIZE, 0);
        for (size_t count = 0; count <= 32; ++count)
            check_batch(k, count, count == 31);
        corrupt_input(k);
    }
    printf("native PASS lanes=%zu differing_bits=0 mutations_rejected=%zu\n",
           compared, injected);
    return EXIT_SUCCESS;
}
