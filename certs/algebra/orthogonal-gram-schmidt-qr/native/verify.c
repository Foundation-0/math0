#include "kernels.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static _Alignas(64) Inputs in;
static _Alignas(64) Outputs expected, actual;

static void require(int ok, const char *message)
{
    if (!ok) {
        fprintf(stderr, "native check failed: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static int64_t sample(int limit)
{
    static uint32_t s = UINT32_C(0x5b5ca713);
    s ^= s << 13;
    s ^= s >> 17;
    s ^= s << 5;
    return (int64_t)(s % (uint32_t)(2 * limit + 1)) - limit;
}

static void generate(void)
{
    for (size_t k = 0; k < COUNT; ++k) {
        for (int r = 0; r < DIM; ++r) {
            in.v[r][k] = sample(VMAX);
            in.x[r][k] = sample(XMAX);
            for (int i = 0; i < COLS; ++i)
                in.q[i][r][k] = sample(QMAX);
        }
        if (k % 4 == 0) {
            /* Three mutually orthogonal signed columns. */
            for (int i = 0; i < COLS; ++i) {
                int64_t scale = k == 0 ? QMAX : sample(QMAX);
                if (scale == 0)
                    scale = 1;
                for (int r = 0; r < DIM; ++r)
                    in.q[i][r][k] = (i & r) ? -scale : scale;
            }
        }
    }
    for (int r = 0; r < DIM; ++r) {
        in.v[r][0] = VMAX;
        in.x[r][0] = r == 0 ? XMAX : -XMAX;
        in.x[r][1] = 0;
        in.x[r][2] = in.v[r][2];
        in.v[r][3] = r == 0;
        in.x[r][3] = r == 1;
    }
}

static int valid(size_t k)
{
    int nonzero = 0;
    for (int r = 0; r < DIM; ++r) {
        int64_t v = in.v[r][k], x = in.x[r][k];
        if (v < -VMAX || v > VMAX || x < -XMAX || x > XMAX)
            return 0;
        nonzero |= v != 0;
        for (int i = 0; i < COLS; ++i) {
            int64_t q = in.q[i][r][k];
            if (q < -QMAX || q > QMAX)
                return 0;
        }
    }
    return nonzero;
}

static int64_t square(int64_t x)
{
    return x * x;
}

/* Polarization on bounded inputs. Each sum of squares is at most 2^53. */
static int64_t inner(int64_t a[][STRIDE], int64_t b[][STRIDE], size_t k)
{
    int64_t plus = 0, minus = 0;
    for (int r = 0; r < DIM; ++r) {
        plus += square(a[r][k] + b[r][k]);
        minus += square(a[r][k] - b[r][k]);
    }
    return (plus - minus) / 4;
}

/* Materialize each row of dI - 2vv^T. For this matrix T, T^T T = d^2 I
 * bounds every squared output and every prefix of the norm by
 * (8*127^2)^2 * 8*8192^2 = 8938501802597285888 < INT64_MAX.
 * Only square the independent reference values, never a corrupted result.
 */
static void oracle(size_t k)
{
    int64_t d = inner(in.v, in.v, k);
    int64_t norm = 0;
    for (int r = 0; r < DIM; ++r) {
        int64_t y = 0;
        for (int j = 0; j < DIM; ++j) {
            int64_t h = (r == j ? d : 0) - 2 * in.v[r][k] * in.v[j][k];
            y += h * in.x[j][k];
        }
        expected.y[r][k] = y;
        norm += square(y);
    }
    require(norm == square(d) * inner(in.x, in.x, k), "scaled reflection norm");
    for (int i = 0; i < COLS; ++i) {
        for (int j = 0; j < COLS; ++j)
            expected.gram[i][j][k] = inner(in.q[i], in.q[j], k);
        expected.projection[i][k] = inner(in.q[i], in.x, k);
    }
}

static int matches(void)
{
    return memcmp(expected.y, actual.y, sizeof actual.y) == 0 &&
           memcmp(expected.gram, actual.gram, sizeof actual.gram) == 0 &&
           memcmp(expected.projection, actual.projection, sizeof actual.projection) == 0;
}

static void flip(int64_t *word, int64_t mask)
{
    *word ^= mask;
    require(!matches(), "missed output bit flip");
    *word ^= mask;
}

static int flip_each_bit(int64_t *word)
{
    for (int bit = 0; bit < 63; ++bit)
        flip(word, INT64_C(1) << bit);
    flip(word, INT64_MIN);
    return 64;
}

static int output_mutations(void)
{
    int count = 0;
    for (int r = 0; r < DIM; ++r)
        count += flip_each_bit(&actual.y[r][r]);
    for (int i = 0; i < COLS; ++i) {
        for (int j = 0; j < COLS; ++j)
            count += flip_each_bit(&actual.gram[i][j][COUNT - 1]);
        count += flip_each_bit(&actual.projection[i][COUNT - 1 - i]);
    }
    require(matches(), "restore corrupted results");
    return count;
}

static int input_mutations(void)
{
    int64_t *items[] = { &in.v[0][0], &in.x[0][0], &in.q[0][0][0] };
    const int64_t bad[] = { VMAX + 1, -XMAX - 1, INT64_MIN };
    for (int i = 0; i < 3; ++i) {
        int64_t save = *items[i];
        *items[i] = bad[i];
        require(!valid(0), "out-of-range input");
        *items[i] = save;
    }
    in.v[0][3] = 0;
    require(!valid(3), "null reflector");
    in.v[0][3] = 1;
    return 4;
}

static void vector_json(int64_t a[][STRIDE], int n, size_t k)
{
    putchar('[');
    for (int i = 0; i < n; ++i)
        printf("%s%" PRId64, i ? "," : "", a[i][k]);
    putchar(']');
}

static void dump(void)
{
    for (size_t k = 0; k < COUNT; ++k) {
        printf("{\"v\":");
        vector_json(in.v, DIM, k);
        printf(",\"x\":");
        vector_json(in.x, DIM, k);
        printf(",\"q\":[");
        for (int i = 0; i < COLS; ++i) {
            if (i)
                putchar(',');
            vector_json(in.q[i], DIM, k);
        }
        printf("],\"y\":");
        vector_json(actual.y, DIM, k);
        printf(",\"gram\":[");
        for (int i = 0; i < COLS; ++i) {
            if (i)
                putchar(',');
            vector_json(actual.gram[i], COLS, k);
        }
        printf("],\"projection\":");
        vector_json(actual.projection, COLS, k);
        puts("}");
    }
    require(fflush(stdout) == 0 && !ferror(stdout), "write dump");
}

enum { BATCH = 256, REPEATS = 2048, SAMPLES = 7 };

/* One process CPU time per problem. Check a rotating coordinate each call. */
static double measure(Kernel run, int op)
{
    int64_t *rows[] = { actual.y[0], actual.gram[0][1], actual.projection[0] };
    int64_t *refs[] = { expected.y[0], expected.gram[0][1], expected.projection[0] };
    uint64_t sum = 0, ref = 0;
    run(&in, &actual, BATCH);
    clock_t start = clock();
    for (int i = 0; i < REPEATS; ++i) {
        run(&in, &actual, BATCH);
        sum += (uint64_t)rows[op][i % BATCH];
    }
    clock_t stop = clock();
    require(start != (clock_t)-1 && stop > start, "timer resolution");
    for (int i = 0; i < REPEATS; ++i)
        ref += (uint64_t)refs[op][i % BATCH];
    require(sum == ref && matches(), "benchmark checksum");
    return 1e9 * (double)(stop - start) / CLOCKS_PER_SEC / (BATCH * REPEATS);
}

static double median(double a[SAMPLES])
{
    for (int i = 1; i < SAMPLES; ++i) {
        double value = a[i];
        int j = i;
        while (j > 0 && a[j - 1] > value) {
            a[j] = a[j - 1];
            --j;
        }
        a[j] = value;
    }
    return a[SAMPLES / 2];
}

static void bench(const Backend **active, size_t n)
{
    const char *names[] = { "reflect", "gram", "project" };
    printf("median CPU ns/case (%d samples, %d repeats, batch %d)\n",
           SAMPLES, REPEATS, BATCH);
    for (int op = 0; op < OPERATIONS; ++op) {
        double times[MAX_BACKENDS][SAMPLES];
        for (int t = 0; t < SAMPLES; ++t) {
            for (size_t i = 0; i < n; ++i) {
                size_t j = (i + t) % n;
                times[j][t] = measure(active[j]->run[op], op);
            }
        }
        double base = median(times[0]);
        printf("%-8s scalar %.3f", names[op], base);
        for (size_t j = 1; j < n; ++j) {
            double ns = median(times[j]);
            printf("  %s %.3f (%.2fx)", active[j]->name, ns, base / ns);
        }
        putchar('\n');
    }
}

static void verify_batch(const Backend *backend, size_t count)
{
    /* Poison padding and every inactive lane to expose oversized stores. */
    memset(&actual, 0xa5, sizeof actual);
    for (int op = 0; op < OPERATIONS; ++op)
        backend->run[op](&in, &actual, count);
    require(matches(), backend->name);
}

int main(int argc, char **argv)
{
    int emit = argc == 2 && strcmp(argv[1], "--dump") == 0;
    int time_it = argc == 2 && strcmp(argv[1], "--bench") == 0;
    require(argc == 1 || emit || time_it, "expected --dump, --bench or no arguments");
    const Backend *active[MAX_BACKENDS];
    size_t n = dispatch(active);
    generate();
    int mutations = input_mutations();
    for (size_t k = 0; k < COUNT; ++k)
        require(valid(k), "input domain");

    /* Empty batch, sub-vector lengths, then every tail after one vector. */
    memset(&expected, 0xa5, sizeof expected);
    for (size_t count = 0; count < 16; ++count) {
        if (count)
            oracle(count - 1);
        for (size_t b = 0; b < n; ++b)
            verify_batch(active[b], count);
    }
    for (size_t k = 15; k < COUNT; ++k)
        oracle(k);
    require(expected.y[0][0] > INT32_MAX, "wide output coverage");
    for (size_t b = 0; b < n; ++b) {
        verify_batch(active[b], COUNT);
        mutations += output_mutations();
        if (!emit)
            printf("%s: %d cases, 0 differing bits\n", active[b]->name, COUNT);
    }
    if (emit)
        dump();
    else
        printf("dispatch=%s, native mutations rejected=%d\n", active[n-1]->name, mutations);
    if (time_it)
        bench(active, n);
    return EXIT_SUCCESS;
}
