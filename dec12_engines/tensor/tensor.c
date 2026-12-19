/* Integer dyadic factorization and identity witnesses. No matrix library. */
#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { LIMIT = 256, MAX_SAMPLE = 1 << 26 };
static int64_t residual[LIMIT][LIMIT], wraps[LIMIT][LIMIT];

static int parse(const char *s, int low, int high)
{
    char *end;
    errno = 0;
    long value = strtol(s, &end, 10);
    if (errno || end == s || *end != '\0' || value < low || value > high) {
        fprintf(stderr, "Expected integer in [%d,%d]\n", low, high);
        exit(2);
    }
    return (int)value;
}

/* Exact nearest integer, half away from zero. */
static int64_t nearest(int64_t x, int64_t d)
{
    return x < 0 ? -((-x + d / 2) / d) : (x + d / 2) / d;
}

static int64_t clipped(int64_t value, int limit)
{
    if (value < -limit) return -limit;
    return value > limit ? limit : value;
}

static void center(int m, int n, int64_t period)
{
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) {
            int64_t w = nearest(residual[i][j], period);
            wraps[i][j] += w;
            residual[i][j] -= w * period;
        }
    }
}

/* Solve one bounded integer least-squares factor with the other fixed.
   At most 256 terms, |factor| < 2^11 and |residual| < 2^32. */
static void fit(int rows, int cols, int transpose, int step, int bound,
                int64_t *target, const int64_t *other)
{
    int64_t norm = 0;
    for (int j = 0; j < cols; ++j) norm += other[j] * other[j];
    for (int i = 0; i < rows; ++i) {
        int64_t dot = 0;
        for (int j = 0; j < cols; ++j) {
            dot += (transpose ? residual[j][i] : residual[i][j]) * other[j];
        }
        target[i] = norm ? clipped(nearest(dot, step * norm), bound) : 0;
    }
}

static void vector(int length, const int64_t *values)
{
    for (int i = 0; i < length; ++i)
        printf("%" PRId64 "%c", values[i], i + 1 == length ? '\n' : ' ');
}

static int encode(char **args)
{
    int m = parse(args[0], 1, LIMIT), n = parse(args[1], 1, LIMIT);
    int f = parse(args[2], 0, 12), b = parse(args[3], 0, f);
    int q = parse(args[4], 1, 10), rank = parse(args[5], 0, m < n ? m : n);
    int modular = parse(args[6], 0, 1);
    int step = 1 << (f - b), period = 1 << (q + f);
    int bound = (1 << ((q + b + 1) / 2)) - 1;
    char token[32];
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) {
            if (scanf("%31s", token) != 1 || strlen(token) == 31) return 2;
            residual[i][j] = parse(token, -MAX_SAMPLE, MAX_SAMPLE);
        }
    }
    if (scanf("%31s", token) != EOF || ferror(stdin)) return 2;

    if (modular) center(m, n, period);
    for (int k = 0; k < rank; ++k) {
        int64_t u[LIMIT], v[LIMIT], peak = 0;
        int pivot = 0;
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < n; ++j) {
                int64_t a = llabs(residual[i][j]);
                if (a > peak) {
                    peak = a;
                    pivot = i;
                }
            }
        }
        int scale = 1;
        while (scale < bound && (scale + 1) * (scale + 1) <= peak / step)
            ++scale;
        for (int j = 0; j < n; ++j)
            v[j] = peak ? nearest(scale * residual[pivot][j], peak) : 0;
        for (int sweep = 0; sweep < 5; ++sweep) {
            fit(m, n, 0, step, bound, u, v);
            fit(n, m, 1, step, bound, v, u);
        }
        vector(m, u);
        vector(n, v);
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < n; ++j)
                residual[i][j] -= u[i] * v[j] * step;
        if (modular) center(m, n, period);
    }
    for (int i = 0; i < m; ++i) vector(n, wraps[i]);
    return 0;
}

static int witness(char **args)
{
    int r = parse(args[0], 1, LIMIT), b = parse(args[1], 0, 30);
    int q = parse(args[2], 1, 30), keep = parse(args[3], 1, r);
    int width = 1 + b / q;
    for (int i = 0; i < r; ++i) {
        int64_t row[LIMIT] = {0};
        for (int j = 0; i < keep && j < keep; ++j)
            if (i / width == j / width)
                row[j] = INT64_C(1) << (b + q * (i - j));
        vector(r, row);
    }
    return 0;
}

int main(int argc, char **argv)
{
    if (argc == 9 && !strcmp(argv[1], "encode")) return encode(argv + 2);
    if (argc == 6 && !strcmp(argv[1], "witness")) return witness(argv + 2);
    if (argc == 7 && !strcmp(argv[1], "bound")) {
        int r = parse(argv[2], 1, 1000000000), b = parse(argv[3], 0, 1000000);
        int q = parse(argv[4], 1, 1000000), den = parse(argv[6], 1, 1000000000);
        long double e = (long double)parse(argv[5], 0, den - 1) / den;
        long double u = (1 - e) * (1 + e);
        printf("%.18Lg\n", u * r * (q - log2l(1 + e / sqrtl(u))) / (q + b));
        return 0;
    }
    fputs("tensor encode m n f b q rank modular < samples\n"
          "tensor witness r b q keep\n"
          "tensor bound r b q epsilon_num epsilon_den\n", stderr);
    return 2;
}
