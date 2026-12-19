/* Independent integer verifier. Compile as a single C11 translation unit. */
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;

#define CHECK(cond) do { if (!(cond)) { \
    fprintf(stderr, "reject: %s:%d: %s\n", __FILE__, __LINE__, #cond); \
    exit(1); \
} } while (0)

enum { E4, E6, DELTA, E8, LEECH, SERIES };
static int64_t witnesses[41], series[SERIES][6], coefficients[2][22];

#include "lattices.h"
#include "four.h"

/* Parse at most ten decimal digits per field. Each separator is mandatory. */
static void read_row(FILE *f, int64_t *row, int length)
{
    for (int i = 0; i < length; ++i) {
        int ch = fgetc(f);
        bool negative = ch == '-';
        if (negative)
            ch = fgetc(f);
        CHECK(ch >= '0' && ch <= '9');
        int64_t x = ch - '0';
        CHECK(x || !negative);
        ch = fgetc(f);
        if (x)
            for (int j = 1; j < 10 && ch >= '0' && ch <= '9'; ++j) {
                x = x * 10 + (ch - '0');
                ch = fgetc(f);
            }
        CHECK(ch == (i + 1 == length ? '\n' : ' '));
        row[i] = negative ? -x : x;
    }
}

static void read_input(const char *path)
{
    FILE *f = strcmp(path, "-") == 0 ? stdin : fopen(path, "rb");
    CHECK(f != NULL);
    read_row(f, witnesses, 12);
    read_row(f, witnesses + 12, 24);
    read_row(f, witnesses + 36, 5);
    for (int i = 0; i < SERIES; ++i)
        read_row(f, series[i], 6);
    read_row(f, coefficients[0], 14);
    read_row(f, coefficients[1], 22);
    CHECK(fgetc(f) == EOF && !ferror(f));
    if (f != stdin)
        CHECK(fclose(f) == 0);
}

/* Use the logarithmic derivative of Q prod (1-Q^m)^24 with Q = q^2.
   This determines tau(n) recursively, independent of the product expansion. */
static void modular(void)
{
    int64_t s1[6] = {0}, a[6] = {1}, b[6] = {1}, tau[6] = {0, 1};
    for (int d = 1; d <= 5; ++d)
        for (int j = d; j <= 5; j += d) {
            s1[j] += d;
            a[j] += 240 * d * d * d;
            b[j] -= 504 * d * d * d * d * d;
        }
    for (int n = 2; n <= 5; ++n) {
        int64_t t = 0;
        for (int d = 1; d < n; ++d)
            t -= 24 * s1[d] * tau[n-d];
        CHECK(t % (n-1) == 0);
        tau[n] = t / (n-1);
    }
    for (int n = 0; n <= 5; ++n) {
        i128 cube = 0, square = 0;
        for (int i = 0; i <= n; ++i) {
            square += (i128)b[i] * b[n-i];
            for (int j = 0; j <= n-i; ++j)
                cube += (i128)a[i] * a[j] * a[n-i-j];
        }
        CHECK(cube - square == 1728 * tau[n]);
        CHECK(series[E4][n] == a[n]);
        CHECK(series[E6][n] == b[n]);
        CHECK(series[DELTA][n] == tau[n]);
        CHECK(series[E8][n] == a[n]);
        CHECK(series[LEECH][n] == cube - 720 * tau[n]);
    }
    CHECK(tau[4] == tau[2] * tau[2] - (1 << 11));
}

static int64_t gcd64(int64_t a, int64_t b)
{
    while (b) {
        int64_t r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static i128 choose(int n, int k)
{
    i128 value = 1;
    for (int j = 1; j <= k; ++j)
        value = value * (n + 1 - j) / j;
    return value;
}

/* Compare monomial coefficients after clearing denominators. The binomial
   expression comes from expanding (1-2tz+z^2)^(-alpha). */
static int64_t sharp(int d, const int64_t *row)
{
    int degree = d == 8 ? 6 : 10, alpha = d / 2 - 1;
    int64_t den = 1;
    for (int k = 0; k <= degree; ++k) {
        int64_t a = row[2*k], b = row[2*k+1];
        CHECK(0 <= a && a <= 10000000 && 0 < b && b <= 10000000);
        CHECK(gcd64(a, b) == 1);
        den = den / gcd64(den, b) * b;
        CHECK(den <= 100000000);
    }
    CHECK(row[0] == 1 && row[1] == 1);
    i128 poly[11] = {0};
    for (int k = 0; k <= degree; ++k) {
        i128 scaled = (i128)row[2*k] * (den / row[2*k+1]);
        for (int j = 0; 2*j <= k; ++j) {
            int i = k - 2*j;
            i128 term = choose(alpha + k-j - 1, k-j) * choose(k-j, j) * (1 << i);
            poly[i] += scaled * (j % 2 ? -term : term);
        }
    }
    /* Simple endpoint factors have opposite signs on the interval.
       Every remaining factor occurs twice. Roots are given in quarters. */
    const int root[] = {-4, 2, -2, -2, 0, 0, -1, -1, 1, 1};
    i128 product[11] = {1};
    for (int k = 0; k < degree; ++k) {
        for (int j = k + 1; j > 0; --j)
            product[j] = 4 * product[j-1] - root[k] * product[j];
        product[0] *= -root[k];
    }
    CHECK(poly[degree] > 0);
    i128 at_one = 0;
    for (int j = 0; j <= degree; ++j) {
        CHECK(poly[j] * product[degree] == poly[degree] * product[j]);
        at_one += poly[j];
    }
    CHECK(at_one == (i128)den * (d == 8 ? 240 : 196560));
    return (int64_t)(at_one / den);
}

static void show_row(const char *name, const int64_t *row)
{
    printf("\"%s\":[", name);
    for (int i = 0; i <= 5; ++i)
        printf("%s%" PRId64, i ? "," : "", row[i]);
    putchar(']');
}

int main(int argc, char **argv)
{
    CHECK(argc <= 2);
    read_input(argc == 2 ? argv[1] : "certificates/witness.txt");
    modular();
    int64_t f8 = sharp(8, coefficients[0]), f24 = sharp(24, coefficients[1]);
    int64_t e8[6], leech[6];
    lattices(e8, leech);
    gap_check();
    for (int n = 0; n <= 5; ++n) {
        CHECK(series[E8][n] == e8[n]);
        CHECK(series[LEECH][n] == leech[n]);
    }
    CHECK(e8[1] == f8 && leech[2] == f24);
    printf("{\"bounds\":[%" PRId64 ",%" PRId64 "],", f8, f24);
    printf("\"kissing\":[6,24,%" PRId64 ",%" PRId64 "],\"series\":{", e8[1], leech[2]);
    show_row("Delta", series[DELTA]);
    putchar(',');
    show_row("E4", series[E4]);
    putchar(',');
    show_row("E6", series[E6]);
    putchar(',');
    show_row("E8", e8);
    putchar(',');
    show_row("Leech", leech);
    puts("}}");
    return ferror(stdout) ? 1 : 0;
}
