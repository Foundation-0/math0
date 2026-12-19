#define _POSIX_C_SOURCE 200809L
#include "engine.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static UniInput uni[5];
static UniOutput uni_expected[5], uni_actual;
static MultiInput multi;
static MultiOutput multi_expected, multi_actual;

static void require(int condition, const char *message)
{
    if (!condition) {
        fprintf(stderr, "verification failed: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static void inputs(void)
{
    uint32_t seed = 173;
    for (int d = 2; d <= 4; ++d) {
        /* Include x^d, x^(d-2)(x-1)^2, x^d-1, x^d+1. */
        for (int i = 0; i < 4; ++i)
            uni[d].f[d][i] = 1;
        uni[d].f[d - 2][1] = 1;
        uni[d].f[d - 1][1] = -2;
        uni[d].f[0][2] = -1;
        uni[d].f[0][3] = 1;
        for (int i = 4; i < UN; ++i) {
            for (int k = 0; k < d; ++k) {
                seed = UINT32_C(1664525) * seed + UINT32_C(1013904223);
                uni[d].f[k][i] = (int)(seed % 7) - 3;
            }
            uni[d].f[d][i] = (i % 2 ? 1 : -1) * (1 + (i / 2) % 3);
        }
    }
    const int signs[4] = {-2, -1, 1, 2};
    for (int i = 0; i < MN; ++i) {
        multi.field[A][i] = signs[i / 500];
        multi.field[B][i] = signs[(i / 125) % 4];
        multi.field[X][i] = (i / 25) % 5 - 2;
        multi.field[Y][i] = (i / 5) % 5 - 2;
        multi.field[Z][i] = i % 5 - 2;
        for (int k = AX; k <= BZ; ++k) {
            seed = UINT32_C(1664525) * seed + UINT32_C(1013904223);
            multi.field[k][i] = seed % 9;
        }
        /* Exercise high bits, equal degrees, equal tuples and divisibility. */
        if (i % 2)
            multi.field[i % 6][i] += INT64_C(1) << 48;
        if (i % 4 == 0 || i % 4 == 1) {
            int rotate = (i / 4) % 3;
            for (int k = 0; k < 3; ++k)
                multi.field[BX + k][i] = multi.field[AX + (k + rotate) % 3][i];
        } else if (i % 4 == 2) {
            for (int k = 0; k < 3; ++k)
                multi.field[BX + k][i] += multi.field[AX + k][i];
        }
    }
}

/* Independent scalar Laplace expansion along rows. */
static int64_t determinant(int64_t m[7][7], int row, unsigned columns)
{
    if (!columns)
        return 1;
    int64_t det = 0;
    int sign = 1;
    for (int j = 0; j < 7; ++j) {
        unsigned bit = 1u << j;
        if (columns & bit) {
            if (m[row][j])
                det += sign * m[row][j] * determinant(m, row + 1, columns ^ bit);
            sign = -sign;
        }
    }
    return det;
}

static void univariate_oracle(int d, int i)
{
    int n = 2 * d - 1;
    unsigned all = (1u << n) - 1;
    UniOutput *out = &uni_expected[d];
    int64_t m[7][7] = {0};
    for (int row = 0; row < n; ++row) {
        int deriv = row >= d - 1;
        int shift = deriv ? n - 1 - row : d - 2 - row;
        for (int p = 0; p < n; ++p) {
            int k = p - shift;
            if (k >= 0 && k <= d - deriv)
                m[row][n - 1 - p] = deriv ? (k + 1) * uni[d].f[k + 1][i] : uni[d].f[k][i];
        }
    }
    int64_t det = determinant(m, 0, all);
    int64_t leading = uni[d].f[d][i];
    require(leading && det % leading == 0, "nonintegral discriminant");
    out->value[DET][i] = det;
    out->value[DISC][i] = (d == 4 ? det : -det) / leading;

    /* Replace the constant column by successive unit vectors. */
    for (int row = 0; row < n; ++row) {
        for (int k = 0; k < n; ++k)
            m[k][n - 1] = k == row;
        int slot = row < d - 1 ? U0 + d - 2 - row : V0 + n - 1 - row;
        out->value[slot][i] = determinant(m, 0, all);
    }
    int64_t lhs[7] = {0};
    for (int k = 0; k <= d; ++k) {
        for (int j = 0; j < d - 1; ++j)
            lhs[k + j] += out->value[U0 + j][i] * uni[d].f[k][i];
        if (k)
            for (int j = 0; j < d; ++j)
                lhs[k + j - 1] += out->value[V0 + j][i] * k * uni[d].f[k][i];
    }
    for (int p = 0; p < n; ++p)
        require(lhs[p] == (p ? 0 : det), "Bezout coefficient identity");
    for (int k = GRID; k < U_FIELDS; ++k)
        out->value[k][i] = det;
}

static int signum(int64_t x)
{
    return (x > 0) - (x < 0);
}

static void multivariate_oracle(int i)
{
    int64_t delta = 0;
    int lex = 0, rev = 0, divides = 1;
    for (int k = 0; k < 3; ++k) {
        int64_t diff = multi.field[AX + k][i] - multi.field[BX + k][i];
        delta += diff;
        if (diff > 0)
            divides = 0;
        if (diff) {
            if (!lex)
                lex = signum(diff);
            rev = -signum(diff);
        }
    }
    multi_expected.value[LEX][i] = lex;
    multi_expected.value[GRLEX][i] = delta ? signum(delta) : lex;
    multi_expected.value[GREVLEX][i] = delta ? signum(delta) : rev;
    multi_expected.value[DIVIDES][i] = divides;
    int64_t x = multi.field[X][i], y = multi.field[Y][i], z = multi.field[Z][i];
    int64_t rhs = multi.field[B][i] * x * z * z - multi.field[A][i] * y * y * y * y;
    multi_expected.value[SPOLY][i] = rhs;
    multi_expected.value[COFACTORS][i] = rhs;
    multi_expected.value[UNIT][i] = 1;
}

static void oracle(void)
{
    memset(uni_expected, 0x55, sizeof uni_expected);
    for (int d = 2; d <= 4; ++d)
        for (int i = 0; i < UN; ++i)
            univariate_oracle(d, i);
    for (int i = 0; i < MN; ++i)
        multivariate_oracle(i);
}

static int test(const Engine *engine)
{
    int killed = 0;
    const size_t lengths[] = {0, 1, 3, 4, 7, 8, 9, UN - 3, UN};
    for (int d = 2; d <= 4; ++d) {
        for (size_t k = 0; k < sizeof lengths / sizeof *lengths; ++k) {
            size_t n = lengths[k];
            UniOutput expected = uni_expected[d];
            for (int field = 0; field < U_FIELDS; ++field)
                memset(&expected.value[field][n], 0x55, (UN - n) * sizeof(int64_t));
            memset(&uni_actual, 0x55, sizeof uni_actual);
            univariate(engine, d, n, &uni[d], &uni_actual, VALID);
            require(!memcmp(&expected, &uni_actual, sizeof expected), "univariate lane or tail");
        }
        for (Fault fault = BAD_DERIVATIVE; fault <= BAD_GRID; ++fault) {
            univariate(engine, d, UN, &uni[d], &uni_actual, fault);
            require(memcmp(&uni_expected[d], &uni_actual, sizeof uni_actual), "surviving univariate mutant");
            ++killed;
        }
    }
    const size_t m_lengths[] = {0, 1, 3, 4, 7, 8, 9, MN - 3, MN};
    for (size_t k = 0; k < sizeof m_lengths / sizeof *m_lengths; ++k) {
        size_t n = m_lengths[k];
        MultiOutput expected = multi_expected;
        for (int field = 0; field < M_FIELDS; ++field)
            memset(&expected.value[field][n], 0x55, (MN - n) * sizeof(int64_t));
        memset(&multi_actual, 0x55, sizeof multi_actual);
        multivariate(engine, n, &multi, &multi_actual, VALID);
        require(!memcmp(&expected, &multi_actual, sizeof expected), "multivariate lane or tail");
    }
    for (Fault fault = BAD_LEX; fault <= BAD_UNIT; ++fault) {
        multivariate(engine, MN, &multi, &multi_actual, fault);
        require(memcmp(&multi_expected, &multi_actual, sizeof multi_actual), "surviving multivariate mutant");
        ++killed;
    }
    return killed;
}

static void field(int64_t n)
{
    printf(" %" PRId64, n);
}

static void dump(const Engine *engine)
{
    for (int d = 2; d <= 4; ++d) {
        univariate(engine, d, UN, &uni[d], &uni_actual, VALID);
        for (int i = 0; i < UN; ++i) {
            printf("%d", d);
            for (int k = 0; k <= d; ++k)
                field(uni[d].f[k][i]);
            field(uni_actual.value[DET][i]);
            field(uni_actual.value[DISC][i]);
            for (int k = 0; k < d - 1; ++k)
                field(uni_actual.value[U0 + k][i]);
            for (int k = 0; k < d; ++k)
                field(uni_actual.value[V0 + k][i]);
            for (int k = GRID; k < U_FIELDS; ++k)
                field(uni_actual.value[k][i]);
            putchar('\n');
        }
    }
    multivariate(engine, MN, &multi, &multi_actual, VALID);
    for (int i = 0; i < MN; ++i) {
        putchar('0');
        for (int k = AX; k <= BZ; ++k)
            field(multi.field[k][i]);
        for (int k = LEX; k <= DIVIDES; ++k)
            field(multi_actual.value[k][i]);
        for (int k = A; k <= Z; ++k)
            field(multi.field[k][i]);
        for (int k = SPOLY; k <= UNIT; ++k)
            field(multi_actual.value[k][i]);
        putchar('\n');
    }
}

static double now(void)
{
    struct timespec t;
    require(clock_gettime(CLOCK_MONOTONIC, &t) == 0, "clock");
    return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

static double median(const Engine *engine, int is_uni)
{
    enum { SAMPLES = 5 };
    int repetitions = is_uni ? 160 : 1200;
    double times[SAMPLES];
    for (int i = 0; i < SAMPLES; ++i) {
        double start = now();
        for (int rep = 0; rep < repetitions; ++rep) {
            if (is_uni) {
                for (int d = 2; d <= 4; ++d)
                    univariate(engine, d, UN, &uni[d], &uni_actual, VALID);
            } else {
                multivariate(engine, MN, &multi, &multi_actual, VALID);
            }
        }
        double elapsed = now() - start;
        int j = i;
        while (j && times[j - 1] > elapsed) {
            times[j] = times[j - 1];
            --j;
        }
        times[j] = elapsed;
    }
    return times[SAMPLES / 2] * 1e9 / (repetitions * (is_uni ? 3 * UN : MN));
}

int main(int argc, char **argv)
{
    int dumping = argc == 2 && !strcmp(argv[1], "--dump");
    int timing = argc == 2 && !strcmp(argv[1], "--bench");
    require(argc == 1 || dumping || timing, "usage: engine [--dump|--bench]");
    const Engine *engines[3];
    size_t count = available(engines);
    inputs();
    oracle();
    int killed = 0;
    for (size_t i = 0; i < count; ++i)
        killed += test(engines[i]);
    if (dumping) {
        dump(engines[count - 1]);
        return 0;
    }
    printf("native: selected=%s backends=%zu univariate=%d grid=%d multivariate=%d "
           "differing_bits=0 mutations=%d\n",
           engines[count - 1]->name, count, 3 * UN, 3 * UN * 7, MN, killed);
    if (timing) {
        double uni_ns = 0, multi_ns = 0;
        for (size_t i = 0; i < count; ++i) {
            double u = median(engines[i], 1), m = median(engines[i], 0);
            if (!i) {
                uni_ns = u;
                multi_ns = m;
            }
            printf("%-7s univariate %.2f ns/row %.2fx  multivariate %.2f ns/row %.2fx\n",
                   engines[i]->name, u, uni_ns / u, m, multi_ns / m);
        }
    }
    return 0;
}
