/* Standalone C11 verifier. The input supplies witnesses, never array bounds. */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { LINE_LIMIT = 4096, SIZE_LIMIT = 65536 };
static FILE *input;
static char line[LINE_LIMIT + 1];
static char *cursor;
static int records, bytes_read;

static bool read_record(void)
{
    ++records;
    size_t n = 0;
    for (;;) {
        int ch = fgetc(input);
        if (++bytes_read > SIZE_LIMIT)
            return false;
        if (ch == '\n')
            break;
        if (ch < 32 || ch > 126 || n == LINE_LIMIT)
            return false;
        if (ch == ' ' && (n == 0 || line[n - 1] == ' '))
            return false;
        line[n++] = (char)ch;
    }
    if (!n || line[n - 1] == ' ')
        return false;
    line[n] = '\0';
    cursor = line;
    return true;
}

static char *token(void)
{
    char *value = cursor;
    char *space = strchr(cursor, ' ');
    if (space) {
        *space = '\0';
        cursor = space + 1;
    } else {
        cursor += strlen(cursor);
    }
    return value;
}

static bool number(int64_t *out, int64_t bound)
{
    const char *s = token();
    const char *digits = s + (*s == '-');
    if (*digits < '0' || *digits > '9' ||
        (*digits == '0' && (digits != s || digits[1])))
        return false;
    errno = 0;
    char *end;
    intmax_t x = strtoimax(s, &end, 10);
    if (errno || *end || x < -bound || x > bound)
        return false;
    *out = (int64_t)x;
    return true;
}

static bool expect(int64_t value)
{
    int64_t x;
    return number(&x, INT64_MAX) && x == value;
}

static bool begin(const char *name)
{
    return read_record() && strcmp(token(), name) == 0;
}

/* Compare arbitrary decimal coefficients as canonical strings. */
static bool field(const char *label, int index, const char *decimal)
{
    return begin(label) && expect(index) &&
           strcmp(token(), decimal) == 0 && !*cursor;
}

#include "series.h"

typedef struct { int64_t a, b, c, d; } matrix;
static const matrix identity = {1, 0, 0, 1};
static const matrix s = {0, -1, 1, 0};
static const matrix t = {1, 1, 0, 1};

static bool same(matrix x, matrix y)
{
    return x.a == y.a && x.b == y.b && x.c == y.c && x.d == y.d;
}

static bool proper(matrix m)
{
    return (__int128)m.a * m.d - (__int128)m.b * m.c == 1;
}

static bool take_matrix(matrix *m, int64_t bound)
{
    return number(&m->a, bound) && number(&m->b, bound) &&
           number(&m->c, bound) && number(&m->d, bound) && proper(*m);
}

static bool compose(matrix *left, matrix right)
{
    /* A prefix is bounded by 10^18 and each factor by 10^15. */
    matrix x = *left;
    __int128 v[] = {
        (__int128)x.a * right.a + (__int128)x.b * right.c,
        (__int128)x.a * right.b + (__int128)x.b * right.d,
        (__int128)x.c * right.a + (__int128)x.d * right.c,
        (__int128)x.c * right.b + (__int128)x.d * right.d
    };
    const int64_t limit = INT64_C(1000000000000000000);
    for (int i = 0; i < 4; ++i)
        if (v[i] < -limit || v[i] > limit)
            return false;
    *left = (matrix){(int64_t)v[0], (int64_t)v[1], (int64_t)v[2], (int64_t)v[3]};
    return true;
}

static bool words(void)
{
    const matrix targets[] = {
        {1,0,0,1}, {-1,0,0,-1}, {0,-1,1,0}, {1,1,0,1},
        {1,-INT64_C(1000000000000),0,1}, {89,55,55,34},
        {-7,3,2,-1}, {13,-8,-8,5}
    };
    matrix square = s, cube = identity;
    if (!compose(&square, s) || !same(square, targets[1]))
        return false;
    for (int i = 0; i < 3; ++i)
        if (!compose(&cube, s) || !compose(&cube, t))
            return false;
    if (!same(cube, square))
        return false;

    for (size_t i = 0; i < sizeof targets / sizeof targets[0]; ++i) {
        matrix target, value = identity;
        int64_t count;
        if (!begin("WORD") || !take_matrix(&target, INT64_C(1000000000000000)) ||
            !same(target, targets[i]) || !number(&count, 128) || count < 0)
            return false;
        for (int k = 0; k < count; ++k) {
            const char *letter = token();
            int64_t power;
            if (!number(&power, INT64_C(1000000000000000)))
                return false;
            if (!strcmp(letter, "T")) {
                if (!compose(&value, (matrix){1, power, 0, 1}))
                    return false;
            } else if (!strcmp(letter, "S")) {
                int r = (int)((power % 4 + 4) % 4);
                for (int j = 0; j < r; ++j)
                    if (!compose(&value, s))
                        return false;
            } else {
                return false;
            }
        }
        if (*cursor || !same(value, target))
            return false;
    }
    return true;
}

typedef struct { int64_t a, b, c; } form;

static bool expect_form(form q)
{
    return expect(q.a) && expect(q.b) && expect(q.c);
}

static bool equal_forms(form q, form r)
{
    return q.a == r.a && q.b == r.b && q.c == r.c;
}

static form substitute(form q, matrix m)
{
    /* Locally derived sources have |entry| < 5000. With substitution
     * entries <= 10^6, every component is bounded by 3*10^16. */
    return (form){
        q.a*m.a*m.a + q.b*m.a*m.c + q.c*m.c*m.c,
        2*q.a*m.a*m.b + q.b*(m.a*m.d + m.b*m.c) + 2*q.c*m.c*m.d,
        q.a*m.b*m.b + q.b*m.b*m.d + q.c*m.d*m.d
    };
}

static form reduce(form q)
{
    /* Only called with one of the fixed positive translates. Unit
     * translations center b, and strict swaps decrease a. */
    while (true) {
        while (q.b > q.a || q.b <= -q.a) {
            int step = q.b > 0 ? -1 : 1;
            q.c += q.a + step * q.b;
            q.b += 2 * step * q.a;
        }
        if (q.a < q.c || (q.a == q.c && q.b >= 0))
            return q;
        q = (form){q.c, -q.b, q.a};
    }
}

static bool reductions(form rep)
{
    const matrix translations[] = {{2,3,1,2}, {1,-4,-2,9}};
    if (!begin("FORM") || !expect_form(rep) || *cursor)
        return false;
    for (int i = 0; i < 2; ++i) {
        form source = substitute(rep, translations[i]);
        matrix proof;
        if (!begin("REDUCE") || !expect_form(source) || !expect_form(rep) ||
            !take_matrix(&proof, 1000000) || *cursor ||
            !equal_forms(reduce(source), rep) ||
            !equal_forms(substitute(source, proof), rep))
            return false;
    }
    return true;
}

static bool primitive(int a, int b, int c)
{
    for (int d = 2; d <= a; ++d)
        if (a % d == 0 && b % d == 0 && c % d == 0)
            return false;
    return true;
}

static bool classes(void)
{
    const int profile[][2] = {
        {-3,1}, {-4,1}, {-7,1}, {-8,1}, {-11,1}, {-19,1},
        {-43,1}, {-67,1}, {-163,1}, {-23,3}, {-31,3}, {-47,5}
    };
    for (size_t i = 0; i < sizeof profile / sizeof profile[0]; ++i) {
        int disc = profile[i][0], h = profile[i][1], found = 0;
        if (!begin("CLASS") || !expect(disc) || !expect(h) || *cursor)
            return false;
        /* Enumerate triples directly. Reducedness implies 3a^2 <= -D
         * and 4ac <= a^2-D. Paired edges retain b >= 0. */
        for (int a = 1; 3*a*a <= -disc; ++a) {
            for (int b = -a; b <= a; ++b) {
                for (int c = a; 4*a*c <= a*a-disc; ++c) {
                    if (b*b - 4*a*c != disc || (b < 0 && (b == -a || a == c)) ||
                        !primitive(a, b, c))
                        continue;
                    if (!reductions((form){a,b,c}))
                        return false;
                    ++found;
                }
            }
        }
        if (found != h)
            return false;
    }
    return true;
}

int main(int argc, char **argv)
{
    if (argc > 2) {
        fputs("usage: modular_cert [file|-]\n", stderr);
        return 2;
    }
    const char *path = argc == 2 ? argv[1] : "certs/modular.txt";
    input = strcmp(path, "-") ? fopen(path, "rb") : stdin;
    if (!input) {
        perror(path);
        return 2;
    }
    bool ok = read_record() && !strcmp(line, "MODULAR-CERTS 1") &&
              words() && classes() && verify_series() &&
              fgetc(input) == EOF && !ferror(input);
    if (fclose(input) != 0)
        return 2;
    if (!ok) {
        fprintf(stderr, "verification failed near record %d\n", records);
        return 1;
    }
    printf("verified %d records\n", records);
    return 0;
}
