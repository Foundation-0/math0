/*
 * Exact control certificates. Each LF-terminated line is an independent
 * proof obligation. An arithmetic range failure always rejects the record.
 */
#include <limits.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 I;
typedef struct { I n, d; } Q;
enum { LINE_LIMIT = 16384 };

static jmp_buf invalid;
static int explain;
static size_t record_number;

static _Noreturn void fail(const char *message)
{
    if (explain)
        fprintf(stderr, "line %zu: %s\n", record_number, message);
    longjmp(invalid, 1);
}

static void require(int test, const char *message)
{
    if (!test)
        fail(message);
}

/* Keep the signed domain symmetric so all magnitudes fit in signed I. */
static I checked_sum(I x, I y)
{
    I r;
    if (__builtin_add_overflow(x, y, &r) ||
        r < -((I)(((unsigned __int128)1 << 127) - 1)))
        fail("sum out of range");
    return r;
}

static I product(I x, I y)
{
    I r;
    if (__builtin_mul_overflow(x, y, &r) ||
        r < -((I)(((unsigned __int128)1 << 127) - 1)))
        fail("product out of range");
    return r;
}

static I magnitude(I n) { return n < 0 ? -n : n; }

static I gcd(I a, I b)
{
    while (b) {
        I t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static Q qi(int x) { return (Q){x, 1}; }
static Q neg(Q x) { return (Q){-x.n, x.d}; }
static int eq(Q x, Q y) { return x.n == y.n && x.d == y.d; }
static int signq(Q x) { return (x.n > 0) - (x.n < 0); }

static Q add(Q x, Q y)
{
    I g = gcd(x.d, y.d);
    I n = checked_sum(product(x.n, y.d/g), product(y.n, x.d/g));
    I h = gcd(magnitude(n), g);
    return (Q){n/h, product(x.d/g, y.d/h)};
}

static Q sub(Q x, Q y) { return add(x, neg(y)); }

static Q mul(Q x, Q y)
{
    I g = gcd(magnitude(x.n), y.d), h = gcd(magnitude(y.n), x.d);
    return (Q){product(x.n/g, y.n/h), product(x.d/h, y.d/g)};
}

static Q divq(Q x, Q y)
{
    require(y.n != 0, "division by zero");
    return mul(x, (Q){y.n < 0 ? -y.d : y.d, magnitude(y.n)});
}

/* Compare via continued fractions so no cross product can overflow. */
static int cmp(Q x, Q y)
{
    if (signq(x) != signq(y))
        return signq(x) < signq(y) ? -1 : 1;
    int order = signq(x);
    I a = magnitude(x.n), b = x.d, c = magnitude(y.n), d = y.d;
    for (;;) {
        if (a/b != c/d)
            return a/b < c/d ? -order : order;
        I r = a % b, s = c % d;
        if (!r || !s)
            return r == s ? 0 : (!r ? -order : order);
        a = b; b = r; c = d; d = s;
        order = -order;
    }
}

static char *cursor;

static char *token(void)
{
    char *start = cursor;
    require(*start != '\0' && *start != ' ', "missing token");
    while (*cursor && *cursor != ' ')
        ++cursor;
    if (*cursor) {
        *cursor++ = '\0';
        require(*cursor != '\0', "trailing space");
    }
    return start;
}

static I natural(const char **s)
{
    const char *start = *s;
    I value = 0;
    while (**s >= '0' && **s <= '9') {
        value = checked_sum(product(value, 10), **s - '0');
        ++*s;
    }
    require(*s != start && (*start != '0' || *s == start+1), "noncanonical integer");
    return value;
}

static Q read_q(void)
{
    const char *s = token();
    int minus = *s == '-';
    s += minus;
    I n = natural(&s);
    require(!minus || n, "negative zero");
    I d = 1;
    if (*s == '/') {
        ++s;
        d = natural(&s);
        require(d > 1 && gcd(n, d) == 1, "noncanonical fraction");
    }
    require(!*s, "invalid rational");
    return (Q){minus ? -n : n, d};
}

static int read_int(int lo, int hi)
{
    Q q = read_q();
    require(q.d == 1 && q.n >= lo && q.n <= hi, "integer outside domain");
    return (int)q.n;
}

#include "poly.h"
#include "state.h"

static int verify(char *line)
{
    if (setjmp(invalid))
        return 0;
    cursor = line;
    const char *tag = token();
    require(verify_poly(tag) || verify_state(tag), "unknown tag");
    require(!*cursor, "extra evidence");
    return 1;
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--explain"))
        explain = 1;
    else if (argc != 1)
        return 2;

    char line[LINE_LIMIT + 1];
    int bad = 0;
    for (;;) {
        int ch, malformed = 0;
        size_t n = 0;
        while ((ch = getchar()) != EOF && ch != '\n') {
            if (ch < 32 || ch > 126 || n >= LINE_LIMIT)
                malformed = 1;
            else
                line[n++] = (char)ch;
        }
        if (ch == EOF && !malformed && !n && record_number)
            break;
        ++record_number;
        line[n] = '\0';
        int ok = ch == '\n' && !malformed && verify(line);
        if (puts(ok ? "OK" : "NO") == EOF)
            return 2;
        bad |= !ok;
        if (ch == EOF)
            break;
    }
    if (ferror(stdin) || fflush(stdout) == EOF)
        return 2;
    return bad;
}
