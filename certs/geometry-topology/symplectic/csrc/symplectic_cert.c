/* Standalone verifier. No generated data, run-time libraries beyond libc,
   or dependency on the producer. Input is a framed stream on stdin. */
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int line_no;
static void check(int condition, const char *message)
{
    if (!condition) {
        fprintf(stderr, "line %d: %s\n", line_no, message);
        exit(1);
    }
}

#include "exact.h"

enum { LINE_CAP = 16384, CASE_CAP = 256, NAME_CAP = 40 };
static char buffer[LINE_CAP];
static char *cursor;

static void read_line(void)
{
    ++line_no;
    size_t n = 0;
    for (;;) {
        int c = getchar();
        if (c == '\n') break;
        check(c >= ' ' && c <= '~' && n < LINE_CAP - 1, "bad line or missing LF");
        check(c != ' ' || (n && buffer[n-1] != ' '), "spacing");
        buffer[n++] = (char)c;
    }
    check(n && buffer[n-1] != ' ', "empty or trailing space");
    buffer[n] = '\0';
    cursor = buffer;
}

static char *token(void)
{
    check(cursor != NULL, "missing field");
    char *s = cursor;
    cursor = strchr(s, ' ');
    if (cursor) *cursor++ = '\0';
    return s;
}

static Wide magnitude(const char **p)
{
    const char *s = *p;
    Wide x = 0;
    while (**p >= '0' && **p <= '9') {
        x = sum_checked(product(x, 10), **p - '0');
        ++*p;
    }
    check(*p != s && (*p == s+1 || *s != '0'), "noncanonical digits");
    return x;
}

static Q readq(void)
{
    const char *p = token();
    int negative = *p == '-';
    if (negative) ++p;
    Wide x = magnitude(&p), d = 1;
    check(!negative || x, "negative zero");
    if (*p == '/') {
        ++p;
        d = magnitude(&p);
        check(d > 1 && gcdq(x, d) == 1, "noncanonical fraction");
    }
    check(!*p, "invalid scalar");
    return (Q){negative ? -x : x, d};
}

static int number(int low, int high)
{
    Q q = readq();
    check(q.d == 1 && q.n >= low && q.n <= high, "expected bounded integer");
    return (int)q.n;
}

static Mat readmat(int n)
{
    Mat a = zero(n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) a.a[i][j] = readq();
    return a;
}

static void expectq(Q x) { check(eq(readq(), x), "incorrect scalar"); }
static void expectint(int x) { expectq(integer(x)); }
static void expectmat(Mat x) { check(same(readmat(x.n), x), "incorrect matrix"); }

#include "quantum.h"
#include "flow.h"

static Q inner(const Q *u, const Q *v, int n)
{
    Q r = integer(0);
    for (int i = 0; i < n; ++i) r = add(r, mul(u[i], v[i]));
    return r;
}

static Q pairing(const Q *u, const Q *v, int n)
{
    int m = n/2;
    return sub(inner(u, v+m, m), inner(u+m, v, m));
}

static void check_pair(Mat a, const Q *u, const Q *v, Q value)
{
    Q x[MAXD], y[MAXD];
    for (int i = 0; i < a.n; ++i) {
        x[i] = inner(a.a[i], u, a.n);
        y[i] = inner(a.a[i], v, a.n);
    }
    check(eq(pairing(x, y, a.n), value), "pairing");
}

static void group_case(void)
{
    int n = number(2, MAXD);
    check(!(n % 2), "group dimension");
    Mat s = readmat(n);
    check(symplectic(s) && same(mm(s, mm(form(n), trans(s))), form(n)), "canonical form");
    Q u[MAXD], v[MAXD];
    for (int i = 0; i < n; ++i) u[i] = readq();
    for (int i = 0; i < n; ++i) v[i] = readq();
    expectq(det(s));
    Q w = pairing(u, v, n);
    expectq(w);
    check_pair(s, u, v, w);
    check_pair(trans(s), u, v, w);
    for (int i = 0; i < n/2; ++i) {
        Q *x = s.a[i], *y = s.a[n/2+i];
        Q xy = inner(x, y, n);
        Q gram = sub(mul(inner(x, x, n), inner(y, y, n)), mul(xy, xy));
        check(signq(sub(gram, integer(1))) >= 0, "conjugate projection");
        expectq(gram);
    }
}

int main(int argc, char **argv)
{
    (void)argv;
    check(argc == 1, "use standard input");
    read_line();
    check(!strcmp(token(), "SC1"), "stream version");
    int count = number(1, CASE_CAP);
    check(!cursor, "extra header field");
    char names[CASE_CAP][NAME_CAP+1], kinds[CASE_CAP];
    for (int i = 0; i < count; ++i) {
        read_line();
        char *kind = token(), *name = token();
        check(strlen(kind) == 1, "record type");
        check(strlen(name) <= NAME_CAP && *name >= 'a' && *name <= 'z' &&
              strspn(name, "abcdefghijklmnopqrstuvwxyz_0123456789") == strlen(name), "label");
        for (int j = 0; j < i; ++j) check(strcmp(names[j], name), "duplicate label");
        strcpy(names[i], name);
        kinds[i] = *kind;
        switch (*kind) {
            case 'S': group_case(); break;
            case 'W': williamson_case(); break;
            case 'Q': quantum_case(); break;
            case 'F': flow_case(); break;
            case 'Y': yoshida_case(); break;
            default: check(0, "unknown record");
        }
        check(!cursor, "extra field");
    }
    check(getchar() == EOF && !ferror(stdin), "trailing bytes or read error");
    for (int i = 0; i < count; ++i) printf("OK %c %s\n", kinds[i], names[i]);
    return fflush(stdout) == EOF;
}
