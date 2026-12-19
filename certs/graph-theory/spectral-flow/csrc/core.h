#ifndef SPECTRAL_CORE_H
#define SPECTRAL_CORE_H
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include <inttypes.h>

#define MAXV 16
typedef struct {
    int n, m, deg[MAXV], adj[MAXV][MAXV], dist[MAXV][MAXV];
} Graph;

typedef __int128 I;
typedef struct { I n, d; } Q;

static void require(int condition, const char *message) {
    if (!condition) {
        fprintf(stderr, "invalid: %s\n", message);
        exit(1);
    }
}

/* Keep the signed range symmetric so that absolute value is always defined. */
static const I I_MAX = (((I)1 << 126) - 1) * 2 + 1;

static inline I checked_mul(I a, I b) {
    I x;
    require(!__builtin_mul_overflow(a, b, &x) && x >= -I_MAX, "integer product");
    return x;
}

static inline I checked_add(I a, I b) {
    I x;
    require(!__builtin_add_overflow(a, b, &x) && x >= -I_MAX, "integer sum");
    return x;
}

static inline I gcd_i(I a, I b) {
    require(a >= -I_MAX && b >= -I_MAX, "gcd range");
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) {
        I r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static inline Q qi(I n) {
    require(n >= -I_MAX, "integer range");
    return (Q){n, 1};
}

static inline Q q(I n, I d) {
    require(d != 0, "division by zero");
    I g = gcd_i(n, d);
    if (d < 0) g = -g;
    return (Q){n/g, d/g};
}

static inline Q add(Q a, Q b) {
    I g = gcd_i(a.d, b.d), s = b.d/g, t = a.d/g;
    return q(checked_add(checked_mul(a.n,s), checked_mul(b.n,t)), checked_mul(t,b.d));
}

static inline Q neg(Q a) { return (Q){-a.n, a.d}; }
static inline Q sub(Q a, Q b) { return add(a, neg(b)); }

static inline Q mul(Q a, Q b) {
    I x = gcd_i(a.n, b.d), y = gcd_i(b.n, a.d);
    return (Q){checked_mul(a.n/x, b.n/y), checked_mul(a.d/y, b.d/x)};
}

static inline Q divide(Q a, Q b) { return mul(a, q(b.d, b.n)); }
static inline int eq(Q a, Q b) { return a.n == b.n && a.d == b.d; }
static inline int cmp(Q a, Q b) {
    I x = checked_mul(a.n, b.d), y = checked_mul(b.n, a.d);
    return (x > y) - (x < y);
}

static FILE *input;
static unsigned bytes_read;

static inline void start_input(FILE *f) {
    input = f;
    bytes_read = 0;
}

static int next_byte(void) {
    int c = fgetc(input);
    if (c == EOF) require(!ferror(input), "input read error");
    else require(++bytes_read <= (1u << 20), "input size");
    return c;
}

static int separator(int c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

static const char *token(void) {
    static char buf[66];
    int c;
    do c = next_byte(); while (separator(c));
    size_t n = 0;
    while (c != EOF && !separator(c)) {
        require(n < sizeof(buf)-1, "token length");
        require((c >= '0' && c <= '9') || c == '-' || c == '/', "invalid input byte");
        buf[n++] = (char)c;
        c = next_byte();
    }
    require(n != 0, "truncated input");
    buf[n] = '\0';
    return buf;
}

static inline void finish_input(void) {
    int c;
    do c = next_byte(); while (separator(c));
    require(c == EOF, "trailing data");
}

/* Parsing never depends on strtol width, locale or the host rounding mode. */
static I decimal(const char **s) {
    const char *p = *s;
    int sign = *p == '-' ? -1 : 1;
    if (sign < 0) ++p;
    require(*p >= '0' && *p <= '9', "integer syntax");
    if (*p == '0') require(sign > 0 && (p[1] == '/' || !p[1]), "noncanonical zero");
    I v = 0;
    const I limit = (I)1000000000000000 * 1000000000000000;
    do {
        v = 10*v + (*p++ - '0');
        require(v <= limit, "integer magnitude");
    } while (*p >= '0' && *p <= '9');
    *s = p;
    return v * sign;
}

static inline I read_i(void) {
    const char *s = token();
    I n = decimal(&s);
    require(!*s, "integer expected");
    return n;
}

static inline int read_int(void) {
    I n = read_i();
    require(n >= INT_MIN && n <= INT_MAX, "integer does not fit");
    return (int)n;
}

static inline Q read_q(void) {
    const char *s = token();
    I n = decimal(&s);
    if (!*s) return qi(n);
    require(*s++ == '/', "fraction syntax");
    I d = decimal(&s);
    require(!*s && d > 1 && gcd_i(n,d) == 1, "noncanonical fraction");
    return (Q){n, d};
}
#endif
