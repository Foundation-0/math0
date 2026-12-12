#include "core.h"

#include <stdint.h>
#include <stdlib.h>

int n, prime;

/* A checkpoint permits cheap disposal of an intermediate calculation,
   e.g. the proof of a single S-pair. Arena storage is zero-initialized. */
typedef struct Block {
    struct Block *prev;
    size_t used, capacity;
    max_align_t data[];
} Block;

typedef struct { Block *block; size_t used; } Position;
static Block *head;
static size_t reserved;
#define ARENA_LIMIT (128u << 20)
#define BLOCK_SIZE (64u << 10)

void *alloc(size_t bytes) {
    const size_t align = _Alignof(max_align_t);
    check(bytes <= ARENA_LIMIT, "allocation too large");
    bytes = ((bytes ? bytes : 1) + align - 1) / align * align;
    if (head == NULL || bytes > head->capacity - head->used) {
        size_t capacity = bytes > BLOCK_SIZE ? bytes : BLOCK_SIZE;
        check(capacity <= ARENA_LIMIT - reserved, "arena limit");
        Block *b = calloc(1, sizeof(*b) + capacity);
        check(b != NULL, "out of memory");
        b->capacity = capacity;
        b->prev = head;
        head = b;
        reserved += capacity;
    }
    void *result = (unsigned char *)head->data + head->used;
    head->used += bytes;
    return result;
}

void *mark(void) {
    Position saved = {head, head ? head->used : 0};
    Position *pos = alloc(sizeof(*pos));
    *pos = saved;
    return pos;
}

void release(void *position) {
    Position pos = position ? *(Position *)position : (Position){NULL, 0};
    while (head != pos.block) {
        check(head != NULL, "invalid checkpoint");
        Block *prev = head->prev;
        reserved -= head->capacity;
        free(head);
        head = prev;
    }
    if (head) {
        check(pos.used <= head->used, "invalid arena position");
        memset((unsigned char *)head->data + pos.used, 0, head->used - pos.used);
        head->used = pos.used;
    }
}

void reset_arena(void) {
    release(NULL);
}

/* The domain is symmetric so a normalized numerator can always be negated. */
#define IMAX ((((Int)1 << 126) - 1) * 2 + 1)

static Int plus(Int a, Int b) {
    Int c;
    check(!__builtin_add_overflow(a, b, &c) && c >= -IMAX, "integer sum overflow");
    return c;
}

static Int times(Int a, Int b) {
    Int c;
    check(!__builtin_mul_overflow(a, b, &c) && c >= -IMAX, "integer product overflow");
    return c;
}

static Int gcd(Int a, Int b) {
    if (a < 0) a = -a;
    while (b) {
        Int t = a % b;
        a = b;
        b = t;
    }
    return a;
}

Rat rat(Int a, Int b) {
    check(a >= -IMAX && b >= -IMAX && b != 0, "invalid fraction");
    if (b < 0) {
        a = -a;
        b = -b;
    }
    if (prime) {
        a %= prime;
        if (a < 0) a += prime;
        b %= prime;
        check(b != 0, "zero field denominator");
        /* Fermat inversion. Residues are at most 65520. */
        if (b != 1) {
            for (int e = prime - 2; e; e >>= 1) {
                if (e & 1) a = a * b % prime;
                b = b * b % prime;
            }
        }
        return (Rat){a, 1};
    }
    if (b == 1) return (Rat){a, 1};
    Int g = gcd(a, b);
    return (Rat){a / g, b / g};
}

Rat radd(Rat a, Rat b) {
    if (a.den == b.den) return rat(plus(a.num, b.num), a.den);
    Int g = gcd(a.den, b.den);
    Int sum = plus(times(a.num, b.den / g), times(b.num, a.den / g));
    Int cancel = gcd(sum, g);
    return rat(sum / cancel, times(a.den / g, b.den / cancel));
}

Rat rsub(Rat a, Rat b) {
    b.num = -b.num;
    return radd(a, b);
}

Rat rmul(Rat a, Rat b) {
    if (a.den == 1 && b.den == 1) return rat(times(a.num, b.num), 1);
    Int u = gcd(a.num, b.den);
    Int v = gcd(b.num, a.den);
    return rat(times(a.num / u, b.num / v), times(a.den / v, b.den / u));
}

Rat rdiv(Rat a, Rat b) {
    return rmul(a, rat(b.den, b.num));
}

int req(Rat a, Rat b) {
    return a.num == b.num && a.den == b.den;
}

static int total(const int *e) {
    int sum = 0;
    for (int i = 0; i < n; ++i) sum += e[i];
    return sum;
}

int cmp(const int *a, const int *b, int grevlex) {
    if (grevlex) {
        int d = total(a) - total(b);
        if (d) return d;
        for (int i = n - 1; i >= 0; --i)
            if (a[i] != b[i]) return b[i] - a[i];
    } else {
        for (int i = 0; i < n; ++i)
            if (a[i] != b[i]) return a[i] - b[i];
    }
    return 0;
}

int divides(const int *divisor, const int *dividend) {
    for (int i = 0; i < n; ++i)
        if (divisor[i] > dividend[i]) return 0;
    return 1;
}

Term *lt(Poly *a, int grevlex) {
    check(a->len > 0, "leading term of zero");
    Term *best = a->t;
    if (grevlex) {
        for (int i = 1; i < a->len; ++i)
            if (cmp(a->t[i].e, best->e, 1) > 0) best = &a->t[i];
    }
    return best;
}

int degree(Poly *a) {
    int d = -1;
    for (int i = 0; i < a->len; ++i) {
        int s = total(a->t[i].e);
        if (d < s) d = s;
    }
    return d;
}

int eq(Poly *a, Poly *b) {
    if (a->len != b->len) return 0;
    for (int i = 0; i < a->len; ++i) {
        if (!req(a->t[i].c, b->t[i].c) || cmp(a->t[i].e, b->t[i].e, 0))
            return 0;
    }
    return 1;
}

static Poly *create(int capacity) {
    Poly *a = alloc(sizeof(*a));
    if (capacity) a->t = alloc(sizeof(Term) * (size_t)capacity);
    return a;
}

Poly *zero(void) {
    return create(0);
}

Poly *mono(Rat c, const int *e) {
    if (!c.num) return zero();
    Poly *r = create(1);
    r->len = 1;
    r->t->c = c;
    for (int i = 0; i < n; ++i) {
        check(e[i] >= 0 && e[i] <= MAX_EXP, "monomial exponent out of range");
        r->t->e[i] = e[i];
    }
    return r;
}

Poly *constant(int a) {
    int e[MAXV] = {0};
    return mono(rat(a, 1), e);
}

Poly *one(void) {
    return constant(1);
}

Poly *var(int i) {
    check(i >= 0 && i < n, "variable out of range");
    int e[MAXV] = {0};
    e[i] = 1;
    return mono(rat(1, 1), e);
}

static Poly *merge(Poly *a, Poly *b, int subtract) {
    if (!b->len) return a;
    if (!a->len && !subtract) return b;
    Poly *r = create(a->len + b->len);
    int i = 0, j = 0;
    while (i < a->len || j < b->len) {
        int d = i == a->len ? -1 : j == b->len ? 1 : cmp(a->t[i].e, b->t[j].e, 0);
        Term t;
        if (d > 0) {
            t = a->t[i++];
        } else if (d < 0) {
            t = b->t[j++];
            if (subtract) t.c = rat(-t.c.num, t.c.den);
        } else {
            t = a->t[i++];
            Rat c = b->t[j++].c;
            t.c = subtract ? rsub(t.c, c) : radd(t.c, c);
        }
        if (t.c.num) r->t[r->len++] = t;
    }
    return r;
}

Poly *add(Poly *a, Poly *b) {
    return merge(a, b, 0);
}

Poly *sub(Poly *a, Poly *b) {
    return merge(a, b, 1);
}

Poly *scale(Poly *a, Rat c) {
    if (!c.num || !a->len) return zero();
    Poly *r = create(a->len);
    for (int i = 0; i < a->len; ++i) {
        r->t[i] = a->t[i];
        r->t[i].c = rmul(a->t[i].c, c);
    }
    r->len = a->len;
    return r;
}

static int descending(const void *a, const void *b) {
    return cmp(((const Term *)b)->e, ((const Term *)a)->e, 0);
}

Poly *mul(Poly *a, Poly *b) {
    if (!a->len || !b->len) return zero();
    check(a->len <= 131072 / b->len, "term product limit");
    int count = a->len * b->len;
    Poly *r = create(count);
    for (int i = 0; i < a->len; ++i) {
        for (int j = 0; j < b->len; ++j) {
            Term *t = &r->t[r->len++];
            t->c = rmul(a->t[i].c, b->t[j].c);
            for (int k = 0; k < n; ++k) {
                t->e[k] = a->t[i].e[k] + b->t[j].e[k];
                check(t->e[k] <= MAX_EXP, "exponent sum overflow");
            }
        }
    }
    if (a->len > 1 && b->len > 1) {
        qsort(r->t, (size_t)count, sizeof(Term), descending);
        r->len = 0;
        for (int i = 0; i < count;) {
            Term t = r->t[i++];
            while (i < count && cmp(t.e, r->t[i].e, 0) == 0)
                t.c = radd(t.c, r->t[i++].c);
            if (t.c.num) r->t[r->len++] = t;
        }
    }
    return r;
}

Poly *power(Poly *a, int exponent) {
    check(exponent >= 0, "negative power");
    Poly *r = one();
    while (exponent) {
        if (exponent & 1) r = mul(r, a);
        exponent >>= 1;
        if (exponent) a = mul(a, a);
    }
    return r;
}

Poly *exact_div(Poly *a, Poly *b) {
    Term *lead = lt(b, 0);
    if (degree(b) == 0) return scale(a, rdiv(rat(1, 1), lead->c));
    Poly *q = zero();
    while (a->len) {
        Term *t = a->t;
        check(divides(lead->e, t->e), "non-exact polynomial division");
        int e[MAXV];
        for (int i = 0; i < n; ++i) e[i] = t->e[i] - lead->e[i];
        Poly *step = mono(rdiv(t->c, lead->c), e);
        q = add(q, step);
        a = sub(a, mul(step, b));
    }
    return q;
}

/* Token decoding consumes exactly one decimal field at a time. */
static Int decimal(const char **cursor, Int bound) {
    const char *s = *cursor;
    check(*s >= '0' && *s <= '9', "expected decimal digits");
    check(*s != '0' || s[1] < '0' || s[1] > '9', "noncanonical leading zero");
    Int a = 0;
    while (*s >= '0' && *s <= '9') {
        int digit = *s++ - '0';
        check(a < bound / 10 || (a == bound / 10 && digit <= bound % 10),
              "decimal exceeds bound");
        a = a * 10 + digit;
    }
    *cursor = s;
    return a;
}

int nat(const char *s, int bound) {
    check(bound >= 0, "negative bound");
    int a = (int)decimal(&s, bound);
    check(!*s, "trailing integer data");
    return a;
}

static Rat coefficient(const char **cursor) {
    const char *s = *cursor;
    int neg = *s == '-';
    if (neg) ++s;
    Int a = decimal(&s, IMAX);
    check(!neg || a, "negative zero");
    if (neg) a = -a;
    check(*s == '/', "missing denominator");
    ++s;
    Int b = decimal(&s, IMAX);
    Rat c = rat(a, b);
    check(c.num == a && c.den == b, "noncanonical coefficient");
    *cursor = s;
    return c;
}

Rat rational(const char *s) {
    Rat c = coefficient(&s);
    check(!*s, "trailing coefficient data");
    return c;
}

Poly *poly(const char *s) {
    if (!strcmp(s, "0")) return zero();
    int count = 1;
    for (const char *p = s; *p; ++p)
        if (*p == ';') ++count;
    Poly *a = create(count);
    for (int i = 0; i < count; ++i) {
        Term *t = &a->t[i];
        t->c = coefficient(&s);
        check(t->c.num != 0, "zero coefficient");
        for (int j = 0; j < n; ++j) {
            check(*s == (j ? ',' : ':'), "invalid exponent separator");
            ++s;
            t->e[j] = (int)decimal(&s, MAX_EXP);
        }
        if (i) check(cmp(a->t[i-1].e, t->e, 0) > 0, "term order or duplicate");
        if (i + 1 < count) {
            check(*s == ';', "missing term separator");
            ++s;
        }
    }
    check(!*s, "trailing polynomial data");
    a->len = count;
    return a;
}
