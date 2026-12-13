/* Independent exhaustive joint oracle. All tokens are unsigned decimal.
 * A batch starts with a case count. Each case has variable, factor and query
 * counts, then (cardinality, evidence + 1 or 0 if free, candidate state) per
 * variable. Scopes are length-prefixed lists of zero-based variable indices.
 * Each factor scope is followed by a numerator and denominator per entry,
 * last axis fastest. Query scopes come last, with no entries.
 */
#include <ctype.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

enum { VARS = 16, CARD = 16, TABLES = 32, CELLS = 256, STATES = 65536 };

struct variable {
    size_t card, evidence, candidate, state;
    uint64_t sums[CARD], best[CARD];
};

struct table {
    size_t axes, var[VARS], size;
    uint64_t value[CELLS];
};

static void check(int condition, const char *message)
{
    if (!condition) {
        fprintf(stderr, "enumeration failed: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static uint64_t add(uint64_t x, uint64_t y)
{
    check(x <= UINT64_MAX - y, "addition overflow");
    return x + y;
}

static uint64_t mul(uint64_t x, uint64_t y)
{
    check(!y || x <= UINT64_MAX / y, "multiplication overflow");
    return x * y;
}

static int next_token(void)
{
    int ch;
    do {
        ch = getchar();
    } while (isspace(ch));
    return ch;
}

static uint64_t read_number(uint64_t low, uint64_t high)
{
    int ch = next_token();
    uint64_t x = 0;
    unsigned digits = 0;
    do {
        check(ch >= '0' && ch <= '9' && ++digits <= 20, "invalid integer");
        x = add(mul(x, 10), (uint64_t)(ch - '0'));
        ch = getchar();
    } while (ch != EOF && !isspace(ch));
    check(x >= low && x <= high, "integer out of range");
    return x;
}

static void read_scope(struct table *t, const struct variable *v, size_t n)
{
    t->axes = read_number(0, n);
    t->size = 1;
    for (size_t i = 0; i < t->axes; ++i) {
        size_t k = read_number(0, n - 1);
        for (size_t j = 0; j < i; ++j)
            check(k != t->var[j], "duplicate axis");
        t->var[i] = k;
        t->size *= v[k].card;
        check(t->size <= CELLS, "table too large");
    }
}

static uint64_t gcd(uint64_t a, uint64_t b)
{
    while (b) {
        uint64_t r = a % b;
        a = b;
        b = r;
    }
    return a;
}

/* Clear denominators once for a whole factor, preserving relative weights. */
static uint64_t read_factor(struct table *t)
{
    uint64_t d[CELLS], scale = 1;
    for (size_t i = 0; i < t->size; ++i) {
        t->value[i] = read_number(0, UINT64_MAX);
        d[i] = read_number(1, UINT64_MAX);
        scale = mul(scale / gcd(scale, d[i]), d[i]);
    }
    for (size_t i = 0; i < t->size; ++i)
        t->value[i] = mul(t->value[i], scale / d[i]);
    return scale;
}

static size_t offset(const struct table *t, const struct variable *v)
{
    size_t index = 0;
    for (size_t j = 0; j < t->axes; ++j) {
        const struct variable *axis = &v[t->var[j]];
        index = index * axis->card + axis->state;
    }
    return index;
}

static void enumerate(void)
{
    struct variable v[VARS] = {0};
    struct table factor[TABLES] = {0}, query[TABLES] = {0};
    size_t n = read_number(1, VARS), nf = read_number(0, TABLES);
    size_t nq = read_number(0, TABLES), volume = 1;
    uint64_t scale = 1;
    for (size_t i = 0; i < n; ++i) {
        v[i].card = read_number(1, CARD);
        v[i].evidence = read_number(0, v[i].card);
        v[i].candidate = read_number(0, v[i].card - 1);
        volume *= v[i].card;
        check(volume <= STATES, "state space too large");
    }
    for (size_t i = 0; i < nf; ++i) {
        read_scope(&factor[i], v, n);
        scale = mul(scale, read_factor(&factor[i]));
    }
    for (size_t i = 0; i < nq; ++i)
        read_scope(&query[i], v, n);

    size_t seen = 0;
    uint64_t total = 0, maximum = 0, candidate = 0;
    for (size_t code = 0; code < volume; ++code) {
        size_t rest = code;
        int match = 1, proposed = 1;
        for (size_t i = 0; i < n; ++i) {
            v[i].state = rest % v[i].card;
            rest /= v[i].card;
            match &= !v[i].evidence || v[i].evidence == v[i].state + 1;
            proposed &= v[i].candidate == v[i].state;
        }
        if (!match)
            continue;
        ++seen;
        uint64_t w = 1;
        for (size_t i = 0; i < nf; ++i)
            w = mul(w, factor[i].value[offset(&factor[i], v)]);
        total = add(total, w);
        if (w > maximum)
            maximum = w;
        if (proposed)
            candidate = w;
        for (size_t i = 0; i < n; ++i) {
            size_t s = v[i].state;
            v[i].sums[s] = add(v[i].sums[s], w);
            if (w > v[i].best[s])
                v[i].best[s] = w;
        }
        for (size_t i = 0; i < nq; ++i) {
            size_t k = offset(&query[i], v);
            query[i].value[k] = add(query[i].value[k], w);
        }
    }
    check(total > 0, "zero mass");
    printf("%zu %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64,
           seen, scale, total, maximum, candidate);
    for (size_t i = 0; i < n; ++i)
        for (size_t x = 0; x < v[i].card; ++x)
            printf(" %" PRIu64 " %" PRIu64, v[i].sums[x], v[i].best[x]);
    for (size_t i = 0; i < nq; ++i)
        for (size_t k = 0; k < query[i].size; ++k)
            printf(" %" PRIu64, query[i].value[k]);
    putchar('\n');
}

int main(void)
{
    size_t cases = read_number(1, 128);
    for (size_t i = 0; i < cases; ++i)
        enumerate();
    check(next_token() == EOF && !ferror(stdin), "trailing data or read error");
    check(fflush(stdout) == 0 && !ferror(stdout), "write error");
    return EXIT_SUCCESS;
}
