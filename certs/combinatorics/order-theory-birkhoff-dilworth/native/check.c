#define _POSIX_C_SOURCE 200809L
#include "kernels.h"

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Bound the input before allocating, including the powerset used for
   exhaustive ideal checks. All arithmetic on allocation sizes is small. */
enum { MAX_ORDERS = 256, MAX_IRR = 12, MAX_FAMILIES = 100000 };
typedef struct {
    Batch b;
    uint64_t *expected;
    size_t words;
} Job;

typedef struct {
    size_t n;
    uint64_t up[64], down[64], covers[64];
} Order;

static Job jobs[TASKS][MAX_ORDERS * 2];
static size_t sizes[TASKS], mutations[TASKS], capacity;
static const char *const names[TASKS] = {
    "closure", "antichain", "chain", "partition", "distributive", "ideal", "lym"
};

static void require(int ok, const char *msg)
{
    if (!ok) {
        fprintf(stderr, "native error: %s\n", msg);
        exit(EXIT_FAILURE);
    }
}

static void *alloc(size_t n, size_t size)
{
    void *p = calloc(n, size);
    require(p != NULL, "allocation failed");
    return p;
}

static size_t padded(size_t n) { return (n + 7) & ~(size_t)7; }
static uint64_t full(size_t n) { return n == 64 ? UINT64_MAX : bit(n) - 1; }

static size_t weight(uint64_t s)
{
    size_t count = 0;
    for (; s; s &= s - 1)
        ++count;
    return count;
}

static Job *job(enum task t, size_t n, size_t count, size_t sets)
{
    require(sizes[t] < MAX_ORDERS * 2, "too many jobs");
    Job *j = &jobs[t][sizes[t]++];
    j->b.n = n;
    j->b.count = count;
    if (sets)
        j->b.sets = alloc(padded(sets), sizeof(uint64_t));
    j->words = t == LYM ? 2 * count : count;
    j->expected = alloc(j->words, sizeof(uint64_t));
    if (capacity < padded(j->words))
        capacity = padded(j->words);
    return j;
}

/* Reject signs, overflow, truncated input, and trailing non-space bytes. */
static int skip_space(FILE *f)
{
    int c;
    do c = fgetc(f); while (isspace(c));
    return c;
}

static uint64_t number(FILE *f, uint64_t limit)
{
    int c = skip_space(f);
    require(isdigit(c), "expected unsigned decimal");
    uint64_t v = 0;
    do {
        unsigned d = (unsigned)(c - '0');
        require(v <= (UINT64_MAX - d) / 10, "integer overflow");
        v = 10 * v + d;
        c = fgetc(f);
    } while (isdigit(c));
    require((isspace(c) || c == EOF) && v <= limit, "invalid or out-of-range value");
    return v;
}

static void closure_jobs(const Order *o)
{
    size_t n = o->n;
    Job *j = job(CLOSURE, n, n, 0);
    for (size_t i = 0; i < n; ++i) {
        require((o->up[i] & bit(i)) != 0, "missing diagonal");
        require((o->up[i] & o->down[i]) == bit(i), "antisymmetry");
        uint64_t covers = 0;
        for (size_t k = 0; k < n; ++k) {
            if (k == i || !(o->up[i] & bit(k)))
                continue;
            require(!(o->up[k] & ~o->up[i]), "transitivity");
            if ((o->up[i] & o->down[k]) == (bit(i) | bit(k)))
                covers |= bit(k);
        }
        require(covers == o->covers[i], "cover reduction");
        j->b.rows[i] = covers;
        j->expected[i] = o->up[i];
    }
    /* Remove an actual cover and independently recover reachability
       by growing each start vertex's reachable set to a fixed point. */
    size_t start = 0;
    while (start < n && !o->covers[start])
        ++start;
    if (start == n)
        return;
    Job *m = job(CLOSURE, n, n, 0);
    memcpy(m->b.rows, o->covers, sizeof(o->covers));
    m->b.rows[start] &= m->b.rows[start] - 1;
    for (size_t i = 0; i < n; ++i) {
        uint64_t s = bit(i), prev;
        do {
            prev = s;
            for (size_t k = 0; k < n; ++k)
                if (s & bit(k))
                    s |= m->b.rows[k];
        } while (s != prev);
        m->expected[i] = s;
    }
    require(m->expected[start] != o->up[start], "cover deletion survived");
    ++mutations[CLOSURE];
}

static void partitions(size_t n, size_t k, const uint64_t *blocks)
{
    /* Column zero is the certificate. Mutate every vertex by deleting
       it or adding a second occurrence. Also clear an entire block. */
    size_t count = padded(2 + n + (k > 1 ? n : 0));
    Job *j = job(PARTITION, k, count, count * k);
    j->b.rows[0] = full(n);
    for (size_t p = 0; p < k; ++p)
        for (size_t i = 0; i < count; ++i)
            j->b.sets[p * count + i] = blocks[p];
    j->b.sets[1] = 0;
    j->expected[1] = UINT64_MAX;
    ++mutations[PARTITION];
    for (size_t v = 0; v < n; ++v) {
        size_t p = 0;
        while (p < k && !(blocks[p] & bit(v)))
            ++p;
        require(p < k, "partition omitted a vertex");
        j->b.sets[p * count + 2 + v] ^= bit(v);
        j->expected[2 + v] = blocks[p] == bit(v) ? UINT64_MAX : bit(v);
        ++mutations[PARTITION];
        if (k > 1) {
            j->b.sets[((p + 1) % k) * count + 2 + n + v] |= bit(v);
            j->expected[2 + n + v] = bit(v);
            ++mutations[PARTITION];
        }
    }
}

static void witness(const Order *o, enum task t, size_t length, uint64_t extreme,
                    size_t parts, const uint64_t *blocks)
{
    size_t n = o->n;
    require(weight(extreme) == length, "duality gap");
    size_t count = 1 + parts + n * (n - 1) / 2;
    Job *j = job(t, n, count, count);
    j->b.sets[0] = extreme;
    for (size_t i = 1; i <= parts; ++i)
        j->b.sets[i] = blocks[i - 1];
    partitions(n, parts, j->b.sets + 1);
    /* Probe every two-point subset, including all forbidden pairs. */
    size_t col = parts + 1;
    for (size_t i = 0; i < n; ++i) {
        uint64_t comparable = o->up[i] | o->down[i];
        j->b.rows[i] = t == CHAIN ? full(n) ^ comparable : comparable ^ bit(i);
        for (size_t k = i + 1; k < n; ++k) {
            uint64_t pair = bit(i) | bit(k);
            j->b.sets[col] = pair;
            if (((o->up[i] & bit(k)) || (o->up[k] & bit(i))) == (t == ANTICHAIN)) {
                j->expected[col] = pair;
                ++mutations[t];
            }
            ++col;
        }
    }
}

static void ideals(FILE *f, const Order *o)
{
    size_t irr[64], r = 0;
    for (size_t i = 0; i < o->n; ++i) {
        size_t lower = 0;
        for (size_t k = 0; k < o->n; ++k)
            if (o->covers[k] & bit(i))
                ++lower;
        if (lower == 1)
            irr[r++] = i;
    }
    require(number(f, MAX_IRR) == r, "irreducible count");
    size_t count = (size_t)1 << r;
    Job *j = job(IDEAL, r, count, count);
    for (size_t i = 0; i < r; ++i) {
        for (size_t k = 0; k < r; ++k)
            if (o->up[irr[k]] & bit(irr[i]))
                j->b.rows[i] |= bit(k);
        require(number(f, full(r)) == j->b.rows[i], "irreducible order");
    }
    size_t left = number(f, count);
    for (size_t s = 0; s < count; ++s) {
        j->b.sets[s] = s;
        for (size_t k = 0; k < r; ++k)
            if (!(s & bit(k)))
                for (size_t i = 0; i < r; ++i)
                    if ((s & bit(i)) && (o->down[irr[i]] & bit(irr[k])))
                        j->expected[s] |= bit(k);
        if (j->expected[s]) {
            ++mutations[IDEAL];
        } else {
            require(left && number(f, full(r)) == s, "ideal enumeration");
            --left;
        }
    }
    require(!left, "extra ideal");
}

static void lattice(FILE *f, const Order *o)
{
    int dist = (int)number(f, 1);
    size_t n = o->n, bottom = 0, top = 0;
    for (size_t i = 0; i < n; ++i) {
        if (o->up[i] == full(n))
            bottom = i;
        if (o->down[i] == full(n))
            top = i;
    }
    Job *base = job(DISTRIBUTIVE, n, n * n, 0);
    for (int join = 0; join < 2; ++join) {
        uint8_t *table = alloc(n, 64);
        const uint64_t *cones = join ? o->up : o->down;
        for (size_t i = 0; i < n * n; ++i) {
            size_t z = number(f, n - 1);
            require((cones[i / n] & cones[i % n]) == cones[z], "meet or join");
            table[i / n * 64 + i % n] = (uint8_t)z;
        }
        if (join)
            base->b.join = table;
        else
            base->b.meet = table;
    }
    /* Changing join(0,0) to 1 forces a failure at (0,0,0). */
    for (int alter = 0; alter <= (n > 1); ++alter) {
        Job *j = base;
        if (alter) {
            j = job(DISTRIBUTIVE, n, n * n, 0);
            size_t bytes = n * 64;
            j->b.join = memcpy(alloc(1, bytes), base->b.join, bytes);
            j->b.meet = memcpy(alloc(1, bytes), base->b.meet, bytes);
            j->b.join[bottom * 64 + bottom] = (uint8_t)top;
            ++mutations[DISTRIBUTIVE];
        }
        const uint8_t *m = j->b.meet, *v = j->b.join;
        size_t failures = 0;
        for (size_t x = 0; x < n; ++x)
            for (size_t y = 0; y < n; ++y)
                for (size_t z = 0; z < n; ++z) {
                    uint8_t yz = v[y * 64 + z];
                    uint8_t xy = m[x * 64 + y], xz = m[x * 64 + z];
                    if (m[x * 64 + yz] != v[xy * 64 + xz]) {
                        j->expected[x * n + y] |= bit(z);
                        ++failures;
                    }
                }
        if (alter)
            require((j->expected[bottom * n + bottom] & bit(bottom)) != 0,
                    "join mutation survived");
        else
            require((failures == 0) == dist, "distributivity classification");
    }
    ideals(f, o);
}

static void order(FILE *f)
{
    Order o = {0};
    size_t n = o.n = number(f, 64);
    size_t width = number(f, n), height = number(f, n);
    require(n && width * height >= n, "size bound");
    for (size_t i = 0; i < n; ++i) {
        o.up[i] = number(f, full(n));
        for (size_t k = 0; k < n; ++k)
            if (o.up[i] & bit(k))
                o.down[k] |= bit(i);
    }
    for (size_t i = 0; i < n; ++i)
        o.covers[i] = number(f, full(n));
    closure_jobs(&o);
    uint64_t anti = number(f, full(n));
    /* The longest chain follows the chain partition in the stream. */
    uint64_t chains[64];
    for (size_t i = 0; i < width; ++i)
        chains[i] = number(f, full(n));
    uint64_t chain = number(f, full(n));
    uint64_t levels[64];
    for (size_t i = 0; i < height; ++i)
        levels[i] = number(f, full(n));
    witness(&o, ANTICHAIN, width, anti, height, levels);
    witness(&o, CHAIN, height, chain, width, chains);
    if (number(f, 1))
        lattice(f, &o);
}

static int64_t gcd(int64_t a, int64_t b)
{
    while (b) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

typedef struct {
    size_t n;
    uint64_t family, sum, le;
} Claim;

static void families(FILE *f, size_t total)
{
    size_t counts[7] = {0};
    Claim *claims = alloc(total, sizeof(Claim));
    for (size_t i = 0; i < total; ++i) {
        Claim *c = &claims[i];
        c->n = number(f, 6);
        require(c->n >= 2, "Boolean dimension");
        c->family = number(f, full(bit(c->n)));
        c->sum = number(f, 420);
        c->le = number(f, 1);
        ++counts[c->n];
    }
    for (size_t n = 2; n <= 6; ++n) {
        if (!counts[n])
            continue;
        size_t subsets = bit(n), count = padded(2 * counts[n]);
        Job *j = job(LYM, subsets, count, count);
        Job *a = job(ANTICHAIN, subsets, counts[n], counts[n]);
        int64_t binom[7] = {1}, lcm = 1;
        for (size_t k = 1; k <= n; ++k) {
            binom[k] = binom[k - 1] * (int64_t)(n - k + 1) / (int64_t)k;
            lcm *= binom[k] / gcd(lcm, binom[k]);
        }
        j->b.scale = lcm;
        for (size_t u = 0; u < subsets; ++u) {
            j->b.rows[u] = (uint64_t)(lcm / binom[weight(u)]);
            for (size_t v = 0; v < subsets; ++v)
                if (u != v && ((u & v) == u || (u & v) == v))
                    a->b.rows[u] |= bit(v);
        }
        size_t row = 0;
        for (size_t i = 0; i < total; ++i) {
            const Claim *c = &claims[i];
            if (c->n != n)
                continue;
            a->b.sets[row] = c->family;
            for (size_t u = 0; u < subsets; ++u) {
                if (!(c->family & bit(u)))
                    continue;
                /* Enumerate strict submasks independently of the kernel. */
                for (size_t v = u; v; ) {
                    v = (v - 1) & u;
                    if (c->family & bit(v))
                        a->expected[row] |= bit(u) | bit(v);
                }
            }
            require(a->expected[row] || c->le, "LYM violation on an antichain");
            size_t p = 2 * row++;
            j->b.sets[p] = c->family;
            j->expected[p] = c->sum;
            j->expected[count + p] = c->le;
            /* Toggle the empty set. Its exact contribution is one unit. */
            int64_t delta = (c->family & 1) ? -lcm : lcm;
            int64_t changed = (int64_t)c->sum + delta;
            require(changed >= 0 && changed != (int64_t)c->sum, "LYM mutation");
            j->b.sets[p + 1] = c->family ^ 1;
            j->expected[p + 1] = (uint64_t)changed;
            j->expected[count + p + 1] = changed <= lcm;
            ++mutations[LYM];
        }
        for (size_t p = 2 * row; p < count; ++p)
            j->expected[count + p] = 1;
    }
    free(claims);
}

static void verify(const Engine *e, uint64_t *out)
{
    size_t words = 0;
    for (size_t t = 0; t < TASKS; ++t) {
        for (size_t i = 0; i < sizes[t]; ++i) {
            const Job *j = &jobs[t][i];
            for (size_t k = 0; k < j->words; ++k)
                out[k] = ~j->expected[k];
            e->run[t](&j->b, out);
            for (size_t k = 0; k < j->words; ++k) {
                if (out[k] != j->expected[k]) {
                    fprintf(stderr, "native error: %s %s job=%zu word=%zu differing_bits=%zu\n",
                            e->name, names[t], i, k, weight(out[k] ^ j->expected[k]));
                    exit(EXIT_FAILURE);
                }
            }
            words += j->words;
        }
    }
    printf("native engine=%s checked_words=%zu differing_bits=0\n", e->name, words);
}

static double seconds(void)
{
    struct timespec stamp;
    require(!clock_gettime(CLOCK_MONOTONIC, &stamp), "monotonic timer");
    return (double)stamp.tv_sec + (double)stamp.tv_nsec * 1e-9;
}

static double sample(Kernel run, size_t task, uint64_t *out, size_t loops)
{
    double start = seconds();
    for (size_t k = 0; k < loops; ++k)
        for (size_t i = 0; i < sizes[task]; ++i)
            run(&jobs[task][i].b, out);
    return seconds() - start;
}

/* Median microseconds per complete sweep, including negative probes.
   Calibrate each run length, excluding file I/O and expected-mask generation. */
static double median(Kernel run, size_t task, uint64_t *out)
{
    double times[5];
    size_t loops = 1;
    while (sample(run, task, out, loops) < 0.005)
        loops *= 2;
    for (size_t i = 0; i < 5; ++i) {
        double t = sample(run, task, out, loops);
        size_t p = i;
        while (p && t < times[p - 1]) {
            times[p] = times[p - 1];
            --p;
        }
        times[p] = t;
    }
    return times[2] * 1e6 / (double)loops;
}

int main(int argc, char **argv)
{
    require(argc == 2 || (argc == 3 && !strcmp(argv[2], "--bench")),
            "usage: native INPUT [--bench]");
    FILE *f = fopen(argv[1], "r");
    require(f != NULL, "cannot open input");
    size_t orders = number(f, MAX_ORDERS);
    require(orders != 0, "no orders");
    for (size_t i = 0; i < orders; ++i)
        order(f);
    size_t rows = number(f, MAX_FAMILIES);
    require(rows != 0, "no families");
    families(f, rows);
    require(skip_space(f) == EOF && !ferror(f), "trailing input or read error");
    require(!fclose(f), "close failed");

    uint64_t *out = alloc(capacity, sizeof(uint64_t));
    const Engine *cpu[3];
    size_t count = engines(cpu);
    for (size_t k = 0; k < count; ++k)
        verify(cpu[k], out);
    printf("native orders=%zu lattices=%zu families=%zu negative_probes", orders,
           sizes[IDEAL], rows);
    for (size_t t = 0; t < TASKS; ++t)
        printf(" %s=%zu", names[t], mutations[t]);
    putchar('\n');
    for (size_t t = 0; t < TASKS; ++t) {
        if (argc == 3 && sizes[t]) {
            double base = median(cpu[0]->run[t], t, out);
            printf("bench %-12s scalar_us=%.3f", names[t], base);
            for (size_t k = 1; k < count; ++k) {
                double elapsed = median(cpu[k]->run[t], t, out);
                printf(" %s_us=%.3f speedup=%.2fx", cpu[k]->name, elapsed, base / elapsed);
            }
            putchar('\n');
        }
        for (size_t i = 0; i < sizes[t]; ++i) {
            Job *j = &jobs[t][i];
            free(j->b.sets);
            free(j->b.meet);
            free(j->b.join);
            free(j->expected);
        }
    }
    free(out);
    return EXIT_SUCCESS;
}
