#include "check.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Independent fixtures. Each batch uses its actual count as the stride,
   including odd sizes and batches smaller than one vector. */
enum { CAP = 8191, MAX_PARTS = 627 };
struct partition {
    int height;
    int width[MAX_CELLS];
};

static const struct engine *engines[MAX_ENGINES];
static size_t engine_count, batches;
static struct partition parts[MAX_PARTS];
static size_t nparts;
static int64_t rows[CAP * MAX_CELLS], cols[CAP * MAX_CELLS], claim[CAP];
static int64_t cells64[CAP * MAX_CELLS], ref64[CAP], out64[CAP];
static int32_t cells32[CAP * MAX_CELLS], ref32[CAP], out32[CAP];

static void require(bool ok, const char *reason)
{
    if (!ok) {
        fprintf(stderr, "native failure: %s\n", reason);
        exit(EXIT_FAILURE);
    }
}

static void compare(const struct engine *e, const char *test, size_t count, bool narrow)
{
    for (size_t i = 0; i < count; ++i) {
        int64_t got = narrow ? out32[i] : out64[i];
        int64_t expected = narrow ? ref32[i] : ref64[i];
        if (got != expected) {
            fprintf(stderr, "%s %s lane %zu got %" PRId64 ", expected %" PRId64 "\n",
                    e->name, test, i, got, expected);
            exit(EXIT_FAILURE);
        }
    }
}

static void check_diagrams(size_t count, int side, bool hooks)
{
    ++batches;
    for (size_t e = 0; e < engine_count; ++e) {
        const struct engine *impl = engines[e];
        memset(out64, -1, count * sizeof(*out64));
        if (hooks)
            impl->hooks(count, side, rows, cols, claim, out64);
        else
            impl->dominance(count, side, rows, cols, out64);
        compare(impl, hooks ? "hooks" : "dominance", count, false);
    }
}

static void check_fillings(size_t count, const struct partition *p, bool standard)
{
    ++batches;
    for (size_t e = 0; e < engine_count; ++e) {
        const struct engine *impl = engines[e];
        memset(out32, -1, count * sizeof(*out32));
        memset(out64, -1, count * sizeof(*out64));
        impl->tableau32(count, p->height, p->width, standard, cells32, out32);
        impl->tableau64(count, p->height, p->width, standard, cells64, out64);
        compare(impl, standard ? "SYT32" : "SSYT32", count, true);
        compare(impl, standard ? "SYT64" : "SSYT64", count, false);
    }
}

static void partitions(int remaining, int limit, struct partition p)
{
    if (remaining == 0) {
        require(nparts < MAX_PARTS, "partition capacity");
        parts[nparts++] = p;
        return;
    }
    for (int w = 1; w <= limit && w <= remaining; ++w) {
        p.width[p.height++] = w;
        partitions(remaining - w, w, p);
        p.width[--p.height] = 0;
    }
}

/* Count all boxes to the right or below by scanning coordinates. */
static int64_t product(const struct partition *p)
{
    int64_t result = 1;
    for (int i = 0; i < p->height; ++i)
        for (int j = 0; j < p->width[i]; ++j) {
            int hook = 1;
            for (int r = i; r < p->height; ++r)
                for (int c = 0; c < p->width[r]; ++c)
                    hook += (r == i && c > j) || (r > i && c == j);
            result *= hook;
        }
    return result;
}

static void pack_hooks(const struct partition *p, size_t count, size_t k, int side)
{
    for (int i = 0; i < side; ++i) {
        rows[i * count + k] = p->width[i];
        cols[i * count + k] = 0;
    }
    for (int i = 0; i < p->height; ++i)
        for (int j = 0; j < p->width[i]; ++j)
            ++cols[j * count + k];
    claim[k] = ref64[k] = product(p);
}

/* Equal total weight turns the prefix inequalities into reversed suffix
   inequalities. Build the oracle from the bottom of the diagrams. */
static void pack_pair(size_t a, size_t b, size_t count, size_t k, int side)
{
    int balance = 0;
    ref64[k] = 1;
    for (int i = side - 1; i >= 0; --i) {
        rows[i * count + k] = parts[a].width[i];
        cols[i * count + k] = parts[b].width[i];
        balance += parts[b].width[i] - parts[a].width[i];
        if (balance < 0)
            ref64[k] = 0;
    }
}

/* Test every pair of cells in the same row or column. Standard inputs
   here are permutations by construction, so no alphabet test is needed. */
static int monotone(const struct partition *p, const int *word)
{
    int r[MAX_CELLS], c[MAX_CELLS], k = 0;
    for (int i = 0; i < p->height; ++i)
        for (int j = 0; j < p->width[i]; ++j) {
            for (int q = 0; q < k; ++q)
                if ((r[q] == i && word[q] > word[k]) ||
                    (c[q] == j && word[q] >= word[k]))
                    return 0;
            r[k] = i;
            c[k++] = j;
        }
    return 1;
}

static void next_permutation(int *word, int n)
{
    int p = n - 2, q = n - 1;
    while (p >= 0 && word[p] > word[p + 1])
        --p;
    require(p >= 0, "permutation exhausted");
    while (word[q] < word[p])
        --q;
    int tmp = word[p];
    word[p] = word[q];
    word[q] = tmp;
    for (int i = p + 1, j = n - 1; i < j; ++i, --j) {
        tmp = word[i];
        word[i] = word[j];
        word[j] = tmp;
    }
}

static size_t fillings(int n, const struct partition *p, bool standard)
{
    int word[MAX_CELLS];
    size_t count = 1, accepted = 0;
    for (int j = 0; j < n; ++j) {
        word[j] = j + 1;
        count *= standard ? j + 1 : 3;
    }
    require(count <= CAP, "filling capacity");
    for (size_t k = 0; k < count; ++k) {
        if (standard && k)
            next_permutation(word, n);
        size_t code = k;
        for (int j = 0; j < n; ++j) {
            if (!standard) {
                word[j] = 1 + (int)(code % 3);
                code /= 3;
            }
            cells64[j * count + k] = cells32[j * count + k] = word[j];
        }
        ref64[k] = ref32[k] = monotone(p, word);
        accepted += ref32[k];
    }
    if (standard)
        require((int64_t)accepted * product(p) == (int64_t)count, "SYT count");
    check_fillings(count, p, standard);
    return count;
}

static void exhaustive(void)
{
    static const size_t cardinalities[] = {
        0, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77,
        101, 135, 176, 231, 297, 385, 490, 627
    };
    size_t pairs = 0, shapes = 0, syt = 0, ssyt = 0;
    for (int n = 1; n <= MAX_CELLS; ++n) {
        nparts = 0;
        partitions(n, n, (struct partition){0});
        require(nparts == cardinalities[n], "partition count");
        for (size_t k = 0; k < nparts; ++k)
            pack_hooks(&parts[k], nparts, k, n);
        check_diagrams(nparts, n, true);
        shapes += nparts;
        if (n <= 12) {
            size_t count = nparts * nparts;
            require(count <= CAP, "pair capacity");
            for (size_t k = 0; k < count; ++k)
                pack_pair(k / nparts, k % nparts, count, k, n);
            check_diagrams(count, n, false);
            pairs += count;
        }
        for (size_t k = 0; k < nparts; ++k) {
            if (n <= 7)
                syt += fillings(n, &parts[k], true);
            if (n <= 6)
                ssyt += fillings(n, &parts[k], false);
        }
    }
    printf("native exhaustive hooks=%zu dominance=%zu SYT=%zu SSYT=%zu per width\n",
           shapes, pairs, syt, ssyt);
}

static void mutations(void)
{
    /* 33 cases put each fault in full vectors and a scalar tail. */
    enum { N = 33 };
    size_t start = batches;
    static const struct {
        int64_t a[3], b[3];
        int expected;
    } cases[] = {
        {{INT64_MAX}, {INT64_MAX - 1, 1}, 1},
        {{INT64_MAX - 1, 1}, {INT64_MAX}, 0},
        {{INT64_MAX, 1}, {INT64_MAX, 1}, 0},
        {{INT64_MAX, INT64_MAX, 2}, {INT64_MAX, INT64_MAX, 2}, 0},
        {{0}, {0}, 0},
        {{3, 0, 1}, {2, 1, 1}, 0},
        {{4}, {1, 2, 1}, 0},
        {{4, -1}, {3}, 0},
        {{3}, {2}, 0},
        {{3, 3}, {4, 1, 1}, 0},
        {{4, 1, 1}, {3, 3}, 0},
        {{INT64_C(1) << 40}, {INT64_C(1) << 39, INT64_C(1) << 39}, 1}
    };
    for (size_t j = 0; j < sizeof(cases) / sizeof(*cases); ++j) {
        for (size_t k = 0; k < N; ++k) {
            for (int i = 0; i < 3; ++i) {
                rows[i * N + k] = cases[j].a[i];
                cols[i * N + k] = cases[j].b[i];
            }
            ref64[k] = cases[j].expected;
        }
        check_diagrams(N, 3, false);
    }

    const struct partition shape = {3, {3, 2, 1}};
    for (int fault = 0; fault < 7; ++fault) {
        for (size_t k = 0; k < N; ++k) {
            pack_hooks(&shape, N, k, 4);
            switch (fault) {
            case 0: claim[k] ^= 1; break;
            case 1: claim[k] ^= INT64_C(1) << 42; break;
            case 2: cols[3 * N + k]++; break; /* wrong conjugate, same product */
            case 3: cols[k] = INT64_MIN; break;
            case 4: rows[k] = INT64_MAX; break;
            case 5: rows[2 * N + k] = 3; break;
            case 6: rows[N + k] = -1; break;
            }
            ref64[k] = 0;
        }
        check_diagrams(N, 4, true);
    }
    /* The empty diagram and a 5x5 square both violate the weight bound. */
    for (int value = 0; value <= 5; value += 5) {
        for (size_t k = 0; k < 5 * N; ++k)
            rows[k] = cols[k] = value;
        for (size_t k = 0; k < N; ++k)
            claim[k] = value ? INT64_C(22122558259200000) : 1;
        check_diagrams(N, 5, true);
    }
    /* Valid one-box shape, excessive side. */
    for (size_t k = 0; k < N; ++k) {
        claim[k] = 1;
        for (int i = 0; i <= MAX_CELLS; ++i)
            rows[i * N + k] = cols[i * N + k] = i == 0;
    }
    check_diagrams(N, MAX_CELLS + 1, true);

    static const struct {
        int label[6];
        int standard, semi;
    } samples[] = {
        {{1, 2, 3, 4, 5, 6}, 1, 1},
        {{1, 1, 2, 2, 2, 3}, 0, 1},
        {{2, 1, 3, 4, 5, 6}, 0, 0},
        {{1, 4, 5, 2, 3, 6}, 0, 0},
        {{1, 2, 3, 2, 2, 6}, 0, 0},
        {{1, 2, 3, 3, 5, 6}, 0, 1},
        {{1, 2, 3, 4, 5, 7}, 0, 1},
        {{0, 2, 3, 4, 5, 6}, 0, 0}
    };
    for (size_t j = 0; j < sizeof(samples) / sizeof(*samples); ++j) {
        for (size_t k = 0; k < N; ++k)
            for (int i = 0; i < 6; ++i)
                cells64[i * N + k] = cells32[i * N + k] = samples[j].label[i];
        for (int standard = 0; standard <= 1; ++standard) {
            for (size_t k = 0; k < N; ++k)
                ref64[k] = ref32[k] = standard ? samples[j].standard : samples[j].semi;
            check_fillings(N, &shape, standard);
        }
    }
    for (size_t k = 0; k < N; ++k) {
        for (int i = 0; i < 6; ++i) {
            cells64[i * N + k] = INT64_MAX - 5 + i;
            cells32[i * N + k] = INT32_MAX - 5 + i;
        }
        ref64[k] = ref32[k] = 1;
    }
    check_fillings(N, &shape, false);
    for (size_t k = 0; k < N; ++k)
        ref64[k] = ref32[k] = 0;
    check_fillings(N, &shape, true);
    for (size_t k = 0; k < N; ++k) {
        cells64[k] = INT64_MIN;
        cells32[k] = INT32_MIN;
    }
    check_fillings(N, &shape, false);
    for (size_t k = 0; k < N; ++k)
        for (int i = 0; i <= MAX_CELLS; ++i)
            cells64[i * N + k] = cells32[i * N + k] = 1 + i;
    check_fillings(N, &(struct partition){2, {1, 2}}, false);
    check_fillings(N, &(struct partition){1, {21}}, true);
    printf("native adversarial batches=%zu lanes=%d differing_bits=0\n", batches - start, N);
}

enum operation { DOM, HOOK, SYT32, SSYT32, SYT64, SSYT64, OPERATIONS };
enum { BATCH = 4093, REPETITIONS = 64, SAMPLES = 7 };
static const struct partition bench_shape = {4, {5, 4, 2, 1}};

static void run(const struct engine *e, enum operation op)
{
    switch (op) {
    case DOM: e->dominance(BATCH, 12, rows, cols, out64); break;
    case HOOK: e->hooks(BATCH, 5, rows, cols, claim, out64); break;
    case SYT32:
    case SSYT32:
        e->tableau32(BATCH, bench_shape.height, bench_shape.width, op == SYT32,
                     cells32, out32);
        break;
    case SYT64:
    case SSYT64:
        e->tableau64(BATCH, bench_shape.height, bench_shape.width, op == SYT64,
                     cells64, out64);
        break;
    default: require(false, "operation");
    }
}

static void prepare(enum operation op)
{
    for (size_t k = 0; k < BATCH; ++k) {
        if (op == DOM) {
            pack_pair(k % nparts, (k / nparts + 5 * k) % nparts, BATCH, k, 12);
        } else if (op == HOOK) {
            size_t i = k % nparts;
            while (parts[i].height > 5 || parts[i].width[0] > 5)
                i = (i + 1) % nparts;
            pack_hooks(&parts[i], BATCH, k, 5);
        } else {
            bool semi = op == SSYT32 || op == SSYT64;
            for (int i = 0; i < 12; ++i) {
                int v = semi ? 1 + (int)k + i / 2 : i + 1;
                if (i == 11 && k % 4 == 0)
                    v = 1;
                cells32[i * BATCH + k] = cells64[i * BATCH + k] = v;
            }
            ref32[k] = ref64[k] = k % 4 != 0;
        }
    }
}

static double median_time(const struct engine *e, enum operation op)
{
    double sample[SAMPLES];
    for (int i = 0; i < SAMPLES; ++i) {
        clock_t start = clock();
        for (int r = 0; r < REPETITIONS; ++r)
            run(e, op);
        clock_t stop = clock();
        require(start != (clock_t)-1 && stop > start, "clock resolution");
        double ns = (stop - start) * 1e9 / CLOCKS_PER_SEC / REPETITIONS / BATCH;
        int j = i;
        while (j && sample[j - 1] > ns) {
            sample[j] = sample[j - 1];
            --j;
        }
        sample[j] = ns;
    }
    return sample[SAMPLES / 2];
}

static void benchmark(void)
{
    static const char *const names[] = {
        "dominance", "hooks", "SYT32", "SSYT32", "SYT64", "SSYT64"
    };
    nparts = 0;
    partitions(12, 12, (struct partition){0});
    printf("CPU ns/item, median of %d samples of %d x %d cases\n",
           SAMPLES, REPETITIONS, BATCH);
    for (enum operation op = DOM; op < OPERATIONS; ++op) {
        prepare(op);
        printf("%-10s", names[op]);
        double baseline = 0;
        for (size_t e = 0; e < engine_count; ++e) {
            run(engines[e], op);
            compare(engines[e], names[op], BATCH, op == SYT32 || op == SSYT32);
            double ns = median_time(engines[e], op);
            if (!e)
                baseline = ns;
            printf(" %s=%.3f (%.2fx)", engines[e]->name, ns, baseline / ns);
        }
        putchar('\n');
    }
}

int main(int argc, char **argv)
{
    engine_count = available_engines(engines);
    printf("native backends");
    for (size_t i = 0; i < engine_count; ++i)
        printf(" %s", engines[i]->name);
    printf(" preferred=%s\n", engines[engine_count - 1]->name);
    if (argc == 1) {
        exhaustive();
        mutations();
    } else if (argc == 2 && strcmp(argv[1], "--bench") == 0) {
        benchmark();
    } else {
        fputs("usage: tableaux [--bench]\n", stderr);
        return EXIT_FAILURE;
    }
    return EXIT_SUCCESS;
}
