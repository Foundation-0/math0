/* Primitive positive sums with a <= b. The cap keeps a*b*c <= 10^18. */
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MAX_C = 1000000, TOP = 5 };

struct hit {
    unsigned a, c;
    uint64_t radical;
    double quality;
};

static void report(const char *kind, struct hit h)
{
    printf("%s %u %u %u %" PRIu64 " %.14f\n",
           kind, h.a, h.c - h.a, h.c, h.radical, h.quality);
}

int main(int argc, char **argv)
{
    char *end = NULL;
    long cap = argc > 1 ? strtol(argv[1], &end, 10) : 0;
    if (cap < 2 || cap > MAX_C || *end || argc > 3 ||
        (argc == 3 && strcmp(argv[2], "--hits") != 0)) {
        fprintf(stderr, "usage: abc_scan MAX_C [--hits]  (2..%d)\n", MAX_C);
        return 2;
    }
    const unsigned limit = (unsigned)cap;
    unsigned *rad = malloc((limit + 1) * sizeof(*rad));
    unsigned *prime = calloc(limit + 1, sizeof(*prime));
    unsigned *skip = calloc(limit / 2 + 1, sizeof(*skip));
    if (!rad || !prime || !skip) {
        free(skip);
        free(prime);
        free(rad);
        return 1;
    }

    clock_t start = clock();
    for (unsigned i = 1; i <= limit; i++)
        rad[i] = 1;
    for (unsigned p = 2; p <= limit; p++) {
        if (prime[p])
            continue;
        for (unsigned i = p; i <= limit; i += p) {
            prime[i] = p;
            rad[i] *= p;
        }
    }

    struct hit top[TOP] = {0};
    uint64_t triples = 0, hits = 0;
    for (unsigned c = 2; c <= limit; c++) {
        /* Stamp multiples of each distinct prime dividing c. */
        for (unsigned r = rad[c]; r > 1; r /= prime[r])
            for (unsigned i = prime[r]; i <= c / 2; i += prime[r])
                skip[i] = c;
        for (unsigned a = 1; a <= c / 2; a++) {
            if (skip[a] == c)
                continue;
            triples++;
            uint64_t radical = (uint64_t)rad[a] * rad[c-a] * rad[c];
            if (radical >= c)
                continue;
            hits++;
            struct hit h = {a, c, radical, log(c) / log((double)radical)};
            if (argc == 3)
                report("hit", h);
            for (int i = 0; i < TOP; i++) {
                if (h.quality > top[i].quality) {
                    struct hit tmp = top[i];
                    top[i] = h;
                    h = tmp;
                }
            }
        }
    }

    double seconds = (double)(clock() - start) / CLOCKS_PER_SEC;
    printf("scan %u %" PRIu64 " %" PRIu64 " %.9f %.0f\n",
           limit, triples, hits, seconds, seconds > 0 ? triples / seconds : 0.);
    for (int i = 0; i < TOP && top[i].c; i++)
        report("top", top[i]);
    free(skip);
    free(prime);
    free(rad);
    return 0;
}
