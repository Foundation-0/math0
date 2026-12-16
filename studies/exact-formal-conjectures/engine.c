/* The three kernels are compiled separately. Each benchmark consumes every
   return value and emits the same integer totals in both builds. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void dittert(void);
void conway(void);
void golay(void);
int64_t dittert_gap(int a, int b, int c, int d);
int conway_check(int x, int y, int z);
int golay_energy(uint32_t a, uint32_t b);

enum { triples = 15*15*15, repetitions = 2048 };

static uint64_t next(uint64_t x)
{
    x ^= x << 13;
    x ^= x >> 7;
    return x ^ (x << 17);
}

static int coordinate(uint64_t word, int offset)
{
    return (int)((word >> offset) & 2047) - 1024;
}

static int64_t gap(uint64_t word)
{
    int a = coordinate(word, 0), b = coordinate(word, 11);
    int c = coordinate(word, 22), d = coordinate(word, 33);
    int64_t value = dittert_gap(a, b, c, d);
    if ((value == 0) != (!a && !b && !c && !d))
        return -1;
    return value;
}

static int quotient(int i)
{
    return conway_check(i % 15, (i/15) % 15, (i/225) % 15);
}

static int energy(uint64_t word)
{
    return golay_energy((uint32_t)word, (uint32_t)(word >> 32));
}

static int run(const char *name)
{
    uint64_t word = 1, total = 0;
    int count = triples*repetitions;
    if (!strcmp(name, "sample")) {
        for (int i = 0; i < triples; ++i) {
            word = next(word);
            printf("%" PRId64 " %d %d\n", gap(word), quotient(i), energy(word));
        }
        return 0;
    }
    if (!strcmp(name, "dittert")) {
        for (int i = 0; i < count; ++i) {
            word = next(word);
            int64_t value = gap(word);
            if (value < 0)
                return 1;
            total += (uint64_t)value;
        }
    } else if (!strcmp(name, "conway")) {
        for (int i = 0; i < count; ++i)
            total += quotient(i);
        if (total != repetitions)
            return 1;
    } else if (!strcmp(name, "golay")) {
        for (int i = 0; i < count; ++i) {
            word = next(word);
            int value = energy(word);
            if (value <= 0)
                return 1;
            total += value;
        }
    } else {
        return 1;
    }
    printf("%d %" PRIu64 "\n", count, total);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc == 1) {
        dittert();
        conway();
        golay();
    } else if (argc != 2 || run(argv[1])) {
        return EXIT_FAILURE;
    }
    return fflush(stdout) == EOF ? EXIT_FAILURE : EXIT_SUCCESS;
}
