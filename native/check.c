#include "check.h"
#include <string.h>

FILE *open_table(const char *dir, const char *name)
{
    char path[4096];
    int n = snprintf(path, sizeof path, "%s/%s", dir, name);
    return n > 0 && (size_t)n < sizeof path ? fopen(path, "rb") : NULL;
}

/* The corpus uses a single spelling for each integer and contains no
   INT64_MIN. Stop before overflow, even on arbitrarily long input. */
int read_row(FILE *f, int64_t *row, size_t count)
{
    for (size_t i = 0; i < count; ++i) {
        int c = getc(f);
        int negative = c == '-';
        if (negative)
            c = getc(f);
        if (c < '0' || c > '9' || (c == '0' && negative))
            return 0;
        int64_t value = c - '0';
        while ((c = getc(f)) >= '0' && c <= '9') {
            int d = c - '0';
            if (!value || value > (INT64_MAX - d) / 10)
                return 0;
            value = 10 * value + d;
        }
        if (c != (i + 1 == count ? '\n' : ' '))
            return 0;
        row[i] = negative ? -value : value;
    }
    return 1;
}

int end_table(FILE *f)
{
    int complete = getc(f) == EOF && !ferror(f);
    return fclose(f) == 0 && complete;
}

int main(int argc, char **argv)
{
    if ((argc != 3 && argc != 4) || (argc == 4 && strcmp(argv[3], "--bench"))) {
        fputs("usage: verify CERTIFICATE_DIRECTORY BATCH_FILE [--bench]\n", stderr);
        return 2;
    }
    if (!__builtin_cpu_supports("avx2") || !__builtin_cpu_supports("avx512f")) {
        fputs("both AVX2 and AVX-512F are required\n", stderr);
        return 2;
    }
    if (!check_theorems(argv[1])) {
        fputs("rejected number theory table\n", stderr);
        return 1;
    }
    if (!check_algebra(argv[1])) {
        fputs("rejected algebra table\n", stderr);
        return 1;
    }
    if (!check_batch(argv[2], argc == 4)) {
        fputs("rejected batch\n", stderr);
        return 1;
    }
    puts("PASS number theory, scalar and SIMD counts, Gaussian and Hurwitz arithmetic, binary64, batch");
    return 0;
}
