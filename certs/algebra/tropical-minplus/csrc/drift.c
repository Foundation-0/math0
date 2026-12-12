/* Replay a max-affine classification with ordinary binary32 arithmetic.
 * Arguments: dimension, point, then rows of coefficients ending in a bias.
 * Use exact hexadecimal dyadics so strtof rounds directly to binary32.
 * Print the first maximizing index followed by the exact rounded scores. */
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#if FLT_RADIX != 2 || FLT_MANT_DIG != 24 || FLT_MIN_EXP != -125 || FLT_MAX_EXP != 128
#error "Binary32 float required"
#endif

enum { MAX_DIM = 16, MAX_ROWS = 64 };

static float read_number(const char *s)
{
    char *end;
    float x = strtof(s, &end);
    if (end == s || *end || !isfinite(x)) {
        fputs("expected a finite number\n", stderr);
        exit(EXIT_FAILURE);
    }
    return x;
}

int main(int argc, char **argv)
{
    if (argc < 3 || FLT_ROUNDS != 1)
        return EXIT_FAILURE;
    char *end;
    long size = strtol(argv[1], &end, 10);
    if (*end || size < 1 || size > MAX_DIM)
        return EXIT_FAILURE;
    int d = (int)size;
    int count = argc - 2 - d;
    int n = count / (d + 1);
    if (count % (d + 1) || n < 2 || n > MAX_ROWS)
        return EXIT_FAILURE;

    float x[MAX_DIM], scores[MAX_ROWS];
    int next = 2, winner = 0;
    for (int j = 0; j < d; ++j)
        x[j] = read_number(argv[next++]);
    for (int i = 0; i < n; ++i) {
        /* Volatile stores force separate rounding of products and sums. */
        volatile float sum = 0;
        for (int j = 0; j < d; ++j) {
            volatile float term = read_number(argv[next++]) * x[j];
            sum = sum + term;
        }
        sum = sum + read_number(argv[next++]);
        if (!isfinite(sum))
            return EXIT_FAILURE;
        scores[i] = sum;
        if (scores[i] > scores[winner])
            winner = i;
    }
    printf("%d", winner);
    for (int i = 0; i < n; ++i)
        printf(" %a", (double)scores[i]);
    putchar('\n');
    return EXIT_SUCCESS;
}
