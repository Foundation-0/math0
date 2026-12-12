#include "engine.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

const Kernels *const paths[PATHS] = {&scalar, &avx2, &avx512};
const char *const names[PATHS] = {"scalar", "AVX2", "AVX-512F"};

_Noreturn void fail(const char *message)
{
    fprintf(stderr, "error: %s\n", message);
    exit(EXIT_FAILURE);
}

static uint64_t reference[MAX_WORDS], result[MAX_WORDS];

static void compare(size_t path, const char *test, const uint64_t *expected, size_t words)
{
    for (size_t i = 0; i < words; ++i) {
        if (result[i] != expected[i] || (path && result[i] != reference[i])) {
            fprintf(stderr, "%s %s differs at word %zu\n", names[path], test, i);
            fail("arithmetic disagreement");
        }
    }
    if (!path)
        memcpy(reference, result, words * sizeof *result);
}

static size_t check_matrices(const Corpus *d)
{
    static uint64_t identity[MAX_WORDS];
    size_t stirling_rows = 0, incidence_rows = 0, words = 0;
    for (size_t i = 0; i < PAIRS; ++i) {
        const Pair *pair = &d->pairs[i];
        size_t n = pair->n, stride = pair->stride;
        memset(identity, 0, n * stride * sizeof *identity);
        for (size_t j = 0; j < n; ++j)
            identity[j * stride + j] = 1;
        if (i < STIRLING_PAIRS)
            stirling_rows += 2 * n;
        else if (i < INVERSE_PAIRS)
            incidence_rows += 2 * n;
        for (size_t rev = 0; rev < 2; ++rev) {
            const uint64_t *a = rev ? pair->right : pair->left;
            const uint64_t *b = rev ? pair->left : pair->right;
            const uint64_t *expected = i == INVERSE_PAIRS ? d->dense[rev] : identity;
            for (size_t k = 0; k < PATHS; ++k) {
                memset(result, 0xff, n * stride * sizeof *result);
                paths[k]->triangle(n, stride, a, b, result);
                compare(k, "matrix", expected, n * stride);
            }
            words += n * stride;
        }
    }
    printf("Matrix rows: %zu Stirling, %zu incidence, 66 dense\n", stirling_rows, incidence_rows);
    return words;
}

static void check_all(const Corpus *d)
{
    size_t words = check_matrices(d);
    for (size_t k = 0; k < PATHS; ++k) {
        memset(result, 0xff, TOUCHARD * sizeof *result);
        paths[k]->touchard(TOUCHARD, d->lhs, d->b0, d->b1, d->p, result);
        compare(k, "Touchard", d->residues, TOUCHARD);
    }
    for (size_t k = 0; k < PATHS; ++k) {
        memset(result, 0xff, HARPER * sizeof *result);
        paths[k]->harper(HARPER, d->left, d->centre, d->right, result);
        compare(k, "Harper", d->signs, HARPER);
    }
    printf("Residues: %d Bell, %d boundary. Inequalities: %d\n",
           MODULI * BELL_ROWS, BELL_ROWS, HARPER);
    printf("Scalar, AVX2, AVX-512F and oracle: %zu words per path, 0 differing bits\n",
           words + TOUCHARD + HARPER);
}

/* Keep the expected results fixed. Each injected fault changes a specified
   entry, so a discrepancy elsewhere cannot count as detection. */
static size_t mutate(const Kernels *k, Corpus *d)
{
    size_t killed = 0;
    for (size_t i = 0; i < INVERSE_PAIRS; ++i) {
        Pair *pair = &d->pairs[i];
        size_t last = (pair->n - 1) * pair->stride;
        for (size_t rev = 0; rev < 2; ++rev) {
            uint64_t *a = rev ? pair->right : pair->left;
            uint64_t *b = rev ? pair->left : pair->right;
            for (size_t side = 0; side < 2; ++side) {
                uint64_t *cell = (side ? b : a) + last;
                uint64_t original = *cell;
                *cell = (original + 1) % MODULUS;
                result[last] = UINT64_MAX;
                k->triangle(pair->n, pair->stride, a, b, result);
                *cell = original;
                if (result[last] != (uint64_t)(pair->n == 1) + 1)
                    fail("undetected matrix mutation");
                ++killed;
            }
        }
    }
    uint64_t *inputs[] = {d->lhs, d->b0, d->b1};
    for (size_t m = 0; m < MODULI; ++m) {
        size_t i = m * BELL_ROWS + 1;
        for (size_t j = 0; j < 3; ++j) {
            uint64_t original = inputs[j][i];
            inputs[j][i] = (original + 1) % d->p[i];
            result[i] = UINT64_MAX;
            k->touchard(TOUCHARD, d->lhs, d->b0, d->b1, d->p, result);
            inputs[j][i] = original;
            uint64_t delta = j == 0 ? 1 : d->p[i] - 1;
            if (result[i] != (d->residues[i] + delta) % d->p[i])
                fail("undetected Touchard mutation");
            ++killed;
        }
    }
    for (size_t i = 0; i < MARGINS + VALLEYS; ++i) {
        uint64_t saved[3];
        for (size_t j = 0; j < 3; ++j) {
            saved[j] = d->centre[j * HARPER + i];
            d->centre[j * HARPER + i] = d->signs[i] ? 0 : (UINT64_C(1) << 30) - 1;
        }
        result[i] = UINT64_MAX;
        k->harper(HARPER, d->left, d->centre, d->right, result);
        for (size_t j = 0; j < 3; ++j)
            d->centre[j * HARPER + i] = saved[j];
        if (result[i] != 1 - d->signs[i])
            fail("undetected Harper mutation");
        ++killed;
    }
    return killed;
}

int main(int argc, char **argv)
{
    static Corpus data;
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--bench")))
        fail("expected no option or --bench");
    if (!__builtin_cpu_supports("avx2") || !__builtin_cpu_supports("avx512f"))
        fail("the full comparison requires both AVX2 and AVX-512F");
    read_corpus(&data);
    check_all(&data);
    if (argc == 2) {
        benchmark(&data);
    } else {
        size_t expected = 4 * INVERSE_PAIRS + 3 * MODULI + MARGINS + VALLEYS;
        for (size_t i = 0; i < PATHS; ++i) {
            size_t killed = mutate(paths[i], &data);
            if (killed != expected)
                fail("incomplete mutation suite");
            printf("%s input mutations killed: %zu/%zu\n", names[i], killed, expected);
        }
    }
    release_corpus(&data);
    return EXIT_SUCCESS;
}
