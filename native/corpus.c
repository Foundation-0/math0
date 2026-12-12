#include "engine.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void read_words(uint64_t *dest, size_t count)
{
    if (fread(dest, sizeof *dest, count, stdin) != count)
        fail("short corpus");
}

static void read_triangle(uint64_t *dest, size_t n, size_t stride)
{
    read_words(dest, n * stride);
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < stride; ++j) {
            uint64_t x = dest[i * stride + j];
            if (x >= MODULUS || (j > i && x != 0))
                fail("invalid triangular residue or padding");
        }
    }
}

static void read_pair(Pair *pair, size_t n)
{
    size_t stride = (n + 7) / 8 * 8;
    if (n * stride > MAX_WORDS)
        fail("matrix too large");
    pair->n = n;
    pair->stride = stride;
    pair->left = malloc(2 * n * stride * sizeof(uint64_t));
    if (!pair->left)
        fail("could not allocate a matrix pair");
    pair->right = pair->left + n * stride;
    read_triangle(pair->left, n, stride);
    read_triangle(pair->right, n, stride);
}

void read_corpus(Corpus *d)
{
    static const size_t sizes[LATTICES] = {1, 2, 5, 15, 52, 203, 2, 4, 8, 16, 32, 64};
    static const uint64_t moduli[MODULI] = {2, 3, 5, 7, 11, 13, 4, 6, 9};
    char magic[8];
    if (fread(magic, 1, sizeof magic, stdin) != sizeof magic || memcmp(magic, "SBICv001", 8))
        fail("bad corpus header");

    for (size_t i = 0; i < STIRLING_PAIRS; ++i)
        read_pair(&d->pairs[i], 26);
    for (size_t i = 0; i < LATTICES; ++i)
        for (size_t j = 0; j < VARIANTS; ++j)
            read_pair(&d->pairs[STIRLING_PAIRS + i * VARIANTS + j], sizes[i]);
    read_pair(&d->pairs[INVERSE_PAIRS], 33);
    for (size_t i = 0; i < 2; ++i)
        read_triangle(d->dense[i], 33, 40);

    read_words(d->lhs, TOUCHARD);
    read_words(d->b0, TOUCHARD);
    read_words(d->b1, TOUCHARD);
    read_words(d->p, TOUCHARD);
    read_words(d->residues, TOUCHARD);
    for (size_t i = 0; i < TOUCHARD; ++i) {
        uint64_t p = d->p[i];
        if (p < 2 || p > MODULUS || d->lhs[i] >= p || d->b0[i] >= p ||
            d->b1[i] >= p || d->residues[i] >= p)
            fail("invalid Touchard operand");
        if (i < MODULI * BELL_ROWS && p != moduli[i / BELL_ROWS])
            fail("wrong Bell modulus");
        if (i < 6 * BELL_ROWS && d->residues[i] != 0)
            fail("prime congruence failed");
        if (i >= 6 * BELL_ROWS && i < MODULI * BELL_ROWS &&
            i % BELL_ROWS == 1 && d->residues[i] == 0)
            fail("missing composite counterexample");
    }

    read_words(d->left, 3 * HARPER);
    read_words(d->centre, 3 * HARPER);
    read_words(d->right, 3 * HARPER);
    read_words(d->signs, HARPER);
    for (size_t i = 0; i < 3 * HARPER; ++i)
        if ((d->left[i] | d->centre[i] | d->right[i]) >> 30)
            fail("invalid base-2^30 digit");
    for (size_t i = 0; i < HARPER; ++i)
        if (d->signs[i] > 1 || (i < MARGINS + VALLEYS && d->signs[i] != (i < MARGINS)))
            fail("wrong strict inequality");
    if (fgetc(stdin) != EOF || ferror(stdin))
        fail("unexpected trailing data or read error");
}

void release_corpus(Corpus *d)
{
    for (size_t i = 0; i < PAIRS; ++i)
        free(d->pairs[i].left);
}
