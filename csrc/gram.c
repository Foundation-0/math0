/*
 * Exact Gram verification with bounded decimal inputs. For p_i = A_i/D_i,
 * moments m/M and norms h/V, check every coefficient contraction
 *
 *   V sum_{j,k} A_i[j] A_l[k] m[j+k] - [i=l] h[i] M D_i^2.
 *
 * Each summand has four factors of magnitude < 10^48. The absolute
 * residual is < (14*14 + 1) 10^192. The product of the distinct primes
 * exceeds 10^216, so simultaneous zero residues prove integer equality.
 * No division modulo a prime is needed, even if a denominator vanishes
 * there. The caller is responsible for binding inputs to the desired
 * family and measure.
 */
#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { CASES = 9, ROWS = 14, MODULI = 27, DIGITS = 48 };

typedef struct {
    uint32_t r[MODULI];
} Integer;

typedef struct {
    Integer mass_den, moments[2 * ROWS - 1];
    Integer norm_den, norms[ROWS];
    Integer den[ROWS], a[ROWS][ROWS];
} System;

static uint32_t primes[MODULI];
static unsigned token;

static int prime_table(void)
{
    int count = 0;
    for (uint32_t p = 100000001; p < 101000000; p += 2) {
        uint32_t d = 3;
        while (d * d <= p && p % d)
            d += 2;
        if (d * d > p) {
            primes[count++] = p;
            if (count == MODULI)
                return 1;
        }
    }
    return 0;
}

static int nonspace(void)
{
    int c;
    do {
        c = getchar();
    } while (isspace(c));
    return c;
}

/* Accept canonical decimal integers only. A token cannot cross an EOF. */
static int read_integer(Integer *v, int positive)
{
    ++token;
    int c = nonspace();
    int negative = c == '-';
    if (negative)
        c = getchar();
    if (!isdigit(c) || (positive && (negative || c == '0')) ||
        (negative && c == '0'))
        return 0;
    int zero = c == '0';
    unsigned char digits[DIGITS];
    int length = 0;
    do {
        if (length == DIGITS || (zero && length))
            return 0;
        digits[length++] = (unsigned char)(c - '0');
        c = getchar();
    } while (isdigit(c));
    if (c != EOF && !isspace(c))
        return 0;
    for (int i = 0; i < MODULI; ++i) {
        uint32_t p = primes[i], r = 0;
        for (int j = 0; j < length; ++j)
            r = (10 * r + digits[j]) % p;
        v->r[i] = negative && r ? p - r : r;
    }
    return 1;
}

static int read_system(System *s)
{
    if (!read_integer(&s->mass_den, 1))
        return 0;
    for (int i = 0; i < 2 * ROWS - 1; ++i)
        if (!read_integer(&s->moments[i], 0))
            return 0;
    if (!read_integer(&s->norm_den, 1))
        return 0;
    for (int i = 0; i < ROWS; ++i)
        if (!read_integer(&s->norms[i], 1))
            return 0;
    for (int i = 0; i < ROWS; ++i) {
        if (!read_integer(&s->den[i], 1))
            return 0;
        for (int j = 0; j <= i; ++j)
            if (!read_integer(&s->a[i][j], 0))
                return 0;
    }
    return 1;
}

static uint32_t mul(uint32_t a, uint32_t b, uint32_t p)
{
    return (uint32_t)(((uint64_t)a * b) % p);
}

static int verify(const System *s, int number)
{
    for (int r = 0; r < MODULI; ++r) {
        uint32_t p = primes[r];
        for (int i = 0; i < ROWS; ++i) {
            uint32_t norm = mul(s->norms[i].r[r], s->mass_den.r[r], p);
            uint32_t scale = s->den[i].r[r];
            uint32_t diagonal = mul(norm, mul(scale, scale, p), p);
            for (int l = 0; l < ROWS; ++l) {
                uint32_t sum = 0;
                for (int j = 0; j <= i; ++j) {
                    for (int k = 0; k <= l; ++k) {
                        uint32_t product = mul(s->a[i][j].r[r], s->a[l][k].r[r], p);
                        sum += mul(product, s->moments[j + k].r[r], p);
                        if (sum >= p)
                            sum -= p;
                    }
                }
                if (mul(sum, s->norm_den.r[r], p) != (i == l ? diagonal : 0)) {
                    fprintf(stderr, "Gram mismatch in case %d at degrees %d and %d"
                            " modulo %lu\n", number, i, l, (unsigned long)p);
                    return 0;
                }
            }
        }
    }
    return 1;
}

int main(void)
{
    if (!prime_table()) {
        fputs("failed to construct prime table\n", stderr);
        return EXIT_FAILURE;
    }
    for (int number = 1; number <= CASES; ++number) {
        System s;
        if (!read_system(&s)) {
            fprintf(stderr, "invalid token %u in case %d\n", token, number);
            return EXIT_FAILURE;
        }
        if (!verify(&s, number))
            return EXIT_FAILURE;
    }
    if (nonspace() != EOF || ferror(stdin)) {
        fputs("unexpected trailing data or read error\n", stderr);
        return EXIT_FAILURE;
    }
    printf("Native Gram checks passed, %d cases, %d entries, %d primes\n",
           CASES, CASES * ROWS * ROWS, MODULI);
    return EXIT_SUCCESS;
}
