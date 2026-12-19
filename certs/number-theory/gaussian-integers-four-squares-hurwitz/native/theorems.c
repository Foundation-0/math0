#include <stdint.h>
#include <stdio.h>

#include "check.h"

enum { PRIME_LIMIT = 2000, ROOT = 64 };

static int is_prime(int n)
{
    if (n < 2)
        return 0;
    for (int d = 2; d * d <= n; ++d)
        if (n % d == 0)
            return 0;
    return 1;
}

/* Bound each untrusted coordinate before doing arithmetic with it. */
static int witness(const int64_t *x, int length, int n)
{
    int sum = 0, previous = ROOT;
    for (int i = 0; i < length; ++i) {
        if (x[i] < 0 || x[i] > previous)
            return 0;
        previous = (int)x[i];
        sum += previous * previous;
    }
    return sum == n;
}

static int check_primes(const char *dir)
{
    FILE *f = open_table(dir, "primes.txt");
    if (!f)
        return 0;
    for (int p = 5; p <= PRIME_LIMIT; p += 4) {
        if (!is_prime(p))
            continue;
        int64_t row[4];
        int t = 1;
        while (t < p && (t * t + 1) % p != 0)
            ++t;
        if (t == p || !read_row(f, row, 4) || row[0] != p || row[1] != t ||
            !witness(row + 2, 2, p) || row[3] == 0) {
            fclose(f);
            return 0;
        }
        /* Cornacchia stops at the first remainder below sqrt(p). */
        int s = p;
        while (t * t > p) {
            int r = s % t;
            s = t;
            t = r;
        }
        if (row[2] != t) {
            fclose(f);
            return 0;
        }
    }
    return end_table(f);
}

static int check_residues(void)
{
    /* A nonzero denominator in a sum of two squares vanishing modulo
       p would give a square root of -1 by division in the prime field. */
    for (int p = 3; p <= LIMIT; p += 4) {
        if (!is_prime(p))
            continue;
        for (int t = 1; t < p; ++t)
            if ((t * t + 1) % p == 0)
                return 0;
    }

    /* Modulo 8 excludes 7, and divisibility by 4 forces all three
       coordinates even. These tests cover every possible residue triple. */
    for (int x = 0; x < 8; ++x)
        for (int y = 0; y < 8; ++y)
            for (int z = 0; z < 8; ++z) {
                int n = x * x + y * y + z * z;
                if (n % 8 == 7 || (n % 4 == 0 && (x | y | z) % 2))
                    return 0;
            }
    return 1;
}

static int two_squares(int n, const int64_t *row, int represented)
{
    for (int p = 3; p <= n; p += 4) {
        if (n % p != 0 || !is_prime(p))
            continue;
        int e = 0;
        for (int m = n; m % p == 0; m /= p)
            ++e;
        if (e % 2 == 1)
            return !represented && row[1] == -1 && row[2] == -1 &&
                   row[3] == p && row[4] == e;
    }
    return represented && witness(row + 1, 2, n) && row[3] == 0 && row[4] == 0;
}

static int three_squares(int n, const int64_t *row, int represented)
{
    int m = n, a = 0;
    while (m && m % 4 == 0) {
        m /= 4;
        ++a;
    }
    if (m % 8 == 7)
        return !represented && row[5] == -1 && row[6] == -1 && row[7] == -1 &&
               row[13] == a && row[14] == (m - 7) / 8;
    return represented && witness(row + 5, 3, n) &&
           row[13] == -1 && row[14] == -1;
}

static int jacobi(int n)
{
    if (n == 0)
        return 1;
    int sum = 0;
    for (int d = 1; d * d <= n; ++d) {
        if (n % d != 0)
            continue;
        int other = n / d;
        if (d % 4)
            sum += d;
        if (other != d && other % 4)
            sum += other;
    }
    return 8 * sum;
}

int check_theorems(const char *dir)
{
    if (!check_residues() || !check_primes(dir))
        return 0;
    FILE *f = open_table(dir, "squares.txt");
    if (!f)
        return 0;

    /* Append one signed coordinate at a time. Even the full box has
       only 129^4 points, so every partial count fits in 32 bits. */
    uint32_t count[5][LIMIT + 1] = {{1}};
    for (int k = 1; k <= 4; ++k)
        for (int x = -ROOT; x <= ROOT; ++x)
            for (int n = x * x; n <= LIMIT; ++n)
                count[k][n] += count[k - 1][n - x * x];

    if (!check_counts(count)) {
        fclose(f);
        return 0;
    }
    for (int n = 0; n <= LIMIT; ++n) {
        int64_t row[17];
        if (!read_row(f, row, 17) || row[0] != n ||
            !two_squares(n, row, count[2][n] != 0) ||
            !three_squares(n, row, count[3][n] != 0) ||
            !witness(row + 8, 4, n) ||
            row[15] != count[2][n] || row[16] != count[3][n] ||
            row[12] != count[4][n] || row[12] != jacobi(n)) {
            fclose(f);
            return 0;
        }
    }
    return end_table(f);
}
