/* Independent odd-order border enumeration. Compile with C11 and -lgmp. */
#include <gmp.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { N = 27, LIMIT = 3654, L_MAX = 2000000 };
_Static_assert(LONG_MAX == INT64_MAX, "64-bit long required");

/* One orbit of borders on a single block. cost=b*sum x^2-4*(sum x)^2,
   where b=d+4r. A block of size at most 26 has at most C(29,3) orbits. */
struct pattern {
    int cost, sum, kind, serial;
};
static struct pattern choices[N][LIMIT];
static int count[N];

static int n, d, k, size[N], b[N];
static long L, h, c[N], tail[N+1], budget;
static unsigned long total, squares;
static int inventory, high;
static const struct pattern *picked[N];
static mpz_t best, large, border, minor_det, threshold, value;

static void require(int ok) {
    if (!ok) {
        fputs("border arithmetic check failed\n", stderr);
        exit(EXIT_FAILURE);
    }
}

#include "high.h"

static int compare(const void *left, const void *right) {
    const struct pattern *a = left, *z = right;
    return a->cost != z->cost ? a->cost - z->cost : a->serial - z->serial;
}

/* List multisets by appending nondecreasing entries. */
static void patterns(int r, int left, int low, int sum, int norm, int kind) {
    if (!left) {
        int j = count[r]++;
        int cost = (d+4*r)*norm - 4*sum*sum;
        require(j < LIMIT && cost > 0);
        choices[r][j] = (struct pattern){cost, sum, kind, j};
        return;
    }
    for (int x = low; x*x < 3*n; x += 4) {
        int tag = x == -1 ? 1 : x == 3 ? 2 : 0;
        patterns(r, left-1, x, sum+x, norm+x*x, kind & tag);
    }
}

static long gcd(long a, long x) {
    while (x) {
        long r = a % x;
        a = x;
        x = r;
    }
    return a;
}

/* All sizes sum to at most 27. With the checked bound L<=2e6, the
   absolute weighted sum is at most 7L since b_i >= n+1. The two pieces
   of the scaled quadratic form are bounded by 26*49*L^2 and 24*49*L^2.
   Both fit into signed long even when added. */
static void extend(int i, int first, long cost, long weighted, int attached) {
    if (i == k) {
        /* attached=0 is an isolated singleton, attached=1 a single
           complete +3 block. Both are already block partitions. */
        if (attached < 2)
            return;
        long q = cost + d*weighted*weighted;
        if (q > budget)
            return;
        long den = d*L*h;
        mpz_mul_ui(value, minor_det, n*den - q);
        require(mpz_divisible_ui_p(value, den));
        mpz_divexact_ui(value, value, den);
        require(mpz_cmp(value, threshold) > 0 && total < ULONG_MAX);
        ++total;
        if (high) seed(picked);
        if (mpz_perfect_square_p(value)) {
            ++squares;
            if (inventory) {
                printf("%d ", n);
                for (int j = 0; j < k; ++j)
                    printf("%s%d", j ? "," : "", size[j]);
                gmp_printf(" %Zd\n", value);
            }
        }
        if (mpz_cmp(value, border) > 0)
            mpz_set(border, value);
        return;
    }
    int r = size[i];
    for (int j = first; j < count[r]; ++j) {
        const struct pattern *a = &choices[r][j];
        long next = cost + h*c[i]*a->cost;
        if (next + tail[i+1] > budget)
            break;
        int lo = i+1 < k && r == size[i+1] ? j : 0;
        int new_block = a->kind == 1 ? 0 : a->kind == 2 ? 1 : 2;
        picked[i] = a;
        extend(i+1, lo, next, weighted + c[i]*a->sum, attached + new_block);
    }
}

static void evaluate(int order, int scan) {
    L = 1;
    mpz_ui_pow_ui(minor_det, d, order-k);
    for (int i = 0; i < k; ++i) {
        b[i] = d+4*size[i];
        L *= b[i]/gcd(L, b[i]);
        require(L <= L_MAX);
        mpz_mul_ui(minor_det, minor_det, b[i]);
    }
    h = L;
    for (int i = 0; i < k; ++i) {
        c[i] = L/b[i];
        h -= size[i]*c[i];
    }
    require(h > 0);
    mpz_mul_ui(minor_det, minor_det, h);
    require(mpz_divisible_ui_p(minor_det, L));
    mpz_divexact_ui(minor_det, minor_det, L);

    if (!scan) {
        mpz_ptr record = order == n ? best : large;
        if (mpz_cmp(minor_det, record) > 0)
            mpz_set(record, minor_det);
        return;
    }

    /* Strict det extension > threshold iff d L h v^t M^-1 v <= budget.
       Drop the nonnegative rank-one square to prune partial assignments. */
    mpz_mul_ui(value, minor_det, n);
    if (mpz_cmp(value, threshold) <= 0)
        return;
    mpz_sub(value, value, threshold);
    mpz_mul_ui(value, value, d*L*h);
    mpz_sub_ui(value, value, 1);
    mpz_fdiv_q(value, value, minor_det);
    require(mpz_fits_slong_p(value));
    budget = mpz_get_si(value);
    require(budget >= 0 && budget < 3*d*L*h);

    tail[k] = 0;
    for (int i = k-1; i >= 0; --i)
        tail[i] = tail[i+1] + h*c[i]*choices[size[i]][0].cost;
    extend(0, 0, 0, 0, 0);
}

static void visit(int order, int remain, int upper, int scan) {
    if (!remain) {
        evaluate(order, scan);
        return;
    }
    for (int r = 1; r <= remain && r <= upper; ++r) {
        size[k++] = r;
        visit(order, remain-r, r, scan);
        --k;
    }
}

int main(int argc, char **argv) {
    inventory = argc == 2 && !strcmp(argv[1], "--squares");
    high = (argc == 2 || argc == 3) && !strcmp(argv[1], "--high");
    if (argc != 1 && !inventory && !high) {
        fputs("usage: border [--squares|--high [OUTFILE]]\n", stderr);
        return EXIT_FAILURE;
    }
    if (argc == 3) {
        square_file = fopen(argv[2], "wb");
        if (!square_file) {
            perror(argv[2]);
            return EXIT_FAILURE;
        }
    }
    mpz_inits(best, large, border, minor_det, threshold, value, NULL);
    for (n = 11; n <= N; n += 4) {
        d = n-3;
        mpz_set_ui(best, 0);
        mpz_set_ui(large, 0);
        mpz_set_ui(border, 0);
        total = squares = 0;
        /* -9 is excluded even at n=27 by the strict square cutoff. */
        for (int r = 1; r < n; ++r) {
            count[r] = 0;
            patterns(r, r, -5, 0, 0, 3);
            qsort(choices[r], count[r], sizeof(struct pattern), compare);
        }
        visit(n, n, n, 0);
        visit(n-1, n-1, n-1, 0);
        mpz_mul_ui(threshold, large, d);
        if (high) setup();
        visit(n-1, n-1, n-1, 1);
        if (high) closure();
        if (!inventory && !high)
            gmp_printf("%d %Zd %Zd %Zd %lu %lu\n", n, best, large, border, total, squares);
    }
    mpz_clears(best, large, border, minor_det, threshold, value, NULL);
    if (square_file && fclose(square_file) != 0) {
        perror(argv[2]);
        return EXIT_FAILURE;
    }
    return fflush(stdout) || ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
