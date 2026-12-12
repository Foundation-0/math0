#ifndef RAMCERT_SIGNING_H
#define RAMCERT_SIGNING_H

#include <string.h>
#include "polynomial.h"

/* Exhaustive verification for connected bases of cycle rank at most ten.
 * The caller supplies validated, lexicographically ordered edges and the
 * integer-stream checker expect(). */
enum { SIGN_N = 14, SIGN_M = 21, SIGN_RANK = 10, SIGN_LEAVES = 1 << SIGN_RANK };

/* Enumerate matchings as increasing lists of pairwise disjoint edges.
 * Each partial list contributes exactly once, including the empty one. */
static void sign_matchings(int m, const int *u, const int *v, int first,
                           unsigned used, int size, Z *mu)
{
    mu[2 * size] = add(mu[2 * size], size % 2 ? -1 : 1);
    for (int e = first; e < m; ++e) {
        unsigned ends = (1u << u[e]) | (1u << v[e]);
        if (!(used & ends))
            sign_matchings(m, u, v, e + 1, used | ends, size + 1, mu);
    }
}

/* Sparse signed walk counts give the power sums.  Newton identities
 * recover the polynomial, checking divisibility at every degree. */
static void sign_polynomial(int n, int m, const int *u, const int *v,
                            int mask, Z *p)
{
    Z power[2][SIGN_N][SIGN_N] = {0};
    Z traces[SIGN_N + 1] = {0};
    for (int i = 0; i < n; ++i)
        power[0][i][i] = 1;
    p[0] = 1;
    for (int k = 1; k <= n; ++k) {
        Z (*prev)[SIGN_N] = power[(k - 1) % 2];
        Z (*next)[SIGN_N] = power[k % 2];
        memset(next, 0, sizeof power[0]);
        for (int e = 0; e < m; ++e) {
            int a = u[e], b = v[e];
            for (int j = 0; j < n; ++j) {
                if (mask & (1 << e)) {
                    next[a][j] = sub(next[a][j], prev[b][j]);
                    next[b][j] = sub(next[b][j], prev[a][j]);
                } else {
                    next[a][j] = add(next[a][j], prev[b][j]);
                    next[b][j] = add(next[b][j], prev[a][j]);
                }
            }
        }
        for (int i = 0; i < n; ++i)
            traces[k] = add(traces[k], next[i][i]);
        Z sum = 0;
        for (int j = 1; j <= k; ++j)
            sum = sub(sum, mul(traces[j], p[k - j]));
        if (sum % k)
            die();
        p[k] = sum / k;
    }
}

static int sign_find(const int *forest, int vertex)
{
    while (vertex != forest[vertex])
        vertex = forest[vertex];
    return vertex;
}

/* Prefixes retain their least significant chord bits.  Level of width w
 * occupies [w, 2w), with children of prefix i at 2w+i and 3w+i. */
static int check_signing(int n, int d, int m, int *u, int *v)
{
    if (n < 4 || n > SIGN_N || d < 3 || d >= n ||
        m < 1 || m > SIGN_M || 2 * m != n * d)
        die();

    int forest[SIGN_N], chord[SIGN_RANK], rank = 0;
    for (int i = 0; i < n; ++i)
        forest[i] = i;
    for (int e = 0; e < m; ++e) {
        if (u[e] < 0 || v[e] >= n || u[e] >= v[e])
            die();
        int a = sign_find(forest, u[e]), b = sign_find(forest, v[e]);
        if (a != b) {
            forest[a] = b;
        } else {
            if (rank == SIGN_RANK)
                die();
            chord[rank++] = e;
        }
    }
    if (rank != m - n + 1)
        die();

    /* Every switching orbit has exactly one representative with the tree
     * positive.  Its cardinality is 2^(n-1), since global reversal acts
     * trivially on edges and the graph is connected. */
    int count = 1 << rank, weight = 1 << (n - 1);
    int mask[SIGN_LEAVES], safe[2 * SIGN_LEAVES];
    Z tree[2 * SIGN_LEAVES][SIGN_N + 1];
    int upper = 0, both = 0;
    for (int i = 0; i < count; ++i) {
        mask[i] = 0;
        for (int j = 0; j < rank; ++j)
            if (i & (1 << j))
                mask[i] |= 1 << chord[j];
        Z *p = tree[count + i];
        sign_polynomial(n, m, u, v, mask[i], p);
        Bounds b = bounds(p, n, d);
        int pass = !b.below && !b.above;
        if (jury(p, n, d) != pass)
            die();
        upper += !b.above;
        both += pass;
        safe[count + i] = pass;
    }

    /* Each characteristic coefficient is an integral multilinear polynomial
     * in signs after reducing s_e^2 = 1.  Averaging a free sign deletes its
     * odd terms, so every conditional mean is integral. */
    for (int w = count / 2; w; w /= 2) {
        for (int i = 0; i < w; ++i) {
            Z *p = tree[w + i];
            for (int k = 0; k <= n; ++k) {
                Z sum = add(tree[2*w + i][k], tree[3*w + i][k]);
                if (sum % 2)
                    die();
                p[k] = sum / 2;
            }
            safe[w + i] = !bounds(p, n, d).above;
        }
    }

    Z mu[SIGN_N + 1] = {0};
    sign_matchings(m, u, v, 0, 0, 0, mu);
    for (int k = 0; k <= n; ++k)
        if (mu[k] != tree[1][k])
            die();
    if (bounds(mu, n, d).below || !safe[1] || !jury(mu, n, d))
        die();

    /* Chord order preserves integer order when expanded to edge masks.
     * Require the first two-sided leaf with an upper-safe prefix path. */
    int chosen = -1;
    for (int i = 0; i < count; ++i) {
        int w = count;
        while (w && safe[w + i % w])
            w /= 2;
        if (!w) {
            chosen = i;
            break;
        }
    }
    if (chosen < 0)
        die();

    expect(mul(count, weight));
    expect(mul(upper, weight));
    expect(mul(both, weight));
    expect(mask[chosen]);
    for (int k = 0; k <= n; ++k)
        expect(mu[k]);
    Z *signed_poly = tree[count + chosen];
    for (int k = 0; k <= n; ++k)
        expect(signed_poly[k]);
    Bounds b = bounds(signed_poly, n, d);
    expect(b.below);
    expect(b.left);
    expect(b.right);
    expect(b.above);
    for (int w = 1; w <= count; w *= 2)
        for (int k = 0; k <= n; ++k)
            expect(tree[w + chosen % w][k]);
    return mask[chosen];
}

#endif
