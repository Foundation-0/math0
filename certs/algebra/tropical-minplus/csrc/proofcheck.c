/* Standalone graph proof checker. The driver clears denominators by one
 * positive factor per graph. With |inputs| <= 10^12, n <= 64 and at most
 * 256 normalized steps, every intermediate fits comfortably in int64_t.
 * A dot denotes a missing arc, distance or predecessor. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { N = 64, POWER = 256, STAR = 1, NEGATIVE, KARP, EIGEN };
typedef int64_t cost;
typedef cost matrix[N][N];
#define NONE INT64_MAX
#define LIMIT INT64_C(1000000000000)

static matrix w;
static int n;

static void check(int condition)
{
    if (!condition) {
        fputs("invalid graph proof\n", stderr);
        exit(EXIT_FAILURE);
    }
}

/* A bounded integer parser avoids out-of-range scanf conversions. */
static cost read_entry(void)
{
    int c;
    do {
        c = getchar();
    } while (c == ' ' || c == '\n');
    if (c == '.') {
        c = getchar();
        check(c == ' ' || c == '\n');
        return NONE;
    }
    int negative = c == '-';
    if (negative)
        c = getchar();
    check(c >= '0' && c <= '9');
    cost x = 0;
    while (c >= '0' && c <= '9') {
        x = 10 * x + c - '0';
        check(x <= LIMIT);
        c = getchar();
    }
    check(c == ' ' || c == '\n');
    return negative ? -x : x;
}

static cost finite_entry(void)
{
    cost x = read_entry();
    check(x != NONE);
    return x;
}

static int index_in(int lo, int hi)
{
    cost x = finite_entry();
    check(lo <= x && x <= hi);
    return (int)x;
}

static void tree(const cost *label, int source)
{
    int parent[N];
    for (int v = 0; v < n; ++v) {
        cost p = read_entry();
        if (source < 0)
            check(label[v] <= 0);
        if (source == v)
            check(label[v] == 0);
        if (label[v] == NONE || (source < 0 ? label[v] == 0 : source == v)) {
            check(p == NONE);
            parent[v] = -1;
        } else {
            check(0 <= p && p < n);
            check(w[p][v] != NONE && label[p] != NONE && label[p] + w[p][v] == label[v]);
            parent[v] = (int)p;
        }
    }
    for (int u = 0; u < n; ++u) {
        int p = u;
        for (int i = 0; p >= 0 && i < n; ++i)
            p = parent[p];
        check(p < 0);
        for (int v = 0; v < n; ++v)
            if (label[u] != NONE && w[u][v] != NONE)
                check(label[v] <= label[u] + w[u][v]);
    }
}

static void star(void)
{
    cost pi[N];
    matrix d;
    for (int v = 0; v < n; ++v)
        pi[v] = finite_entry();
    tree(pi, -1);
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v)
            d[u][v] = read_entry();
        tree(d[u], u);
    }
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v) {
            cost best = u == v ? 0 : NONE;
            for (int k = 0; k < n; ++k)
                if (w[u][k] != NONE && d[k][v] != NONE && w[u][k] + d[k][v] < best)
                    best = w[u][k] + d[k][v];
            check(best == d[u][v]);
        }
}

static void karp(cost mean)
{
    cost dp[N+1][N], pi[N];
    for (int v = 0; v < n; ++v)
        pi[v] = finite_entry();
    for (int k = 0; k <= n; ++k)
        for (int v = 0; v < n; ++v) {
            cost best = k == 0 ? 0 : NONE;
            if (k)
                for (int u = 0; u < n; ++u)
                    if (w[u][v] != NONE && dp[k-1][u] != NONE &&
                        dp[k-1][u] + w[u][v] < best)
                        best = dp[k-1][u] + w[u][v];
            dp[k][v] = read_entry();
            check(dp[k][v] == best);
        }
    int attained = 0;
    for (int v = 0; v < n; ++v) {
        for (int u = 0; u < n; ++u)
            if (w[u][v] != NONE)
                check(w[u][v] - mean + pi[u] - pi[v] >= 0);
        cost best = 0;
        for (int k = 1; k < n; ++k)
            if (dp[k][v] != NONE && dp[k][v] - k * mean < best)
                best = dp[k][v] - k * mean;
        check(best == pi[v]);
        /* max_k (d_n - d_k)/(n-k) >= mean iff d_n - n*mean
         * >= min_k (d_k - k*mean). Equality must hold somewhere. */
        if (dp[n][v] != NONE) {
            cost endpoint = dp[n][v] - n * mean;
            check(endpoint >= best);
            attained |= endpoint == best;
        }
    }
    check(attained);
}

static int equal(matrix a, matrix b)
{
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            if (a[u][v] != b[u][v])
                return 0;
    return 1;
}

static void eigen(cost value, int root)
{
    cost x[N] = {0};
    int reached[N] = {0};
    for (int u = 0; u < n; ++u)
        x[u] = finite_entry();
    check(x[root] == 0);
    reached[root] = 1;
    for (int i = 0; i < n; ++i)
        for (int u = 0; u < n; ++u) {
            cost best = INT64_MIN;
            for (int v = 0; v < n; ++v) {
                if (w[u][v] == NONE)
                    continue;
                cost candidate = w[u][v] + x[v];
                if (best < candidate)
                    best = candidate;
                if (candidate == x[u] + value && reached[v])
                    reached[u] = 1;
            }
            check(best == x[u] + value);
        }
    for (int u = 0; u < n; ++u)
        check(reached[u]);

    int t = index_in(0, POWER - 1);
    int p = index_in(1, POWER - t);
    static matrix a, next, anchor, previous;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            a[i][j] = i == j ? 0 : NONE;
    for (int step = 0; step <= t+p; ++step) {
        if (step == t-1)
            memcpy(previous, a, sizeof a);
        if (step == t)
            memcpy(anchor, a, sizeof a);
        if (t && step == t+p-1)
            check(!equal(previous, a));
        if (step > t)
            check(equal(anchor, a) == (step == t+p));
        if (step == t+p)
            break;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                cost best = NONE;
                for (int k = 0; k < n; ++k) {
                    if (a[i][k] == NONE || w[k][j] == NONE)
                        continue;
                    cost cand = a[i][k] + w[k][j] - value;
                    if (best == NONE || cand > best)
                        best = cand;
                }
                next[i][j] = best;
            }
        memcpy(a, next, sizeof a);
    }
}

int main(void)
{
    int kind = index_in(STAR, EIGEN);
    n = index_in(1, N);
    for (int u = 0; u < n; ++u)
        for (int v = 0; v < n; ++v)
            w[u][v] = read_entry();
    if (kind == STAR) {
        star();
    } else {
        int length = index_in(1, n);
        int root = index_in(0, n-1);
        int u = root, seen[N] = {0};
        cost total = 0;
        for (int i = 0; i < length; ++i) {
            int v = index_in(0, n-1);
            check(!seen[u] && w[u][v] != NONE);
            seen[u] = 1;
            total += w[u][v];
            u = v;
        }
        check(u == root);
        cost claim = finite_entry();
        if (kind == NEGATIVE) {
            check(total == claim && total < 0);
        } else {
            check(total == length * claim);
            if (kind == KARP)
                karp(claim);
            else
                eigen(claim, root);
        }
    }
    check(getchar() == EOF && !ferror(stdin));
    return EXIT_SUCCESS;
}
