/* Exhaustive tensor evaluation instead of symbolic polynomial expansion.
 * Both base spaces have size at most 27. Power counts fit in signed int:
 * the largest unscaled count or Cartesian power is at most 5^12,
 * and even three times that is below 2^31. */
#include <stdbool.h>
#include <limits.h>
#include <stdint.h>

_Static_assert(INT_MAX >= 732421875, "slice counts need 32-bit int");
enum { SLICE_Q = 27 };

static int slice_budget(const Node *obj, int p, int n, int rank, int t[3])
{
    const Node *thresholds = get(obj, "thresholds");
    const Node *counts = get(obj, "counts");
    require(len(thresholds) == 3 && len(counts) == 3, "slice dimensions");
    /* Accumulate coefficients of (1 + u + ... + u^(p-1))^n in descending
     * degree. Each summand with smaller index still has its previous value. */
    int ways[49] = {1};
    for (int i = 1; i <= n; ++i) {
        for (int j = (p - 1) * i; j >= 1; --j) {
            for (int k = 1; k < p && k <= j; ++k)
                ways[j] += ways[j-k];
        }
    }
    int bound = 0;
    for (int i = 0; i < 3; ++i) {
        t[i] = ((p - 1) * n - i) / 3;
        number(at(thresholds, i), t[i], t[i]);
        int count = 0;
        for (int d = 0; d <= t[i]; ++d)
            count += ways[d];
        number(at(counts, i), count, count);
        bound += count;
        if (i == 0)
            number(get(obj, "eg_bound"), 3 * count, 3 * count);
    }
    number(get(obj, "bound"), bound, bound);
    number(get(obj, "rank"), rank, rank);
    require(rank <= bound, "slice rank exceeds bound");
    return bound;
}

static int slice_points(const Node *points, int p, int n, int q, bool member[SLICE_Q])
{
    int size = len(points);
    require(1 <= size && size <= q, "slice point count");
    int prev = -1;
    for (int i = 0; i < size; ++i) {
        const Node *point = at(points, i);
        require(len(point) == n, "slice point dimension");
        int lex = 0, code = 0, place = 1;
        for (int j = 0; j < n; ++j) {
            int x = number(at(point, j), 0, p - 1);
            lex = lex * p + x;
            code += x * place;
            place *= p;
        }
        require(lex > prev, "slice point order");
        member[code] = true;
        prev = lex;
    }
    return size;
}

/* Digits of e and v are exponents and point coordinates, respectively. */
static int slice_eval(int e, int v, int p)
{
    int value = 1;
    for (; e; e /= p, v /= p)
        for (int i = 0; i < e % p; ++i)
            value = value * (v % p) % p;
    return value;
}

static bool slice_ap(int x, int y, int z, int p)
{
    for (; x || y || z; x /= p, y /= p, z /= p)
        if (((x % p) - 2 * (y % p) + (z % p)) % p != 0)
            return false;
    return true;
}

static void slice_factorization(const Node *groups, int p, int q, int t[3],
                                const bool member[SLICE_Q])
{
    uint8_t mon[SLICE_Q][SLICE_Q], tensor[SLICE_Q][SLICE_Q][SLICE_Q] = {{{0}}};
    int degree[SLICE_Q] = {0};
    for (int e = 0; e < q; ++e) {
        for (int d = e; d; d /= p)
            degree[e] += d % p;
        for (int v = 0; v < q; ++v)
            mon[e][v] = (uint8_t)slice_eval(e, v, p);
    }
    int prev = -1;
    for (int i = 0; i < len(groups); ++i) {
        const Node *group = at(groups, i);
        require(len(group) == 3, "slice format");
        int axis = number(at(group, 0), 0, 2);
        int code = number(at(group, 1), 0, q - 1);
        require(axis*q + code > prev && degree[code] <= t[axis], "slice key");
        prev = axis*q + code;

        /* Within a slice the remaining axes occur in increasing order.
         * All axes preceding the distinguished one must exceed their cut. */
        const Node *terms = at(group, 2);
        require(len(terms) >= 1 && len(terms) <= q*q, "slice term count");
        uint8_t pair[SLICE_Q][SLICE_Q] = {{0}};
        int last = -1;
        for (int j = 0; j < len(terms); ++j) {
            const Node *term = at(terms, j);
            require(len(term) == 3, "slice term arity");
            int a = number(at(term, 0), 0, q - 1);
            int b = number(at(term, 1), 0, q - 1);
            int c = number(at(term, 2), 1, p - 1);
            require(a*q + b > last, "slice term order");
            last = a*q + b;
            require(axis == 0 || degree[a] > t[0], "slice assignment x");
            require(axis != 2 || degree[b] > t[1], "slice assignment y");
            for (int u = 0; u < q; ++u)
                for (int v = 0; v < q; ++v)
                    pair[u][v] = (uint8_t)((pair[u][v] + c*mon[a][u]*mon[b][v]) % p);
        }
        for (int x = 0; x < q; ++x)
            for (int y = 0; y < q; ++y)
                for (int z = 0; z < q; ++z) {
                    int w = axis == 0 ? x : (axis == 1 ? y : z);
                    int val = mon[code][w] * pair[axis == 0 ? y : x][axis == 2 ? y : z];
                    tensor[x][y][z] = (uint8_t)((tensor[x][y][z] + val) % p);
                }
    }
    for (int x = 0; x < q; ++x)
        for (int y = 0; y < q; ++y)
            for (int z = 0; z < q; ++z) {
                int value = tensor[x][y][z];
                require(value == slice_ap(x, y, z, p), "slice tensor mismatch");
                if (member[x] && member[y] && member[z])
                    require(value == (x == y && y == z), "slice nondiagonal restriction");
            }
}

static void verify_slice(const Node *root)
{
    keys(root, "kind p n points rank thresholds counts bound eg_bound slices power");
    require(equals(get(root, "kind"), "slice"), "slice kind");
    int p = number(get(root, "p"), 3, 5);
    int n = number(get(root, "n"), 2, 3);
    require((p == 3 && n == 3) || (p == 5 && n == 2), "slice parameters");
    int q = p == 3 ? 27 : 25;
    bool member[SLICE_Q] = {false};
    int size = slice_points(get(root, "points"), p, n, q, member);
    int t[3], power_t[3];
    int bound = slice_budget(root, p, n, size, t);

    const Node *power = get(root, "power");
    keys(power, "n rank thresholds counts bound eg_bound");
    int dimension = number(get(power, "n"), 2*n, 12);
    require(dimension % n == 0, "slice tensor power");
    int rank = 1;
    for (int i = 0; i < dimension / n; ++i)
        rank *= size;
    slice_budget(power, p, dimension, rank, power_t);

    const Node *groups = get(root, "slices");
    require(len(groups) == bound, "slice count");
    slice_factorization(groups, p, q, t, member);
}
