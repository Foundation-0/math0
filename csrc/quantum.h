/* Packed Paulis modulo phase. Bits 0..n-1 encode X, bits n..2n-1 encode Z. */
#ifndef ERROR_CODES_QUANTUM_H
#define ERROR_CODES_QUANTUM_H

enum { Q_MAX_N = 23, Q_BITS = 2 * Q_MAX_N };

typedef struct {
    uint64_t row[Q_BITS];
    uint64_t pivot[Q_BITS]; /* one-hot masks */
    int rank;
} QSpace;

static int q_weight(uint64_t p, int n)
{
    return __builtin_popcountll((p | (p >> n)) & ((UINT64_C(1) << n) - 1));
}

static void q_reduce(QSpace *space, int rows, int width)
{
    int r = 0;
    for (int j = 0; j < width && r < rows; ++j) {
        uint64_t bit = UINT64_C(1) << j;
        int i = r;
        while (i < rows && !(space->row[i] & bit))
            ++i;
        if (i == rows)
            continue;
        uint64_t temp = space->row[i];
        space->row[i] = space->row[r];
        space->row[r] = temp;
        for (i = 0; i < rows; ++i)
            if (i != r && (space->row[i] & bit))
                space->row[i] ^= space->row[r];
        space->pivot[r++] = bit;
    }
    space->rank = r;
}

static bool q_member(const QSpace *space, uint64_t p)
{
    for (int i = 0; i < space->rank; ++i)
        if (p & space->pivot[i])
            p ^= space->row[i];
    return p == 0;
}

/* Each free column of the reduced S J gives a vector in its kernel. */
static int q_kernel(const QSpace *eq, int width, uint64_t *basis)
{
    uint64_t used = 0;
    for (int i = 0; i < eq->rank; ++i)
        used |= eq->pivot[i];
    int count = 0;
    for (int j = 0; j < width; ++j) {
        uint64_t bit = UINT64_C(1) << j;
        if (used & bit)
            continue;
        uint64_t p = bit;
        for (int i = 0; i < eq->rank; ++i)
            if (eq->row[i] & bit)
                p |= eq->pivot[i];
        basis[count++] = p;
    }
    return count;
}

static bool q_commutes(const QSpace *eq, uint64_t p)
{
    for (int i = 0; i < eq->rank; ++i)
        if (__builtin_parityll(p & eq->row[i]))
            return false;
    return true;
}

/* axis = 0 visits all three labels. The two CSS passes restrict to X or Z.
   Selecting sites in increasing order visits each nonempty support once
   per labeling. At every node, zero syndrome requires membership in S. */
static bool q_low(const QSpace *s, const QSpace *eq, int n, int axis,
                  int start, int left, uint64_t p)
{
    if (q_commutes(eq, p) && !q_member(s, p))
        return false;
    if (left == 0)
        return true;
    for (int i = start; i < n; ++i) {
        uint64_t x = UINT64_C(1) << i;
        uint64_t z = x << n;
        if (axis != 2 && !q_low(s, eq, n, axis, i + 1, left - 1, p | x))
            return false;
        if (axis != 1 && !q_low(s, eq, n, axis, i + 1, left - 1, p | z))
            return false;
        if (!axis && !q_low(s, eq, n, axis, i + 1, left - 1, p | x | z))
            return false;
    }
    return true;
}

/* Consecutive reflected Gray words differ at the lowest set bit of i. */
static bool q_distribution(const uint64_t *basis, int rank, int n, const uint64_t *claim)
{
    uint64_t histogram[Q_MAX_N + 1] = {1};
    uint64_t p = 0;
    for (uint64_t i = 1; i < (UINT64_C(1) << rank); ++i) {
        p ^= basis[__builtin_ctzll(i)];
        ++histogram[q_weight(p, n)];
    }
    return memcmp(histogram, claim, (n + 1) * sizeof(*claim)) == 0;
}

static bool q_shor(const QSpace *s, int n)
{
    int pairs = 0;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            pairs += q_member(s, ((UINT64_C(1) << i) | (UINT64_C(1) << j)) << n);
    return pairs == 9 && q_member(s, UINT64_C(3) << n);
}

/* The caller restricts (n,k,d) to the supported cases. */
static bool verify_quantum(const uint64_t *data, size_t count)
{
    if (count < 7 || data[0] > Q_MAX_N || !data[1] || data[1] >= data[0]
        || !data[2] || data[2] > data[0] || data[3] > 1)
        return false;
    int n = (int)data[0], k = (int)data[1], d = (int)data[2], r = n - k;
    if (count != (size_t)(7 + r + 2 * (n + 1)) || r < 2 * (d - 1))
        return false;
    uint64_t mask = (UINT64_C(1) << n) - 1;
    uint64_t logical = data[6];
    const uint64_t *rows = data + 7, *a = rows + r, *b = a + n + 1;
    QSpace s = {0}, eq = {0};
    bool css = true;
    for (int i = 0; i < r; ++i) {
        if (rows[i] >> (2 * n))
            return false;
        uint64_t x = rows[i] & mask, z = rows[i] >> n;
        if (x && z)
            css = false;
        s.row[i] = rows[i];
        eq.row[i] = (x << n) | z;
    }

    if (css != (n != 5) || data[3] != (uint64_t)css)
        return false;
    eq.rank = r;
    for (int i = 0; i < r; ++i)
        if (!q_commutes(&eq, rows[i])) /* S J S^T = 0 */
            return false;
    q_reduce(&s, r, 2 * n);
    q_reduce(&eq, r, 2 * n);
    if (s.rank != r || eq.rank != r)
        return false;
    if ((logical >> (2 * n)) || q_weight(logical, n) != d ||
        !q_commutes(&eq, logical) || q_member(&s, logical))
        return false;

    uint64_t size_a = UINT64_C(1) << r, size_b = UINT64_C(1) << (n + k);
    uint64_t sum_a = 0, sum_b = 0, low = 0;
    if (a[0] != 1 || b[0] != 1 || b[d] <= a[d])
        return false;
    for (int i = 0; i <= n; ++i) {
        if (a[i] > size_a || b[i] > size_b || a[i] > b[i])
            return false;
        sum_a += a[i];
        sum_b += b[i];
        if (i < d && a[i] != b[i])
            return false;
        if (i > 0 && i < d)
            low += a[i];
    }
    if (sum_a != size_a || sum_b != size_b || data[4] != low ||
        low != (n == 9 ? 9u : 0u) || (n == 9 && !q_shor(&s, n)))
        return false;

    uint64_t ball = 0, power = 1;
    for (int i = 0; i <= (d - 1) / 2; ++i) {
        ball += power * choose(n, i);
        power *= 3;
    }
    if (ball != data[5] || (!low && ball > size_a) ||
        (n == 5 && (ball != size_a || r != 2 * (d - 1))))
        return false;
    if (!macwilliams(a, b, n, 4))
        return false;

    /* For CSS, X and Z components have disjoint syndrome coordinates in
       the supplied basis. Each component weighs at most the original error.
       When both belong to S, so does their product modulo phase. */
    if (css) {
        if (!q_low(&s, &eq, n, 1, 0, d - 1, 0) ||
            !q_low(&s, &eq, n, 2, 0, d - 1, 0))
            return false;
    } else if (!q_low(&s, &eq, n, 0, 0, d - 1, 0)) {
        return false;
    }

    uint64_t normalizer[Q_BITS];
    int dimension = q_kernel(&eq, 2 * n, normalizer);
    return dimension == n + k && q_distribution(rows, r, n, a) &&
           q_distribution(normalizer, dimension, n, b);
}

#endif
