/* Independent finite Kakeya checks. Parameters are bounded before indexing.
 * q <= 7, n <= 5, m <= 4, q^n <= 2500. At most C(32,5) monomials
 * before support filtering. The largest mixed-radix key is below 28^5. */
#include <limits.h>

_Static_assert(INT_MAX >= INT32_MAX, "Kakeya counts need 32-bit int");
enum { K_N = 5, K_Q = 7, K_M = 4, K_D = K_Q*K_M, K_SPACE = 2500, K_TERMS = 128 };

static int k_pow(int base, int exponent)
{
    __int128 r = 1;
    for (int i = 0; i < exponent; ++i) {
        r *= base;
        require(r <= INT32_MAX, "Kakeya power overflow");
    }
    return (int)r;
}

static int k_choose(int a, int b)
{
    __int128 r = 1;
    for (int i = 1; i <= b; ++i) {
        r = r * (a+1-i) / i;
        require(r <= INT32_MAX, "Kakeya binomial overflow");
    }
    return (int)r;
}

static int k_ceiling(int a, int b)
{
    return a / b + (a % b != 0);
}

static int k_bounds(const Node *root, int q, int n, int m)
{
    int jets = k_choose(n+m-1, n), degree = -1, order = -1;
    for (int t = 1; t <= m; ++t) {
        for (int d = 0; d < t*q; ++d) {
            if (d - (t-1) < (m-t+1)*q && d >= degree) {
                degree = d;
                order = t;
            }
        }
    }
    int finite = k_ceiling(k_choose(n+degree, n), jets);
    int limit = k_ceiling(k_pow(q, 2*n), k_pow(2*q-1, n));
    number(get(root, "jets"), jets, jets);
    number(get(root, "dkss_degree"), degree, degree);
    number(get(root, "dkss_order"), order, order);
    number(get(root, "dkss_bound"), finite, finite);
    number(get(root, "dkss_limit"), limit, limit);

    /* For j coordinates before the pivot, split each exponent into
     * quotient and remainder mod q. Count quotient sums via stars and
     * bars and remainder sums by repeated convolution. */
    int counts[K_D] = {1}, residues[K_D] = {1};
    for (int j = 0; j < n; ++j) {
        for (int k = 0; k < m; ++k) {
            if (j == 0 && k) continue;
            int ways = k_choose(j+k-1, k);
            for (int r = 0; r < m*q; ++r)
                for (int d = q*k+r+1; d+(q-1)*k < m*q; ++d)
                    counts[d] += ways * residues[r];
        }
        for (int r = m*q-1; r >= 0; --r)
            for (int h = 1; h < q && h <= r; ++h)
                residues[r] += residues[r-h];
    }
    const Node *layers = get(root, "layers");
    require(len(layers) == m*q, "degree layer count");
    int dimension = 0;
    for (int d = 0; d < m*q; ++d) {
        number(at(layers, d), counts[d], counts[d]);
        dimension += counts[d];
    }
    int lower = k_ceiling(dimension, jets);
    require(lower <= k_pow(q, n), "impossible dimension");
    return number(get(root, "lower"), lower, lower);
}

typedef struct {
    int n, q, m, count, degree;
    int e[K_TERMS][K_N], c[K_TERMS], d[K_TERMS];
    int shift[K_Q][K_D][K_M];
} KPoly;

static void k_polynomial(KPoly *p, const Node *root)
{
    int q = p->q, n = p->n, m = p->m;
    const Node *terms = get(root, "terms");
    p->count = len(terms);
    require(p->count > 0 && p->count <= K_TERMS, "polynomial length");
    int previous = -1;
    for (int i = 0; i < p->count; ++i) {
        const Node *term = at(terms, i);
        require(len(term) == n+1, "monomial length");
        p->c[i] = number(at(term, 0), 1, q-1);
        int key = 0, cost = 0, pivot = 0;
        for (int j = 0; j < n; ++j) {
            int a = number(at(term, j+1), 0, m*q-1);
            p->e[i][j] = a;
            p->d[i] += a;
            key = key*m*q + a;
            cost += a / q;
            if (a) pivot = a;
        }
        require(key > previous, "unordered support");
        previous = key;
        require(p->d[i] + (q-1)*(cost - pivot/q) < m*q, "support outside space");
        if (p->degree < p->d[i]) p->degree = p->d[i];
    }
    require(p->degree >= m, "degree below multiplicity");
    number(get(root, "degree"), p->degree, p->degree);

    /* Compute [T^b](x+T)^e by recurrence, including e >= q. */
    for (int x = 0; x < q; ++x) {
        p->shift[x][0][0] = 1;
        for (int e = 1; e < m*q; ++e)
            for (int b = 0; b < m; ++b)
                p->shift[x][e][b] = (x * p->shift[x][e-1][b]
                    + (b ? p->shift[x][e-1][b-1] : 0)) % q;
    }
}

static int k_jet(const KPoly *p, const int *x, const int *beta, bool leading)
{
    int sum = 0;
    for (int i = 0; i < p->count; ++i) {
        if (leading && p->d[i] != p->degree) continue;
        int v = p->c[i];
        for (int j = 0; j < p->n && v; ++j)
            v = v * p->shift[x[j]][p->e[i][j]][beta[j]] % p->q;
        sum += v;
    }
    return sum % p->q;
}

static void k_check_jets(const KPoly *p, const int *x, int *beta, int j, int budget)
{
    if (j == p->n) {
        require(k_jet(p, x, beta, false) == 0, "nonzero Hasse coefficient");
        return;
    }
    for (int b = 0; b <= budget; ++b) {
        beta[j] = b;
        k_check_jets(p, x, beta, j+1, budget-b);
    }
}

static int k_point(const Node *a, int *x, int q, int n)
{
    require(len(a) == n, "vector length");
    int key = 0;
    for (int j = 0; j < n; ++j) {
        x[j] = number(at(a, j), 0, q-1);
        key = key*q + x[j];
    }
    return key;
}

static int k_line_key(const int *a, const int *b, int t, int q, int n)
{
    int key = 0;
    for (int j = 0; j < n; ++j)
        key = key*q + (a[j] + t*b[j]) % q;
    return key;
}

static void k_obstruction(const Node *root, const KPoly *p, int lower)
{
    int n = p->n, q = p->q, m = p->m;
    const Node *points = get(root, "points");
    require(len(points) == lower-1, "deficient set size");
    bool present[K_SPACE] = {false};
    int previous = -1, beta[K_N], a[K_N], b[K_N];
    for (int i = 0; i < len(points); ++i) {
        int key = k_point(at(points, i), a, q, n);
        require(key > previous, "unordered deficient set");
        present[key] = true;
        previous = key;
        k_check_jets(p, a, beta, 0, m-1);
    }
    k_point(get(root, "direction"), b, q, n);
    k_point(get(root, "derivative"), beta, m, n);
    int pivot = -1, w = 0;
    for (int j = 0; j < n; ++j) {
        if (b[j]) pivot = j;
        w += beta[j];
    }
    require(pivot >= 0 && b[pivot] == 1, "unnormalized direction");
    require(w < m && p->degree-w < (m-w)*q, "line inequality");
    int value = k_jet(p, b, beta, true);
    require(value != 0, "zero leading jet");
    number(get(root, "value"), value, value);

    /* Visit every line of the parallel class, including empty lines. */
    int hist[K_Q+1] = {0}, classes = k_pow(q, n-1);
    for (int i = 0; i < classes; ++i) {
        int key = i, hits = 0;
        for (int j = 0; j < n; ++j) {
            a[j] = j == pivot ? 0 : key % q;
            if (j != pivot) key /= q;
        }
        for (int t = 0; t < q; ++t)
            hits += present[k_line_key(a, b, t, q, n)];
        require(hits*(m-w) <= p->degree-w, "incidence bound");
        ++hist[hits];
    }
    const Node *incidences = get(root, "incidences");
    require(hist[q] == 0 && len(incidences) == q+1, "incidence histogram");
    for (int i = 0; i <= q; ++i) number(at(incidences, i), hist[i], hist[i]);
}

static void k_line_union(const Node *root, int q, int n, int lower)
{
    const Node *lines = get(root, "lines");
    require(len(lines) == (k_pow(q, n)-1)/(q-1), "projective direction count");
    bool seen[K_SPACE] = {false};
    int row = 0, size = 0, a[K_N], b[K_N];
    for (int j = 0; j < n; ++j) {
        int block = k_pow(q, j);
        for (int h = 0; h < block; ++h) {
            const Node *line = at(lines, row++);
            require(len(line) == 2*n, "line length");
            int code = h;
            for (int i = n-1; i >= 0; --i) {
                b[i] = i < j ? code % q : (i == j);
                if (i < j) code /= q;
                a[i] = i < j ? b[i]*b[i] % q : 0;
                number(at(line, i), b[i], b[i]);
                number(at(line, n+i), a[i], a[i]);
            }
            for (int t = 0; t < q; ++t) {
                int key = k_line_key(a, b, t, q, n);
                if (!seen[key]) ++size;
                seen[key] = true;
            }
        }
    }
    require(size >= lower, "line union below cutoff");
    number(get(root, "size"), size, size);
}

static void verify_kakeya(const Node *root)
{
    keys(root, "kind q n m jets dkss_degree dkss_order dkss_bound dkss_limit "
               "layers lower points terms degree direction derivative value incidences lines size");
    require(equals(get(root, "kind"), "kakeya"), "Kakeya kind");
    int q = number(get(root, "q"), 3, 7), n = number(get(root, "n"), 2, K_N);
    int m = number(get(root, "m"), 1, K_M);
    require((q == 3 || q == 5 || q == 7) && (m == 1 || m == 2 || m == 4)
            && k_pow(q, n) <= K_SPACE, "Kakeya parameters");
    int lower = k_bounds(root, q, n, m);
    KPoly p = {.n = n, .q = q, .m = m};
    k_polynomial(&p, root);
    k_obstruction(root, &p, lower);
    k_line_union(root, q, n, lower);
}
