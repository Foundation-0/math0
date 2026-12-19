/*
 * Integer certificate checker. One ASCII record per line, one verdict per
 * record. All certificate arithmetic uses signed checked 128-bit operations.
 * A range error is inconclusive and never counts as a mathematical failure.
 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <setjmp.h>
#include <string.h>

typedef __int128 Z;
typedef uint32_t Monomial;

enum {
    VARIABLES = 4, CONDITIONS = 8, SIZE = 32, TERMS = 128, FACTORS = 32,
    MAX_ORDER = 70,     /* binom(4 + 4, 4) for a degree-four square root */
    MAX_TERMS = 20475,  /* binom(24 + 4, 4) for a degree-24 product */
    MAX_LINE = 1048576
};

typedef struct {
    int count, degree;
    Monomial exp[TERMS];
    Z coefficient[TERMS];
} Polynomial;

typedef struct {
    char kind;
    int variables, order, degree, factors, grid;
    Z scale, determinant;
    Z entries[SIZE][SIZE], weights[FACTORS], h[5], crossed[5];
    Monomial basis[SIZE];
    Polynomial target, moments, roots[FACTORS], constraints[CONDITIONS];
    int mask[FACTORS], conditions;
} Record;

typedef Z Matrix[MAX_ORDER][MAX_ORDER];
enum Verdict { PASS, FAIL, OVERFLOW, INVALID };

/* Single-record scratch space. No allocation depends on untrusted counts. */
static Record record;
static Matrix matrix;
static jmp_buf escape;

static Z plus(Z x, Z y)
{
    Z z;
    if (__builtin_add_overflow(x, y, &z))
        longjmp(escape, OVERFLOW);
    return z;
}

static Z minus(Z x, Z y)
{
    Z z;
    if (__builtin_sub_overflow(x, y, &z))
        longjmp(escape, OVERFLOW);
    return z;
}

static Z times(Z x, Z y)
{
    Z z;
    if (__builtin_mul_overflow(x, y, &z))
        longjmp(escape, OVERFLOW);
    return z;
}

/* Dividing the minimum integer by -1 would also overflow in a % check. */
static Z divide_exact(Z x, Z y)
{
    if (y == -1)
        return minus(0, x);
    if (y == 0 || x % y != 0)
        longjmp(escape, INVALID);
    return x / y;
}

static void require(bool condition)
{
    if (!condition)
        longjmp(escape, INVALID);
}

static const char *cursor;

static bool separator(char c)
{
    return c == ' ' || c == '\t' || c == '\r';
}

static void skip_space(void)
{
    while (separator(*cursor))
        ++cursor;
}

static Z number(void)
{
    skip_space();
    bool negative = *cursor == '-';
    if (negative)
        ++cursor;
    require(*cursor >= '0' && *cursor <= '9');
    Z value = 0;
    do {
        int digit = *cursor++ - '0';
        value = plus(times(10, value), negative ? -digit : digit);
    } while (*cursor >= '0' && *cursor <= '9');
    require(*cursor == '\0' || separator(*cursor));
    return value;
}

static int bounded(int low, int high)
{
    Z x = number();
    require(low <= x && x <= high);
    return (int)x;
}

static Z positive(void)
{
    Z z = number();
    require(z > 0);
    return z;
}

/* Each exponent occupies five bits. Products have total degree <= 24,
 * so packed addition exactly implements monomial multiplication. */
static Monomial monomial(int variables, int degree)
{
    Monomial e = 0;
    for (int i = 0; i < variables; ++i) {
        int power = bounded(0, degree);
        degree -= power;
        e |= (Monomial)power << (5 * i);
    }
    return e;
}

static int total_degree(Monomial e)
{
    int degree = 0;
    for (; e; e >>= 5)
        degree += (int)(e & 31);
    return degree;
}

static void read_terms(Polynomial *p, int variables, int degree)
{
    p->count = bounded(0, TERMS);
    p->degree = 0;
    for (int i = 0; i < p->count; ++i) {
        p->coefficient[i] = number();
        require(p->coefficient[i] != 0);
        p->exp[i] = monomial(variables, degree);
        int d = total_degree(p->exp[i]);
        if (p->degree < d)
            p->degree = d;
        for (int j = 0; j < i; ++j)
            require(p->exp[j] != p->exp[i]);
    }
}

static void read_matrix(Record *r)
{
    for (int i = 0; i < r->order; ++i)
        for (int j = 0; j < r->order; ++j)
            r->entries[i][j] = number();
}

static void parse(Record *r)
{
    skip_space();
    require(*cursor != '\0');
    r->kind = *cursor++;
    require(separator(*cursor));
    switch (r->kind) {
    case 'G':
        r->variables = bounded(1, VARIABLES);
        r->scale = positive();
        read_terms(&r->target, r->variables, 16);
        r->order = bounded(1, SIZE);
        for (int i = 0; i < r->order; ++i) {
            r->basis[i] = monomial(r->variables, 8);
            for (int j = 0; j < i; ++j)
                require(r->basis[j] != r->basis[i]);
        }
        read_matrix(r);
        break;
    case 'S':
        r->variables = bounded(1, VARIABLES);
        r->degree = bounded(0, 4);
        read_terms(&r->target, r->variables, 2 * r->degree);
        read_terms(&r->moments, r->variables, 2 * r->degree);
        break;
    case 'L':
    case 'P':
        r->variables = bounded(1, VARIABLES);
        r->degree = r->kind == 'L' ? bounded(0, 4) : 0;
        r->scale = positive();
        read_terms(&r->target, r->variables, 16);
        r->conditions = r->kind == 'P' ? bounded(1, CONDITIONS) : 0;
        for (int j = 0; j < r->conditions; ++j)
            read_terms(&r->constraints[j], r->variables, 16);
        r->factors = bounded(1, FACTORS);
        for (int i = 0; i < r->factors; ++i) {
            r->weights[i] = positive();
            r->mask[i] = r->conditions ? bounded(0, (1 << r->conditions) - 1) : 0;
            read_terms(&r->roots[i], r->variables, 8);
            int degree = 2 * r->roots[i].degree;
            for (int j = 0; j < r->conditions; ++j)
                if (r->mask[i] & (1 << j))
                    degree += r->constraints[j].degree;
            require(degree <= 16);
        }
        break;
    case 'D':
        r->order = bounded(1, SIZE);
        r->determinant = number();
        read_matrix(r);
        break;
    case 'E':
        r->scale = positive();
        r->grid = bounded(0, 16);
        require(r->grid == 0 || r->grid >= 4);
        for (int i = 0; i < 5; ++i)
            r->h[i] = number();
        for (int i = 0; i < 5; ++i)
            r->crossed[i] = number();
        break;
    default:
        longjmp(escape, INVALID);
    }
    skip_space();
    require(*cursor == '\0');
}

/* A Bareiss elimination step. The trailing entries are bordered minors,
 * so the preceding nonzero pivot divides each numerator exactly. */
static void eliminate(int n, int k, Z previous)
{
    for (int i = k + 1; i < n; ++i) {
        for (int j = k + 1; j < n; ++j) {
            Z a = times(matrix[k][k], matrix[i][j]);
            Z b = times(matrix[i][k], matrix[k][j]);
            matrix[i][j] = divide_exact(minus(a, b), previous);
        }
    }
}

static void exchange(Z *x, Z *y)
{
    Z temp = *x;
    *x = *y;
    *y = temp;
}

static Z bareiss(int n)
{
    bool odd = false;
    Z previous = 1;
    for (int k = 0; k + 1 < n; ++k) {
        int p = k;
        while (p < n && matrix[p][k] == 0)
            ++p;
        if (p == n)
            return 0;
        if (p != k) {
            odd = !odd;
            for (int j = k; j < n; ++j)
                exchange(&matrix[k][j], &matrix[p][j]);
        }
        eliminate(n, k, previous);
        previous = matrix[k][k];
    }
    Z det = matrix[n - 1][n - 1];
    return odd ? minus(0, det) : det;
}

/* Fraction-free symmetric pivot LDL^T. At each step the active block is
 * the rational Schur complement times the previous positive pivot. A
 * zero diagonal is admissible exactly when its entire active row is zero. */
static bool psd(int n)
{
    Z previous = 1;
    for (int k = 0; k < n; ++k) {
        int p = -1;
        for (int i = k; i < n; ++i) {
            if (matrix[i][i] < 0)
                return false;
            if (matrix[i][i] == 0) {
                for (int j = k; j < n; ++j)
                    if (matrix[i][j] != 0)
                        return false;
            } else if (p == -1 || matrix[i][i] < matrix[p][p]) {
                p = i;
            }
        }
        if (p == -1)
            return true;
        if (p != k) {
            for (int i = k; i < n; ++i)
                exchange(&matrix[k][i], &matrix[p][i]);
            for (int i = k; i < n; ++i)
                exchange(&matrix[i][k], &matrix[i][p]);
        }
        eliminate(n, k, previous);
        previous = matrix[k][k];
    }
    return true;
}

static void copy_entries(const Record *r)
{
    for (int i = 0; i < r->order; ++i)
        for (int j = 0; j < r->order; ++j)
            matrix[i][j] = r->entries[i][j];
}

/* Stars and bars ranks four-variable monomials by degree and then by
 * successive prefix sums. The largest index is binom(28,4)-1. */
static unsigned rank_of(Monomial e)
{
    unsigned a = e & 31;
    unsigned b = a + ((e >> 5) & 31);
    unsigned c = b + ((e >> 10) & 31);
    unsigned d = c + (e >> 15);
    return a + b * (b + 1) / 2 + c * (c + 1) * (c + 2) / 6
        + d * (d + 1) * (d + 2) * (d + 3) / 24;
}

/* Keep a list of every occupied slot, even when cancellation takes its
 * coefficient to zero. Iterate only over that list during multiplication. */
typedef struct {
    bool occupied[MAX_TERMS];
    Z value[MAX_TERMS];
    Monomial exp[MAX_TERMS];
    int count;
} Expansion;

static Expansion left, right, scratch[2];

static void clear(Expansion *p)
{
    for (int i = 0; i < p->count; ++i)
        p->occupied[rank_of(p->exp[i])] = false;
    p->count = 0;
}

static void accumulate(Expansion *p, Monomial e, Z value)
{
    unsigned k = rank_of(e);
    if (!p->occupied[k]) {
        p->exp[p->count++] = e;
        p->occupied[k] = true;
        p->value[k] = value;
    } else {
        p->value[k] = plus(p->value[k], value);
    }
}

static Z get(const Expansion *p, Monomial e)
{
    unsigned k = rank_of(e);
    return p->occupied[k] ? p->value[k] : 0;
}

static bool equal(void)
{
    for (int i = 0; i < left.count; ++i) {
        Monomial e = left.exp[i];
        if (get(&left, e) != get(&right, e))
            return false;
    }
    for (int i = 0; i < right.count; ++i) {
        Monomial e = right.exp[i];
        if (!left.occupied[rank_of(e)] && get(&right, e) != 0)
            return false;
    }
    return true;
}

/* Distribute the constant and each variable square in every factor. */
static void lift(int n, int power, Monomial e, Z coefficient)
{
    if (power == 0) {
        accumulate(&left, e, coefficient);
        return;
    }
    lift(n, power - 1, e, coefficient);
    for (int i = 0; i < n; ++i)
        lift(n, power - 1, e + (2u << (5 * i)), coefficient);
}

static void expand_target(const Record *r, int power)
{
    clear(&left);
    clear(&right);
    const Polynomial *p = &r->target;
    for (int i = 0; i < p->count; ++i)
        lift(r->variables, power, p->exp[i], times(r->scale, p->coefficient[i]));
}

static bool gram(const Record *r)
{
    copy_entries(r);
    for (int i = 0; i < r->order; ++i)
        for (int j = 0; j < i; ++j)
            if (matrix[i][j] != matrix[j][i])
                return false;
    if (!psd(r->order))
        return false;
    expand_target(r, 0);
    for (int i = 0; i < r->order; ++i)
        for (int j = 0; j < r->order; ++j)
            accumulate(&right, r->basis[i] + r->basis[j], r->entries[i][j]);
    return equal();
}

static void multiply(Expansion *out, const Expansion *a, const Polynomial *b)
{
    clear(out);
    for (int i = 0; i < a->count; ++i) {
        Monomial e = a->exp[i];
        Z x = get(a, e);
        if (x != 0)
            for (int j = 0; j < b->count; ++j)
                accumulate(out, e + b->exp[j], times(x, b->coefficient[j]));
    }
}

static bool weighted_squares(const Record *r)
{
    expand_target(r, r->degree);
    for (int i = 0; i < r->factors; ++i) {
        const Polynomial *q = &r->roots[i];
        clear(&scratch[0]);
        for (int j = 0; j < q->count; ++j)
            accumulate(&scratch[0], q->exp[j], times(r->weights[i], q->coefficient[j]));
        multiply(&scratch[1], &scratch[0], q);
        int side = 1;
        for (int j = 0; j < r->conditions; ++j) {
            if (r->mask[i] & (1 << j)) {
                multiply(&scratch[1 - side], &scratch[side], &r->constraints[j]);
                side = 1 - side;
            }
        }
        const Expansion *term = &scratch[side];
        for (int j = 0; j < term->count; ++j) {
            Monomial e = term->exp[j];
            accumulate(&right, e, get(term, e));
        }
    }
    return equal();
}

static void basis(Monomial *out, int *count, int variables, int degree, Monomial e)
{
    if (variables == 0) {
        out[(*count)++] = e;
        return;
    }
    for (int i = 0; i <= degree; ++i) {
        Monomial power = (Monomial)i << (5 * (variables - 1));
        basis(out, count, variables - 1, degree - i, e + power);
    }
}

static bool separate(const Record *r)
{
    Monomial v[MAX_ORDER];
    int n = 0;
    basis(v, &n, r->variables, r->degree, 0);
    clear(&left);
    for (int i = 0; i < r->moments.count; ++i)
        accumulate(&left, r->moments.exp[i], r->moments.coefficient[i]);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            matrix[i][j] = get(&left, v[i] + v[j]);
    if (!psd(n))
        return false;
    Z pairing = 0;
    for (int i = 0; i < r->target.count; ++i) {
        Z moment = get(&left, r->target.exp[i]);
        pairing = plus(pairing, times(moment, r->target.coefficient[i]));
    }
    return pairing < 0;
}

static bool psd_pair(Z x, Z y, Z z)
{
    return x >= 0 && z >= 0 && times(x, z) >= times(y, y);
}

/* For each choice of distinct grid roots, orient the product polynomial
 * by its sign at the first omitted node. Discard it if the signs disagree.
 * Strictly increasing nodes make comparison of their indices sufficient. */
static bool facet(const Record *r, const int *roots, int degree)
{
    int orientation = 0;
    for (int node = 0; node <= r->grid; ++node) {
        int sign = 1;
        for (int i = 0; i < degree; ++i) {
            if (node == roots[i])
                sign = 0;
            if (node < roots[i])
                sign = -sign;
        }
        if (sign == 0)
            continue;
        if (orientation != 0 && orientation != sign)
            return true;
        orientation = sign;
    }

    /* The projected plane uses u = t^2 and even crossed moments. */
    bool projected = degree == 2;
    int scale = projected ? r->grid * r->grid : r->grid;
    Z f[5] = { orientation, 0, 0, 0, 0 };
    for (int i = 0; i < degree; ++i) {
        int root = projected ? roots[i] * roots[i] : roots[i];
        for (int j = i + 1; j >= 1; --j)
            f[j] = minus(times(scale, f[j - 1]), times(root, f[j]));
        f[0] = times(-root, f[0]);
    }
    Z dot = 0;
    for (int i = 0; i <= degree; ++i) {
        Z moment = projected ? r->crossed[2 * i] : r->h[i];
        dot = plus(dot, times(f[i], moment));
    }
    return dot >= 0;
}

static bool all_facets(const Record *r, int *roots, int degree, int depth)
{
    if (depth == degree)
        return facet(r, roots, degree);
    int first = depth ? roots[depth - 1] + 1 : 0;
    for (int i = first; i <= r->grid + 1 - (degree - depth); ++i) {
        roots[depth] = i;
        if (!all_facets(r, roots, degree, depth + 1))
            return false;
    }
    return true;
}

static bool dispersion(const Record *r)
{
    const Z *h = r->h;
    for (int i = 0; i < 5; ++i) {
        if (h[i] < 0 || r->crossed[i] != ((i & 1) ? 0 : times(2, h[i])))
            return false;
    }
    if (h[1] > h[0] || h[3] > h[2] || h[4] > h[3])
        return false;

    /* Include the non-principal minors. Only the 3-by-3 determinant
     * requires full elimination here. */
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            matrix[i][j] = h[i + j];
            for (int k = i + 1; k < 3; ++k)
                for (int l = j + 1; l < 3; ++l)
                    if (times(h[i + j], h[k + l]) < times(h[i + l], h[k + j]))
                        return false;
        }
    }
    if (bareiss(3) < 0 || !psd_pair(h[1], h[2], h[3]))
        return false;
    if (!psd_pair(minus(h[1], h[2]), minus(h[2], h[3]), minus(h[3], h[4])))
        return false;
    if (r->grid == 0)
        return true;
    int roots[4];
    return all_facets(r, roots, 4, 0) && all_facets(r, roots, 2, 0);
}

static bool check(const Record *r)
{
    switch (r->kind) {
    case 'G': return gram(r);
    case 'S': return separate(r);
    case 'P':
    case 'L': return weighted_squares(r);
    case 'D':
        copy_entries(r);
        return bareiss(r->order) == r->determinant;
    case 'E': return dispersion(r);
    default: return false;
    }
}

/* Catch arithmetic and syntax failures at a single record boundary.
 * No automatic object modified since setjmp is read after a jump. */
static enum Verdict process(volatile bool parsing)
{
    switch (setjmp(escape)) {
    case OVERFLOW: return OVERFLOW;
    case INVALID: return INVALID;
    default:
        if (parsing) {
            parse(&record);
            return PASS;
        }
        return check(&record) ? PASS : FAIL;
    }
}

static const char *verdict(const char *line, unsigned repetitions)
{
    static const char *const names[] = { "PASS", "FAIL", "OVERFLOW", "INVALID" };
    cursor = line;
    enum Verdict result = process(true);
    if (result == PASS) {
        /* Force one actual verification per iteration of a timing run. */
        enum Verdict (*volatile run)(bool) = process;
        for (unsigned i = 0; i < repetitions; ++i)
            result = run(false);
    }
    return names[result];
}

static unsigned repetitions(int argc, char *argv[])
{
    if (argc == 1)
        return 1;
    if (argc != 3 || strcmp(argv[1], "--repeat") != 0)
        return 0;
    unsigned count = 0;
    for (const char *s = argv[2]; *s; ++s) {
        if (*s < '0' || *s > '9' || count > 1000000)
            return 0;
        count = 10 * count + (unsigned)(*s - '0');
    }
    return count <= 10000000 ? count : 0;
}

int main(int argc, char *argv[])
{
    unsigned count = repetitions(argc, argv);
    if (!count) {
        fputs("usage: positivity_cert [--repeat N]  (1 <= N <= 10000000)\n", stderr);
        return 2;
    }
    static char line[MAX_LINE + 1];
    bool seen = false;
    for (;;) {
        size_t length = 0;
        bool malformed = false;
        int c;
        while ((c = getchar()) != EOF && c != '\n') {
            if (length == MAX_LINE || c == 0 || c > 127)
                malformed = true;
            else
                line[length++] = (char)c;
        }
        if (c == EOF && length == 0 && !malformed)
            break;
        seen = true;
        line[length] = '\0';
        if (puts(malformed ? "INVALID" : verdict(line, count)) == EOF)
            return 1;
    }
    if (ferror(stdin) || fflush(stdout) == EOF)
        return 1;
    if (!seen) {
        fputs("expected at least one record\n", stderr);
        return 2;
    }
    return 0;
}
