/* Upper hulls in dimension two or three and planar hinge arrangements.
 * Included by tropical_cert.c after the checked rational and reader routines. */

enum { GEO_TERMS = 20, GEO_BASES = 4845 }; /* binomial(20,4) */

typedef struct {
    int exponent[3];
    Q height;
} GeoTerm;

typedef struct {
    int mask;
    Q point[3], volume;
} GeoCell;

static Q geo_minor(Q a, Q b, Q c, Q d)
{
    return sub(mul(a, d), mul(b, c));
}

static Q geo_det(Q m[3][3], int dim)
{
    if (dim == 2)
        return geo_minor(m[0][0], m[0][1], m[1][0], m[1][1]);
    Q sum = q(0);
    for (int i = 0; i < 3; ++i) {
        int j = (i + 1) % 3, k = (i + 2) % 3;
        Q minor = geo_minor(m[1][j], m[1][k], m[2][j], m[2][k]);
        sum = add(sum, mul(m[0][i], minor));
    }
    return sum;
}

/* A basis gives a vertex exactly when all remaining lifts lie weakly
 * below its supporting plane. Compute the complete set on the plane,
 * including terms that lie inside a face. */
static int geo_vertex(int dim, int n, const GeoTerm *terms,
                      const int *basis, GeoCell *cell)
{
    const GeoTerm *origin = &terms[basis[0]];
    Q m[3][3], h[3];
    for (int i = 0; i < dim; ++i) {
        const GeoTerm *t = &terms[basis[i + 1]];
        h[i] = sub(origin->height, t->height);
        for (int j = 0; j < dim; ++j)
            m[i][j] = q(t->exponent[j] - origin->exponent[j]);
    }
    Q det = geo_det(m, dim);
    if (!det.n)
        return 0;
    for (int j = 0; j < dim; ++j) {
        Q saved[3];
        for (int i = 0; i < dim; ++i) {
            saved[i] = m[i][j];
            m[i][j] = h[i];
        }
        cell->point[j] = divide(geo_det(m, dim), det);
        for (int i = 0; i < dim; ++i)
            m[i][j] = saved[i];
    }
    cell->mask = 0;
    int tied = 0;
    for (int i = 0; i < n; ++i) {
        Q delta = sub(terms[i].height, origin->height);
        for (int j = 0; j < dim; ++j) {
            int dx = terms[i].exponent[j] - origin->exponent[j];
            delta = add(delta, mul(q(dx), cell->point[j]));
        }
        if (delta.n > 0)
            return 0;
        if (!delta.n) {
            cell->mask |= 1 << i;
            ++tied;
        }
    }
    cell->volume = tied == dim + 1 ? (det.n < 0 ? neg(det) : det) : q(0);
    return 1;
}

/* Distinct upper cells intersect in dimension at most dim-1. In three
 * dimensions any two shared terms and one off their line suffice. */
static int geo_facet(int dim, int n, const GeoTerm *terms, int shared)
{
    const int *a = NULL, *b = NULL;
    for (int i = 0; i < n; ++i) {
        if (!(shared & (1 << i)))
            continue;
        const int *c = terms[i].exponent;
        if (!a) {
            a = c;
        } else if (!b) {
            b = c;
            if (dim == 2)
                return 1;
        } else {
            for (int j = 0; j < 3; ++j) {
                int k = (j + 1) % 3;
                if (geo_minor(q(b[j] - a[j]), q(b[k] - a[k]),
                              q(c[j] - a[j]), q(c[k] - a[k])).n)
                    return 1;
            }
        }
    }
    return 0;
}

static void verify_newton(void)
{
    int dim = integer(2, 3);
    int n = integer(dim + 1, GEO_TERMS);
    GeoTerm terms[GEO_TERMS];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < dim; ++j)
            terms[i].exponent[j] = integer(0, 1000000);
        terms[i].height = read_q();
        for (int k = 0; k < i; ++k) {
            int different = 0;
            for (int j = 0; j < dim; ++j)
                different |= terms[i].exponent[j] != terms[k].exponent[j];
            check(different);
        }
    }

    /* Exhaust independent supports to check completeness. One cell can
     * arise from many bases. Its full tie mask fixes the point uniquely. */
    GeoCell cells[GEO_BASES];
    int basis[4] = {0, 1, 2, 3};
    int count = 0;
    for (;;) {
        GeoCell candidate = {0};
        if (geo_vertex(dim, n, terms, basis, &candidate)) {
            int pos = 0;
            while (pos < count && cells[pos].mask < candidate.mask)
                ++pos;
            if (pos == count || cells[pos].mask != candidate.mask) {
                check(count < GEO_BASES);
                for (int k = count; k > pos; --k)
                    cells[k] = cells[k - 1];
                cells[pos] = candidate;
                ++count;
            }
        }
        int j = dim;
        while (j >= 0 && basis[j] == n - dim - 1 + j)
            --j;
        if (j < 0)
            break;
        ++basis[j];
        for (++j; j <= dim; ++j)
            basis[j] = basis[j - 1] + 1;
    }
    expect("CELLS");
    check(integer(1, GEO_BASES) == count);
    for (int i = 0; i < count; ++i) {
        check(integer(1, (1 << n) - 1) == cells[i].mask);
        for (int j = 0; j < dim; ++j)
            check(eq(read_q(), cells[i].point[j]));
        check(eq(read_q(), cells[i].volume));
    }
    expect("DUAL");
    int remaining = integer(0, count * (count - 1) / 2);
    for (int i = 0; i < count; ++i) {
        for (int j = i + 1; j < count; ++j) {
            if (geo_facet(dim, n, terms, cells[i].mask & cells[j].mask)) {
                check(remaining > 0);
                check(integer(0, count - 1) == i);
                check(integer(0, count - 1) == j);
                --remaining;
            }
        }
    }
    check(remaining == 0);
}

enum { HINGES = 10 };

typedef struct {
    Q coeff[3], weight;
} Hinge;

static Q hinge_pivot(const Hinge *u)
{
    return u->coeff[0].n ? u->coeff[0] : u->coeff[1];
}

static Q hinge_value(const Hinge *u, Q x, Q y)
{
    return add(add(mul(u->coeff[0], x), mul(u->coeff[1], y)), u->coeff[2]);
}

/* A sum of nonnegative multiples of hinges expands into a maximum of
 * affine subset sums. Empty, repeated and dominated forms count here. */
static void hinge_polynomial(int n, const Hinge *units, int sign)
{
    Q scaled[HINGES][3];
    int size = 0;
    for (int i = 0; i < n; ++i) {
        if (cmp(units[i].weight, q(0)) != sign)
            continue;
        Q w = sign == 1 ? units[i].weight : neg(units[i].weight);
        for (int j = 0; j < 3; ++j)
            scaled[size][j] = mul(w, units[i].coeff[j]);
        ++size;
    }
    check(integer(1, 1 << n) == (1 << size));
    for (int mask = 0; mask < (1 << size); ++mask) {
        for (int j = 0; j < 3; ++j) {
            Q sum = q(0);
            for (int i = 0; i < size; ++i) {
                if (mask & (1 << i))
                    sum = add(sum, scaled[i][j]);
            }
            check(eq(read_q(), sum));
        }
    }
}

/* Opposite orientations contribute the same jump per absolute scale.
 * A group with zero total jump is affine across its entire line. */
static int hinge_lines(int n, const Hinge *units, Hinge *lines)
{
    int groups = 0;
    for (int i = 0; i < n; ++i) {
        Q pivot = hinge_pivot(&units[i]);
        if (!pivot.n)
            continue;
        Hinge canonical;
        for (int j = 0; j < 3; ++j)
            canonical.coeff[j] = divide(units[i].coeff[j], pivot);
        canonical.weight = mul(units[i].weight, pivot.n < 0 ? neg(pivot) : pivot);
        int k = 0;
        while (k < groups) {
            int j = 0;
            while (j < 3 && eq(lines[k].coeff[j], canonical.coeff[j]))
                ++j;
            if (j == 3)
                break;
            ++k;
        }
        if (k == groups)
            lines[groups++] = canonical;
        else
            lines[k].weight = add(lines[k].weight, canonical.weight);
    }
    int active = 0;
    for (int k = 0; k < groups; ++k) {
        if (lines[k].weight.n)
            lines[active++] = lines[k];
    }
    return active;
}

/* Each new line splits one region per open segment between consecutive
 * intersections, including unbounded segments. Store the free coordinate
 * along the new line to deduplicate concurrent intersections. */
static int hinge_regions(int size, const Hinge *lines)
{
    int count = 1;
    for (int i = 0; i < size; ++i) {
        const Q *a = lines[i].coeff;
        Q cuts[HINGES];
        int distinct = 0;
        for (int j = 0; j < i; ++j) {
            const Q *b = lines[j].coeff;
            Q det = geo_minor(a[0], a[1], b[0], b[1]);
            if (!det.n)
                continue;
            Q num = a[0].n ? geo_minor(a[2], a[0], b[2], b[0])
                           : geo_minor(a[1], a[2], b[1], b[2]);
            Q cut = divide(num, det);
            int k = 0;
            while (k < distinct && !eq(cuts[k], cut))
                ++k;
            if (k == distinct)
                cuts[distinct++] = cut;
        }
        count += distinct + 1;
    }
    return count;
}

static void hinge_affine(int n, const Hinge *units, Q x, Q y)
{
    Q form[3] = {q(0), q(0), q(0)};
    for (int i = 0; i < n; ++i) {
        Q value = hinge_value(&units[i], x, y);
        /* On a canceled line evaluate the activation at the formal
         * perturbation (x + eps, y + eps^2). This keeps affine terms
         * such as relu(x) - relu(-x) even at x = 0. */
        if (value.n > 0 || (!value.n && hinge_pivot(&units[i]).n > 0)) {
            for (int j = 0; j < 3; ++j)
                form[j] = add(form[j], mul(units[i].weight, units[i].coeff[j]));
        }
    }
    for (int j = 0; j < 3; ++j)
        check(eq(read_q(), form[j]));
}

static void verify_relu(void)
{
    int n = integer(1, HINGES);
    Hinge units[HINGES], lines[HINGES];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < 3; ++j)
            units[i].coeff[j] = read_q();
        units[i].weight = read_q();
    }
    expect("F");
    hinge_polynomial(n, units, 1);
    expect("G");
    hinge_polynomial(n, units, -1);
    expect("LINES");
    int size = hinge_lines(n, units, lines);
    check(integer(0, n) == size);
    for (int i = 0; i < size; ++i) {
        for (int j = 0; j < 3; ++j)
            check(eq(read_q(), lines[i].coeff[j]));
        check(eq(read_q(), lines[i].weight));
    }
    expect("REGIONS");
    int count = hinge_regions(size, lines);
    check(integer(1, 1 + n * (n + 1) / 2) == count);
    int previous = -1;
    for (int i = 0; i < count; ++i) {
        int mask = integer(0, (1 << size) - 1);
        check(mask > previous);
        previous = mask;
        Q x = read_q();
        Q y = read_q();
        for (int j = 0; j < size; ++j) {
            Q value = hinge_value(&lines[j], x, y);
            check(value.n != 0);
            check((value.n > 0) == ((mask >> j) & 1));
        }
        hinge_affine(n, units, x, y);
    }
}
