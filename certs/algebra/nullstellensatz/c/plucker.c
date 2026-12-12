/* Exterior algebra on at most six basis vectors. A set is a bit mask,
   with the highest bit denoting the first column. Thus decreasing masks
   enumerate fixed-cardinality subsets in lexicographic tuple order. */
#include "core.h"

static int cardinality(int mask)
{
    int size = 0;
    for (; mask; mask &= mask - 1)
        size++;
    return size;
}

static Poly *minor_det(Poly *matrix[3][6], int row, int mask, int m)
{
    if (!mask)
        return one();
    Poly *det = zero();
    int sign = 1;
    for (int i = 0; i < m; i++) {
        int bit = 1 << (m - 1 - i);
        if (mask & bit) {
            Poly *cofactor = minor_det(matrix, row + 1, mask ^ bit, m);
            Poly *term = mul(matrix[row][i], cofactor);
            det = sign > 0 ? add(det, term) : sub(det, term);
            sign = -sign;
        }
    }
    return det;
}

/* The sign records the removed element's position in B, then the
   transpositions to insert it in A after appending it on the right. */
static int relations(Poly **out, int k, int m, const int *index)
{
    int limit = 1 << m;
    int count = 0;
    for (int a = limit - 1; a > 0; a--) {
        if (cardinality(a) != k - 1)
            continue;
        for (int b = limit - 1; b > 0; b--) {
            if (cardinality(b) != k + 1)
                continue;
            Poly *q = zero();
            int j = 0;
            for (int bit = limit / 2; bit; bit >>= 1) {
                if (!(b & bit))
                    continue;
                if (!(a & bit)) {
                    Poly *x = var(index[a | bit]), *y = var(index[b ^ bit]);
                    int parity = (j + cardinality(a & (bit - 1))) % 2;
                    q = parity ? sub(q, mul(x, y)) : add(q, mul(x, y));
                }
                j++;
            }
            if (!q->len)
                continue;
            if (q->t[0].c.num < 0)
                q = scale(q, rat(-1, 1));
            int seen = 0;
            for (int i = 0; i < count; i++)
                seen |= eq(out[i], q);
            if (!seen) {
                check(count < 45, "excess relations");
                out[count++] = q;
            }
        }
    }
    return count;
}

static Poly *evaluate(Poly *q, Poly **coords, int d)
{
    Poly *sum = zero();
    for (int i = 0; i < q->len; i++) {
        Poly *term = scale(one(), q->t[i].c);
        for (int j = 0; j < d; j++)
            for (int e = 0; e < q->t[i].e[j]; e++)
                term = mul(term, coords[j]);
        sum = add(sum, term);
    }
    return sum;
}

static void syzygy(Poly **quadrics)
{
    char **terms = next("syzygy", 5);
    Poly *sum = zero();
    for (int i = 0; i < 5; i++) {
        Poly *c = poly(terms[i]);
        check(c->len > 0, "zero syzygy coefficient");
        for (int j = 0; j < c->len; j++) {
            int degree_sum = 0;
            for (int v = 0; v < n; v++)
                degree_sum += c->t[j].e[v];
            check(degree_sum == 1, "expected linear syzygy coefficient");
        }
        sum = add(sum, mul(c, quadrics[i]));
    }
    check(!sum->len, "invalid Plucker syzygy");
}

void verify_plucker(const char *name)
{
    int k, m, d, count;
    if (!strcmp(name, "gr24")) {
        k = 2; m = 4; d = 6; count = 1;
    } else if (!strcmp(name, "gr25")) {
        k = 2; m = 5; d = 10; count = 5;
    } else {
        check(!strcmp(name, "gr36"), "unknown Grassmannian");
        k = 3; m = 6; d = 20; count = 45;
    }
    check(prime == 0 && n == (d > k*m ? d : k*m), "wrong Plucker ring");
    char **space = next("space", 2);
    check(nat(space[0], 6) == k && nat(space[1], 6) == m, "wrong space");

    Poly *matrix[3][6], *generic[3][6];
    for (int i = 0; i < k; i++) {
        char **row = next("row", m);
        for (int j = 0; j < m; j++) {
            matrix[i][j] = scale(one(), rational(row[j]));
            generic[i][j] = var(i*m + j);
        }
    }
    Poly *numeric[20], *universal[20];
    int masks[20], index[64] = {0}, position = 0, full_rank = 0;
    char **entries = next("minors", d);
    for (int mask = (1 << m) - 1; mask > 0; mask--) {
        if (cardinality(mask) != k)
            continue;
        int i = position++;
        check(i < d, "too many coordinates");
        masks[i] = mask;
        index[mask] = i;
        universal[i] = minor_det(generic, 0, mask, m);
        numeric[i] = minor_det(matrix, 0, mask, m);
        check(eq(numeric[i], scale(one(), rational(entries[i]))), "invalid maximal minor");
        full_rank |= numeric[i]->len > 0;
    }
    check(position == d && full_rank, "missing minors or deficient rank");

    Poly *quadrics[45];
    check(nat(next("quadrics", 1)[0], 45) == count &&
          relations(quadrics, k, m, index) == count, "wrong Plucker relation count");
    for (int i = 0; i < count; i++) {
        void *scratch = mark();
        Poly *q = poly(next("quad", 1)[0]);
        check(eq(q, quadrics[i]), "wrong Plucker quadric");
        check(!evaluate(q, numeric, d)->len, "minor relation failed");
        check(!evaluate(q, universal, d)->len, "polynomial identity failed");
        release(scratch);
    }
    if (m == 5)
        syzygy(quadrics);

    int first = ((1 << k) - 1) << (m - k);
    int second = first >> k;
    Poly *witness[20];
    char **form = next("obstruction", d);
    for (int i = 0; i < d; i++) {
        witness[i] = constant(masks[i] == first || masks[i] == second);
        check(eq(witness[i], scale(one(), rational(form[i]))), "wrong exterior form");
    }
    char **values = next("values", count);
    int obstruction = 0;
    for (int i = 0; i < count; i++) {
        Poly *value = evaluate(quadrics[i], witness, d);
        check(eq(value, scale(one(), rational(values[i]))), "incorrect obstruction");
        obstruction |= value->len > 0;
    }
    check(obstruction, "no failed relation");
}
